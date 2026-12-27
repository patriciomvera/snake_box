import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s24514 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172003) (lf 57349) (lf 57349)) (node (lf 2214830097) (lf 136354072559706) (lf 2214830097) (lf 2214830097)) (node (lf 15906463885) (lf 8707709960891962720276) (lf 15906463885) (lf 15906463885)) (node (lf 8255332411) (lf 990895279094595644) (lf 8255332411) (lf 8255332411))) (node (node (lf 1188963496839159812) (lf 102264245534736) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1053944578863022218) (lf 8855419057754612645974) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14765670548) (lf 945846087204765732) (lf 14765670548) (lf 14765670548)) (lf 3490077)) (node (node (lf 44533509398541) (lf 963865983540641816) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407855654) (lf 738665110243147784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843877) (lf 846770196219133994) (lf 843877) (lf 843877)) (lf 3195211)) (node (node (lf 1946378259) (lf 16107503728) (lf 1946378259) (lf 1946378259)) (node (lf 138551150198940) (lf 936825693676273676) (lf 138551150198940) (lf 138551150198940)) (node (lf 68727060930661) (lf 8707691962986127622194) (lf 68727060930661) (lf 68727060930661)) (lf 3375481))) (node (node (node (lf 1335431) (lf 837769597188259894) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 8855301942174068244526) (lf 303139) (lf 303139)) (node (lf 114912858300559) (lf 6567788577942053109796) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980353213) (lf 129749620686916) (lf 16980353213) (lf 16980353213))) (node (node (lf 5033517067) (lf 7084369458605781860368) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688721) (lf 90167738884132) (lf 62125695688721) (lf 62125695688721)) (node (lf 66526426882073) (lf 90167738957860) (lf 66526426882073) (lf 66526426882073)) (lf 3309863)) (node (node (lf 936836693155233928) (lf 1080977167783411736) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558553) (lf 828737105206640648) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990891) (lf 1062947375842476080) (lf 1990891) (lf 1990891)) (lf 3359063)) (node (node (lf 15944730714125) (lf 1080977171541786702) (lf 15944730714125) (lf 15944730714125)) (node (lf 565315) (lf 6936714443421567451156) (lf 565315) (lf 565315)) (node (lf 1974385) (lf 97864320221234) (lf 1974385) (lf 1974385)) (lf 3539327))) (node (node (node (lf 4630814725) (lf 1080977171206242382) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 9150566940944269787182) (lf 56628540203047) (lf 56628540203047)) (node (lf 1513271053890756624) (lf 936838887815643172) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 1974465)) (node (node (lf 1206980094371930122) (lf 9150593946049359642640) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1089971177395601554) (lf 6376063044) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 828753596807315494) (lf 1810525) (lf 1810525)) (lf 3424565)) (node (node (lf 7748434236364146507923) (lf 113260167282716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 738667309266403340) (lf 1531963) (lf 1531963)) (node (lf 15906676901) (lf 103361072824368) (lf 15906676901) (lf 15906676901)) (lf 3408225)) (node (node (lf 103914654638229) (lf 123156980039726) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027736550504384708614) (lf 828743699055116308) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986896947) (lf 891813887195267128) (lf 7986896947) (lf 7986896947)) (lf 548888))) (node (node (node (lf 9597689991) (lf 1080943082922508304) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 9298122889031309770816) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033618214931) (lf 7305739405685070168100) (lf 50033618214931) (lf 50033618214931)) (lf 3293449)) (node (node (lf 9731956875) (lf 131952670539800) (lf 9731956875) (lf 9731956875)) (node (lf 3825508373) (lf 129749620613208) (lf 3825508373) (lf 3825508373)) (node (lf 1843421) (lf 1062940778773151782) (lf 1843421) (lf 1843421)) (lf 3506497)) (node (node (lf 5838921751) (lf 8855301932278463594524) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 936825693676109836) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196226605860044900) (lf 111058459639856) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3178861)) (node (node (lf 270359) (lf 138550948364346) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 801722104512135188) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2039929) (lf 8707854095871248138296) (lf 2039929) (lf 2039929)) (lf 1376419)))) (node (node (node (node (lf 548869) (lf 16107462768) (lf 548869) (lf 548869)) (node (lf 4362346521) (lf 138553498501216) (lf 4362346521) (lf 4362346521)) (node (lf 15906611341) (lf 1062930883168206868) (lf 15906611341) (lf 15906611341)) (node (lf 68727732019293) (lf 108859436351556) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 92918464454789) (lf 119856431841296) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060967) (lf 9150666044325327929434) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426915254343) (lf 1062939679261229092) (lf 65426915254343) (lf 65426915254343)) (lf 3473695)) (node (node (lf 82208726765350394861289480) (lf 1116988373152940056) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 101717107957911) (lf 828737101985349640) (lf 101717107957911) (lf 101717107957911)) (node (lf 942187) (lf 1062942977796112426) (lf 942187) (lf 942187)) (lf 3359055)) (node (node (lf 6107127827) (lf 963865989043896366) (lf 6107127827) (lf 6107127827)) (node (lf 516151) (lf 76973599129612) (lf 516151) (lf 516151)) (node (lf 1639378441600868458) (lf 846774592386596914) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3539321))) (node (node (node (lf 1597587) (lf 1080963977066709046) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 8043708253324154880046) (lf 1351843) (lf 1351843)) (node (lf 114363102478478) (lf 8707610890496253411364) (lf 114363102478478) (lf 114363102478478)) (node (lf 1007727) (lf 108859436630086) (lf 1007727) (lf 1007727))) (node (node (lf 13624254603) (lf 8265006115321614434320) (lf 13624254603) (lf 13624254603)) (node (lf 1369155862660497424) (lf 101161445556272) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1794139) (lf 846767993437683750) (lf 1794139) (lf 1794139)) (lf 3244331)) (node (node (lf 3422724115) (lf 1135026961187029016) (lf 3422724115) (lf 3422724115)) (node (lf 8120639513) (lf 846751503716155400) (lf 8120639513) (lf 8120639513)) (node (lf 8929278100447367282850) (lf 891813885987192880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178841)) (node (node (lf 51131384569877) (lf 1135024765116842070) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 738671709728833556) (lf 1630403) (lf 1630403)) (node (lf 62129722695761) (lf 7674692312553558081592) (lf 62129722695761) (lf 62129722695761)) (lf 92369916657680))) (node (node (node (lf 10000375941) (lf 1080981569252753494) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 9150666020136072118318) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448465) (lf 1062939679261065252) (lf 14027448465) (lf 14027448465)) (lf 3187075)) (node (node (lf 9731940491) (lf 783712100156669976) (lf 9731940491) (lf 9731940491)) (node (lf 3825623077) (lf 129749620613188) (lf 3825623077) (lf 3825623077)) (node (lf 68725987057693) (lf 909818389160558630) (lf 68725987057693) (lf 68725987057693)) (lf 3506487)) (node (node (lf 1946361877) (lf 131951865233436) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550600218) (lf 8707601870102859120652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986815079) (lf 111055641018416) (lf 7986815079) (lf 7986815079)) (lf 3514795)) (node (node (lf 121508719763613) (lf 102266795671606) (lf 121508719763613) (lf 121508719763613)) (node (lf 14430036103) (lf 936830091722620948) (lf 14430036103) (lf 14430036103)) (node (lf 8121131123) (lf 909828286778523704) (lf 8121131123) (lf 8121131123)) (lf 117660831105048))) (node (node (node (lf 11208351879) (lf 7084252365015470014480) (lf 11208351879) (lf 11208351879)) (node (lf 101166412513416) (lf 9298239982621621616704) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020456222074355730) (lf 828752498369429540) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3293453)) (node (node (lf 11745222795) (lf 12214255640) (lf 11745222795) (lf 11745222795)) (node (lf 7852236837) (lf 630578717843881992) (lf 7852236837) (lf 7852236837)) (node (lf 16980353181) (lf 828755793683021866) (lf 16980353181) (lf 16980353181)) (lf 3195205)) (node (node (lf 14429642887) (lf 8265069172313467502620) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 76973598965772) (lf 68723570860061) (lf 68723570860061)) (node (lf 1621361844068098148) (lf 1062964968028782640) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3309933)) (node (node (lf 188431) (lf 123158187999296) (lf 188431) (lf 188431)) (node (lf 13893197963) (lf 7305739396888977145876) (lf 13893197963) (lf 13893197963)) (node (lf 66528306077753) (lf 103359999148092) (lf 66528306077753) (lf 66528306077753)) (lf 105564391891008)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644595832) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 7084369475098456277038) (lf 6510092321) (lf 6510092321)) (node (lf 1062970472298791052) (lf 8707800032884510294036) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 68726792364093) (lf 114356189265988) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 756683911430455428) (lf 138548129792016) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218744414351) (lf 76972189843468) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 936838889426518052) (lf 118211661586583) (lf 118211661586583)) (lf 3195173)) (node (node (lf 79724190736521) (lf 1116992771199516696) (lf 79724190736521) (lf 79724190736521)) (node (lf 101167352135846) (lf 74773770403848) (lf 101167352135846) (lf 101167352135846)) (node (lf 1892581) (lf 828760191729549360) (lf 1892581) (lf 1892581)) (lf 3490127)) (node (node (lf 12550643867) (lf 1080963977402253366) (lf 12550643867) (lf 12550643867)) (node (lf 96716463925156082222497824) (lf 990868890010189836) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16980484331) (lf 936846584397201458) (lf 16980484331) (lf 16980484331)) (lf 3391869))) (node (node (node (lf 1409359877) (lf 981886984287633466) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 9298086850338686091310) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 7674611236765148987428) (lf 62128917192783) (lf 62128917192783)) (node (lf 2072825) (lf 114356994637904) (lf 2072825) (lf 2072825))) (node (node (lf 13624369291) (lf 7896134284241535614992) (lf 13624369291) (lf 13624369291)) (node (lf 3691405331) (lf 120952655151152) (lf 3691405331) (lf 3691405331)) (node (lf 104576584825608357357895706) (lf 91265371078694) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457327)) (node (node (lf 10403094675) (lf 11275567132) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297257) (lf 666609713886167052) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047258181) (lf 990893079265738800) (lf 7047258181) (lf 7047258181)) (lf 3359067)) (node (node (lf 85837127663781805736280084) (lf 1117015864165466208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178125514752004) (lf 6936723450620822208532) (lf 178125514752004) (lf 178125514752004)) (node (lf 13577312605488510992432) (lf 891813885987291192) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 864780748316999696))) (node (node (node (lf 1105927) (lf 702640708586242064) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 9150449851752004452406) (lf 100617059360903) (lf 100617059360903)) (node (lf 1843409) (lf 801730898189238308) (lf 1843409) (lf 1843409)) (lf 3285391)) (node (node (lf 10537279629) (lf 1080949679992307736) (lf 10537279629) (lf 10537279629)) (node (lf 4094058517) (lf 111058459811914) (lf 4094058517) (lf 4094058517)) (node (lf 15101305051) (lf 1062940778772856870) (lf 15101305051) (lf 15101305051)) (lf 3440955)) (node (node (lf 10537312389) (lf 7600842270470639566876) (lf 10537312389) (lf 10537312389)) (node (lf 102816351084699) (lf 747674509863337996) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986798663) (lf 6979878960) (lf 7986798663) (lf 7986798663)) (lf 3309923)) (node (node (lf 121508719730829) (lf 123157516910646) (lf 121508719730829) (lf 121508719730829)) (node (lf 13960265864) (lf 81370840170516) (lf 13960265864) (lf 13960265864)) (node (lf 13724936103172250681444) (lf 8707800052675719594040) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 136350381572120))) (node (node (node (lf 13356032135) (lf 11275468816) (lf 13356032135) (lf 13356032135)) (node (lf 10994736874783047434250) (lf 9298122896727891165262) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16309248211) (lf 7674692301558441803812) (lf 16309248211) (lf 16309248211)) (lf 3490065)) (node (node (lf 13892968591) (lf 14362001432) (lf 13892968591) (lf 13892968591)) (node (lf 11363716799950966112276) (lf 666607514862911496) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 778327) (lf 1062942977795948586) (lf 778327) (lf 778327)) (lf 3342661)) (node (node (lf 18143619751945) (lf 11678318638) (lf 18143619751945) (lf 18143619751945)) (node (lf 8389107741) (lf 828739303156154380) (lf 8389107741) (lf 8389107741)) (node (lf 7315742795) (lf 1062970465587003440) (lf 7315742795) (lf 7315742795)) (lf 3441009)) (node (node (lf 1319063) (lf 123159127523406) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 828743702276407316) (lf 129207314800843) (lf 129207314800843)) (node (lf 13872496543863466033208) (lf 909830485801779260) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 12215148598)))) (node (node (node (node (lf 1335429) (lf 1008901980485435427) (lf 1335429) (lf 1335429)) (node (lf 12953329809) (lf 8264979110216524578862) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929465358) (lf 1062930883168501780) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 14020088513050138345532) (lf 129749620555844) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2885787659) (lf 8264925050528321617936) (lf 2885787659) (lf 2885787659)) (node (lf 11745411214) (lf 81370840555540) (lf 11745411214) (lf 11745411214)) (node (lf 14430027926) (lf 90167738826788) (lf 14430027926) (lf 14430027926)) (lf 3326245)) (node (node (lf 114909770817677) (lf 1135012667535654936) (lf 114909770817677) (lf 114909770817677)) (node (lf 1515577) (lf 8707664918298619166728) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 936846584397054000) (lf 1876131) (lf 1876131)) (lf 3244369)) (node (node (lf 12550627467) (lf 1008911880922333248) (lf 12550627467) (lf 12550627467)) (node (lf 11806208975238511067168) (lf 1062926485658894348) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1135039063399416036) (lf 1062947375842623538) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 1008911880586788928) (lf 2483134469) (lf 2483134469)) (node (lf 1026913085091496068) (lf 9150548926545760272430) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1513271053890756686) (lf 846766893926055972) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2040049) (lf 7785480280) (lf 2040049) (lf 2040049))) (node (node (lf 15944059559947) (lf 8265105194513416765456) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213631667) (lf 7785406512) (lf 133603213631667) (lf 133603213631667)) (node (lf 990912328639266970) (lf 91267250126886) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244337)) (node (node (lf 14161207443) (lf 1134999475544096796) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 666609718449569804) (lf 136352328261814) (lf 136352328261814)) (node (lf 7315693605) (lf 103358656905264) (lf 7315693605) (lf 7315693605)) (lf 3277149)) (node (node (lf 103914386186381) (lf 100067235512366) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 6789167512429386874900) (lf 1630279) (lf 1630279)) (node (lf 16175169744) (lf 990893079265837112) (lf 16175169744) (lf 16175169744)) (lf 1134996725959720976))) (node (node (node (lf 4764803079) (lf 864770297587499024) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 7896134310629814681664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206673) (lf 801730900605157412) (lf 15101206673) (lf 15101206673)) (lf 3350935)) (node (node (lf 3154255887) (lf 105564391079960) (lf 3154255887) (lf 3154255887)) (node (lf 7852154901) (lf 115455701016658) (lf 7852154901) (lf 7852154901)) (node (lf 14832853149) (lf 936839988938145830) (lf 14832853149) (lf 14832853149)) (lf 3375425)) (node (node (lf 1677910023) (lf 9297942725255005323292) (lf 1677910023) (lf 1677910023)) (node (lf 103366643761306) (lf 828739301008605196) (lf 103366643761306) (lf 103366643761306)) (node (lf 15503769766) (lf 990900775847247920) (lf 15503769766) (lf 15503769766)) (lf 3228009)) (node (node (lf 8117414157133615939724) (lf 105565599039546) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663051) (lf 6936777493816350752788) (lf 1663051) (lf 1663051)) (node (lf 7986896983) (lf 101162049798200) (lf 7986896983) (lf 7986896983)) (lf 10469531676))) (node (node (node (lf 9739988966106397196292) (lf 1008898685172187152) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361715851) (lf 9298140911126400680014) (lf 129204361715851) (lf 129204361715851)) (node (lf 14832787605) (lf 8707709969688055742500) (lf 14832787605) (lf 14832787605)) (lf 3375385)) (node (node (lf 44533509398543) (lf 16643981336) (lf 44533509398543) (lf 44533509398543)) (node (lf 65424767508519) (lf 666607519426314248) (lf 65424767508519) (lf 65424767508519)) (node (lf 12986944728738600517664) (lf 801734199945347114) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260743)) (node (node (lf 48932092846089) (lf 13825802318) (lf 48932092846089) (lf 48932092846089)) (node (lf 139101174472861) (lf 846753700323491852) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906726059) (lf 129750157590576) (lf 15906726059) (lf 15906726059)) (lf 3539313)) (node (node (lf 1237135) (lf 131955757547606) (lf 1237135) (lf 1237135)) (node (lf 15906513099) (lf 7305757411287486660628) (lf 15906513099) (lf 15906513099)) (node (lf 8389615731) (lf 945859282820808764) (lf 8389615731) (lf 8389615731)) (lf 13825065027))))) (node (node (node (node (node (lf 90117) (lf 15033720928) (lf 90117) (lf 90117)) (node (lf 4362346525) (lf 138553095848026) (lf 4362346525) (lf 4362346525)) (node (lf 15906611409) (lf 846758101591228436) (lf 15906611409) (lf 15906611409)) (node (lf 8255135803) (lf 990895279899902012) (lf 8255135803) (lf 8255135803))) (node (node (lf 92918464454791) (lf 105562780467216) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 9298140915524447191126) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1802388) (lf 90165859614756) (lf 1802388) (lf 1802388)) (lf 3522845)) (node (node (lf 44532435656713) (lf 981880382318559256) (lf 44532435656713) (lf 44532435656713)) (node (lf 93696104730989123407855638) (lf 8707601867903835865096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 909820588183814186) (lf 876645) (lf 876645)) (lf 3244363)) (node (node (lf 3959660571) (lf 16644374648) (lf 3959660571) (lf 3959660571)) (node (lf 138551351550108) (lf 76971720081420) (lf 138551351550108) (lf 138551351550108)) (node (lf 13429788193594314408036) (lf 828760195756130354) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424633))) (node (node (node (lf 1204363) (lf 927841589735833654) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 9150449847353957941294) (lf 319523) (lf 319523)) (node (lf 113813078204559) (lf 6936723459416915230756) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127525053) (lf 7785480260) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 9597722763) (lf 8855256889685120040976) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446929) (lf 93463052279850) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769369) (lf 1062939679798427684) (lf 66526963769369) (lf 66526963769369)) (lf 3326247)) (node (node (lf 936836693155217544) (lf 1080981565829988376) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524279136281) (lf 8707691939896383438856) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925283) (lf 97864319909936) (lf 1925283) (lf 1925283)) (lf 3424599)) (node (node (lf 51129237069837) (lf 1008923975550238806) (lf 51129237069837) (lf 51129237069837)) (node (lf 581699) (lf 738671707312914452) (lf 581699) (lf 581699)) (node (lf 62129856946281) (lf 990889782341763122) (lf 62129856946281) (lf 62129856946281)) (lf 11275624515))) (node (node (node (lf 9463472261) (lf 1117005968225271886) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109418018) (lf 8855446057362144362542) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1712335) (lf 90165859450916) (lf 1712335) (lf 1712335)) (lf 1843393)) (node (node (lf 1206980094170578948) (lf 9150666003643397701648) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1089973376418857106) (lf 120952655151172) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057755) (lf 828753597881057318) (lf 68725987057755) (lf 68725987057755)) (lf 3359031)) (node (node (lf 1220629) (lf 117658213859356) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 7674584201973245181964) (lf 32439015923739) (lf 32439015923739)) (node (lf 15839568036) (lf 1062952873400696880) (lf 15839568036) (lf 15839568036)) (lf 3440993)) (node (node (lf 121506840682645) (lf 131953073193006) (lf 121506840682645) (lf 121506840682645)) (node (lf 14430101703) (lf 846758097833033748) (lf 14430101703) (lf 14430101703)) (node (lf 7718199347) (lf 891813888269008952) (lf 7718199347) (lf 7718199347)) (lf 100066497314840))) (node (node (node (lf 10134560903) (lf 1116971880478343184) (lf 10134560903) (lf 10134560903)) (node (lf 828755251310133384) (lf 8855446067257749012544) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 63227757748243) (lf 7674674287159932289060) (lf 63227757748243) (lf 63227757748243)) (lf 3326217)) (node (node (lf 9731956871) (lf 136350717116440) (lf 9731956871) (lf 9731956871)) (node (lf 7852204069) (lf 120953259155548) (lf 7852204069) (lf 7852204069)) (node (lf 15101304989) (lf 91267250585638) (lf 15101304989) (lf 15101304989)) (lf 3522881)) (node (node (lf 12282159251) (lf 9298023790048298139676) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 76971719917580) (lf 68723839311931) (lf 68723839311931)) (node (lf 1621357445551800420) (lf 114355115524144) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3195245)) (node (node (lf 778273) (lf 113262583201856) (lf 778273) (lf 778273)) (node (lf 12175328519691862294538) (lf 801722105317441556) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528440393833) (lf 1062950674377801784) (lf 66528440393833) (lf 66528440393833)) (lf 1376323)))) (node (node (node (node (lf 90119) (lf 16643981347) (lf 90119) (lf 90119)) (node (lf 6509830169) (lf 136355548954736) (lf 6509830169) (lf 6509830169)) (node (lf 129757137731786) (lf 81371645640724) (lf 129757137731786) (lf 129757137731786)) (node (lf 68727329366109) (lf 936859778536783940) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731907717) (lf 123154966773776) (lf 9731907717) (lf 9731907717)) (node (lf 25841409253391) (lf 9150666047623862812768) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106488855) (lf 90167738662948) (lf 48934106488855) (lf 48934106488855)) (lf 3490079)) (node (node (lf 82209907356971112272592904) (lf 1135002771930857496) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107859607) (lf 846751500763267080) (lf 101717107859607) (lf 101717107859607)) (node (lf 942147) (lf 936842187961401386) (lf 942147) (lf 942147)) (lf 3408207)) (node (node (lf 6107389979) (lf 1080959579355742254) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 891789697939456012) (lf 516143) (lf 516143)) (node (lf 1639378441399517284) (lf 8117414167024857743410) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 1116992774085738550) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 8265069182209072152622) (lf 1368227) (lf 1368227)) (node (lf 114363102445710) (lf 765702099828031524) (lf 114363102445710) (lf 114363102445710)) (node (lf 974959) (lf 1062958371496099910) (lf 974959) (lf 974959))) (node (node (lf 11476787339) (lf 8855301925681393827856) (lf 11476787339) (lf 11476787339)) (node (lf 1369155863667154960) (lf 103360468844592) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 67626206978123) (lf 91264028901414) (lf 67626206978123) (lf 67626206978123)) (lf 3309867)) (node (node (lf 5570207763) (lf 1080987063388209176) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023577) (lf 74773770731528) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876069) (lf 909828284765110320) (lf 1876069) (lf 1876069)) (lf 3211609)) (node (node (lf 51131384569869) (lf 1008926174573494362) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 738671710534139924) (lf 1663171) (lf 1663171)) (node (lf 62129722695729) (lf 846777890921480248) (lf 62129722695729) (lf 62129722695729)) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 1117010366271782998) (lf 11074117765) (lf 11074117765)) (node (lf 100617059377319) (lf 9298239972726016966702) (lf 100617059377319) (lf 100617059377319)) (node (lf 15101206735) (lf 90167738499108) (lf 15101206735) (lf 15101206735)) (lf 3195139)) (node (node (lf 10537246859) (lf 864776894657298456) (lf 10537246859) (lf 10537246859)) (node (lf 3825623061) (lf 7785406532) (lf 3825623061) (lf 3825623061)) (node (lf 1567320846489067610) (lf 936839987327434790) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3522871)) (node (node (lf 1946329093) (lf 136349911810076) (lf 1946329093) (lf 1946329093)) (node (lf 103916399648939) (lf 738667312487628812) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274567) (lf 114354578554928) (lf 7047274567) (lf 7047274567)) (lf 3539297)) (node (node (lf 103914386137229) (lf 105565330604086) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466157489704943750) (lf 945837291111579668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389566579) (lf 8707773031077955321912) (lf 8389566579) (lf 8389566579)) (lf 119857706909720))) (node (node (node (lf 13355835527) (lf 7600761199080276983824) (lf 13355835527) (lf 13355835527)) (node (lf 101166412497032) (lf 8265105228598277226574) (lf 101166412497032) (lf 101166412497032)) (node (lf 14698602707) (lf 8707691955289546227748) (lf 14698602707) (lf 14698602707)) (lf 3326221)) (node (node (lf 13892706443) (lf 12482723864) (lf 13892706443) (lf 13892706443)) (node (lf 7852236821) (lf 6789032397843495747592) (lf 7852236821) (lf 7852236821)) (node (lf 16980353181) (lf 846770192460939306) (lf 16980353181) (lf 16980353181)) (lf 3227973)) (node (node (lf 14429905047) (lf 8855364982673246896156) (lf 14429905047) (lf 14429905047)) (node (lf 4362575901) (lf 801717704049704972) (lf 4362575901) (lf 4362575901)) (node (lf 1925227) (lf 6980042800) (lf 1925227) (lf 1925227)) (lf 3342701)) (node (node (lf 778263) (lf 131954281152576) (lf 778263) (lf 778263)) (node (lf 15772377291) (lf 7453313349478921994260) (lf 15772377291) (lf 15772377291)) (node (lf 66528305946681) (lf 103361072889916) (lf 66528305946681) (lf 66528305946681)) (lf 131952670957680)))) (node (node (node (node (lf 1106053) (lf 16912769148) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 8264961095818015064110) (lf 10805813393) (lf 10805813393)) (node (lf 129757137682572) (lf 936830094138802196) (lf 129757137682572) (lf 129757137682572)) (node (lf 14020088513050675347548) (lf 1062963868517138500) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1138699) (lf 6715398548333900709904) (lf 1138699) (lf 1138699)) (node (lf 96218677297294) (lf 76972190007308) (lf 96218677297294) (lf 96218677297294)) (node (lf 14430126278) (lf 8707800041680603316260) (lf 14430126278) (lf 14430126278)) (lf 3227941)) (node (node (lf 114908697059469) (lf 1008911876090232856) (lf 114908697059469) (lf 114908697059469)) (node (lf 101167352135830) (lf 1062924286098276360) (lf 101167352135830) (lf 101167352135830)) (node (lf 1925349) (lf 846774590507466800) (lf 1925349) (lf 1925349)) (lf 3539279)) (node (node (lf 14698127515) (lf 1116992774421282870) (lf 14698127515) (lf 14698127515)) (node (lf 11806208975238779568176) (lf 76972793987084) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16175177957) (lf 97862441009202) (lf 16175177957) (lf 16175177957)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 1116994973108994106) (lf 2483101701) (lf 2483101701)) (node (lf 1315106069256880132) (lf 8043744282121173909550) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 53331750412305) (lf 765702103586127908) (lf 53331750412305) (lf 53331750412305)) (node (lf 2072817) (lf 114356994768976) (lf 2072817) (lf 2072817))) (node (node (lf 13624500363) (lf 8043708236831480463376) (lf 13624500363) (lf 13624500363)) (node (lf 7717969971) (lf 6980100144) (lf 7717969971) (lf 7717969971)) (node (lf 121510733439179) (lf 990883183661023270) (lf 121510733439179) (lf 121510733439179)) (lf 3506479)) (node (node (lf 12013707411) (lf 963862689703706652) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184553) (lf 6789068428839538032652) (lf 136902151184553) (lf 136902151184553)) (node (lf 7047258149) (lf 101162049536048) (lf 7047258149) (lf 7047258149)) (lf 3391835)) (node (node (lf 86322065875085) (lf 1135030262674980960) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221259480481796) (lf 747678906567671828) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577312605488510795824) (lf 936849882932084792) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 927831143100301328))) (node (node (node (lf 1006706695) (lf 9663873040) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 9150666024534118629430) (lf 127005875364007) (lf 127005875364007)) (node (lf 1974481) (lf 7674647265562168016932) (lf 1974481) (lf 1974481)) (lf 3293443)) (node (node (lf 10537246853) (lf 1134992876326060056) (lf 10537246853) (lf 10537246853)) (node (lf 7852236851) (lf 114355585351760) (lf 7852236851) (lf 7852236851)) (node (lf 15101305051) (lf 91267250290726) (lf 15101305051) (lf 15101305051)) (lf 3506491)) (node (node (lf 85771907383428) (lf 7895990175650529263644) (lf 85771907383428) (lf 85771907383428)) (node (lf 846779546229620890) (lf 765688907030675468) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7986798631) (lf 129749620391984) (lf 7986798631) (lf 7986798631)) (lf 3342691)) (node (node (lf 6936696433977169445004) (lf 131953610063926) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13960265864) (lf 1062930883168043028) (lf 13960265864) (lf 13960265864)) (node (lf 8121147507) (lf 936849885348102200) (lf 8121147507) (lf 8121147507)) (lf 138549404860440))) (node (node (node (lf 1122313) (lf 783718703803252752) (lf 1122313) (lf 1122313)) (node (lf 10994736881380117200906) (lf 8265123242996786741326) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698569875) (lf 846766895805202468) (lf 14698569875) (lf 14698569875)) (lf 3522833)) (node (node (lf 7600842263877932630150) (lf 14630469656) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716799950965997588) (lf 6789068426640514777096) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 778319) (lf 93466273382442) (lf 778319) (lf 778319)) (lf 3162439)) (node (node (lf 31337759285257) (lf 12215189558) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557187741) (lf 828739304229896204) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315742763) (lf 120954064437296) (lf 7315742763) (lf 7315742763)) (lf 3457393)) (node (node (lf 1319055) (lf 131955220676686) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 8707691946493453205524) (lf 120410416439435) (lf 120410416439435)) (node (lf 13872496543862660726840) (lf 936852083566051388) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 12483584058)))) (node (node (node (node (lf 1597573) (lf 1116988373152940067) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 7600923345159537033262) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929432590) (lf 81371645935636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 14020088509751603462204) (lf 7785349188) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 5033271307) (lf 8855220860888101011472) (lf 5033271307) (lf 5033271307)) (node (lf 96218677297294) (lf 81371645861908) (lf 96218677297294) (lf 96218677297294)) (node (lf 118211594469526) (lf 990882084955062308) (lf 118211594469526) (lf 118211594469526)) (lf 3162407)) (node (node (lf 720655664502898824) (lf 963883575726948376) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362543159) (lf 801715508247674888) (lf 4362543159) (lf 4362543159)) (node (lf 1925351) (lf 97862440861744) (lf 1925351) (lf 1925351)) (lf 3293521)) (node (node (lf 14698111115) (lf 1080969474960392256) (lf 14698111115) (lf 14698111115)) (node (lf 12953559225) (lf 738671705970737172) (lf 12953559225) (lf 12953559225)) (node (lf 7584211023) (lf 97864320057394) (lf 7584211023) (lf 7584211023)) (lf 3441023))) (node (node (node (lf 4630618117) (lf 1080969474624847936) (lf 4630618117) (lf 4630618117)) (node (lf 1026913085091496068) (lf 9298122879135705120814) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1513262256791076880) (lf 90164517273636) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2040033) (lf 129750157590616) (lf 2040033) (lf 2040033))) (node (node (lf 15944059559941) (lf 8855401004873196158992) (lf 15944059559941) (lf 15944059559941)) (node (lf 133602945163411) (lf 97864320278578) (lf 133602945163411) (lf 133602945163411)) (node (lf 120960977617050) (lf 6936777503711955402790) (lf 120960977617050) (lf 120960977617050)) (lf 3326257)) (node (node (lf 12013756563) (lf 95667980976156) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475176) (lf 6125057699778824273932) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852564549) (lf 891816085010481200) (lf 7852564549) (lf 7852564549)) (lf 3342685)) (node (node (lf 121506572230797) (lf 102266258800686) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687948871) (lf 6936741465019331723284) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255348851) (lf 101162049634360) (lf 8255348851) (lf 8255348851)) (lf 11275624472))) (node (node (node (lf 4764852231) (lf 927820693310210064) (lf 4764852231) (lf 4764852231)) (node (lf 101716168335525) (lf 8043708263219759530048) (lf 101716168335525) (lf 101716168335525)) (node (lf 16174948497) (lf 801730901410463780) (lf 16174948497) (lf 16174948497)) (lf 3178761)) (node (node (lf 5301739535) (lf 117659019165720) (lf 5301739535) (lf 5301739535)) (node (lf 4094107685) (lf 115456506323026) (lf 4094107685) (lf 4094107685)) (node (lf 16980353243) (lf 8707800042780114944038) (lf 16980353243) (lf 16980353243)) (lf 3408193)) (node (node (lf 3691192343) (lf 7084387479601361141788) (lf 3691192343) (lf 3691192343)) (node (lf 102816283967642) (lf 846753699786522636) (lf 102816283967642) (lf 102816283967642)) (node (lf 66528037642343) (lf 108858631045168) (lf 66528037642343) (lf 66528037642343)) (lf 3260777)) (node (node (lf 8117414155484147122316) (lf 123157785346106) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 58829979639883) (lf 801722102096216084) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896951) (lf 1062950674377670712) (lf 7986896951) (lf 7986896951)) (lf 1008895937198424092))) (node (node (node (lf 1188959098322862084) (lf 1080956279210246160) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 837765199679471754) (lf 9150593980134220103758) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1802450) (lf 846766897684250660) (lf 1802450) (lf 1802450)) (lf 3424537)) (node (node (lf 18143082815497) (lf 16912449560) (lf 18143082815497) (lf 18143082815497)) (node (lf 30239992635415) (lf 738665108900970504) (lf 30239992635415) (lf 30239992635415)) (node (lf 12986944728738600452128) (lf 828755795830571050) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293511)) (node (node (lf 84626873552489231146975240) (lf 14362673238) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 105565801365660) (lf 846753701665669132) (lf 105565801365660) (lf 105565801365660)) (node (lf 15772246187) (lf 6936804531906789441586) (lf 15772246187) (lf 15772246187)) (lf 3277173)) (node (node (lf 87971266216078) (lf 136353804124246) (lf 87971266216078) (lf 87971266216078)) (node (lf 14027415693) (lf 7674692292762348781588) (lf 14027415693) (lf 14027415693)) (node (lf 8389615707) (lf 990895278289256508) (lf 8389615707) (lf 8389615707)) (lf 14362632278))))) (node (node (node (node (node (lf 155653) (lf 15033172035) (lf 155653) (lf 155653)) (node (lf 6509830173) (lf 131956428636256) (lf 6509830173) (lf 6509830173)) (node (lf 14832771213) (lf 936830091722784788) (lf 14832771213) (lf 14832771213)) (node (lf 2072701) (lf 1062952873401057340) (lf 2072701) (lf 2072701))) (node (node (lf 9731907719) (lf 113259361976336) (lf 9731907719) (lf 9731907719)) (node (lf 1433647) (lf 8855446079352376918102) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 990882084149559332) (lf 1761367) (lf 1761367)) (lf 3359007)) (node (node (lf 44533509398537) (lf 1008901980485435416) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 747672308155727880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876647) (lf 936842186350690346) (lf 876647) (lf 876647)) (lf 3293515)) (node (node (lf 6107144219) (lf 16912810108) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 76972793823244) (lf 532543) (lf 532543)) (node (lf 13429788193594314408036) (lf 846774591044419634) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3449251))) (node (node (node (lf 1335435) (lf 963870386754863158) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 9298023799943902789678) (lf 352291) (lf 352291)) (node (lf 114363102478534) (lf 747687702660694052) (lf 114363102478534) (lf 114363102478534)) (node (lf 139104060407996) (lf 129750157590596) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 10403029131) (lf 9150404794865009737744) (lf 10403029131) (lf 10403029131)) (node (lf 1369129474381430800) (lf 93464864260138) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1549304248956297302) (lf 765703200681836582) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3162411)) (node (node (lf 1204243) (lf 1008926169741606936) (lf 1204243) (lf 1204243)) (node (lf 4362543129) (lf 828737106011947016) (lf 4362543129) (lf 4362543129)) (node (lf 1990851) (lf 846777889042399280) (lf 1990851) (lf 1990851)) (lf 3490135)) (node (node (lf 33537050976269) (lf 1080981569588297814) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 7674584206371291693076) (lf 614467) (lf 614467)) (node (lf 62129856913457) (lf 97864320352306) (lf 62129856913457) (lf 62129856913457)) (lf 1335363))) (node (node (node (lf 10000343173) (lf 1135020366734786638) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 9150593962542034059310) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101206735) (lf 990882084149395492) (lf 15101206735) (lf 15101206735)) (lf 1135043461647171776)) (node (node (lf 1206980094371930116) (lf 9298239956233342550032) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8929061901273685835922) (lf 6979878975) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555816989) (lf 846767996390572070) (lf 53332555816989) (lf 53332555816989)) (lf 3408183)) (node (node (lf 1677893651) (lf 119857237147676) (lf 1677893651) (lf 1677893651)) (node (lf 67623924949035) (lf 738667310608580620) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892455) (lf 103361878130736) (lf 1892455) (lf 1892455)) (lf 3473761)) (node (node (lf 103914654638221) (lf 136351119769646) (lf 103914654638221) (lf 103914654638221)) (node (lf 15503843527) (lf 81368424251412) (lf 15503843527) (lf 15503843527)) (node (lf 16309182643) (lf 891813889074315320) (lf 16309182643) (lf 16309182643)) (lf 105564055535640))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (node (lf 101166412513444) (lf 9298167925027583557696) (lf 101166412513444) (lf 101166412513444)) (node (lf 12470512453668972421186) (lf 828752497295687716) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3178765)) (node (node (lf 11745239183) (lf 138549740404760) (lf 11745239183) (lf 11745239183)) (node (lf 7852204053) (lf 129749620686943) (lf 7852204053) (lf 7852204053)) (node (lf 2072797) (lf 1062940779310055462) (lf 2072797) (lf 2072797)) (lf 3547567)) (node (node (lf 14429642899) (lf 7896134290838605381660) (lf 14429642899) (lf 14429642899)) (node (lf 4094124061) (lf 76972793659404) (lf 4094124061) (lf 4094124061)) (node (lf 1621361843598311524) (lf 114356189265968) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3244397)) (node (node (lf 221207) (lf 117660629778496) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 6936804515414115024916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528440295513) (lf 101162855235640) (lf 66528440295513) (lf 66528440295513)) (lf 95668787241006)))) (node (node (node (node (lf 155655) (lf 16644333688) (lf 155655) (lf 155655)) (node (lf 4362346513) (lf 138554572243056) (lf 4362346513) (lf 4362346513)) (node (lf 120960239353996) (lf 909808496374530068) (lf 120960239353996) (lf 120960239353996)) (node (lf 68727329366077) (lf 111057654333508) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11342520453) (lf 131951059927056) (lf 11342520453) (lf 11342520453)) (node (lf 91277957943850287122169870) (lf 9298276037806919712880) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103366625961301253300994070) (lf 909817291662245924) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3522847)) (node (node (lf 82209907429036952849072140) (lf 864791188308672536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 100617327796375) (lf 74771354484744) (lf 100617327796375) (lf 100617327796375)) (node (lf 942115) (lf 8707800044979138199594) (lf 942115) (lf 942115)) (lf 3440975)) (node (node (lf 10537361555) (lf 1116988376374771758) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 936825694213242892) (lf 1581121) (lf 1581121)) (node (lf 1639378441600868452) (lf 846774593460338738) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3219847))) (node (node (node (lf 1089541) (lf 927843788759089210) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 8855364992568851546158) (lf 1400995) (lf 1400995)) (node (lf 113813011087502) (lf 6936741473815424745508) (lf 113813011087502) (lf 113813011087502)) (node (lf 909407) (lf 114356189331536) (lf 909407) (lf 909407))) (node (node (lf 13624270987) (lf 9150449830861283524624) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 6375899184) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 891803990382477350) (lf 51133398212635) (lf 51133398212635)) (lf 3359023)) (node (node (lf 3422773267) (lf 1135030259721961496) (lf 3422773267) (lf 3422773267)) (node (lf 106115288719529) (lf 1062924286098604040) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315726437) (lf 936849882931986480) (lf 7315726437) (lf 7315726437)) (lf 3227993)) (node (node (lf 85835946946058649289785356) (lf 1135026964140097626) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 747678905225494548) (lf 1728707) (lf 1728707)) (node (lf 62129722499121) (lf 846777891995222072) (lf 62129722499121) (lf 62129722499121)) (lf 819744752043212816))) (node (node (node (lf 11074183301) (lf 1080987066810892384) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196615) (lf 9298276001523035996206) (lf 96218610196615) (lf 96218610196615)) (node (lf 16174948559) (lf 6789203550022498926628) (lf 16174948559) (lf 16174948559)) (lf 3219847)) (node (node (lf 86321394720901) (lf 981870486713761816) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852204083) (lf 108859436556358) (lf 7852204083) (lf 7852204083)) (node (lf 1567305453124927516) (lf 91265371242534) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3359035)) (node (node (lf 10182728842672787832836) (lf 138548935098396) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399648923) (lf 747674507178983436) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047274535) (lf 5906137136) (lf 7047274535) (lf 7047274535)) (lf 3162467)) (node (node (lf 121506572181645) (lf 117659958689846) (lf 121506572181645) (lf 121506572181645)) (node (lf 14027382921) (lf 81369766428692) (lf 14027382921) (lf 14027382921)) (node (lf 8389599349) (lf 936849883469054008) (lf 8389599349) (lf 8389599349)) (lf 123156241842200))) (node (node (node (lf 11208417415) (lf 8264843985735028801552) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 8855401038958056620110) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 828752499174735908) (lf 16309215443) (lf 16309215443)) (lf 3375377)) (node (node (lf 11745222791) (lf 12885426200) (lf 11745222791) (lf 11745222791)) (node (lf 7852040213) (lf 630578719186059272) (lf 7852040213) (lf 7852040213)) (node (lf 794719) (lf 93463052156970) (lf 794719) (lf 794719)) (lf 3260741)) (node (node (lf 13745439023113) (lf 8043744272225569259548) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389140541) (lf 8707664920497642422284) (lf 8389140541) (lf 8389140541)) (node (lf 7449976939) (lf 129749620555824) (lf 7449976939) (lf 7449976939)) (lf 3285391)) (node (node (lf 86441664369572614215221262) (lf 136352327729216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14698504331) (lf 7674674278363839266836) (lf 14698504331) (lf 14698504331)) (node (lf 66527500640313) (lf 1062952873400762428) (lf 66527500640313) (lf 66527500640313)) (lf 136350717468792)))) (node (node (node (node (lf 1138821) (lf 864786790262095907) (lf 1138821) (lf 1138821)) (node (lf 12953329821) (lf 8855256906177794457646) (lf 12953329821) (lf 12953329821)) (node (lf 129757137731724) (lf 990873288056700948) (lf 129757137731724) (lf 129757137731724)) (node (lf 14020088513050675347516) (lf 114356994572356) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1006739467) (lf 7895990169053459496976) (lf 1006739467) (lf 1006739467)) (node (lf 11745444006) (lf 76973599350796) (lf 11745444006) (lf 11745444006)) (node (lf 118211594469526) (lf 936838890231824420) (lf 118211594469526) (lf 118211594469526)) (lf 3260709)) (node (node (lf 88520417976457) (lf 1080969471201902616) (lf 88520417976457) (lf 88520417976457)) (node (lf 101167352037526) (lf 74774575710216) (lf 101167352037526) (lf 101167352037526)) (node (lf 1990885) (lf 97861098684464) (lf 1990885) (lf 1990885)) (lf 3178833)) (node (node (lf 12550627475) (lf 1080966176425508922) (lf 12550627475) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 76973599293452) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16980517101) (lf 990889780730953778) (lf 16980517101) (lf 16980517101)) (lf 3539325))) (node (node (node (lf 4630585349) (lf 927847087293972544) (lf 4630585349) (lf 4630585349)) (node (lf 92370051022980) (lf 8265105211006091182126) (lf 92370051022980) (lf 92370051022980)) (node (lf 62127843434513) (lf 801730896981262372) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072801) (lf 1062963869054238800) (lf 2072801) (lf 2072801))) (node (node (lf 7453250302387237781643) (lf 9150512881256066826256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878437907) (lf 129749620351024) (lf 63225878437907) (lf 63225878437907)) (node (lf 120410684874907) (lf 91266444820518) (lf 120410684874907) (lf 120410684874907)) (lf 3522863)) (node (node (lf 14161191059) (lf 981877088213221404) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897448) (lf 6936642381429482881036) (lf 105565532897448) (lf 105565532897448)) (node (lf 7852630117) (lf 1062950674377408560) (lf 7852630117) (lf 7852630117)) (lf 3490139)) (node (node (lf 103914386186389) (lf 1117024660258488432) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459221259480481796) (lf 747678909788897300) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577312605488242360368) (lf 945857082321043512) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1008895936393117712))) (node (node (node (lf 1543577607) (lf 783705503086870544) (lf 1543577607) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 8855301948771138011194) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712273) (lf 801730899531415588) (lf 1712273) (lf 1712273)) (lf 3318163)) (node (node (lf 702640716170477700) (lf 1376280) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3422855189) (lf 114356189388880) (lf 3422855189) (lf 3422855189)) (node (lf 1810651) (lf 891803991590617126) (lf 1810651) (lf 1810651)) (lf 3522875)) (node (node (lf 1237015) (lf 8855220867485170778140) (lf 1237015) (lf 1237015)) (node (lf 103366643826858) (lf 765688908372852748) (lf 103366643826858) (lf 103366643826858)) (node (lf 6912794663) (lf 7785185328) (lf 6912794663) (lf 6912794663)) (lf 3178857)) (node (node (lf 8117288054694580748428) (lf 136351656640566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1622152) (lf 81371645476884) (lf 1622152) (lf 1622152)) (node (lf 8121147479) (lf 945857082723811384) (lf 8121147479) (lf 8121147479)) (lf 10469269532))) (node (node (node (lf 13745036271623) (lf 864783497096069136) (lf 13745036271623) (lf 13745036271623)) (node (lf 90068884532267569981440010) (lf 8855419053356566134862) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 133605092909203) (lf 8117414159328276348964) (lf 133605092909203) (lf 133605092909203)) (lf 3277077)) (node (node (lf 1187857) (lf 15033171992) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 6936642379230459625480) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 6936777505910978658346) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 48929945329673) (lf 12483625018) (lf 48929945329673) (lf 48929945329673)) (node (lf 139101174472891) (lf 8707691942095406694412) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181262891) (lf 129749620686896) (lf 7181262891) (lf 7181262891)) (lf 3482023)) (node (node (lf 1269911) (lf 136353267253326) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 828743703081713684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13872496542763149099064) (lf 8707800054874742849596) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 12886237248)))) (node (node (node (node (lf 1138823) (lf 1116988373153112110) (lf 1138823) (lf 1138823)) (node (lf 1008911880453062800) (lf 7896071250339426730030) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 100949364644899552838074382) (lf 1062930883705405460) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484317) (lf 120953259130948) (lf 16980484317) (lf 16980484317))) (node (node (lf 2885902347) (lf 9150368766067990708240) (lf 2885902347) (lf 2885902347)) (node (lf 35737416622097) (lf 90166329540644) (lf 35737416622097) (lf 35737416622097)) (node (lf 66526963769431) (lf 990882085760368676) (lf 66526963769431) (lf 66526963769431)) (lf 3211559)) (node (node (lf 936828446616682632) (lf 981897974504865816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825655833) (lf 828737102790721544) (lf 3825655833) (lf 3825655833)) (node (lf 1990887) (lf 990889780730806320) (lf 1990887) (lf 1990887)) (lf 3162451)) (node (node (lf 14698373275) (lf 1116998271979421760) (lf 14698373275) (lf 14698373275)) (node (lf 12953559201) (lf 6567779561946705330196) (lf 12953559201) (lf 12953559201)) (node (lf 7584210991) (lf 909824989048946738) (lf 7584210991) (lf 7584210991)) (lf 3473791))) (node (node (node (lf 2483200005) (lf 1116998271643877440) (lf 2483200005) (lf 2483200005)) (node (lf 125355399856260) (lf 8265123225404600696878) (lf 125355399856260) (lf 125355399856260)) (node (lf 1513271052884099088) (lf 891802890870849572) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2040001) (lf 129750157590632) (lf 2040001) (lf 2040001))) (node (node (lf 9887580933094851559428) (lf 9150548910053085855760) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 837769598262853778) (lf 111057050353732) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120960977551514) (lf 801731997700866086) (lf 120960977551514) (lf 120960977551514)) (lf 3375413)) (node (node (lf 14161240211) (lf 100066027552796) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780456) (lf 738667307924226060) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7852564517) (lf 936852081955274800) (lf 7852564517) (lf 7852564517)) (lf 3318163)) (node (node (lf 121508719730843) (lf 105564793733166) (lf 121508719730843) (lf 121508719730843)) (node (lf 47834057990151) (lf 765693308298412052) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679251) (lf 1062950674377506872) (lf 7852679251) (lf 7852679251)) (lf 286744))) (node (node (node (lf 4764917767) (lf 963849490866044944) (lf 4764917767) (lf 4764917767)) (node (lf 92919941079177) (lf 8043744292016778559552) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 6936804524210208047140) (lf 1728595) (lf 1728595)) (lf 3211529)) (node (node (lf 3154239499) (lf 119858042454040) (lf 3154239499) (lf 3154239499)) (node (lf 4094107669) (lf 120952655151192) (lf 4094107669) (lf 4094107669)) (node (lf 14832853149) (lf 91266445148198) (lf 14832853149) (lf 14832853149)) (lf 3440961)) (node (node (lf 5838675991) (lf 8855274910680699322396) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 76970377740300) (lf 1548349) (lf 1548349)) (node (lf 66528037642341) (lf 1062958370958917680) (lf 66528037642341) (lf 66528037642341)) (lf 3309929)) (node (node (lf 8117414157133615890572) (lf 131953878499386) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 50033081278475) (lf 7674647256766074994708) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986798647) (lf 101162855104568) (lf 7986798647) (lf 7986798647)) (lf 1080953531236483100))) (node (node (node (lf 1188963496369373188) (lf 95667175669776) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1053944579064422562) (lf 9150666037728258162766) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14765670548) (lf 909817289648930852) (lf 14765670548) (lf 14765670548)) (lf 3490073)) (node (node (lf 26939175837705) (lf 864786790262095896) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424633258023) (lf 6789140484234552836104) (lf 65424633258023) (lf 65424633258023)) (node (lf 12986944728738332016672) (lf 8707691958588081111082) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3342663)) (node (node (lf 84628054252200188107210772) (lf 14631108698) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138551351550138) (lf 846753702739410956) (lf 138551351550138) (lf 138551351550138)) (node (lf 1941613) (lf 7674674294856513683506) (lf 1941613) (lf 1941613)) (lf 3309941)) (node (node (lf 1318945) (lf 123159932829786) (lf 1318945) (lf 1318945)) (node (lf 15906611403) (lf 846758099712180244) (lf 15906611403) (lf 15906611403)) (node (lf 8389615675) (lf 103361073053756) (lf 8389615675) (lf 8389615675)) (lf 14362001475))))) (node (node (node (node (node (lf 286725) (lf 15033983072) (lf 286725) (lf 286725)) (node (lf 2214797329) (lf 136354475212896) (lf 2214797329) (lf 2214797329)) (node (lf 15906513037) (lf 81370840334356) (lf 15906513037) (lf 15906513037)) (node (lf 68727732084845) (lf 103361878491196) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11342520455) (lf 117657408552976) (lf 11342520455) (lf 11342520455)) (node (lf 26941189349415) (lf 9150666042126304673878) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106587207) (lf 90166933356580) (lf 48934106587207) (lf 48934106587207)) (lf 3440927)) (node (node (lf 44533509529617) (lf 1080959575597105176) (lf 44533509529617) (lf 44533509529617)) (node (lf 101717107957927) (lf 801715503818473480) (lf 101717107957927) (lf 101717107957927)) (node (lf 942183) (lf 93465468239914) (lf 942183) (lf 942183)) (lf 3342667)) (node (node (lf 3959644179) (lf 864786797241565230) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 1062926485121695756) (lf 516155) (lf 516155)) (node (lf 1639371844329750628) (lf 7674692309255023198258) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3506553))) (node (node (node (lf 1335443) (lf 1008906383028650038) (lf 1335443) (lf 1335443)) (node (lf 417827) (lf 7896134300734210031662) (lf 417827) (lf 417827)) (node (lf 936862535504150670) (lf 7674593222366639472676) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1007735) (lf 108858631192646) (lf 1007735) (lf 1007735))) (node (node (lf 11476770955) (lf 7896071233846752313360) (lf 11476770955) (lf 11476770955)) (node (lf 1369155863667154990) (lf 101159298072624) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1549304248486510616) (lf 828753594659766310) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3195179)) (node (node (lf 1543675923) (lf 1080983764853276696) (lf 1543675923) (lf 1543675923)) (node (lf 8120705081) (lf 846751501300236296) (lf 8120705081) (lf 8120705081)) (node (lf 1990819) (lf 101159633616944) (lf 1990819) (lf 1990819)) (lf 3539287)) (node (node (lf 51129237020685) (lf 1117010366607327318) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 738671708655091732) (lf 680003) (lf 680003)) (node (lf 62129856716849) (lf 1062947376379822130) (lf 62129856716849) (lf 62129856716849)) (lf 734172510832263184))) (node (node (node (lf 11074084997) (lf 1008923975214694486) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 9298167915131978907694) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16174948559) (lf 90166933192740) (lf 16174948559) (lf 16174948559)) (lf 3162371)) (node (node (lf 86321394720907) (lf 10469212184) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094107699) (lf 6980100164) (lf 4094107699) (lf 4094107699)) (node (lf 68725718605853) (lf 846767997195878438) (lf 68725718605853) (lf 68725718605853)) (lf 3424567)) (node (node (lf 1946329107) (lf 123155772080156) (lf 1946329107) (lf 1946329107)) (node (lf 94905178124558541550665754) (lf 738667311682322444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449944167) (lf 108856349327408) (lf 7449944167) (lf 7449944167)) (lf 3490145)) (node (node (lf 121506840682637) (lf 138550143057966) (lf 121506840682637) (lf 121506840682637)) (node (lf 15503909063) (lf 891794094777827348) (lf 15503909063) (lf 15503909063)) (node (lf 16309174450) (lf 909828285704781880) (lf 16309174450) (lf 16309174450)) (lf 117658683621400))) (node (node (node (lf 13355786375) (lf 6420169578360718196752) (lf 13355786375) (lf 13355786375)) (node (lf 92919873962120) (lf 9150666030031676768320) (lf 92919873962120) (lf 92919873962120)) (node (lf 12470512453668770955282) (lf 8117396144929766834212) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3244301)) (node (node (lf 13892722831) (lf 11677319192) (lf 13892722831) (lf 13892722831)) (node (lf 4093943829) (lf 7785480287) (lf 4093943829) (lf 4093943829)) (node (lf 1810589) (lf 801734195516145706) (lf 1810589) (lf 1810589)) (lf 3178821)) (node (node (lf 12282159239) (lf 8043708243428550230044) (lf 12282159239) (lf 12282159239)) (node (lf 8389107771) (lf 1062926485121531916) (lf 8389107771) (lf 8389107771)) (node (lf 1621361844068098150) (lf 114356994572336) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3260781)) (node (node (lf 778267) (lf 119859653066816) (lf 778267) (lf 778267)) (node (lf 14698537163) (lf 828743699860488212) (lf 14698537163) (lf 14698537163)) (node (lf 66528306077785) (lf 1062950674914705464) (lf 66528306077785) (lf 66528306077785)) (lf 102265857007674)))) (node (node (node (node (lf 155659) (lf 16643981379) (lf 155659) (lf 155659)) (node (lf 6509830161) (lf 138555109113976) (lf 6509830161) (lf 6509830161)) (node (lf 129756332376204) (lf 936830093333495828) (lf 129756332376204) (lf 129756332376204)) (node (lf 68727329235005) (lf 114355115524164) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11342585993) (lf 136349106503696) (lf 11342585993) (lf 11342585993)) (node (lf 91277957943850287122137102) (lf 74774576095240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 103367511432038939215052822) (lf 936838888352776228) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3178789)) (node (node (lf 82209907429036952849072136) (lf 1080963973643681816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 828762948696850582) (lf 74772696662024) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 106994141370981130044981282) (lf 1062942977796407338) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457359)) (node (node (lf 10537361547) (lf 864791195288076342) (lf 10537361547) (lf 10537361547)) (node (lf 35738222010417) (lf 8707800028486463782924) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175177963) (lf 846774594265645106) (lf 16175177963) (lf 16175177963)) (lf 3375485))) (node (node (node (lf 872488965) (lf 963872585778118714) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 9150512897748741242926) (lf 1466531) (lf 1466531)) (node (lf 1712209) (lf 765702101170208804) (lf 1712209) (lf 1712209)) (node (lf 14093861976347205419070) (lf 1062963868517204048) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 11476885643) (lf 9298023783451228373008) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 6376063024) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 936839987327270950) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440943)) (node (node (lf 10134659219) (lf 1117024657037197336) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 1062924286635638792) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 101160975794224) (lf 7852597349) (lf 7852597349)) (lf 3277145)) (node (node (lf 85837127537679366701088780) (lf 1080987067146436704) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 178127595151426) (lf 6789149498030877360148) (lf 178127595151426) (lf 178127595151426)) (node (lf 62129454063665) (lf 846777892800528440) (lf 62129454063665) (lf 62129454063665)) (lf 837759150552727568))) (node (node (node (lf 738671712145571973) (lf 1117015863829921888) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 100616656707719) (lf 8855301946572114755638) (lf 100616656707719) (lf 100616656707719)) (node (lf 123709085573265) (lf 6936777502612443775012) (lf 123709085573265) (lf 123709085573265)) (lf 3252619)) (node (node (lf 9731940485) (lf 1008892084880637976) (lf 9731940485) (lf 9731940485)) (node (lf 4094058533) (lf 111057050468426) (lf 4094058533) (lf 4094058533)) (node (lf 1567320846287716380) (lf 91266444984358) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3391803)) (node (node (lf 10537312403) (lf 7084333436405832597532) (lf 10537312403) (lf 10537312403)) (node (lf 103916399583387) (lf 747674508521160716) (lf 103916399583387) (lf 103916399583387)) (node (lf 7449927719) (lf 120952453627952) (lf 7449927719) (lf 7449927719)) (lf 3195235)) (node (node (lf 121508719730837) (lf 119858981978166) (lf 121508719730837) (lf 121508719730837)) (node (lf 1704134) (lf 990873288056373268) (lf 1704134) (lf 1704134)) (node (lf 8389566565) (lf 936849884542795832) (lf 8389566565) (lf 8389566565)) (lf 131952334995480))) (node (node (node (lf 13355901063) (lf 8855139796094808195088) (lf 13355901063) (lf 13355901063)) (node (lf 58827831894059) (lf 9150548944137946316878) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134419) (lf 846766894463025188) (lf 14430134419) (lf 14430134419)) (lf 3457297)) (node (node (lf 13892706439) (lf 13825064984) (lf 13892706439) (lf 13892706439)) (node (lf 11363716799950966112292) (lf 6051198663690790535176) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 778331) (lf 93464394334250) (lf 778331) (lf 778331)) (lf 3293509)) (node (node (lf 48929945346057) (lf 8855446047466539712540) (lf 48929945346057) (lf 48929945346057)) (node (lf 68723839311901) (lf 801717707270930444) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255283307) (lf 7785349168) (lf 8255283307) (lf 8255283307)) (lf 3375473)) (node (node (lf 1319067) (lf 138551351017536) (lf 1319067) (lf 1319067)) (node (lf 15772246155) (lf 828743701202665492) (lf 15772246155) (lf 15772246155)) (node (lf 13872496543863466164280) (lf 103361878196284) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 11678277678)))) (node (node (node (node (lf 1204357) (lf 864786790463569966) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 9150404811357684154414) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 81371645804564) (lf 1695823) (lf 1695823)) (node (lf 14020088513050675216444) (lf 6980042820) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1812045835) (lf 8043564121643404345360) (lf 1812045835) (lf 1812045835)) (node (lf 11745443982) (lf 81368088707092) (lf 11745443982) (lf 11745443982)) (node (lf 14430126230) (lf 90166933520420) (lf 14430126230) (lf 14430126230)) (lf 3309861)) (node (node (lf 114908697043081) (lf 1116998268757737496) (lf 114908697043081) (lf 114908697043081)) (node (lf 100617260679318) (lf 801715505026449416) (lf 100617260679318) (lf 100617260679318)) (node (lf 1876163) (lf 909824986230177840) (lf 1876163) (lf 1876163)) (lf 3211601)) (node (node (lf 14698111123) (lf 963875884648546368) (lf 14698111123) (lf 14698111123)) (node (lf 11806208975238779502624) (lf 76973599424524) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16980484325) (lf 97863514751026) (lf 16980484325) (lf 16980484325)) (lf 3359103))) (node (node (node (lf 1409392645) (lf 963875884313002048) (lf 1409392645) (lf 1409392645)) (node (lf 125355601207458) (lf 8855401021365870575662) (lf 125355601207458) (lf 125355601207458)) (node (lf 62128917192721) (lf 828752495148138532) (lf 62128917192721) (lf 62128917192721)) (node (lf 2072769) (lf 129749620686936) (lf 2072769) (lf 2072769))) (node (node (lf 1155085) (lf 8043744265628499492880) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 7785144368) (lf 102816619585683) (lf 102816619585683)) (node (lf 120960977617098) (lf 1062940778772693030) (lf 120960977617098) (lf 120960977617098)) (lf 3211569)) (node (node (lf 12013723795) (lf 1008898685977493532) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780456) (lf 666609716570521612) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7315693637) (lf 101162854842416) (lf 7315693637) (lf 7315693637)) (lf 3244381)) (node (node (lf 121506572230805) (lf 1135039058768003184) (lf 121506572230805) (lf 121506572230805)) (node (lf 1459221259480481796) (lf 765693303735009300) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175177937) (lf 101160975892536) (lf 16175177937) (lf 16175177937)) (lf 1080953530431176720))) (node (node (node (lf 2617319431) (lf 819734300642705424) (lf 2617319431) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 9298023806540972556346) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16174948497) (lf 8117369123332002562084) (lf 16174948497) (lf 16174948497)) (lf 3326211)) (node (node (lf 1140973579) (lf 95668786282520) (lf 1140973579) (lf 1140973579)) (node (lf 7852154917) (lf 114356994695248) (lf 7852154917) (lf 7852154917)) (node (lf 16980353243) (lf 936839987864404006) (lf 16980353243) (lf 16980353243)) (lf 3350935)) (node (node (lf 1677910035) (lf 9150368772665060474908) (lf 1677910035) (lf 1677910035)) (node (lf 103366643826842) (lf 801717702841729036) (lf 103366643826842) (lf 103366643826842)) (node (lf 15503777959) (lf 108857557303344) (lf 15503777959) (lf 15503777959)) (lf 3211625)) (node (node (lf 8117414157133615939732) (lf 138550679928886) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1704072) (lf 6789203541226405904404) (lf 1704072) (lf 1704072)) (node (lf 8121147447) (lf 990893079266000952) (lf 8121147447) (lf 8121147447)) (lf 10940022812))) (node (node (node (lf 13745036271621) (lf 927833891879370768) (lf 13745036271621) (lf 13745036271621)) (node (lf 102816082649227) (lf 9150566958536455831630) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 846766896878944292) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3326229)) (node (node (lf 9346855575561) (lf 16107044888) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 666607516205088776) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555800657) (lf 801734196724121642) (lf 53332555800657) (lf 53332555800657)) (lf 3227975)) (node (node (lf 48932092846101) (lf 12886278208) (lf 48932092846101) (lf 48932092846101)) (node (lf 139100906021021) (lf 828739305035202572) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906726091) (lf 7785480240) (lf 15906726091) (lf 15906726091)) (lf 3506545)) (node (node (lf 1269903) (lf 123159664394326) (lf 1269903) (lf 1269903)) (node (lf 14832771275) (lf 846758098370002964) (lf 14832771275) (lf 14832771275)) (node (lf 2039992) (lf 936852084371357756) (lf 2039992) (lf 2039992)) (lf 13825761358)))) (node (node (node (node (lf 1204359) (lf 1135002771930857507) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 8265006131814288850990) (lf 1335331) (lf 1335331)) (node (lf 114912858300615) (lf 747687701318516772) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484285) (lf 120954064437316) (lf 16980484285) (lf 16980484285))) (node (node (lf 5033385995) (lf 9297942718657935556624) (lf 5033385995) (lf 5033385995)) (node (lf 62126769446959) (lf 90166933577764) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348761) (lf 1062939679261524004) (lf 53332287348761) (lf 53332287348761)) (lf 3227943)) (node (node (lf 936836693155233932) (lf 1008919572671741976) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8120639543) (lf 828737104132898824) (lf 8120639543) (lf 8120639543)) (node (lf 1892515) (lf 97863514603568) (lf 1892515) (lf 1892515)) (lf 3277139)) (node (node (lf 1286173) (lf 1008919577503727694) (lf 1286173) (lf 1286173)) (node (lf 106115490054304) (lf 6789140490831622602772) (lf 106115490054304) (lf 106115490054304)) (node (lf 7449731119) (lf 936846586813218866) (lf 7449731119) (lf 7449731119)) (lf 3506559))) (node (node (node (lf 4630683653) (lf 1008919577168183374) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 8855419035764380090414) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078771728) (lf 909817289648767012) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1974497)) (node (node (lf 1206973497100812292) (lf 8855446040869469945872) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1089973376620322978) (lf 114355585286212) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410617757850) (lf 801732000922091558) (lf 120410617757850) (lf 120410617757850)) (lf 3391797)) (node (node (lf 14161436819) (lf 105563585773596) (lf 14161436819) (lf 14161436819)) (node (lf 136352328261800) (lf 6936714439023520940044) (lf 136352328261800) (lf 136352328261800)) (node (lf 6778560549) (lf 990895278289027120) (lf 6778560549) (lf 6778560549)) (lf 3375457)) (node (node (lf 88521223348365) (lf 113261375242286) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736546106338197510) (lf 801722100888240148) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852679219) (lf 101162854940728) (lf 7852679219) (lf 7852679219)) (lf 1335320))) (node (node (node (lf 4765048839) (lf 1008885487810838544) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335497) (lf 8855401031261475225664) (lf 101716168335497) (lf 101716168335497)) (node (lf 63228026216531) (lf 828752495953510436) (lf 63228026216531) (lf 63228026216531)) (lf 3227913)) (node (node (lf 5301985295) (lf 123156577386520) (lf 5301985295) (lf 5301985295)) (node (lf 7852236857) (lf 6980100184) (lf 7852236857) (lf 7852236857)) (node (lf 139103053766813) (lf 1062940778773020710) (lf 139103053766813) (lf 139103053766813)) (lf 3473729)) (node (node (lf 3691175955) (lf 9297996768450533867548) (lf 3691175955) (lf 3691175955)) (node (lf 4362575931) (lf 909804095509233676) (lf 4362575931) (lf 4362575931)) (node (lf 13282196226605860044900) (lf 108859436351536) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342697)) (node (node (lf 270363) (lf 136351925076026) (lf 270363) (lf 270363)) (node (lf 12175256455500754599946) (lf 801722103438393364) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986667575) (lf 990893080071340088) (lf 7986667575) (lf 7986667575)) (lf 1376291))) (node (node (node (lf 1188963496839159814) (lf 100065222246416) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1053937981793255562) (lf 8265123247394833252438) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1720468) (lf 936838887815807012) (lf 1720468) (lf 1720468)) (lf 3391773)) (node (node (lf 44531361882121) (lf 927837185984806936) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 6936714436824497684488) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709823778976) (lf 846770195413827626) (lf 123709823778976) (lf 123709823778976)) (lf 3162443)) (node (node (lf 84628054252200188107210760) (lf 15033761888) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1135012671898730652) (lf 909804095509397516) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68727060930667) (lf 828760193877082162) (lf 68727060930667) (lf 68727060930667)) (lf 3252619)) (node (node (lf 2214830105) (lf 131956025983066) (lf 2214830105) (lf 2214830105)) (node (lf 14832722061) (lf 846758100785922068) (lf 14832722061) (lf 14832722061)) (node (lf 8255332443) (lf 103361878360124) (lf 8255332443) (lf 8255332443)) (lf 14631067738))))))
set_option maxRecDepth 524288 in
private def p24514 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfe41eb450d9bba15040268ddb0c16133c0cf81528a171c843cc867887ef0ed4374864d0e2e13541138083163e145c28983f507fa0fdc1ff84171bb637345b880ff0b5210f2113c52b1b6e0b140418b1f01522dc4017852b0dde195434b82271bb6150475742278dd6193c33386e70c921d3437986a501062c7c6db83a101522dc401780b319f6089404980231bba15cc1138ea11b9a35fc7568ea4875f182c2c54227805e03fc05f40839b6e089c28580830a560ebc37386490d4a1a6c5b880a70a1a33ea75fce7d0dcd3abe1108c648a1b377411385bf1afe143428480830126008c750c5190a2a3aba34dcddd044e16fc6bf850d0a16142428380830126008c29585190a2a1a6c16285430dce19243528ea119f63abe139834105853a8601d8eae844f089c34d8dda9cdf0b1437786551b831a5c110469b8a5636dc16286ef0caa1a5c2a08c650d360882113c0830a5636dc1d082c50dce1bac324864f0e9a089c3b28dc7016633ec11285730a1e161c2a585a91b820f346e642c587420eba113c2c50ae2020c6db83a100463774295874d079a37042a5850f1d82089c7378daa844f08941138cfb1d4235fa162cdcd0a5616a40418ebf18ca36dc1d080150a320b141d74ec1874214ac3b2864f0dd60eba75fc57d0462150a75ec7610f161d32758c5ab0b0d3a2e2de85bf1baa04fc6bf4e638b5208ce2b88586810708cc6328ddd010601141768bee810708cc63280831bba146428b802b05da0b5c5f781331afd08ce1198b711cc63a2a1dbc3a1076d3a762b985869d1736dc01d83a1008e14ac28c83b7058b0b143744e638a823a746ed42338a82376c1198dab1d3a15046ed8ddd0c1a140c023852b0a320b143b1469d8b56158a119c0470106146428b802b04662fbc6db83a10a82376c6ee852b1d3234bc37485ab058b19343ab823504ba158c2a68cc084673acc0e58e8702220352041c5190a2e004c00f82330d36376c1628dab0d3a36dc01d803f16e22fbc0e580d5010608d234ec2330d36376c1628dab0a32144c632803916e21a7467d8eb105011a76119806519821a6c6ed822300ce37042a580511a5e0a1c34e8e708d37150475e42c58a56377402880651982019c6e0854b003e08cc7458cfb0ae6183416286491cc50b162b980030446146428a869b0d4a091c13982d305ea0d041628d7e9d1708cc7458ebd98ca01046db4e8b8466018c03080131bba146428985411b6e376c01d803f16e22fbc13f82851d163aee06a81b3037e07ea745c0f51d1634ba758c06300c2004c759834f03f508ce1198cfb00ca33046db80671b82152c1d180510a560ecc37386490d36088c28c851304fe0a141224eaf8a560ecc37386490e9a15046ed850f1d7216fc3068d7f1d4236aa119ceaf1b6e08cc63285411bb615cc0338dc1074637742958eb11b56183475cc3b30b163ade3758eb58efe1d92758ceaf00ca33046db823318ca15046ed857300ce370411183a30a563ad45b8809907661b9c32486a51d6209c275ac06300c2004c75981fb0372021406a4eb3838a045406a423380ca3304111852b04653abe0338dc11d5e36da758c2871a5d3abe34b86550dde0e8c1dac52b07693ab620b841f1b82152c02c83be9d5709cc35286490dce0eda754c52b0d2e195437783b69d4b15f415682270a56146428b85110b7e150c287854b0a9a3704660807107963a9412b8ea782d60c4a752c25d163e34bc751c0fd017d3a8628c851506960b0a74fcb1f01fa34ba74ec5ab1a5d3a6e01d82250a7e08ca74cc53b007e0eda74bc16b092d3a5610281ed09f21a143cc873e8ceb1db433a46ff81861bfc3c586649d2719f43a487869d2307cc14c458d8712056c2eb83050be61b0c3cc87808b13029c06a45038b1a140c2c44e8f9d0e054a746c5710b153a2e2d5852d0c1a0aa435b86b90c9a193c3b187591d13161428285629d0f04c409781fa9d0b08a412d82349cf31594351ce790d35196632c86a28df71cf437d4e838c5e16d43cb8e818f321dba73fc78b0dfd39f632486f2800f001c000854d048939ee3798e798f161d5273bc78b0d4939d637a87009ce715cc7314e71800e000c2b982709cdf18342c5471f8ae615c468146518ca21c7a004c009000239b62a583be9cd71594734c64d0ead399e2b285070ba11bd632686f49ccb179c5b44e638ec2162a382c6ff0f161d8234ec69d04891a9e32a87048d3b1a743c686a69cc31e2c34d46a98efe1aa272fc229047939762a685649cb71d14337c7750cdd39660b281690055395e0b381630055294606c829d021d264e0388256931f111c1f38428922f1b343cc878e872f0e141cb408982660b02041c083011200aa488c911064e0c6c4c94911933a0c7c4c7490d9222245c194831f1219245e4888a51063a245a488c32706360c944884e5588860f2a729c5af0b5a378a728c1f103ea0762726c1f303ee0762724c307067108861108232857308ac28e82b904b135ee1638d7b1c9a31ec1648d8e858f392416f82c705b6316a723ce4705be0b6c6254e4f83220d5a726c2cd05c6313a725cc3905ae344a6bdcd7b1c93392416982e91899392663682cf1b05391e61b82e91a6d35ee62e8d7b05ae36ba722ce450b5a16a46a04e459a8616bc7024e4380d201b40fd4e41853e0a8c44e43b187420ec271fc2110729) (q (ReplayFast.packedGroup 6 0x396c0874f0788a616e2782c6ef0d153c0e06c810e9d77195c39f4eb980c2018c0fd4eb38ca61a2a752c1ed0ea13a5608685b30ce61de2736c01d0121399e1e184989c7f036c0874a51808e08d23d0cc3b0f3f14ec625479d899213e222dc45b0b711e6e09f85c505851e663bd861a8f27012475d479189da3a523c6c3a11d711e2e2978e6684ab08ac12a45c1844617021d7c535075d1a961c286a48b1b0c8c2c6475387161d4a3c2c3a11d49048e2ba81228eff0e8c736477580863aca3a4c53304410e661c28398851b0e2c1464273844a09ca13ac22504e909c6112827087cb0e941f2473d841a294227dc4ed09f50f061d183c0860b0e2418242478446091a121c2230485091611182448493088c124428f87160a3a1f0c3a507c10c061c483008e6b0e1471f4395870a0e521c9c38507250e461c283908dcb00fc1d843bf87460efa232c3a708c911a61d38468896313bc258441989e61062343c6e50d0d1b8e37286e28dab1b9436a46cb8dca1b2a35ac6e50d6919ce372867283db1d240f646818e921a02388c7490e211b5e3a487348ce31d24338467d8e9219f2008c6d700211aee36b86ba8d331b5c34c466b8dae19aa331c6d70cc5194e39e86528e371cf438d46698e7a19a23b9c7750ee51c3e3ba870e8d631dd435846c18f0a1b02391c7850e451dee3c987908e671e4c39946cf8f261b3a35fc7930d7d1d363cc874c8caf1e6432b47318f321cc2390c7990e411c263cc87088d9b1e6436646c38f321b0a3b6c76d0ef51ce63b687388e5f1db439747378efe1cda38cc77f0e311c0e3bf87028d731dfc35c46678efe199a395c78d0e551c5e3c687168d6f1e3435b468d8f161a32323c78b0c8d1c763c5871c8c5f1e7431747978f4218ba3a8c79f0c5d1d3e3cd862e8e9b1e5c317450f8e9e143a346c74d0a1d1a2e3a8850e83db1a2c0f646898d1207b2343c68d03d91a1634381ec8caf1a140f640118cae0042329c6530021192e32580108c8f191c008467f840a13b427d87410f2619fc0c181b10f2217f430b873f0f321b3416c8347870e0d1a1a4c387069112be27784ae891b13c4246448f89e2123a20ec4f30839106e279841a87bf0e941ef43e3874a0f8a233c3a708cd3c0610884f89dbf08ac76f4ee3845a3b8a74dc5571d353b261148ec89d83083c7604ec384323b0a754c5c51d513a661d08e9883170e1c0c545178746145a742c04d1d0908d61148234846f08a411b427b845a09ea13fc22d04fd09f6116827c87eb0eac1fa4089845e022212bc22b04ad09661158258850308b414042bd845e0af2160c22f058111de1d68476857f08bc15f42c3845e0b0a141c22d05050f2e1d483ca9deb0ea477a4ed7845a3b5a0eec22f03b93bfe0be8efd8e8619ee3c2867a9df7312c3058c449df3115408e42558a22192412a4ef7807e0eda392c7490e491b1e3c286c68efb1bbc3be464980ca192277ac0710aae0f2a779c0ed01d200aa27cc4ed09f13bc607282989ddf08143a581b10d071b943414ee584223b92776c8710546260227ec4ed09f93bae3a187838f0a1e0a774c0651dcf01140484ee589da13e434d83969dc70eac2bd85289dc3007c0484edf80ca095a76ec2a114453b6e2a580590aca01f4740c75d0cc31cf433046ad9d021ab23a9c0d9051d17062a985c105fa143c12386590ea53b660c881d89daf15ec05982809dab173430b4ed3842a0e7a768c5310ac93b3e112809904e539561eb8e5507a93b365e08b0902ea34ba765c04d02a50ece01d83b2847b08a411e4eab8a6e15cc1d08225013200ec75546ef8e7a1bba764c04b046908f6025823c9d8f1bc433bc6d70ced264e2ab89929d8b16741c582a101b20a32761c0e5023d3b06276843709f53af61d083b38a6e0eca6bfc21b1afd048e0508270823b048c0f9811c9d5f2f140ba8d4c847708a4026823a9d5b322429a8c8a9d5304fc23b430387120c0a1fbc3f70dd119561c286549d4b00d41d94ea1875201ac07883ca9d370c1c4c942bb8056395c15d83129d17012c11c4e898db2375e3cc86ac9bab1e4c33f458d894616326e3ce810e1135fe0728120847308a411c4bef845609524c9c22b13251d9610c81228eaf03c4214474787520a64214807107951bce23884ba8d4b13b4108865509f61a6e370865d8e921d1a32ac2110731193e0248e870055062e301818b068d07762e2813f0581076e0ed81ef03b919362878ebd0b15145e2aa805f07810fde3c6865c8107376428b8c651bba146428a8db701060bb417482d717de36ac6bf813305860d2c67d8e9b16e2089e02481cb02a5020e0418b1f1b6e0fdc1138dc7074a3aa2324c07107a9145e0418b1f1b6e0fdc1138dc7074a14ac2a08ddb07661bac32787650ae23ac4697450d880a0f5a1fbc0351b6d089e11383a11b6d089e1138db6876b3ad43494227844e020c58f8ddd0a56145c28983b50dce1ba437586ef0c92193432786550de61d5c3b2869707ee375c28683f51d5a373434d85411bb6182c2d48e888d37377428c851518ca150c20082ed05d20b5c5b88bef1b5635fc74d813305860d2c67d450d87ee020c1da86eb0c9e1cdc2868bef0d3612a46eb8ddd1bb6182c26781a716e20fec1eb450d89520fdc6eb8ddd076a1bac32787370dce192438e869b0a8614340928e8b026a119c6ea469b8106) (ReplayFast.packedGroup 6 0x427e3c485f0a13b14fc737509b84821a3284cc17500f9425e29f8041076d1e263718788a12b41f476847678eda1d9a849c057211d42462b9858aa11f0edc1fb807c8cb319643785089a1121da42c5508d9cc20912845c3b71d6e161a844c6ef1d31421e02b906ea10b1a643a44f5b80823d6a1d7c573075d0ed61da8586a10717b42b250818b5e158a83fc56320fb1d7437782c4a0f7152c2b1507981863e0474650778d5619a4827507585420a8c47e50738c163a32838c32110fd41be01a83b707ee01ea836c0350de21ba43318e6900fa0c8c7685049a0921d72342c6c70d0941ae4b8829d12ed15867348560a0d33a4c0be46ad85423fec3568752a0cf016403e4f5b9eb61d22832c099017d0a0e2bd80b30505143e28785649ee33dd42b148c18ae61a321f0c57507c11b267b886c89173128425188b8917b22f4431849f1181418e27980df03d9192e37a864aa0c3155c0388258a0bf1a3c34b86931cfe19a475a83e1017e10d42c3505d82f201f282dc5a90b0d4166050857507c5415e35a8796a0ab115c08f4eb18a5a3ac2829c541047941467c080c2a09f0264061504d8ae63b3a825c6670d25412637783b6a08b1a4473486931d6a14cc2d59044a08f178419c50458b0e14142b050438a96410602c83c0a07f152c7684ffb8b3a3fea81ec36d072940ee1c385fd0e993d2610682a31e9139be0208e6ea07308b41158294893711d424d503797da374c1768c62a06b07cc214503388861d5a7bfc0df1efd3fbe26185fb040a3da41b88feea063034410981d8a05f015c01a807d07ee0ec2816c5d502ba082c0be86790cf61c843a1848f09fa0ee421783d2a057067425d502981c2038c0154f2f9e5e0e62813c1830bfa0d1a812c4c309f53e6610784331f31186e786861a8c9f029c116864ea03b0c8c80e4de38646056c2eb8304966f2cdc6f185eb1c792cde2f385ed1bcd06a60d481ab166d280e4a28a03098a25324a2c4c309922512811c16b09353bf61058efc91a7130c4694f0f8bf63c3a810c20b02fd407e2ea85f0939b056c0ae89cca03b056c80d4139827a04e40fd4ed983b23b640c78280a037082c2518efc9f1308241b68325072929f60c881fa85730ae47c44a7b81a2047245ac8b51516230c2198a7c916b22d421b843514f522d6460843111694066078842aa027404c505477d8a760edc3be85d09fcb05847f2501781960fa42065015814e4042809ca07086e223a7d8cfb1076d40462bc827ea01f0ddc7c2500d84220e5a805c20d1d8a375c36c83989f0f1d347c3500981b608042198f69200f396c08650058d120432801c04301a9400623584969d7713b424f815d1d7613f27ffc057048d3ff60a481ff036118662fd86189ff70a842d94ff985ae2c527fbc163061d3fd63878744831b06340a781d483170abc0c54ff382660af27f8c16b09313fbe78686169fdb0c0c36587969fd7036c06c8a2e84a30a641268251067512e6779829887570eb41d584b89fd3064c273814f08e607541fd84b89fcf03c414c41e983d2043a7f2c5df06053f8e23584b9092e0fb472c4fe18eae3b5c7de4fd988a23f627efc3ed1fbb066c25e4fdb803e054a7ecc4e109fd3f561f38fd49faf1a040d84fd5897a07dc2144fd3865a3f0a7e8c531076d3f3e02b854d1d653f3615089c49f97135425e4fc98092162279bc4d51e6d3f1e02480d48cff132433f4fc588d611ea287ce690a1d1a9e20d84190a961a9c1f14fc384960a640fc83149f8311ac74b4fbf830e0d1a7dec0f1052d3eee05f8fb98cd61bc27dbc6f1076d3ed613980570ca61aaa7d9c44313e93ec62b28faf9cd21ba27c7c0731f1d3eb60228eb900553eae75c80909f5319ec36e83989f4f0f9c27f81ef09793e961f3840c9e4b08447924fa384fe09ec2bd8f349f43011c2a08e5e9f3f1c8c3a14f9d87860f3a399c7330e813e6e34086e09f33036c0864f5b9eb60eda7cbc4e31db13e5603983d29f27094415b802a9f2306340c7802a9f1f08fc1344f8d832a07ea7c5c19303b13e2618682c08d1319bc3444f878ede16ca7c2c19106b13e0e0c6814f03ad3e06335876a9eff167c20c4f7d8b3e0a327bdc2151db13de60268e5e9eef15947bace690d213dce3708f718cba13f2353c6a70d153dbe01d80c29d2b03642ce8e949edb0dbc1cb4f139e2604327b5c0d9053a04327b4c4c909f53d9e2bc827c9ecb1dec36d498f931e0f9c07780eb097211cc0154f6389c63d8610b84fe9e373c6c2d94efd89fa3bf40bf4f5f81a605440ea4f5d87b2106222dc59508b53d6e34c86f09eb3375c3364f57872a3c640bf4f559cae0c527a9c0df08353d460b0848e9e9f10dc1518f249e43166c7904f4d8a2a0b027a5c29d01b23d261cb8f2f02193cc62ce829f1e621e563bc85b28d071a0c3ca4f4789ce11ea7a2c06517dd3c3e78784fa9e8705740bf4f41877201cc1ea4f3f8a8208da79ec19309793cee0c284c70bf612c279cc7770b693cde1f38f35833a12f2799c3c308553cc610183969e5f19c43704f2d81ca0a5a795c04704713ca605b83d908253c9e32e86b29e4b0e5c791c69b09f53c8606d84189e3f1dcc2da4f1d8efa0b123bcc6e30ef13c6e78a84fc9e3319f43704f1789f63c5632e87769e271c243364f118b3e0a3a328c6510dd93c3e30c8f0d8ef61d02785cec11e13))) (q (ReplayFast.packedGroup 6 0x46d609d91b48d6f1adc3488220a3c3080c1b78394a30346044c051df89aa0fd28eec43112fd370601c8dc120c9476e01c8dc1018147660a4817aa3af00f411051d583ca06c25b6c2d716d9464e8c98980a2cb45944c051d39dea3a841494a87951624bc24f8a86a3a302cc20748a581660fd242bc8a506520c7c42b48a5914a0c7443151cf8b562dca729ce5306520c7c4874e5394a60c74497487790f621dc43cc43110f137467298dd10b56373a8e6c8e113360c844c84f5784123d5a8e5c27706f946660529198a23344641b98588a3931e6c18b51c791c226d425089a4a38b098452851c388de00aa8e0c45507ad46fe0388beea37b0fdc040519580da46528ddc45107ad1afe35f86c4a30f03a48c346a38d46158a467c5cd119e13f28dcc1f7053146de0ce8193070146d61a682c2a363082c25185d702b646c28d9c4d51f8946c627e8743235f19ec3638783227605f416c85f0982316ac7094c0f9822303a60cce2d0b5638ba608c5af0b5a3062607cc110b56303a8d6c5cd0be12d160808b44a357128c50251a980ca018c18b51a78416128c27e492d802624b28d2cc95059a314a8c4c3292311468e47a849d11e1468646a83291305467e4bb832511a927de25184a113ed308616c8c20a33b23e4503849f13f5466e32c912c8d5719843555199837203528b7c04922dd465e35086fb0a2d46561858256a32721c41508970a323464c2d69190a327327c2d78c929ee708447b951918b5632428c7c29f13894636251897ea31704148374b0180622c021a7c34f050145fe104917ea3130c9c4765093806a424a8c3c0a7052546160e884829dff3bfc27e518391da0a8c429518192ee0a7c4b8517f89463dca8bec32911ed45ee780869b0e693dce7b98734a2f3011c0478234a2ef153475d51758bd238ea8b9c2a3111d45c6193888ea2df072c0a9802301a945b68b682a1053e220a8b6c9bd054621f28b5c2a311211a7e333869ea2d325fc46a849f12f503162eb85f28183031400180c0a2cf10cc4f9516590e20a8c4bb51639dd613f28b0c36d1419457e14e89c293c3457c1b6835f13c1457e4ec836713dd45764f6832511f1456e0f781f70235074e10981d2a2b3141475851578a9a158c3aa875d1cc21bbc8aac007076d454e080888ca2a300ec85bd0b7076d453e2a68562a20b013411a4fb188aa21c27c9c307220a42aa3a3cea10e8d3aee2988fb084a3082c75d40ed81da094274ac22f1f2514961508e948577149415d5129841a44a2878c53521e1416e296905a8d3b14b434e4f0f89863c3a356c59d0d590ae603682b89e9708347a5467f86ce19fa88ec20f2239453601c8220a25b14c477b506380760eda731c52d1cc5409e1c59062a0170a8c8054f5f89ce3d7a7b5c20d1ed53d3e1078f4e9f4f059c8964aed80822bb27b6c369204d3da61018f6c9a1708147b443b387420eca091c225024511162228fa699b3342c1438cd8a29707bc0fb811ea2930df48a3c38303220d6a8a2c5310f09450e2d58980a28302642b98270a27f14ec1db513d8a4e149472c802b07921262213c3e901d6109a89ac4d9226944ee2eb8302a273029c0518296a26f13ec7fa841aa26b11ac899c193097544c60fa81f103a944be03581faa25b093c18a512b81be167c20e5129853a0e447448752a24f15341224bdd97ba0b541768d9e97bb304c16b8bdc97c3449c6d282ed17c1449e16b82d51835449607381faa24708240be47c98f8e1f242945121840608341048850a23f127480f484f9096127c42742f1855e0bc27d3c4d31f4d447615080d9086e401c760511b81b610d42cd841aa233029c14051178b36432288ac20f08664092889c74b0dc61952888c1cb1f913e561dc8f94a21f407c3908780a21b067c06a510b8046005c06a5085a10a1d7a884c0330e91441e23b847ea20b007c16051038dd63ad42c15101880e0f5a87fc25f1dbd43f61128287024543ee053827ea10314cc84050f9a1420f3a460c2250a5a23027a6c1331e9a3de287bc17d1e320e5287ac57f0abd43ce7d78ed0a1e3182c2e84f059e0a0eca877cf71044143b60998152a1d700e43a44f779eee08822b0c5610dd143a62bc8280a1cf08441cc869b1e011a26344810e8cf319e4390848ea1cb3bd41ea50e3808a098411a4fb78076030c3358fb6a1c315e42cc50df82660b0a86ec66b0185436e0238e5ea1b3413c7dc8ebc877f017c2aa83bea1af0574105849f21ab3bfc27c50d38a6e0b1237fc6ff07c5434620183d6a19f148423b478d8a6e1e326e0c6691b814336059857b07e9432e22e814308fd24b600e80d492530a8c865492586960df2466c8cd125a24942648928925b1314263892c9efb037c7be4ec79d8e0532395c72b0dd1432e2cd820d086a3c7e78f8398a19310dc7608f159e2a16d278fcf1f0dbd431e09a84768477150411d50c582663b2a754c3ad1d51430e2a08f2aa18315047bc50bf8a6239ba85ec19d06b142ee2b890b98a6e422a469c22b04520992467ceeb0be1233646688d3119d42de7d78562917322e445e50b580be0912367c6cf068d417e04d857120bd42ce1a58ed6a163179c25245858a121612857c0970c8d42b62a68057048942ae1838256a15315347ff50a78a961592852c3070581428e05880b306b142861e5806707ad2bb601c803315d9) (q (ReplayFast.packedGroup 6 0x59424d4fe3893a40b21d5c3ab1fc5263e1d5898e9cab43dc72a49f7a33a27dc8d145838b064a5675b82c4909f45c42f585ed1aed1f263e4884f0fa11f263e487cd0942211a3e4c4a3093a1f228f7c97f12f225cc4c188d523de26024d8c9b11346128446f51dd87863fc278cc17f1e320e4278bc4cb0e6e1baa4d3d1dd1301238e78b85b291af238446c829f11ad236e4d388e3093a236a4d3c4a3134d4a4e4bb88d50656260a948c97312fe235480e8982a3bb47744bc43e181420f82947c05f1d654a3629d8ca0a5171f3c424849f10994a2629b8531193d4a1e29985390a7e38823d0c7a10a7a14fc6aa51bd8f0a00d48de5285807a2bda940c21104121f326e0cb631ad6310c67785331b8149fe6a691e3a13a310a8b8cd2f1ad617a46b75163842213f434d900c8b6316c43bcc779072d033e06480cea1ef0ea41ea5075827e11fa811c5fb030a131c2574b25964a03f45bb501f898644da7cbc49d22c6447a362c6c522751b561c385d7063e0abc3cb86cb0daa3b7689d8a4b83ca0d1a451ca4b0546228a720c79b204538c602f82469a1f0574687901e94d3085c7cb4a6789461e7250ac4a121ed1b3e19484a323a91afe35f91fc8d8b1b3c3624893942a224a4b1c36506ce258a531c6770ebd297e06d80d914551a0e1b88682861709ac1858266949f16bc2d68e3c90d308240ff88689497228c14e8a4a9487373c2f38dd2943f373471885e91c59231610884fc915f231445746138ef6184a50aca1f05462852512d1e309f522b68b888ad0652216250fca1f149d228e53482a11449228684e8db69127228444988a2943f0a8450847b78f6e0a7c3d84a15853a2852449c29f1125231644f829f1189229e52188a7112922ee50f88ba9487298c150829d14bd287e52182a3143d298e50e82a3146d22ee94088be914f229c14f88ba9487298c14e8a42922b24547208a67053a2922720ce411db9245693f88c290ab245483a8859053e215250fc2a1143d245648a8861053a241a941c90512560a8442f510789aa441a940c899053e22a293fce41115949f624f8a38a4f7128c2508a34a4f304d423d527782a6120a5aacb51050e2d522c6c5af0b1949d619c8264889f086c073844f023d49ce130825d062937d63cd847e9b3f0c4c12f83169b0f082c8f54a879b3e0b3c64a4a8598e2361c16b8df694ab2a1c5428a5512552a1625184a11509295624e892292c337d42d58df292bb257452a836512c149c62378496983330642d785ad1c6d49be70d82d71b2548de01182c285773e9c15d5229a46e48a24afc35f06d60db44af4cd58a9a335287bc15d21ed3e6e29b906e835b080c1b592571f3606b24aec36b06be2572936c0a5014607ea935c47b24d304d40a951c3875a470a928c1f124a141a60a481ff0b9a41a2933c155062d49960c281ec8d0717ec26381850d051bce0ce86f28f2313140c28790a4c7135481547258e4a1b82379c4d50de5498602585889aff13646bf51af82b6175c8d7525f863a272a92ec7110dc1496e7bc826aa4b30964133525784060dac1ca4ed5841e10cc27e468383621a0c76a506982b6175c8344e8b9d1608e4023811c97df0c4c188816717dd49562618a00a3ab052426491d4a4a70344273811d023e452c0c681d5008a40a2928c1f9023d493e1958f89213f173484f5223a44627b2926d13511e5492e2198978a49307d425d5241840a49028d8c21301ce0344224811e818b128c105815b236205242d780c502f9491e0248152a48b08ac1178310a4873bac2fa524186e249028eac1ff09f21d0c3a0867b1baa47540be5241899248862e6922109f148fe14f893aa47b0c8c8d849bb854226ea91dc94906de2832899c371127d35fe238913288b311640478d7ea1ef08240a4836b21ed48e623684969fcb0b447f25237875a0ea4249523589d21202919c16b062e3a5c11783ad0b8a14a27c7c6c91f1e4072408c80d102214a2403c803100e14a2918c2eb193148be236847ea45b0b6462a522b8b8a11fa914ce590931489e2368492a44b11b474b5223911e0a744e252218e861d043c1877b0be2189c76a521f815609fa90ec5fb030a185c34181b0a43705747ab521989ce105290bc7830ef6481a8bfc32b22fd481e2e69206a42b0b647f247999f120db42e68798a427137c79e5069a0d217c2908c5d72075483e18c826aa41b164c783506ba0d621c2905c16b062d186e2648d0b06e2186a904c4c512f93bbe77784fa910b10dc44251f987720f3a442c431110942d6022848297c32f848fc90b519412f765ee8c95174a0b6462949a7893e269a903c6150c4e17c2902c14902f942d616c82ed18b11e1e44582a1138119f68cb90b4818b19f43c380c4a407142c0bf520189920dbc8bd51ff82b63bf28fec15b22753c8e7918734a3f7175424746c984161b228fccbe1175147de133824b067209aa182c6c706091b266f184a30d9147d68b6915f911a457c4f551f391da239c14f88f6819f033c72b4b2d811e4702595cb2b0b562cb28f8ce5706263a4e09d81fa8f331e6436d4d0f9d2605fa670ccd90b5a33841438d0ea3df10c480e51ed853e27028f5c4a302fe3a4c2f851e98a0a161a8f3c16b06294236846868ea3cb190c502476b8ae6161c3b0876b1cee1a647388220a3c7396c08550b58aaa42d24fbc9f72339) (ReplayFast.packedGroup 6 0xf343ab491d8712056c34341e181b6078248dc33f062912c627d873309612366221929e916f0b6462541df86ce077a459c2a10b3a22c632a84371e2902f67dc80bc8f1f10344c384148e6f08c45ed8d9b05aa302a396c53f0a6636ea394c5370a6214ec71e47198a624a3236ace9713251b467f8902d23cd1af629c83b521ed18b6011801502a5170e104820d10bd16c625186dd0f061c8c33d832b042211948fd815d254a447c810852f00b239ea2c4c03b076115d605b841489b7088c94744719f761e12233cebf0efd0c0619383950dba485c36d42f18b7a119a0f3d08d0441077e18f82af0bae17f42e684710d7a1e043c782f105de17bc30a852d03be1b441a381e70daa168c2a381eb807a43ba0efc5cd0bfa0abc18f84710f1e185430b85d70f0217bc29686bd05e20bbc01e8a4b03be0e5417a85e10d8e0c048d1913b0a9a07ac0af86d50b4615d426d8589122619044954589847e08c4321927489b7136c32188d88aeb13240a68a630ac5136e4d786411331077e18f82af03bd11c636186cd1db9119632a869b2541066e26d8fde832f066c0cb43f380862a3a1f8c219073d0f7e270821b09fd0f461f383c5878610920f1c3e7081500160ce835680071624002846509e613c4001863b088a29ba001c42f000a190c23283df000618b427981e703c613c41e28a5909a218d47b084ff14e2246c31f896504360cac536836f11620e5415186e10b621a0430581b10286120a1e2c005088a1192002c0050aea1192002c5c308ca13c4276842f075a00141e8846b108e11cc212842b07e612d425981f31f5a120a002c3ad0b86119400284f109da10bc1e183c5108e11c429483f1085207dc7e54197832e00aa2e1c4f309da13c45358589a36611922bac4d508f512fe270847a88cb13bc2788465097e15d431a8a828aeb10bc232864309e213bc25f8a5d07be000c31681e30c7e2a047b1896d06de15d4260860b09fe16c410d82a3116d15d627884bf09de1194217863f1502190c52e84e109fe086c45b82a3156112fe23284bf078613cc27785750c6a29e22bac4f3085e000c1ef8465097e0f0c2778fd9123a086c4598f6312ce190c52d862d03ce078c1b784e10c7618fc2418a7714ea050c19582a3072a16c4370860b1fad12fe7ec81f10931119627684ef09e629cc2788a7f085e2a64951443f833a12fa1efc00307be10fc2d4852f09e613b421c87170e361d8c3ae91e90d3a2ab221fc52f0b850f7e00183df0a5e2b2454f8ae087cb012c06a43df800614bc27984ef09da10fc2048401090601241f28ac1159e2b741628a9b0dce1bb407a8e7f0e720f7c266809322190f9629784f309da2a7c2328abd15861ca43968e7f0e321cdc1f2843b152a2a9407a819f0b1110fe001852f087e2b045498a9b02022aba21fc0030a5e2a7c2328a910e5a1c6455684f309da16bc080843e87cb13cc27780a10aea0f9254cc4f309de13c42768a7f078629ca54ac4ef09da1332232c4f109da42c2002c005158e001400184f309e213b456085e7094a1cb438c84390b5e2ab2002c0030a5611940028a9f1531170e54a84f309da170a002c52b153e150454e80050b5e2aba54fc4f109da179c162872b09492a6627984ed058a1ba438b84390b522b82328c1cd1f8d1196001852b08ca13cc27682c50dd21c5c21c85ad1565132e03383ce88cb19441768a990a5601042328ad908f22b8c56f90970dda1ce439784ef09e213b425285cd099519465728541153d11961db865109de13c42de8464953713cc276843b152b4aac1624a8f815200aa38ac0a7005511a605180a90851000e5658003153600fc27984ed15ce14c41db86e90e2e11a2001c0031595170e2d4843888d310e42d78ab8801304d4015400380064274550400589e613b4956400389e613bc27884ed0452013495c8a9515ce14c495b8a8f157216bc21c87150e2e39f473f871d0dd20edc001800500120f7c5668ad10752019c054802b026a04cc56d8abb0b8611a295cc03b09e613b455c810108761c5c3748fd115cd4ade27984ed256e10ec38b86e9228a2b9a95bc1051571061e73b809d04e6061c32352b58bda15a2959c57107c541b62a680570dce41b47308ffe9f3f13f47cf848e9e47084479152b19c8609625edd2b105da0b5c5ed52b197460b6462852afa1d61a4c35c82a6a55b425c95584388d6f1adc15352ab8e321baa954c14f02a23bca788c0df1e2139ee36e86e10e4619748fd8ed520f639ec3bf52a78b3610d42d94f2f841a3cba952c5d5094217ca951ce6703f210aa797cf2f021d4a861518398a3f7057425091faa53f0f0c80c4655841e10dc27e40818656195203fc081000201fa439c873131621ec14e899a930f15dc1fa48759a6234d43058d3690e721d4151829f10e521d64c382a110e94a7681c802b1de6019414c5057841a0e5a825d04b209d3d26279838b0b3e415c14744e389c6085c22884fe8d8b144428d859883c310d47a441df83c2077c3624a4b8dba1b6436386cd14960c0a94dc4e90c494a662728624a39305ac7f88e97205a472269ece451a794a5e19f8310a5133df47bf899d8e221aca3cac795072526364c6829f133947f601883b6857304dc15c51bf8a7e4a22434c20710d1468e19191fc9ea7167c7a9519d806a44fa87bc539229940b62ab91be8937)))) (q (q (ReplayFast.packedGroup 6 0x10f646d89b085f3052460742f1811e2382092c097004604941e683b90e2a0be4080889b191230942a685630eaa1d743af87590e3a19a438d86bb1d6a0304220843d05560aa47588e630a06132420b836f225615ac2b78c7d190a1c2c1fa877b095212cc30b82f11901226e1628ab30dd230a4734914e8e2b31fc38a8c2685f3025c01183cd0b720be41628c89190630945a0854d0ac61d6475a889b190a13dc281861118de1dd47ec8a049137158c3ac8eb51cc60ffc63e42f98dd239a42b1854d152230a204bc09705f214c454785af11362a44162489b812e226c547ca8f012e0be429883cd15723d6c6494ab98a620f342d590bf184e15342b187550eba39dc73086ef149630c41f9906316852a3e54782f9012e14c416285ab15212ace2d585311522418a551c53105892a3e1d480670452011c015809705f214c41e68a8f19b638bc2a68ab30aca1d543ae8e610dde2a8c0538d0d050e4552559c5e71c692a8e2989063171d2a3e04b889b85f214c42d7889b19be2a3c83e8568951f179c672489b812e16bc17c85310e2b153483f42f9812e0f3403383a905f23344709854d1136342411683f3170e2a3c38a8c88951f42047ba90ea9137025c17c8cd10a9a0f34709828711363224943908113171d543af8e610d32001c110489b85f233441438097079a384c2d785b9075208a40238a8f170e040425c898b011e226a547c3a900ce08a4023802b1c320f342dc9187131609846de85ed0bee292238ac04723a200aa1f9c22d00ce0ea4021871485f32a3c04b85ab0a5a0f3455c854d0ac61d743ac871b1d6a2a8c11682f918fe320c1f98e6318f92a8e04b85ab151e2ae4296854d0ac61d5473b8e6114960be46174a4b850e15cc893800b04e10fce1e68c7f00ce0ea41f98b411d3a161c0808c2f0ad6110421e80b309ee105c8ef8c8485f3025c2d5852d151e2ae42a685630eb23ad43aa8e77079a019c1dc83a90452011c015809305f20fcc053871f1496398c5518ab29497382c87e8d0485f316ac296854d0ac61d6475a87551cee0be45c08a4b1a0a02cc1198e0a85f3024c8e885ab0a5a15342b187591d6a398c3af86bb0eba1c6c33487551cc20be482d4aa3850e09c217cc0030ade15b42b98b5315460404281843d017e110415482ab018244ac000836f0e261c3c12386e30c5e0be439a4ab98a5a0f3403383a9199633346128229008e00ac55785690eb23ad47318cc9016632942b9905a951f025c2d5852d151e1dac1104a8f8752019c1e68097151e010c2d5852d0b722ae4665854d1012158c0158755014e39dc68282871ce12ae601e83a900ce0f3404b8a8f008616ac2dc8ab91766202401580cb02a52ae62d583cd0b72153484087550eb2398475a80071cc60a1c4048ab38086019c1d483f30056029c6814a8f8a5a2a3c8758221169e2e04016854d21021d543ac8e611d6a001c731828716fe2acc5a94a8f8b5614b43b5c693151e1a4204bc3cd07722ae4943876b1cde38446678ac5158e38845c281010b5a025c01c90f723b61a5c349905f0e361ae475a843d05520aac281912b24ba47823b5cab9079a019c1d48043157600ac116876a9577029c3b5cabb1c22333c710876b1a0d2aee9438e6e95730ea455c8229008e12e41e683a900ce08a4023802b157a0f3455d8ce122f230642dc919322da098432188e71382128c2fb89c4957b02cc053840e95772aec1d480670452011c01583cd0b72223447b8207157a029c8c380a90146270c214829d19b227cc4f5843323c92af6207841507d20fb427283d90982139c27089f313fe28344a48a05030a17ec21984b095032a047164abb811e0f342dc898095730f342dc80670752321c8c88c9f237e0b143758eb50b0e3a7455c85711866022c5598c8c95730f3464880670752161c74e85711866323411680b307e600ac5a3808d020221ea559c22d016600aa558c4e509052abe2f38cd2947328e4522849f121129fe2bc8a7e955b0ff423d4aa587520f1c9128528954333041438cfa88eb0ea41e3816508e92a7e298915688eb125c23a8528953b00ec54dc5310a9a42da54cd10709052a56716914f19ad2a4e32189ae95231ba43758a8f9cd23ad4541d1590ac52a060808b9294ff43a413e80ab053129e689c929c94ef37342d78dd894eb323c2d78c9694e710cc4904a718942057490191fa94df081426284fa94db13941c1473384363f62301c6030e651cde69182d517a91af6879914485ef1cdc6454289a0ee413204bd0f70d261ae434b86690d1e398429c8039020216b48ed80bf05520aac35e800b012a025c14482030a0a15bc12382f705f23a92535c54d2105298e02b905c88c701641d38e7d0c8e118c82146d58daa3bd252ec2d705d20bb45ec4a5b94b60b541738d8e94b7300c1678be28e0b092c14c441981b6080c1c284f3254224a437092650dbe1dcc37087110ce20a8c10692a70b36036c2968419021a15c405c858b0e0a4aca342c15b0d0a468a52cce411d4d1cce10284c509f61ccc257476b8a720a1c2d6876a94970a1c8a0495b92be258c4ad44118dc21c4421a859b01b63d7406d84350dc21b7c3388773021a4a9c05b857d0821266610980d120a9261e235926292db1504135496782d63a9c18b824b067d0026022800892cb008c00e82c3057a1e6c28e8e970796) (q (ReplayFast.packedGroup 6 0x1cc22e813903fa086c47b8a0502fe11bc4fc427982163bc407c4097821603e4072850b012e04d40998299011e0f342ab86d50eae3ef42a185c71dc5025e08580f901ca023c04583f31572019c1d4809702a6155c8ca8f91042607ea0f5c0970056155c87f82791e5a44e4059848d0e8d04961e6812481f30f3407c81258a1628e207cc57502160fcc1e685b900ce03e4022809104be3f9c08383cd07e603e40858067008a024412f84e11d2213fa083c88d22ce281207cc3cd0b720fcc07c825f130103e62ba810b050a0fcc18c850b14ae0ee40f5812514ae325c64f8ba9190e00fc75e90bb0de21ba43758c8d0d761c5c75a82a9054e161c2818107020203e42b68b4707fe0e5464d41eb850a39bc0f58c071c42385c01e86b704421a5c349871b0d723ad415485870a06041c08080f90ae215b45c28e0d07fe38741cac4f70c2210e41ca925d083907ae73781eb0ed60884000803d17661534351912683d733440f58c088aeb0fcc28583cd0aea097c51c867883d715340f5467982160a142858a57079a19e47378ccb1c2215344c585628cf3142c52b83cd024a32422f8d04521d515d62858a57079a16e450b898088170654181cfe10da909e613c8f2c82c3268421989ae8217142c1e68a3907e60f342dc889b021605844d786430c760cf20b0c3cd0b720fcc08588e1132e226c4c88319077201cc20589a5093e0c0a085c3cd0b720ee4039808f02c217c4491890710aa21841e180d90c862484941859f0866083c20d91370e2613043398575021517c61f985f106660f343218161011e226c2dc8073141627e41e1888d13e6274c5028651886640722f8c08f079a16e40b088a708170fcc20588ba82c3023c44d83f306320f342dc83b900e612140b0833310aa224c45583030c761942181c5df02ba480c7a84161890a023c44d83f308160c642858a57079a16e41dc80730cf224bc42a890f0baa190c0b08a551ea21c9c39086cb0f020c0c2f885f305ae049233cc48502ba22ac538891514a6190c2ef8a550cf122ae104820b040e22fc32188aa91370fcc205809706320f342dc83b900e62a4c44d808f065a0cc4453891510aa29c410482071155226e1f9840b012e2a4c18c83cd0b720ee403988e1113626944cb899514e226d2549d20b151f04fc74b499582c6265418b815d027e3a5c4d249978412082c549899a932b058c18c8073065e266c18b82b71eae0d7c4ca489b91c2058c18b813f1d2e26948e3849f0c7626ba205c25f20590fce1e685b907e617dc44d808f0816215448a83291ba2457a205c50b113609941e6824b08162b046e8440b9136142c132824b157a023c2fb83f3079a16e420584150966138445e440b8816265c011889b0a1609941258abd011e17dc1f983cd0b720ffc25990031ec222f2205c9970046226c04783cd081e102c2739002932f226c0468ab9079a019c1d4802b1de62a3a44dc89b0786265c36a89931d4e04fc81683f315720f342dc806707521e6c8b2808b005609dc7964997913622ee42b8096913717dc1f98ab90a160f341d4889b012e099400b80231eaa16e44888ab31ba2471a44dc3cd1dea226c3ab8abb2059226e2fb83f30a160f342dc88bb113630644cb89b5064e266a44dcef5117640b47de80b31326019c2fb8ab90a160f342dc83a9238e46446e8889b0056395c1708c0f02660c4a45dc5f707e60f342dc808f1576092c55e8ac11ba222ea560c5f707e6243255ec5f707e6142c48689969577023c2fb83f30a160f342dc891510aa229c2508329132d2ae61158027012d2ace2dc8c19239a265a548c165092d2a3e89c91d1052d295e94391bf1d590fce2fb83f2942f285c8c84a39a3224a1c50bce6f12c3295c2d78c1087e7142c4b083f3079a285c8c88c191ba24a1c51c85ed1cde295e70885ad1c4128e66e8888f11f20a8418e89c51fa6275250bc3cd0c86142c2dc8a0b0b7245f445e8996936345d471b49979b6e31948df8e6e931310dc33f496180ce0fcc1e685b90122260444dc0450a160f348c8889b1ba12296033809087e70f3432183a90116023c10c86370c7a2294115902d132603947618f2d227247c41f948a5811e022c28583cd0b720ea404b8023004e3d5417891911832374421e8165092e04d444dc2e1181d0bc6047807305e226d44d789b71322082c2eb815b064617348f5450ba2f247140238229079a294412e80970a16226c6e888a511b717dc48648a580460ea47aa489b94a2097404b8023238a011c11483a91eaa22948e28047079a16e4729889b14a20f342dc88a50a16097404b8857117522f68d588f6917712cc47b84a113f122968e285f690af059493846519176215424f88a68a1747142fb8857079a4714528825d0a16190c2dc865114a9215e1e68047238a294412e80970a16215c44dc0831cbd19461e6804714a2097404b80230786397c289846f08fe11ec32891df081d215e01182290b720ea42fb8f551ca5142e2fb8dd11832190c28588571fa623e418e89d490af215c8f38a39054222f242bc8570542242418e8a168a1730646e885ed166e17ac2d68e32896727b48b98a0a891b0f0c74b8415081e12cc452417f82ba127c0bf850b09191d761b88a568e3b04e41f9811e8e2b39144b0470b88de3a5a33cc67902fd15be4d28989053e265a220c46f08fd) (ReplayFast.packedGroup 6 0x6416a815314ed2666117822d06aa1fca418c4c71ff90d262fd85fd226a20c21a3c6d91bae1b841c580d9041a1d4c17f81ec84df0d1c137834886a7276c117822d14ea204c52d899906de0d4c0c887d694b72a043f7822b045a296a540ca530fde08bc114822b045a392c16b8c2d050e308a53bc7ef045608b45e18bbb050e2ec253ac9db0fe92976117822b06620c4252dcd45198e0a1c6804a538fde08bc115822d19ea344c1438cba94734a0441c820b0f8926664cc87f4942f401c27d49db93b61f82197c22f04560cba4edc22f045a26dc31e835513b31fc4409880d03be1fca4dbc22f04560cb418845c1842a3e2a197c32f062109be13785c0936b1fcc1b287d6935f38fc7a0911a932f0c644694825932e0d7c3f943458932209217ed1a70e861e0c251911f02ba0b6442a42fb868a0bec17e8ea4934b0d6c1bd49a181b63cba3dac9a10f6920fe21b8435107d268621887b29337084421888e293330d8c3f943618fae0d843f94997845e08b41aa47efa0721fba4cace0318ea0b5c6c54721898e1c824c8c2290456229a46bc19d11ad2636251922093170dcc85e49658b363c7a497c5052205248e2a685330ac91e7e29f879e9243088c2a690f50d19243e01f8ec7076d23867258d4491af08bc116835a917f080c10087b0917705cc0bb8b0e915708247d491228a4b10dc29248a786660992452c0db08663c2476a489b806a423a230c32b04124a821ddc3bb08c23aca449d113118921561058efe8fd700ec86c47e9841e3c223f2c0e50e09184e30987408f5330dc84e8d268f331cac1d8476b853e16d23a3c4310b361d4432e8a6e8e4f114c1e741b1840606140d847218bf6185a1d6d049207d00a617482e7182d006e00d83ad1e8d006e1d680290036054c23f43b5806614e41da82208e3b14dc3c2471b8aaa38c238bc20f086e238a385c3731c9d1b4652e8a5a8d9f057424f8efc8d970ca47f146a3973642745e246798c8e196c03e462389c21032301c4e5082515d622a840c8adf3e647ac8f7c885b03c4216450b85d23152246d293021511266e98c9505b637da205cc8b1b7e0b84605440988120ba452d440988122eac1698b9c88130b441758c5a87ff139424043ab88920ff421443a993b6077c4e842f7840a131477742f181620fd20bfcbdb05ed03e63f587e5053e1fa204bc0970c7203e40bf83ff02fe460210dc4d5075505fe31e809781f2025c1e6806707521024246817f0116452c928850b0fd615bc10d8219023e449481482f11526102a178c50b081205fc10d86430ade0bc210dc4090a16266c19f850b081203e403983b9136a0f340bf88e1132e0cac53889a50ade26dc04b857d23ce0bc43cc821b098213fa2b7c0f90a1618dc2b6c3ff2301142e04b8595130605fc31f80970c8225fc46a820b0b1e4834045807307720ea43f0929314e2042c4bd899908ea40a20bfc48d081203e41e688a5008e15b4320863f20d6260c142887111aa25fc2518a8102fe14cc28581011706455c5a8456d91c226d443d91651dda464c32182851fce26bc4d084a308662a040bf92af1719142e5408b8d1c1e14c401d90491529140e3f487a9053a1f92246c0670086024404b80f902220a6480a8043079a019c1d4848d230218cc8c0863f12fe25c446a87e113064a4c08584a31542049419e448d881210e63208980883b0dc436744098812025c1e690c311aa190c4bf8983094629d484e8e0f0b5e385a205c6c5079510262d080f907fe2634204833f0b42235c1e686d10ade12841948a768813025c1e68911067a430c20485af1b764274634440998c636cc85f8dce87ff3bc48b243f3878e48ca07cc0f91dd2025c2ab902d04560f341d483f304f21d5c3a386d5092248e42c785930a510fce03380f90122010c7748097079a26048b28643205a0ee4438897f04f210dc1078757081a25e4260859b01b644da1cacc17174e0b5c5ef42a985c60b6c6ff41fd85223e34874417f968a323a0a0c5290af20a5a07cc3cd011e40b4072809701f2086476184011e5a1d5c38e86d4824b3e4410981fb023e031c72b40f9811e40b40728097079a03e410d84ff0812047a07cc17f011e264c816808b0456025c1e68067075203e4796812501663b5c20080091d2a452c1ab862308f50496047902d132603e404b81eb0aae08ac1e681410e8d03e6047902d01f2022c796899304560ea409280b31dae395c74a8312824b03e404b808f0bee191481681eb1326155c11583cd024a1d1a0bfc0f9011e40b407289930116019c11583cd075211fc796871d03e20c4c09f802b04ee02cc4b240f9812e023c8168557079a03e40bf874703fa09e61fe848283fb04d4556417f811e05fc07c41eb8af23cb20bfc70b132503e6047902d0116019c2ab822b079a0ea40158f2d227202cc3a38ec3011e264c74b902d0752019c045822b0056155c8ca80e5079a3cb413b871d0436084c07c41418b2e2a9207cce9708ba0f0c18c80f9130218e419f41258b262a92085c8d512fe25dc4988983130a128c90040f981f225fc4bc8975126210c41b08f232002482207cc93f13d2278c4ec84310306400430189e6812f0f3403383a915720fcc08580f9011607ac04b80f9011e042c1f983cd04f2155c74d9195024a102c0a0412587e6049408580f901ca0c641e685b90772))) (q (q (ReplayFast.packedGroup 6 0xe2c7cc90050cda122c6eb874d051e0bfc2b341a38f56004405087f71e42051c3f782a10b3a068c35987771d8a3fec2da852d068d068e3f787f7041e03641508671021a043c017865d09f61954276838b1e42446c04d8349091607b40d184cf21ba1cea1a4c0d9054216741a4876f1bae3b1414790591cea145a1a4c2a10b3a3fec2da92b31cea410a1a3d0591cfe39ca050c7ab028e083c00887ef0142149406c82a10b3a16cc3bb8671021e00bc3b78dd70e2200941ae8f0f1e361fbc37a87f6814302843f784c901b20a845628073045208ac41f40a18fde0a842ce80d90fee0d1c79c87ef054203642ce820f068e1acc1478ec50afe16042768229045602843898673021e043403980570692099c3d140a18fde0a8406c859d068e1acc1478ec50afe1604276838b043e3c8488d83a50142017c1cb83491f32447433684c30c121d3435385db0bb2159a1cbc7ef0d663b1479080a1074a0a8406c859d051e15342bf858109da0e2c10f8ac50986182482c86a70ea21c042e98e6a86931b4c012835d0fde0e2c10f802f0512413c2fe86650ea2061c13743478afe083c32e86710e224094087810d005e3c8404d86fe828f200c0a384e30fad0cbe25085d5065246b214ec1830fde037c279802506ba08bc11588bf0f620e5c37086d9204e375c81d8155051e0bfc18b87ac84a3411c2b24189845e08a40a4814b97aa2efc16b8b9a828f051c40186351025051e302819f004a0e0c321880280231eac0c4801115aa051c40187d7029600941ae87ef098a1fd414e8f24828f2b5440180110f5606243eb814702971fcc46b87fe828f083c27687ef01b200941ae838b030a13143f987f70f4a0dd42cf88131a163c3c2fd91371fde1cfc56382f70ae21d342e785cb15420f740a581470aa2136a0c4c01115aa06243f087ab0fde0e2c11782290456036414e87d70fee200c3fa8201030613cc453880d0f7e469c12889b483132b544018011004a0d041bd87e10fae009c114822b0032229c40681530f7e05242518bcc8023009400883791026004456b880915aa1eac401802506f20dcc0cf822f045208ac0c4882d068e20bc905882106920cbc2eb8833114e1f9a1a3c0210a3e12141e58726865f1fbc2cf820f09da0e2c3a687970ea21cfc33686b50e22445476a8f991c7e00bc37a41898fee17f427687ef071608bc114822b0b3e06243a8832f0ff6482c4ec88a70fc10cbe29385190a46147c2ea85df10220cbc3f841898fde167c2fe820f09da03641c5865d0ce21c4488a8ed51f3238fc7bf8f53005e01640c4834709121e5c35a86f4868f145c1e085511e91062604d90dd0df9004656b8ad50f561fd440187f70fde00941ae8f4b201a1b84338873d005e1b646eb87111e4a458c2cf8f7f1ea63df4788809b002212ac37a401180b20e94012835d201a1b8c36c820f09da1fbc06c838b043e1e5c24485170dfa1bdc008870320b2062432b8a5b068e05bc3e1470788a60f5a37acf7f1ea63df478890590e0e1c0433186f520ce127c28b4ad78fde2b5c3d5829d0fe92b5e320880895ab18fc40445038fde0a14281483f84ce1f823dac83f0f692b4e239814f08f9137626e80cb07da1032037c06f225d2b4622a8abc8727173419386151eca0e4a567cab903a92b3655f81d484ff02cc2bd827e959731ec16c8c4e81df03bc0154ac988d6400426b9248958f061410284b0958b10dc1078f0a90f310d443c45698bf6130c3a6873f09f1159e8cb871a8a0315a428085668f6f00c484c43e789ce064c3db83e701a610320a0c327213e40f200dc01b0281049600d81248973006c25c4009803600220cbc01b032d2b0e00d929c9583006c9544abf80363e42067c01b019d2af600d92529577006c814464f8036193a55cc01b1f592ace00d8e56955b006c72c402b803600aa294c01b0a51062e1b3818a9557452c05a4a798036022c53c811e916f00ec05e83b68f9322dc61a47678a4e1464291851f0f910ebe1d7876721e12a86117822904560bb46104a958fde0a14117851f17dd2a061048f188f1f12ec3c7476b845e08ac18b472186de1c82232c59d0ed50eae07383aa88130d7420442118422119215dc527057529de29d90628e3314fc38c45c38422170a53ac20d2541299e0018abe94a7000c56a4a2580062b5a50ac00315a5276e00d82850fde3bca4ccc2051ddd263e1078a2492c7131c90e40c586520312427c31f235d1ede26a898e8aeb0c6442744df865628521b0c31f20d10d7e1b891d486a707fc533434386be258a157cfbd23a50a2e18286dc804b0d4c31982af0516034414582af04260d4c01284df1f1500961a182af0516009429191b107e90d0e157828b06a613ac2ba42af86a618dc15742fb8fde0bec14e82a110750bee3db87ee855f0d8452989990fde0e2c117822b045a1eac40487f501b21674150820d072e33ac6548aab0db20d0c32b82fb055d26d63fd874b241624743f8482581ce10a21b0c3530c6e20943fa42af8fe2482c3fd815d0f7d0a2e1a9863506c208bc11683550fde08ac4ed87f30fae200c0c18205136a294c654828b055e1fc452d87f5136e1f824dac22f045a0d544da4a5b89da1fbc1c5822f04564034370926703d9276e3f783530c6e1fd414f863310110d861a98637045e08b41aa82290fea0d8467a8c2d004e) (ReplayFast.packedGroup 6 0x1e8e2989150823f086408f4797860e41823b7c2e518f51da6099802a8ecf182c3088d448e371c6c3e4476185c20b946254197832e12ea39dc61f0d891cde17082e519291c6e17687368e270324015470385da37fa380c2e705d22f5237fc39505da0b546d046fd85ce2f020ccc1990def065401546f59cd21402369c02f1d450d568a383548d37469c34d80808da3084c53e46b58da22b2c5d046a784ee0a5a339c34b0f3519a6218885e8cc304fc2e290a48c9b14bc72e45ff80c60214030879286a30d440fd45cf862e058c23b45b3808a3a3a2cfc44708521d5c90f456f815e07ea2b3c1fb157e3a3a292c16b23922a4c0158abb033207ea291c3cd0931140e1098abc89b713dc78b82c4897f0dbc79144af886e267a256c6911cd241ea17bc18505ed12ae87d85130479122e47b923d13a512268cd871a88c7073c1c143f7a3fa0fdc3db444d90be217424e8862887f004c7ed43dda4e629421d7c04521d90e5e2f68eba872301140a94363a19e0fd21a4c53121290d162618934866f3aa423d42ffa0da451217ec0550cf10bee39c84ce853b057442a426f86c645ea128c58f0b2614a2120c0431f55068e0998226833b179c16281098dda1ba43b68e690f1500460ce90bd06ae09fc0ee843e8007068c0018011045e08ac3208503252e04220d1c6390021000e00886390006004446986410671000e4cb8003002200941ae822f045208ac90581a3089a16e413386330c7e15f40398d9f14721d9c0aa81f908560ee4120883d1eae1f42120c241106e29c43e24241804a0d747ab83010fa5068e320801083130bb45eb417b8cca413a013ce6921520bd41284021830a20c2008c7ab00420624008882b004e26dc3f6402780420044115822f031220ac905884b0fa20574103826f004a0d7441e832507221b7433d8349150205ec3b3801982861384241401184de0084117822b05f60a74008920b067100461378003004a08bc0138229045a006419b82fd00220d146258c3505b22e6c0a981cb048203fc0d142fd866e09bc17d829d06320084001802506ba01cc17e883b06f2212217ec7ef01b208bc1cb82ff1e5e112c41b876710720bf468d43978a4e009c21b83af072e20e21d7c02506ba0de44238527004e0e5e2228477097d0de6250921a866f09bc17d829d06320cdc3f780d9000600941ae838b045208ac3e787c50f8e1674106839109e2175436c874d04ce01cc7978379088a1f2c2fd86350fa50a7614e832706521f1219bc2fb04de008419f87bb06520a7217dc18904de1fc43df8329053a0cb43f0426f84de1fba0c4c7ef04de008417a82fb0006068c19b818886f31f3c21b87cc83130bec013801902a606243ee84370c861f6a0c4c1890f7d0cde012837906e6276217fc22f045234646b382d718810bee17a802105f6243419c829c848308bc11481ef967a2d5c16b8b6882ff355416b8d1482130cdc488829c8043008417f82fb03dd0086114822b0042006400182ff05f60e5c048826506322974039802506ba10bc1d78109105220ec0ad8a811f3a18ec945410985fe10dc084863b1071042621b87ef0b3a0bfc17d801900420e5c1d78207045208ac04882650632297403980d9004a0d7482b91290dba1b8433d8671021217843f7822f045218ec413815b048205ec0a1803717c23aec0bf43af8f9e10dc31d87cc872f1784114822b00220d2413387ba86930094117802704521464291822d00320d146258c2b186a0b642df8b9b02a6073c62283af18921e8461d82c50dda1db42e886050b310d161a28347a13a35521a2c07705ae0bb429e8ce7177e054c0e5819f16ae412c1104011845e08a400842ff93221f8214ec22f04520a2669b8c3705ae3442137c2a1101107be00181a38452110c0a3cc41213a352a050c20f0219004657d8ff9160d000e3d58003002210bc013801901422104219884d1ec6138493b40a18fee00443d5863f0a4e1464291851f0866201a001c011085e1ed400187b3014218d43dc40a18fde16742d0864305f6190c117822d1ec63f643d381ef053a0d6c3d740038fde167400182a1086a02843218834814300941ae90570db218d442280a10c76210a050c22f045608b47ec81ef03e20c5c1ad8823242220b2008c7ef0022051c05087ab0346087e10780d9054213b42ce87130e121ad4339876f1d8a0a3c087810d1ff616d402b802f0ae614b42c587610ed239dc73086610cd24134854807d209e060c48e41a3802202843d587f7028e083c3f782a109da1674790911b0346087c4718f1b095612b41a2421f8fde0d241ed83dd074a0364150821f04de3b04562911d222e1cfc01780590a5a152c398858b0c9a1d842ff818708c612ba137c7ef0692083c15084c5095612b41378f99068e19bc3a284fc84df0e9410787ef01b20a84276859d004a0d741c582ff116613f4452852d0e7e00bc02c8dd70d9a1d34144826f051d0bfe1dc84ed0fde16741c5822f04560e5c2da8e830eee1dbc24490271bae055417f828e872f14b42a58e8d0ec21da43b18e7d0cd239a48278565000212741e0434987ba083c06c82a10b3a3b142b786b31bae1974338876f14de043c7fd85b5005e14b483c434587721fbc150859d071608bc11586ad0b663e1c3bb8489204e055417fc2ff062e0d121a3c20f0fde036415084ed0b3a)) (q (ReplayFast.packedGroup 6 0x2132415c82b1871125e61f8d1705ae3582183c3cf00ca08ac13b862324a2264c8168557011603943ab90f9092e0494410822b00ca022c4c9902d01ca049431e85f70c620c1c1c1883d0679208609a839084ef20ec13b47eda13a383a13bca51081e188c13b927f079e208408f80e11d86019c928808b0fda10f2430c31710b704cc83a47ed843203d4292833b202212bc24a87ec8a4b1494117920a90430cfc21e91e71222349c6538d33092a0fcc8bb427784ee0f3a36ac149017909de032822b0c46264c816855701163b0c3ab90a1067e1b5441089670056213413b879a8c47132c41d86228cd32184334885a8997011c26546238c4625ac1e7496f84f2139c1c8496b828e007c0b083c312c745a493f495d8292258a48dc01f02c11c6e24a88b482971c6c0a541eb8a3607ac7a248e39722069460a487992ba0de243bce61049110b67de8ed708590fce02083f290df2b0c8c9484ba4562a6241acd3516b234bc6938d331a5200ec29b83b70a961b9c73e83c108a2121421e48319a6a34b4416c5a91a65132e2658090904b175c0ad8d86877f3afc1df465182ca27da1bcc9eb141623dc1bc89f881f340e407c459f8a2a16622bacef104fe209420684c112ee25fc4bc88e3130112be4258dc0892b15d48b88d330bce34da246c96b10de10cc4b7416190ee058443b8879095d00de5ae803717890fce01d8b3c867b20b46894279802e3b82120c8bd1415007e229801e8217152c24a401f819a22fc00185b90b2a09e412083fd067a404431c863f0532007c32081f703e607e4048891b002e2444567810a867b18e43208279052a0cf42d09293067e20d2120c2790b72163c06688bf00e60904808859f0c7218fc14c864103f2246c4c188d510e225fc4bc865112e5090631c8240867b0334320906a84830fcc2d080cd04f20a54320906b067a09021f9c641081a138413c8295019a41ac2dc90c30b1e164c2d0883107e610f213cc5b9019a3ba413c848c8bff00742ff429d893e0a721bcc32b06f10f9e22383e6803740e400d49918396461210fc437043d263626c8ad2897340e425c479d840a1e72353c0e90d4d094649a8250929b10d47904935819a000a490c34b0a2a144c91b828092330234043808f000600aa487c52d1241106621a841888e300d4238474789de1d1a342c3890d09061e112818691c7166c4cd43f387e63fc246bcbc1186e0bb469b448d881a18e4320863f0b721654273848c906335ac6218d4d106232c2120c9111069071e8c689828377071c0dd824091a70b9c1748bf48dfb349437e8c36917f0054736436f86de27b245cd22713ed229e5e28c3b05aa3452452cd5518760bb45e248639ada35346778eab16c510ee21d903690bf103c1fa84d508291a0e0ff868290bb0ba41698c5690ab0c4c9228ab2909b00ac55d8aaa909710f4914849710930f248e1483b812e0f3a1bfc33306fd1d765238a13148a077c50c445b8b9a17ba1a1c3430eb9115e830826686032ab424b411da3124572066c45b08ae16e40668301011e047413543018b7215f44c28639130619044bb88d5041220ec180484784ca3e841344845a44a3bd238dc1430e350336066845707ad20f641e913313dd033631c808f01990c061b68300819b190419f40c7818e033401546d187061b441be484387063492420c20307310dbe4a5836f141d20fe4e6817c907b0db41b5894c9077128c31f897e907314dc94a85868427084c568483783ea02d455940bd807602f42c4413b956600ac0fd813b062d037e06f8f488ac30b048a444958a621584162416582ca12523f3c7e70a5120d65ac8d331a4e2a74653483386b60e020bfc17f187520c60208a9a905f0f2401545838a6e182c2c1435182d60d44753482d9a8a0b645e1482b97860bb46a248118a6214b46a94737807e2e6a21dc43b0e6e0b8c6094775a19a10321a7c0431cda1dd2057c0af069d1dd63ba881089370d2c18b449588de125223ad13d08ea126a414c1dd08fd209e482927b1489208e241847b026a491a410ca8f1d4d204e495814912dd2046021919904811bde10c8111019e032406886f703f51a0e0a48682901b0fa4214427d8416263213dc27b04fa00542898e5e900f139420a4803972617a45ca47ff8f36120237bc6f707011fee08c811303f5007e00e801e8fef31b462682d9173d095e11a82370026095a249c1dd09251fbe3f78a64803f004c00f47f58bae0c7c46747f3808e483472f46ff9b320b546044395872a1bfc9168c988fe3148414047ef9232127c53047e7878e15623eec40309051f6e10588588faf0a143f78ac080ff03f403f47d3966e26c23e8cb710bce2dca226c8b908991f3e20284828d9329fc14a458d8b1a1b223e5c7cb0f9e381c2f58dfc8f9f17a42f68dfe8f9b3a441cf47cb9b5e36b42f38daa83a7456c0e947c9814a03523e3d0c103b51f162a090e084af144412b47c38c6216623dfc25b1d911eee12e8a508f731504745808f023b414c08e47b584ae2afc55981fa803f007c56147b38c1e133a006c17523fa243c378800d0cc61eda036c0a700da3f1a21dc73717490ec627b843b25560ec2327c057231501b60538793037e01b432747b19b5e0bb45f247afa33a179c37a86e88213179c084919c8f5b01042a587a68f57121428b47a78a6242da3d2c53120fd) (ReplayFast.packedGroup 6 0x45408b80370676010c764918114f244e409c8137060235ec2b68edf00e60d741bc873b1ba1049601b833b00123b2400f8111022a0344067c5b300b5007e01b833b003e22fc004834f1da6400a00fc009008602440308065003e4a4c01b833b0012010c0488ec9069e17fc37e40c78ae616a441c405187be2e6a01bc009008601440678037010a04940048037022204540428117019a025c0218073252646042b680f91e5a29e489c82530f6a0d440b181fb03fa06546e88878806f031c01b40cf80a2002402181eb010a033c092c63707e2491437b40cf952a002408b92931d9230dc0888115008604942d98bc1019e0b9c69240cf8012044408a8117008604941bd80c9019e3e3401541eb80a20024764804301220d3c1f585ff25261bf2028c7e100a2002419f80c7022e044408a8085019a010c09285b30c6e07ac46a893105f22602063c009008622fc13c864110dd014619f800907d6021408a811100a23a1c2d981cb004a031a028c0091d920144004833f07d6044408a80851d920ec409b814a83d7044408a80cd00861b1406480cf005604ec0fd81eb1e8a06541408f2c87d700240218003117e02448018ab300c217fc10a81bb14fa1ffc8d443b18012010c3894137826e3a4a1cac491079d022e0688008806f0024021809100ca018400fc29920d5002600484550116011401b801f117e09e4437435186a22962045c00908aa0ec40048279006e025c039808b14a2190c1f5843d10960e521f5c643085e3fc494843e99bb2319485f8db6877f14cc7bb43b18c7a022e0458036875b16ac70c4037801200dc22a88be80a308bc0a54037801211540018279006e01440228ee90722024410a806300c22ae453e81b5036e3b4c31e833b062e0c563cd847a85f740fc2a68cac80a3014423f81dd0ec109de5e08d3705b234420d0c2e70341016e28d88d680a300241e68ff104f2212c54c85151e56052a01bc009079a09e4217827700b600dc0228ee9012225bc02883350bed0146030806300a20bd418a91a9063218c420983d909320e4431d819f008a000c039847b158615642e284770f3612a41f58a7d0a5207042958f8504da0eb417d928907620b146a68d4f1aa618443f789a1113d0ec637386ed1cc21ce41df8249076215546ad43bf996e32cc30884ce8763153412443ad9a8634e46a08b5b1a7632a41d683b30a964a2443b86e685f70bec6a88d5b196a0efc16242fb87620b146a38d4f1aa61dfc30882fb0df10ec637386ed1cfa1ce43bf8d5f0f6635621d6cd451a7235045ad8d3b08ce29da01bc27700b600dc2fb42838fd633a201bc009079a09e419a8ff1006e3cac28a8a98806f0024228827700b60cd41e68ff10bc245a401b83ac83430b54689405d90d2257202dc009079a10bc039833f25262aa45538d2716b234a469a8835076600ec005805100b6017437880910cd601145e080c3017e08040d0868884ef00241e690c308a209dc2f08283008a0244031849922d22d8c6a6803b075b35ac6a68d570f3e0eb2141c7dd001109de004845108060fe486183cd067e4a4c6978d2b1a4e2d64694858901361b9c3788e7d0cd609dc7748ca70f5610f213bcd2707e62d646988bc1034e030a0d5cc39213a34e208fc7ed191d022e00f9164801320ec52881471076022c004864304ee0f3c1e18423023e132c4b1408b8012190c1414009907600242fb83b1011606ac0738f33089e002400f92931a5e34d44168a54876320ec13b90c3011606ac20b80f5001217dc9498d2f1a4e0fcc1fe83b11a6106ae41d81ab001217da0d5c08b01ea002413b92931a5e349c5ac803b035634d475e86f10cd6349c5ac803b01ea02fc832809319d215ec42f41ab96b200ec8618c370a7e425c37886ed0cd61ce40d5906519d106ae86683fd095234c427b84db099a18140cf81ab1085058684e88a681170fa400f81610116132c0048073079e019c1e18091008a12bc31d92931a6630dc69a8bc10b520b9c1bc44af8bee4a4c21e8d2e87d309dc1fe83cf00ce42d404841618996002400f83cf00ce025c048804502c218ec94988d68117025c80c88728013002431e80090116190c00f92512296086489289a68117022c04b801f07d240648c943e98012190c48d4283803e269a045c33b0012022c1e7864304ee0f0c211843d023e353426591e28117190c00f81611d86086408f80e1079e022c042925101ea09dc81685252142144428f83171e5600ac15b8283095d002641d86d10b8e0cd4928876b0116021413b83e90056216c3b08a5100111d86528814a8da30cd419f85c724a21dac045808504ee18c43b0802b157602cc0928f2d07221b441e78ef510960c5a368d1c90da2428a3b0c3350b8e494442b83cf1dea21822e3c33f003e171c2658f9d079e09e40338091008a212c0a545c78c76058201bc037007e00ec5984009866a49443b5808b079e019c13b800907fa150c2e38317243243b22e3c067066a155c74d902d01ca0a5c0928ee31042171a004d14b0c4646c409280e100121e3a311c82108f515d670a909d1929146e3b08b9b05c62f521efc2eb18950eae16982e918a50c1e842892284ef09dc1ef862284ef20ec1e7840f081a188c1d5840d0c4609dc0338307003e022c2ba90a10a22146c30e85988aeb15f492885f70c7a0cd43b58a930aea))))) (q (q (q (ReplayFast.packedGroup 6 0x159a35ec8bb11f515e6203845104a6000c0dd83390d7a47d41258295053215e472687ab13ee3fc455285970c891eae014850b075e1c9235ec25308a206ec93f833913ee3fc41e682671042392441641bb827247d409d8d7b13ee21840dd461d8a3e233416788bb0f5622bc4a286bd140d0f1613083d684a7100c12983ab9f420f5a129c40311ca190c1fe861d13ee1394092864304a60cb4021808907560f140834253910a041c129461d827600a4285832d01121874092490193de45ac50648e589c2139432248df820e047a46ec1b721da35ea46bc3d30aae099a442d035073d041e083851b910a222c21a89f0868b0d1427c448d938e22441508a0c8863123428d8437091a10c428d46c985321b240fb835691a703ac1e5401b8d8a049400d48bf86e226121b2c36512e9167e49889830b3e261245dca0f13ae48f450448af928a0dc44a348a592320f4a451c70b21d122860a8814f0055167e2e6859e90f324ec150894887630ec41894877927e251c4a4821110c90676297819c90e7097c1eb486f852a47d2436c88b140a0a8c4f4434584160d12274c4e9090521ae1698c3490c3092c8f3476f8bd2193216dcc6d213a36fa0dbc1b705b621843b78ba090c30b7c16e8baa836f06dc224c8d318da0bac5cf425384a6112416f82e318e1217e1e783d700ce3b9a2f5ca1f0bd6290a129c44904a6318a2f5c5eb0bda38ca3cac0d90d091c0e3ca870285b70b8416d82e318051e563ca8bd505ba35123cac2df05ca2f0a381cd251a6e0bac5e040298e0600a49188ba68c5318a43ca485d8d8e468a05ac18f01691c0e5fe870318e521463ab902d0849123e25085d502ba443c247484d85da3102138c271024602645af484b9cca2d92421cc4705ae347a41bc017214a14748554719838206d475c45b38b661c64645852f190d20d62a683488ec31d8461e482d868e1e840bf850b0a3e06ac307819c904f2fdc1768dee901b1ec448c40eb805603ac406444d893a11341508a549043354484e8c468fdf301c16a8d96811f023c00447ed914a02240bf47e188f61ec423b47d1914622ba3d9cb550f651ed67578b0c8f672d4433e8b8a80df06fc037449d904e1ecc24e89088f67209c93d927c81e74274452406b80d603ca3d8d27909050a4e4ed82928d131a240d584cb01fa427457f4457865a115a3d5cc5918ee0b4c650449d893a128c480479f9d420a623cccb0d213a2bea3c9c48308f604d476545cf8a3a3aa42e7478f806a00fc5774471801611c23bfc2d31895068616881a118691dae84e817e8ec342746a34347868e312a3a8c25b1d351cee6a08b0b1a7207f46544739867e1c9612582668d3f1a7c82746598cb242a2389c64904b11bf6133833e8df3276c14b46f7988a42746a746d18772446a35ecc730bce31ea1a1c95b12be0d0a334c669123e10d449546b58b3a1d42077c8e511ba130c46f40eb81d603ba167c2cf213a17fa218c43110d50eae1d58a848b3f0dc42cf42e785ce0ba46054689967e42745bc46139c1219f46694611955e333a2ffcc6f1b0a0b5c6f745c795660c5a2d9c7190a7a14cc711459f98f642746f7457b8e4a47ea2b7cc99213a386a28fc51f13290b3e16782e90adb42746cd45598e32418a292c5e7168d010e23f81dd00850eae1d58a868a3f217464e82cf1b45142e28f852505a6142a292cda1059e326228fcdff1b120b5c639451b891a21b421a896889ef37a484e8c7289b7288c19488fc863f0c7c18e832913a9133e2f585ed172d133613481b889972c9c07e8b78895f02ac2b744a99d3e2dc2233c8c7064224f221ec43d10a5113e30984f8887b41c4441442392fe224c4bb4421928e21942198940881335146a1860b1a7d0c7e474831f11f10fc6925897e87d7214c447888b1f1e21fa1efc03b21710ec60fc883686f3145472f406f829e06cc037802a86a30edc49787a6868b083c1028850860713241a2422d884203ca0f5cecd06060d420dcd1bb045906560f58d7c827706e409d41399c8e04e40ca8d4486a334bc45d8bcc869f15347b8434d88fe120c26a8ea8866b1e64253430382f205dc57842f989aa3f52154c20907310a063e88b7684f3172c346425385d236a2116c8d50bee4684116822b914208aa116c5f7038d08ae041823718c907f62a686bc83eb446c06d8f1283d7374c16b8c628393110c7ce41c38b3a3c6a0dec2cd186906ee0ee847a83730aa463982df193106de3d88c5c832b0b8c61c413b98ca36ac1748ddc826f04dc16141399c8e3492002d02b03ba0012092c5210b3d045e52f8f2e822b01140e181b71f5503e69378c82819f0b5c6cc40c997322db45a440918122321204bc2d71b21024670f82d71b290216184834d03f5018e03182e9059e366a031cc8b05a63142021c4090d6900de0e481bd03f5007e334843714e5002600f863d001217dc00f400980c600240888115010a00dc021833501a2032409d822d045e00943b5837b03ea0d6a045c1c5037207ea031c009008602440308063117e400c3c981bb090500de004804300ca024408b83cf0222045408b80650086264c816803702c629e201bd02d045649b40fd802b032a04f4181401f8012007c08b803701f2022c04b81110856190c066807323dd022e19d80091d92044408a808b019d03e600f80cd024a03e494980090222) (q (ReplayFast.packedGroup 6 0xafe02480451df10af615e82bf00461fc2139c57304e511f64be8931134e0bdc4bf4465853e1de4232430382a211f2002c3730009072618189371366268c23581c886070c0c26484c5135211ac4d64303926624e423583028b3f0f644a6457584be00222b7cb2b161d159e148806c8927124c66a8e268ac32c440ba8bd08ab33d4c4ce8f7c82333fc43f041138092034408981191d1d1556747852f82260f5a0d4c52f0352238a297cbfd16f6069c6fd43638ae20d8a1b0c94711ea281c1b089d08a4b27a48f68a0487ff11dc1ff4517904e31ba285d23b13d50de61bc893e896f10141e244b58c1e1d9c6bc44979ae218346b944938a96155466e446f8a6a14b46bb444d8a9a091a1f9c7151a790fb677585f286f348fc4a44017857a0afc00b837886cb0d9449843e385b2381a1e5c7290796388c29a8e20879714b42978e24875b0eb470b43638a6a422209ec4d507da104a058c13d016212d41b143438a5e0d0a1e3cb1916060b5c5974355a0563b5c25b43438bce1742129ca0304a50bee33d87231e863e548fd42518b861f6a04bc5c3012e081c45441ef930a13244bf41c9898e13244d5411f88a600a42dc40978b861f6c489409192fa25fc2618984805300a404b877f027609440e48631024a0ccc19885e104c202443d08485011a021c12f800310ae46cc01582c10b3e0e0c2b080cb09ce433420683cd0fda0b1437386e91cfa39a41a182fb1da1025e3bf813b04a203bc048802904be025c1e787050786041c6b28caf1ac6359c2a685e70c39025e3bf813b04c2024412880ef06ba1e840148485011a021c12f857d000610bc1e6840302ca0cdc241802b22de0e44049819f07f220240bf81ef092e0b141f988b70dce39f41a180971abe145c65c4097858a1ba473486ed0e5e1b9c73f8843066a129410383e281230944014877f0276023412f8091066647d442b84b881231dfc09d825101de097c0148261011a0d5404883cf0e0a0f0c0838097023d02463bf813b0052097c046825101de0d5490583390c8602421aac85b09720e6c8fa40978aea2f748b78355012e31fa1aad09d184e32445a1854d0bce43cc2ac40918efe04ec12880ef00e6097c13085b30052121404680870632000c21783cd08063fc40b28337090611ec19c802b09720e448b7846b0126067c31b8373091a3d9c1aa83c701221e9c2b382a10b9a184a1e3d09d058a1bc4374866b1cd23dbc3d98b47167614942a68ed086ab281450588f713a622f48ff43439ab6145c65a42518052114c1e783c70c8218e41284301804611bc18042518672489412843379fe2124a014c0290c6200a43198712805316dc3bf813b04c20234043825f000600a419983cf0c721b141e58fe723ea03ac01187b110b64044273914906aa0d0c47040298b6e00a431f870501dd00a63bf813b04be16dc1e7808700521b141e58fe704c21a24226848d023e15bc2e6901280531dfc09d80870b6e0f3c320808d04be000c19c80290706139c241847b0f62228407584dd0b9d00a63bf813b0b6e0984046808713ee142c014822f075e137427383368b6f16dc31887068b6f16dc38387138c3e03ba383c7e708a6100c1fc86c50fa504ee09d83d68e0b18d43218f63070517fe38291f48a3f159c447406380c617fa1f1c565033a141478783e28277147c31887070a3e1dfc30f813a8d1327dc93f45679f9a282a28fc4510e0e101c1fc840310c220b436281250efe000c45183310906099c04487130fa611ec32483d52366124428f83830382159a28fc51f0f4e1a2441e8e4f13c1228e22888610e0e19121d4c3a9140d2186383877f06660e6c07748438bce210a2b3c1511582159a416d0c1090514962928b4a8fb7083c3ed4823979e347416c8d72901335bc68d82d718851f9e22981248eff1eac3bf863108a6114420183f90d8a049479f877f08f61f4c235863d22ca25fc37b8985098625f23e9c7b109061f8479e8391087e39523e3c1b502a51eae00483d68eff00243bf47a79112222c26188908eff1dfc1eb45cf8b9e0f2a3bfc33f0736114c0774769a242232a311c4d51fbd18766a583491ac9167e1678c350efe06aa2bccc67213a36e213ec32904f90f9e49a83e68ad30dcc7bd422f845e1da228dc003019a20221ddc3a7077511d628a847489df13bc2b443938942343a11dc36d0725071e18c87d2831f00d43d340ef82760024880818f0c6e04ec00490d1090608ec077859e831f04ec29140ef82760024271851b0a46085431b83d7080639342e0818f052e464c37b927f038e03ba291c009067e06e228dc23b21a2076a0c7cf7b03b2063c8744253941227f4263894683774394134413b84a604ec0dd879288db11b43f341bb8276094c82987c6827706ec1298823037604ec12980030196034c24187b100de22920ddc13b0376094c1eb82938c46120a0ddc253027639340ed81bb042a0764743818f0a4506ee129813b1ec206ec09d887304a6076c7268f61081a1ec40a882930166148a149c579052627dc12091f51e66146c0a34579a4fe237c7f391f48a4724641eb413b8af2094c0018451080e120c3d8847b027627dc8d9882d065a07742918451085e0cb431b861c8a4720b472881510f56126437c852308ad20b6769839104d504ee09d832d03ba142a3d5c2151c9a39440a888a3003a) (ReplayFast.packedGroup 6 0xadc7558b311d9211fc54c804b090a12441e484a5094e49cc01584f507ae07ac051926d0ff60cb4045821c877b2f342f38bc51736150c84b86e91cd2248c5d684610f762e6c17185751781031e2a08bd1018e2f4a128c52108e908ce29b8232812f025c27a825087770ef41dd405d86e201721a8c52d06a10ec692283b088af115c13544758a4e11d20d0c35d03410aae1c485d70c5d08060ff820104062162153c7390671090e1768e228277306c605813b15f2090c85f8baa827704ec60e82a717a904ee605813b213a2eaa09dd0530556090c77c813a8557306c1218af917aa302c1558b3901fa12d629884b48557302c1218af9183614c45ea8bf5228a1bc437486bb1cd2101c60985af020a0aac280832b237905e62f681791db50a9e1538c1a896b11c483742a7831e302a121ca5117aa09745da8243177a0a5414382a70fe6270a153cc1b0b5e16ac60987dd1839090e60d825d176a15341308bf517aa1fcc7d08c1d0a5a16ac8a788f70eaa1d7c3ac8e610d763ad41198c0d04fe0a141218321054d125e164800680b3016432590428813076c07343119dea0c42187c409096a125a0b3c167061d136e065802a897b0984769406f809201bc1ea44ad895a442c76544ad819606fc0e581b3039a000c0248f8300de2ae41ea40278dce1ba4730802688fb07343124469a28a354a0c7c035031d0ad673c90a88237180415a8fbe81cb039408d446781364142098c1310f8d118600e83d688b349ac558444b87120e144e5430780720c1a1abc28504fd01fe29984ad23ad001e003856d18b5001e6cd807f16de414c7648da70e5236941ab8b1b04ba348c65f85ab0a9a2a6c2b187550eb239dc7308eb5000e292c119828508950d5e6cd807f16de414c6d384671b4901fe6cd803b06ae360c6d28461163611648a28be30de205cc331807f1a4511866d28d9b007629447d0825d1a46369c65f85ab153511666cd90c108c2369a1abc46908b23cfc1ab813a88d3366c6d38da5238a2c6c233c03508c3348c0c7c5ab0a5a063c282908a88b3023c014444b9b3a09fc67c40c381321aa43338eb5209a030c1b4909086af09848e043018c6e18cc8b2405190561c0402842e789b60c9c192890885b73c9c762429b88861052149d1a70946490a141c10d0142025a0d4d229060220ba0cbc2e70a2d057e69a8b590506349a08cc11d0f5103a61328008816b413c7c0909080cb16c40404061888e3e7200ec4550052100c00e85410526048200ec455005215040908403001211442cb859307f2101c00e83cd101a14442a0808700c217dc01180e9016901862fb91f504ca09647f88688803b17dc2c985410a3210bc3218637080e100c1fc801d079a021c0468abf097a145408c831f0d7a15e416d85cd24aa281a00ec569003a17dc8c98495130500762418ee7003a018403290e9053502d648c80ef239602d2097c5150a223e4a090c26b0371047e0ed81a901cd0446066811e81cf039c463410f847e3f9a073c93101ce252c097833102223f0c087411181ce252c0978197128e04444a4815f10ca10dc090849f0c7a250c49f8fc1054620f45018f24825f065c4a381111292057c432843702420d5c49f82a308ce1a94097889286af039c31e894a821f065c4a3820b022225240af8865086e13f43a287730cde1cfc6eb874b01ce1f643ea893b10f2167408788b281cf065c4a381111292057c43284371262469c3a586e308c224fc07383571f1e24f21abc197128e24c4088894902be219421b91a70e961b8c230893f0e8a19bc39f8dd70946082c17a8fd3127621e41ab859d1d8a1d4c06c88b300ee42a434f810c825f127c2608a031f8a250a088c12f0c82065c088893f032e251c090883d22fd04864988197128e04842518631129504860908637127d108619985f682430484318894b064a065c4a3820b118a224c3a18421109e24f2210c38d0c6621dc3f2837882432cb409043658e861b1c7f24357927621e4781412190ca065c0908946862f00240dc4197862e250c0ae8643127e0d941ab84a10c7e065c00cc01911550d96321893f06560d5a18bc31706af18ec4a54317862e18fc4a4433b88963e7218bc3170c8624fc19582a90412114439984e11f3a21942088940862f18fc3218197929224fc1bc82a310ca1164498410f821e3fea0afcb2d1261053e04791c0821f14b421b820b09da0e2c06c87531d8a028408780570a9a15cc01780990aca1d547308647030e3ffc0af8686824310dc4a48111918e03342108865128e10bc09081110c820f3c49f83b90786250c24f8f010e861c8c8fd812f8c72252a090c0f508d2400c1eb411189823e945018595100d039e19688c7247a24f2071c45d1d2d03860048ef901c2002415f821903961552070c21901c2046c15f821901c2053c74740e1857e009455d813501c2038c11780e703ee048427a811102860334818835706ca065c23e41218c8625fa08dc0090241044e251820b21a9044615f82190222073c0048e8f0a5e002477c41118676044401284791d2e044c15f82191d1e039c321811a82230afc10c833b0b6607340a98e8f21da04bc0728111062e40b41ea433b8c7a0cea2d9c0090ec9046e0a18319019a046a0a7c0250225046e46a85b312f5044e00482bf0432053c55d8113023516ce4bf89a70539))) (q (q (ReplayFast.packedGroup 6 0x113c28cd1350121074e21c80d109e625fc4388437041e260c27886270c6e26148d088ce81c318dc4c240d1862e13c428c831909e623544c1897f01c2128c2788637130a002492080e701a2074a28cc39b09e113ce32184f0887310e4278c7ab08aa459422991650b7200a441d81b889db0ba443544eb9af217a46ba43119d4e0c42274c6390c82047218dc51909f9093e18d88e882cf093c0b344db83fe0ca49024447837621fa075c0cd0006111c07544a582c61b62240c88f10fe06ec445403380664a1223ec2e10aa911de053900288eb392437e446d92fe260c8d08f9712f5119e84e8c4887cf396c32a4377894a16da19fc4a508e90aae25282aa80f7129403d4313894a3e1a185c4a50d0909de2528e8284df129448e41ed894a1d3a0edc4a503d9058e252865682bf1294317414b894a1d3208cc1190e6e30ea08cc041007a2f1201cc0272259005e27580390b2a0464185803904de0f9c08c856d061618dc8fa8017029500e600b8119061615b431b862506ee18cc8fa80390f36052a01cc1190901005e08c830b007215b431b815f02c6189431883770c66005c8fa890d04ed058e30f81190a8208f40ed415f82320c2c0af816304df403c1bb901503b5058e08c815f0072414c89892350f360c4a0afc119007218941bb815f047a145402583e71d4e0c4c42a816301521204909847682bf44c43ff831282330c2c01c856d0c6e067c31991f5067e1894318826f06ee046413d811d02bd046631b856d007218c4185863323ea04621f7c22f10a90cfe2b68633007217dc38943239a5e349c0ce8d32861718cc191830b06ee13a40e584eb0ada000c2098ed715820a5a191c61f061713ac2b686250c6203ba01cc03915610c064268bc8804f153401340398c620c8c94d81b503820ddc275826f007215b400186370c6a0ce420984151dae0c042a18633045a097c38c8295114211ec8fa83cd027a0fbc236927f11721f82180c339009a3de4742851508f6437c90585c7027a431a116c22d1c86099a116d1f7061607ec056822c80730c5c2b68029007218dc318833e80734a6c274826f220a15b431b8605033e0ddc3188301252630dc69b8d3516b200e429e80b519d23b5c69584671d190f9e3cd9234864715b401442f98ada000c26d426f839611f20ddc8530946082c0dd826f0e860be431b889085f313e426082f50f3a130c0738889000a077c440426f8946082c42741bb910606ec44884a30416213c36e8743010213b446241bb8bae128c927410f90fe214c2f084f507d60be4441810f09e2039c319889104de1304261888907ce263489a8fdf123206ea137c323094645ec780826f06ba1d0c4408e4f0d8e149a17cc42f0bae214c251820b071213d431b88910c82223408385a705f213bc44444f18646128c4419201112213b6319810f89ea22348fa8107021e1632252c4f30b7a28545338a5309e213b42f384a50e562a8a2e1c19f218916f651284f389e613b4228844313e1031e06387528b6f0acc2fc8fec88e314dc2388f9a8b672c7484e8afc8b6306441b981d68af329d492e911a8ae31174811456d811e115453d429f853e022c744884083131fdc0c4813b05aa001a0c4c2d70311158e09d85e917a1157e0a485168aab0b8c09d453985a20b4c09d452f894219f2293c2ad234512fe26484be8a333c3430a4239902241ba01bcbd1006e04ea097c25b025e08e228bcbf70a4e145c600851915ea14bc5ff853917f616a42aa8b350abe09745e18101051d15562aa855fa13a2e822aac51915ea157c29745398aaa2cd428c8af50a5e14e42afc25d1d9115565ff851718022f0c2d5851915ea0f345fc854b17fa14dc1d986e91cd2157c2f3813a8a732e845e18bff0a322bd428b8c010b561eb41e68bf88a5f2f0c28b8c0117fe16ac5d885370a5e2eec8a787551cee3984525452f97fe2f0c5d8854d0a2e30042d58537229e1e8c54d87550eb22cd40008e611d6a449c75882850a5715ac87d4527811e2bd45fb85198a2e30045e1818f17fd145e5fb909d1742150428b90db15e9145e28c8bc30a2e2fec082849117ca2ffc2d7888d0c8218e4456451997ee42745d087b90a2f2fdc2488bc317ca101c59a803b0a2e2bd407e84b517fd145e1e68bff17f22ff425bc54b072d12460a78028816b00e429c80b488eb0e2c35a42b58a9a0ad2230c2a101b202821dec09b0ae23f3a100c20110d21da2182c5e7060d0a4602b87b70bce3a04326428f9e0e21ea03dd1450de2198c3738e610a9a015c85690a9069240bc3ca807a84ab179c65a40c7860a1aba045c59d051d00de5e2852b1e3a2f341de854117a6179c063808b177e16fc1a190f1059a09dc5e78037166212dc76440378c0a0ef42a08bd3179a179c5e283a10a220ecc37386e91cee39a44878bad04b6465412a828522822edc148803707360e0a045c3bd0a822f4c5e68bc50bce434c1a486ed0a96022c5e340c78a5615045e98bc30c1a174416987030a0e16f45df8bcb03ba198417a80c71759022e41482f5077a15045e98bcd0bce14ac0458bb712422f0c381860d0ea217445d68507018f0ad48e28af0811720a417a83bd0a822f4c5e685e7178a14ac0458bc30e0618343a885d1018e2eb42838bc9056a0f34578408b9bea14548da88290e5e0ef42a08bd3179a179c5e285190682) (ReplayFast.packedGroup 6 0xeea0eac4ad0a2d06f66e185e71b8906ee4258b62831f0df400b837a805314c41f4401ba182063c09291f501a2009401484e71582006c14b82990bfe01b42898ed9011235ec10b8004805343040a8802911b9063e06891f50376092c0c741bb82a212e409986c8831f16442cb90c1002e054487687c3067235ea0b7c289050e06f46254151808a47040dd8045009a03441358151054e04448fa4151808a0344026826b02a206ec024802d0bc20cc40ea863101a2099c11f826b0632039c41e8383031e42740b784cb10a5063e068826b18ee2bfc637818f005231e20b7d09d09962c9c6f5888310fe22440b783bf23c2152414541d5809a05440dd8631107a0e0c27b4043808647d20ddc0d1009a011413586410376190c00241bb8c8603441968333057e01340228013031a10bc46b9258831b147c10d8787088e0a844738169a47a26e2076c287032902ae69583e119d1029e1d283bc809f053c259400581a2010c1968333063202ac0b486bd043607e40028a0711f2013c073867f1fde0d7c4ef8a01130e27da027c0d1066603b481c821509ce029c0dd804f01a62afc1cd81d6809f40e40ea818d159a2464027825b237106ee81c801522722b32053c0ed029e40e456088a1052e029c01480b30825001610d86bd037623a44e884a304160a4c20e88cf0b56039c313831b089e0d9c26084c3139200144e741bb8d7a086c0a782850712175c0dd888b075223d40f3870d05e61b0c3c0845b235a16944fb81ed0bf6261c4fe42f391ea0ea40a7888b050a468c6f182ad047e1c2c7f3836113e2128433e911a83cf056c10385d70cf61b0436387832346378c22d82ad0a9a157438580e702920dc48ec82f300ee01d40f341bb8376083c7cb85d70712077c91e88eb11e20c0c3a1873f0f06116c2d585a50c36052c07385fb24990c0e27d90251a161304479800501cd086e502848b141507e635e814f0b9a223c50389d511f2083c0fc87430e7e19ec363821b13ee27ec90a883e84371c24366815b0712281c0a7888f041e23644fa91b301b6446c50081630772062c0c2833713be1c2c07341f9940e13f481289f7236628020b4c14f020e3f9c217887301a1025e502888d11ee274c08288248087053c0688043085e041c4398fe68087053c08f809710da0c6481c8303008605a41518f730e6a3c8c24f86e1098202ac4fc865d1202409468589ff0436039a0b4c303029e034423b84b3023e0cc424d809710da0c644f580ab120205a44f281f907720f0c1b289e301ce036c2cd84c9226d07e6068849903f20a6412f83d486cb0ee41e189e301b6166c89b84c3226a279a0b4c15b0bbe127c3678f411f3d010e181814f01a211dc259811f0662126c04b886d06320d7429389eb0156240441e89e10d4e010c4f2849f053a0d9427e404381a2010c24c8e6720020ee44f189e701b6166c80f4043866240e40fc81690532228412d80428a4f053c1b685268607053c441830306d60db407384bf802e2402181c14f1106047c436831920723dcc791849f0982221c0558901097e130c07388890437064c2358303043511de0a784770a4f02ac480449b89a221fa23bc5e10c0a1912116c42f253e041a08fd18311ed02ae2958295053202ac0fc81f303ee3f9c31b814f01a200a4293833108ee201c30184e51dae433425d8fc108e627dc25c8919045a013424d811e88ef005c23b80d08a4f18dc293452b8c6e034412585278c620ce223bd26108ee099a062c88f10a6223444580c510fd13ce04783d689a3272c15189d28813050c26081a7081110ae0f9842a896b1bd43b1449781a23502180c3010669051e0a38d668603121454c4147828e0c040a38bc91ac6352c01f83d7008e35942f38fd105b21ba468c8e69092e04bc3268cae828f051c1eb43bd805e14b41de4147828e438c6b28d671a5a352c29884971792023c2568b6100760edc3748e690ede32bc254c25d2209125e1728d2c88db19648a243e994d63ebc7e842dd8d4a23b2115c2df05ba04ea041c22b07d208ac132846d163e020c86d43e988da2c7c12e83e888db37642368ddb1a5e063c6db446d80e60f5c0398db7080e2dc425484b4838316ec460401f803e19a20dac1b5038207ea21cc0410f1d00f601f803d160104de2688fc4810b021409b428785c6125a119c733005218fc31a873309c617dc321838301dd074e5e081d316662f9c119846d15e603f425a8bf084672f9c5f9853703a62ccc01d83b70dd21bac7348eb517e216ac54141d397ce10e45f9823303a62bca119c28704662fb221cc287080e2fb2143cbe7050e2fc42d78bc0850f13cc579843917e62f04068909d173e09741438bf089e710e40e98bf2887313cc5999053087113ce5f8852708da13cc5f9452795e603fc25a44f389e62bcc0c78bc089e715f4047842f178216e48a9428797ce16a45d7854d050e1e8c5994287975e15345f385a917821a7454f8759050a0a1c75a8bb90a563ac2236cbe71f4210e684e8b9e84672fc41e68be90a962f9c5f9843916662f042d5869d0eb23ad411983fb17d510e65f8854b07661ba4734869d1781074e5e0818f17e1038610a85b081a313c431e84f3130625fc06884a311a9034627880e103a610e4068887109e625fc32a87430f06168421b820f130618142e691a108da49042fa80e72286)) (q (ReplayFast.packedGroup 6 0x4bc6b78495011e17dc0ca810b02ba22d48e286430bee0f3c1e18a5482170f346aa810b1abd06566b791c51a6e03d42d48147079a35546af854b032a2da401d8396832b023c25687ce82d7023c8e285f71c7235dc068809704ba16b44fb8ce31c6612148f383cd07d638a4150867c82bb38cc0a3812f8b56025a07ace2501ea328c09790e31bce023c2568b99007638f40ae8e35079a38ec25b8e2a82bb03d4651812f1af238f404784ad173200ec527810115360a3c12e8ce4825f03d465187bb19ca04ec71d8e25007e00241308de7005238f207ad09d1c4902060da843e802704bc0098836803305ac0408a0d003228140ae80f513f2175447b849f04161734467848f072610bc7ca416ba2fa0572040c0810c6e27aa040c019140a057447b820b01ea27e404b832b01021a6c36e842f050d0576505863d01ea27e447b8019140a127c04b89eb02ba10bc192889282bb05ac0ae81cd13d505ae0ae8019140a27ac07a89f911ee127c04b8ee502d627fc26181be82d705741eb8981131a137448c415d80322814073815d099218c4506415d93d603d44fc88f7093e025c0ca8ee4803307b400c864313d5006607a89f911ee12840ae80970656006207ac0f511ed050627380e081eb05040b5842f01ea041c1e18427130205960b288a482d705ac4c041b383d2406a0b5c141140a05ac50580970d3627ac14b8141140a05ac50581e702d6084a07ac56d01e905ae3188a0d0282281407a863d226a27ac4ff84c3064a06ca0a0c4e301eb039c07a8a0d028227ac285816b13a60c840f28a0503ae078a0f2c4c90365075e04b8f690dc21b5c34084c72046432c0d8416b81ea28340738097028227ac7b486e10dae05ac80081d683c704dc4ff41418c8605020ebce970ae227fa0a0ca0501ce03d4506841d0c7a282a07ac6370c6a281407389eb064a06cc2628ac913fd025e04b8a050c6a078c07a80e7028227e447b81e5141628343418fc113fd050606881e3040a0cb44f588f70412079450585d50942137c0a081d6840b025c502864303f203447e181e283cb025c31d8a0483c7078c04b91e483c7078c04b8a050c760ce20f1c8f713a6056c04b8a050c8627ac19080f501ce0e240f1888d010607944fc84a103db18ec50541e5840618d409b833b141a27fc4f991e1030a036c25241e3812e1ccc50240f5812e138c502409791ee025c4f5832503d9025e04b80f501ce005c50680d10a3618f4769821514160d741b9827d13ba130c0ef89ff13a646dc311898d1f4e3d7c015409781ea039c00b8a0d09ea034428d831903da27ac31e832d1416086c2e6842f0a06025a07ac0f5029e223207ac8f709ea03d4120849f13f2078c3188a0d1a161d2c371863d13d60c9492b40f581ea132450681e513d608140f641e581ea132431b8a0c81eb03d40f289eb0c6e0dc450642138652282a0f2c38f03d903d610981e501ea067c1a287411baa3ff2109c0f5033e084c50583450e8619ec26d421381a217dc18c8333036627aa102c3270c62282a0f6c4f503660e340f680e7040a00142648a0d0c62020c27a8240840b0e340fcc14f23e907b600b8a0d098627fc27a851b042647d400288f70106127c89a89f883cf13d445e808283af06fc07341b38366075c4fc849f11ed075e0eb84f50d4a078e217814f1f3a041a0ebc0d1165a075a0d9d17b036645820ebc4f5071a47d41168f23053207361b681bf802e28320d9d17b002e0a620cac29913d503b6083819501da46920c4c18903da0b8c0fc4111842a064c2e0802503ad043626a81e281cb1d4c7da828c80df1354272897d01ce25fc10284c1130a03940378f3b0e621cfc8b484f880df039c4c2806f12fe0f64086842f086e0fc44c0885102220024266410d87b201bc4bf820501a2130427d87450cde06cc086900901b225e48198970836713044bf820509f61cfc39890230e8a1dcc38483d900de03944bd87df01a202dc05d80b90366114c221898112f2446c95383db0b02079a0d9c4c112fe081427d87410ef6103c2be83710c3101be072897b12fe081406884c110e2235424f84f90e961b8c7b4897708aa01ba072c97f098203940d984f310e106ce0d980d901b625c446c8978836725fc0d98d0b1d820fc40308980836706144bf82050e7e1d2c398902308ba3a5c4b9826f11a90396260844301a2081421784fb0e7e1cc4811845d0e8a1dcc38481850bf612c43ef87e312f20f6c7d88e9708a625cc4c0838922361d1c95391170aa2176c2eb85810a1d01be4bf80cd1302235407289710716167403780e38c7a260a037c20b09460d4c277873f0baa175c398897b12e6038c8114025819601bc0e581bf0366390c012406f819601bc0d981bf1d72072c012c025114106a60d489f680df07342568267019600240e5802500dd07360e581cd036640c2175c2eb177d0bee29c833c85a30b446c682eb000d0b4616883e2838f2cdc0e3808285e700ac12684b8857f414c7834085810a0b0214cc36b01cd0a5e196821a851713b4725411f829e047a115c0b7081100861b88020843310dc230404184561122019c0410065039610c80e48513139422c428789420bea10bc4f1084501760cf805c80b30e8c02c41f9859a0b945ce41ed8276001c1658188835f13947ea417d8e861d0433d8dd502fa07940d741e788be) (ReplayFast.packedGroup 6 0x70406f4053829e12b401b81d31a4e00fc69b90531a6a34cc764825d194e026c0a3840510ea06740414037847a1454764814f00964664256805304ba00dc00b80d5221649840cd8055134a0b048f383fe80ab18dc01bcec900a6097411e851320a60afc025814f006e17dc02a808f22320a5424685cd0a3d015602980370bee3b2412e82bf0096053c43791f5121a019c7fb84b8806f014c11e9053029e12b415f89910706023c172803680a73b24829814f009612b415f80a301d6032c1c180d524c2024c2418405028e18f426a864303ee0f2c08085a900a604ec5e28af10ac62a5c3d287af11862a2c5448a8d0a8e152408184ee80a716a41728d55162a2adc67983a1225a00d40b982250dce1ba444d80551cd2014c40988d1124e4ad43c8410197a60b946bc40cb819608a40a7804b095a3b240e8826923320714721802b0202053c0258ec904d246640c788db04960adc255835a81d709a407581d1019604048fa811f04960c74268843c820318f41b9831f0ffe2152075c097016e0e0c06a80e70c8644e43c3848d099218f428f83290481028e11e85111d92053c0259199002e03549308017014624b4134913904b218dc4d2830d0c6a08740fd40c19b7a059469340a78446029a04dc5a9153501e67ee8fa2803706a400d8dad00f22ca400d8dad09223814060809a80f3438c03c8e0681372df40758dea8037006c28b82e51c0d006e00d810101363814594814f095a2df4060cd4101fa11c46f5409b8202006c594814f095a2df46a080c11bd60fe46f8809b0da619ac37882ae8203125c00d920e81d703ac060401b803606a470382cd218a363200dcdeb029e006c256825080370c640468deb029e2df40808c770a7e3504769914d0d2e1bbc1d9801b1c0904060048d41097a023418c85f70f96013a060cdeb04a20304702810120a62df2080c1051be235046f98deb01823814011814f016e00ec080809b081a02fc27286650f8a39fc67f83e1082e08cc08341059a8203047028541029e15dc20083fd16fa3804011822b0b3209f428b40c19a8201842be83f3012d01e628b807905da31da03cc10500f2145c1708c7680f3145c03c8df91bd6145c16c8d8d027e171418c803f1bfa1f2c0bb830080f3030403c8b2905ca04168e28dac818314ec6f540799bd60b946d68079020a030407e8d40820b37ac0ea8df305b236340098cc50c9e3502060ce990de219ac0a480c080f304ac6f582e51b5a3a6437386f10cc619dc01883a7029a0b440098cc50446015c3238079017207546f981051a810abe162853b1c0d06a663b909d1bd503ae2038e050a6e115470381a91d6e03aa128d09d18ed075622a8b7d095a145c29d8e990dd63ad40d4c40507f6101c7008df120e63812075d0971d32075463b40cd93ea128c477408d88a60182033c9211cbd015602a81270c8d018601185b88027096c00940238046114c1d540238b1e164c066800309221c9c18d832104d6099404680670aae14a403082bb004603ac42240618b1e164c06680030aae14a483080610aae159c89c8251055d018600e8491019a17dc119832709d2020c22980cd000606a44fb802309ba018427387750df10c9e0018491121a020c31681a886430c6c22980cd10bd0c6e24883170b1e164c06680030e4e124413285570a5200742fb831b023a020a18dc233245e27da188c03f22ed0c0e1b882f682b3055c0ac865285ab101479a4293a34e1d043bd87430f060ca425183670b9a481c2d58292853323f40a4894e852f05d48fe872b094d0a3e50484a3141d08ee11d836d0c510a1e6ef8d310b56378213ec637003509de2a9860704ed08b624885f68437086c70984911b6608b460282e51c2908b62488db3218208b463f4261803247d4246864309861e1a120c8e7223a214a116c2e31c29086e2be81471c2216e4097421386660cb435e4205929a3fd476041f79aee0b945e841ed9ba220c20f4c42b09fd079e06c82a1158907965ae8b850b562e1a062c0d106660312087c0190f0e147c08784370542239c7c789b883470094923405b80b6068c0b741e38bde1e241cc41d7800a03148fa41cd916a10c400f81490652074a054c0a907c900f601e8ba2837f2bdc16a8b16832b05240e941658b5a025a0aec20f142d04c679a8f3d06f50496223888e81db0dc42af40e9886a38fa062c0d1000a025c073832d0f0e031421b818c803b12440ae81bf073e430431e8641032a04940a78643062e45bc0b2808d026203a40e7856921be0c5c04686c5108e03b41fc801d079a43841d892b1063e1be4328808281db0c5c42386c5029e0f3c0768855202e0c42076d2b11fc203b20dfc15d062e059410a80e9872203a43d8415d862e05940ae8482832b005c18b8165011a0a220b5c329010505961eb8403090625b492d415d8012139432086c5011a021c20183fd029e000c1e7815d21f2234c44287570852008c0fb901109ce216c419415d88060f3c320808d01d218f40a780030c860f0c0b280ef08fe05741ce8395095d05960b284410df2041c2f5851e81d3124427384e508f2100c1fe814f21a203a41e7816b0c821b14850416b8c863a5c32090c1024a022407641658e36051a074c317010e01142128757218203a4830862d07dd05764248164821708242bd8398811f03d48e2864302d6)))) (q (q (ReplayFast.packedGroup 6 0x4ec01f83a1092247140148b15017a32e411180571dee2a6c8bb908711361b9c2d1820702ea3984323846d215a035c42786af051902f61a391c5162a35546bb853102761efc0098b69073602f40068d6e817b019c09d819f034e0e0c3108822813b08b4014409380ae0fda038ccb104aa32e2033c33d05f60bac0034031808a08c401290ed0ed500a66a984670062019c58984a91ada32dc0338b1300620a0c5b38d530076438c0148d3480cf019c01882e509d634d47428cb700620b941418b671aea354c40880fb210d019e01882e505062d9c017804d1aea2ad46a98811228a1b9c37686e91cee1db4734809d1a6a0bfc75d903f0a0232dc28285070a92151c6ae80711af2032c690822f00ce024c67885d1017a03fc35683130bfa09d205ec5c30179032e6bc809d059a34d2033cd7900620b9404e8d35009a019c16f8d42813b35e41728d751aa645143748e69006219347428cb6806335d4096881102f6354c1d080cb17a62c4c0188ef70dce39846bc82ed189205646908013196e088c02b9177215242b407d902f05ea0a1406c8b6702e204ac255830b0c8e0274678415997a60b646bc412d82f62c4c0ac8c49025a44220acc0cb02b2096c0b98ec916cd05ce0bd8b131022354c5e9906f237a002c36a4159902205ec6a98b13210e32da095c12b025235a40ee8d20819735b40bd8b1317a634d401880cb196e298c33186f102b1032e0bc8d5d1a6a2f4c6a9817b1626155c0388173006235d42f680cb066905e66ba8bd302f62c4c69a8031102205e20bdcd6d1aa62f4c01f800902f634d41708c4904ba32dc014c0291ae905ee8e2846682b31b946a9412d8d2e1bbc23440fb8a9a03dc07d80ff005e015c1118ab51022354c1d08ebb0f0a2a6c44d86e71cc242a4122815b1ff61dc43bb86c703b6468c09690ae8183312461c860d189502b606d80d91fd6297c34d88fe80ff0fec16a406b804a18b40e04061815a01aa000c0a10182349c11680611b7608b46de85ab18be1cb46dd83cd1b62020c2a5907b00fe1d543af875b0eb2074c73e86990eda3ad43a480010782121c6da84791b7236fc30585850685030605081591f42018610d8061018105662298dbb045a36f40978d2681cb0bb40e940a1963a02841168b22814303945758b0901420f7c28287a5164103be1a582bd04f6248411b8fd3031d03962d982bf164204bc58440a18b562c8203bc59d01b20e2c10784fd01de070c45980a10e7e1d2c03a80771bae3b143a98573013205640c380e502f5056613781632152056435040e581b203920c0c057023503960c1818101c9087e2ce80d9041e446c89b84c9043d046e2b98099005e01f433c865b0cbe39dc34680c3023609ca191c8b109fa18ac1f643218c563c7a085c32b02150c7622183d0863708b494c430d81ea2cba0ffc5db06ed01ee01a807a82fb07fc0be41af888606ba130c26101a10a061c1845107e508ce04681f8827f26ec09f40a1886e0f9c05041d5847a17340ea422d84660072077c4370fd21952011c281099e200a00ec01d0c3e03ba00ec22d0046007432240ef892217dc01180ee80f309fc03c43018c0a067c1c042f38f6a0bcc6b5883519610bce2b083490a9a2c140ba8bac807b05449344033887200cc01e42e588ce354a0a7c14f090104960a78124839b053c0e6410f829e043a062c14f0189075e0a781d680d7053c0354043829e010a001c00305e50b460a787868583053c43642bb829e147a0c6c14f03190ade0a78900855f053c4374287829e4442100c14f0401066600181988507053c256427d829e0a0a130c14f0bfd09460a7922281df053c0774241829e123211ec14f0fa1007e0a7801e8457053c8854229829e3f2208ac14f022901760a7805c843b053c1f241fb829e4982036c14f00d907de0a787c883ab053c48a41d1829e45ba0e2c14f202507060a78fc68367053c10e402b800600aa0d4c14f10e1066e0a7889082ef053c4454165829e214a0a6c14f111d04fe0a788808247053c44b4111829e219a083c14f10f904160a7889e8207053c44c4101829e2252075c14f1139000e0a7800281bf136408840d5807e053433a86ed225a3af46ba40cb890a3952055c3a11e09028e28283b480ab469c3a2866f0365014e65b8cb90c1632ca01bc23d0a26414c0a784ad057e00dc0e98053012e374420283fb050e02a405180ab1b7a372c01f913f0dce39dc73f80cb19fa048c02a82850c6e45b2065c2bf0096053c88c84bf24c102ae0978dbb06c63722054cde7025e3792051c605029e414c01b8053057e025c6e8840500960fec14384ad03a6182c6de8dcb007e44fc3738e771cfe015467e806705b2360202ac12320b20a141304053829e12b401b81d3047a144c82982bf009634d469b8d27007e014c321911900aa02a475e86e71cfe02ac20b832310ea101431e81cd028d015669b81d303a20dcc16c87ff1a21014e01b8d270742053c2568d3720a634d469981d30796012c0298b090f0a0b6437386ed0dd234443b68e6900ce33a42b9805503a221d4698878b0b06156c2e488c080ab414c01b8d350096053c256818f0682014c69381d31a6e2c2416c8d1100ce33a42b983cb0f0a1ba473486ed0eda1b9c73f8e771d9209a411f803f074234cc1c180d50152181404980ab06a21e2c13a85e30ab6) (q (ReplayFast.packedGroup 6 0x190c76483d7080a01fc12986f6802318f400881d1004a00441b98643006e062423f87cf069a077421d91dd01f500961cd80118022007e0128140802300440e08229014a0d62008c01103f6012c0fb8358802306dc115924700221a9c321821d007a0142008c643065a0044115924706660c6431b80b701ce007c0a7825301da0a3c00c814901da05f47608a08803f0e3405b88e701d2059406c80190542167421b820f043219b433786371bae1d1447d828d204a342c13688f31316039a002c64300da007c00e801902ca051c15080d111ce18f47e98005063e07b2036c64309ce00640b288f5086e051c15088e701e23f847f38fbd01c201b42b440e991ea190c476407581b6166c151820d070a1b8436c86df0ce21c443b980e908364a9c03a854b0b0215fc28785650bf21d540a58e7d0bb20f02077c4430219032e150859d0d661d4c11f80ab84ca008c13440a181b60814794815c8133017c050408f845a01cc18685ab0a0217b470d405f80e6000484e80730002017c0118099079a3184634854b011e1e9204cc02318c601cc000805f004630dc2d6812f18d1023e2d58c3680bf01cc0008023045a4274635404783320d6a015c13d0055008e11691c50bee023c0e38a5104ba125400c85ad01ae17ac1e680230466031408e8285010606f42978cc28047471424a825d0bee011c3218099038e006424a85ad0bd6035c2fb805f004610141418482813319444fb84b923ce03ba02fc01909260eb47138cdd0b12017c3738e61048a091c14282f501dd023e528822d027247142fb8013141e190c5038099011e053447c820704ba0f2c0238073015600a4065813109720d743d88f0f09aa2802055c5cb029a23e4103880b003215fc303860b03ce3b044e2873f1fce3f4c4fa831f13aa036c2cd913700020e244c7814b0aa202aa09cd1c50bee013c09c8099028e27b4027814d00e6110c4fa811d134104e611684e30c6a00641b782808263190c12e839f0f9a07c41ee80ee825b04b410d412f907214143d2412d92c23544005c5af001504ae1218c06825312d4758412587660edc01a8ae8823f096c12b411b8db21b3437086710e7a3dac08d8f30821f060404540ff8032041c21b89c0811b02340ea40a9811a02a207dc08d039903be046810e8087023402140d7811a04ba04bc08d012d023e046808e8033023400c40d5811a0b02065c08d05750316046811e800b023400240c3811a0ada05ec08d055d02ce04683788163023413040af811a08f200fc08d003d013e046804e813f023452a409d811a47ca04dc08d0a49026604681c4812b02343224085811a288203dc08d120d019e0468a2c80c3023451b405b811a2922020c08d12a900fe0468a3e801716a401440038006039c1b8800b0272023407383710032004c41e819b0c86282421b8213117d002e046800b007a190c31a82b6801723740a880408007023400b800b007e034402d8ed3058e01040fc89e102660544353800280b7002c01f80170076190c53489e0807702340688019000a010c168863d065a049421b818c8017023400b800b04820adc32180051da5002e09c8029068e14d4174828b167a139c014819f18763d1c20983b300761fac7db878d03ba19843738c2b0016141417a8c1f1cc209fc1428248807f139c187403d811a00f2009c63509ca11ec18d8ab1026a089c009403d818a010a009c01d09ca10540098017007e18c401e8ea90fc2145431b8f79012a05ba01ec01700c200f402d4061826a005c1e68ecb0241016e19b879302dd00fe02d8631002e00fc030405b80260c6c272801d082a180c02d8637031e019c05890cd06b5019e00e829a80c31394248829b00260c6c24884e5082a180c02d80611fe218dc19c406189220f2403390cd005218141ad82f1033215ac016804d0f1a05fa02dc135002e3aa43cd86730cc2171419b8375052a107c0d98061010900fe04681d68027135c0098635003a1892009c22d011a01ec23586310c6a18dc02d8043002600fc04c405b8c6e18c403d801700b60256046811f01ce047401e819480b718dc0c783410c6a18c403d846b08e6005c009803f1d96016c04a4099831e0d040e8809593ee218a03dc4d72056019e31b818e807f004c26b803f00ce04e4248862480cf135c03386370261019e009803f09ae42cc1aa846b0c6218d44fb8808807f135c03c804d220a3de486085130c4a18dc0578131097602cc23980028027135c241400f868e35546bb8531027600fc1d080990e06019c6a2849100260ab40148cb90446026c0a3800f238a0fec58a8d6100ae1c7411c889b0dce081c0a28647013e01ea007c0291aee04ec6aa803f0a9a14c45b483b3034a1e8c8bb86e70dd63edc2d18e610186002c0078095224e113414686af10ba035204cc09d01ae0ab405e835d068e08c46aa8d770a6204ec01f80991d9200dc8e2825b06322c5465c82ef22ee11b435f902e813333cc2b98d55007e2da406580990f1a3edc2fe81a71eda245c30b40d7817a33cc09d8007059634dc24880290ae635546bb8531007e035c5b480cb01321e341a083011f6d035e09d82cb1a6e0d1c8e28b15092200a405e8cf31aaa35dc29883a10f7e32e42a68ef708da1b9c15988c0819735547558b68817b0d1c09d80ef000e0b2c0948d3704da0d1c6aa8d770a62) (ReplayFast.packedGroup 6 0x6018807301320b2402c822d0001016684e8d1480ab00c41168055213a1bfc06b87ee80ab00c41188160806300c402b804500b215d48768055039e02f4339847a80b3015c0998227006201cc04c822d0462295c171909d171245343488e69011e388a02bd09d006208b402b8096806301cc1188059213a49fc6aa82e3013215d40188cab10420c145ae4059846203ca02bc12b0b56302417680f4800301cc00082c91b32364c5b58d970bda17c202ac3af039e0dcc18a40419b2e2dac1838cbc805f08c40cb40218afe09e2008c05512fe00840738041042a004402a802f0122064c7af823501a2015489a8962802306a4068802100aa007400c843701ce004427384830142072c14d89788023015c46a80410042039c00889750bfa0e1c00c8ec10e7e1c243a187230cba016c31e8059130625ec8fd85d50772052c19f859b006e10b44bc405b91aa010401080e700220064760873f0d9a25cc4ba802101ce015c02080df031625f2008c21500323b0439f8709032200440a081d9028604540dc831921ae25ec02c897302b6044c071405980323fc48ee83b9223625e202bc02f1309008601789850352067c02a801d005e235400c897f00de07bc4c480191d821d046ea843701a225d4010897d01423cdc4bc40558c860106020863b0a45010646a802f008203444bf8977064a25dc104801907321b8432e81a904223b0424f84c1039211ea020c019008225fc21b81a88083467c00c821712fe01fc8b4402f805e18d44bf402f802e002400c88d506360d740d480e7086e052417b897d0c622b244c186cb12f500ae06c846520ae17b4296855b20160a7c79780570235009632a865d01950016321801d006e059400c842111ea23ec3de87c111f203c401780e7042a010426084c311e600147f48d7f032601e47af898b058623ac0ef88e9065a059c012802a80831674150871700824472017c2a1099201541b4802e80ab10dc15080d907161324685802f03ce057439f8183017602e402c8998805f167406c871703ce4474760857f005e1cfc6eb808b051a015c76786ab00f9010606c859d1d8243240f3873f0a5a156c6eb86cd021e3b1201bc0370c86010201fc08302ea026201bc037137a18f401f4041806e26f201fc9c100aa021201bc065071a010401b809b007e138c059403f806e0e3403280950082026c31a80af0032463c7c486dd0f060cbc04682a300ba019a01bc065012a0c94104801905521b7437087830ce21c4401b805b0c6a00fc088895712b20cbc4a9833b12a210d44d7405b80ca01044e0403780b6019404a8041020600740a4836b064a006415486e10e221a0401b8a3d030a06c40d684c1016e104c14d83d9129a28aa01bc06500b601d403080950082021426f881902060c9400c82a90dc21c443388209071a06bc03d80ad1456045c4b2827d083200dc88d407580ca0254020808509be28d43028683147a261c2358e970eb9016e0328095064a006415486e10d0218d402d80eb10362074526802114821114517843500e9016e31a809506d60c9400c82a90dc21c44338820909be016c082881f14760cec518843503c2106488d8e3f125200de05c80bb006d016e04a84df0d06019c2708095064a0064154820908a2104402d409580ca00641c6803f040223241738165013a24240208399120a1b6c31a877b12161734390890308a21114269841111fd02160208a4480f7040c00e8019086a03bc515403f80ca138c01f801700c30184523403f89c6019401f89c0808301040304067820204dc091406580ca01ec18d822d138e0db4033407b86ba0194116806789ea00641c68233020e03fc0768147088626fa032c63b1381016e151805b145223fc09b8a2723f2042a02dc2a309c21114481833b03d228cc1dc810a808301041738055138901060208067020e271402a88fd0946469c91e87430e7e284433d8709002e253c14c84db053a055450e80851cce286c3688ff08083010400b8957071a0944484805b00ce041c31a801d02920dac17b80ed148206bc5174041802e041c0338041071a2324173836b00c9010625191a7065608443a580170dc6495c0204067820e10dc00c40658c6a3dcc791849d15920194262895709462322032ca410946240a030c03f138d015627a897111ce128c1948083065a03fc0b4403f820e271404a80f700aa01ec042832b00ca128c34d90e700c2019c261831d007d015607b8095041e10dc0708817102a23f425191a70e861cfc3c1870905ce1fd419780550646233c5088a1d0aba156c31585d31e3615fc34586fb2082446c8ee8a1a81c303dc04a82e70b9a10dc107838507320844352823b01c21b6430485e501f503de4b88019086e239c2518329247a26e41968082812b025c07b860509ea025207bc0f7086e13d401d88e71da60a4c1b9813e81ef03dc07340fb8b46052a07bc9c5083a239a033c4370866019a078c20f04160592076d00d1e9e078437084c1016e1c442cf841281d3182c6aa40e18642078a069c233005101d603a8928814b18d42718643070501fe00b84f512ee03440d48317086e0c6428c86a480db166c88d8dc70b69016607b816302da049c17e405185b61952025d25f11d900f61e1844307a500de0ab8058804b034c17c401f8b9a172c87840118c6e0044068801f0012))) (q (q (ReplayFast.packedGroup 6 0xd1a000c01924fe16042518049028600048d984e714020c0c0734005800600640068333003a00ec0148015086e051c107860501b216740078023000a110c1ea8007094627d41dc821f03ea156489b87eb01d1003e00c80030b3a0e2c0068333003a00ec014832d002a15fc2c083190c0a49fc00284a3003e202c40789d521a6056c37381ff001e177434640158006006400e800d007600a42bf8581065a0ccc18c8805100223d450389d10b9a0e240ad85d71aaa434c373800f002a008c08f83c507aa00bc21783b913e201b42cd855b03fe1a3200aca070b9a00ec1a3400f80320e242ce80c703fe426a006c003003200742fb800d086e003c016831f010627dc04c801701fa00540358054802b000c18f801511f223a42e681df11d605044c380e71fde23ca00bc019010602640068437041e007401481470b02349c2218785019a1ba42cd80db1cd234dc2e6860b1a66429c89b400f8032000c2fb800d086e083c3028025019627dc32e80051a16409425180e7226a2802006c8f5140e1734194805f002a01ac5928d368017128c0b54009a03e2802003c0190caa1cfc38487430e460144112843700ee0e8c407911b23f61fe401e87fc80070044003800300120ce405881f31fb2010a004c007000618ec0214003800e00cc05580170096020c11685f70152013c02e85cd0005001e004800b0046096c003800d00d6004c248802908de0f541dc83d70632006c038800f1aa22c446b58d772126173425184511411003e03881bb092200a4237800f0bce2c546aa80270765006e00c814d13da15e47d9400f892200a400c8d4d196215bc0138124801b002c004825b00461244014802b001e0024005802304b6006c2f3800c80371244014852d003235346588bcd007215ba003c00b00460f5c21783d50012096c248802900321784198844b003601ac0098f79009a3d342378511000e35445888cb51aee0e8401a82230042015c2a78276800f178401b802908de00640038d55195607945868d15008a193416985bf05621d5439d80a71cc245246a483572159001e2f08029024a1ba43758e691d6a3b44282854d0b1632e4029800708f200fc5488030806f00646a68cb103fa15ba00dc00b0012096c01184910052006c015cd5116222f4465a8d6b0a6e024a00dc5e1001e0036006800b0046002412d804707ae10bc2488029063201840ce860b00b50036004800b04b6353465883111799002e410927f00121244014801f0082007c1d0800900c60ce417a8491005220842968019001649fc351804900361e6423a803702ea00340d0816511da1ef4101802a80370064248800b028e097c1e6801b09121d82031c0090bc2124401488210a5a49fc00f80490083004c1a3819d0002118c0204049803e208435181191fa21ba47348ed10a8a1534024801a80c3008c12d82f28013018404c805f1a4e17dc6998083045a125469b89ed11f204241b681eb10ea002469240618bee0472025c04b064a093a02ec04f018a128c06a405b88a20b7447a4021a1a6015c01086e680b335346b78b0f1ad632c42e681fc80af1e34284877c80ab473c5ba4049803e49fc2ba86490f3239542428296808f2c346558d5105222f12003c5e70716067416283490c0e1bc437585050a92151c2a6815f0cd63ad42c38b05169a1ac401a8006808b2c3415a8caa800b0a14002400180023bea020c001018100de1538036807f1e7c01b4033850a08ca018c4b9006d00be7f38036805b3f4c01b401f800230ea00dc001183d005e1258036802b00fc0e940018002034400b4007800e022a001c63501850006118800104d6005484e80031b2e0b5c7114015800608c400a90bf00c5005600d84910002005400f8227026a143423d401f871a14cc001800104622bb400b874907aa1a4c22b86b9050a1adc15285ab019203f41e3401b802e08c40008233007618ec8fb40178006016200ac491002a08c400080330e921a4473486970dde000c8a288a70dfe16ac051869c802b42740018001037d00260e78a6c800f036406e80be8007004400d8491002a002400082310e4a099c12680071fe601ac3538003045e05440d540158022006c000823104ce1e5c1ea40098012005c0ee802f003e002400b8ff3069602240998153002a00b40248151045a00a47de82850462295c110868f1cee1484379909d07ea33b438f8270805f073c23d401f8012005c017801f002100be044851d1fe6096415c80690101007e000823104cd005e0088009000208c401880170496098c18487d70369005e00080090062072c57681cf002e067c1168231005e0cb452b82210d2a1db40698233124a1bdc84e8347003e33b405a8b5c806300bc1968013070500be118800104d5006e000823102410026118800901e6029401d4009a13a08c423e80e508150006004800104620b3a004c0570266015c0d1822d000208c4001909d1bda34e406b801a800f42740174001a13a08b40188055000201641188009010e295c2ba804501f2016c00381cb050e089c14487b1080a138442b812d013e011c1bf40078082184400382d71712388c8a685ab069d001e00385e71b2d016e06780f48083010416b8b891c460c1c669405984621daa000d09d006201cc04c82c900aa01641168d991b2600041438cf70ae6365c2f685ab0251) (ReplayFast.packedGroup 2 0x14000800b0026283a003c00100262822002c421000500060018019003a003401d8333065a00a400a820f086e00140008023023e00bc1ea83b9000e23e447488ef0b36036c88d91370e1e18241554007803210dc107803b00b227dc06684a32366166c06d80088003007401d802924fe27dc00088f90b9a)) (q (ReplayFast.packedGroup 1 0x600081a9000600040b28177000a05340a7832d0015001631e8002800300440008005002623ea002c0190006001c21b8001000a004c1094005800e) (ReplayFast.packedGroup 0 0x86430005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24514 : (runProg 6 (evenMask 217) (s24514,get4 s24514 0) p24514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h76 h86 h88 h90 h100 h102 h106 h108 h116 h122 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s24514 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4297 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R (R Z5410 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1960 102),Z7126,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3137 63),(R Z7727 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4787 u22 22) u86 86),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1074 u86 86),Z5854,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u122 122),(R Z7251 u98 98),(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122)⟩,Z3456⟩,⟨⟨Z369,(R Z4960 u76 76),Z369,Z369⟩,⟨Z1363,(R Z6754 u98 98),Z1363,Z1363⟩,⟨(R u49 Z2509 49),(R Z7443 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3663⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5205 u20 20) u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6994 u98 98),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2764,Z7576,Z2764,Z2764⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4422,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5461,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2007,Z7175,Z2007,Z2007⟩,⟨(R u128 Z3219 128),(R (R Z7766 u98 98) u116 116),(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨(R u1 Z213 1),Z4827,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1192,(R Z6231 u122 122),Z1192,Z1192⟩,⟨Z2252,(R (R Z7291 u116 116) u122 122),Z2252,Z2252⟩,Z3505⟩,⟨⟨(R Z404 u88 88),(R Z5033 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1400,(R Z6826 u116 116),Z1400,Z1400⟩,⟨(R u113 Z2534 113),(R Z7499 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3716⟩,⟨⟨Z676,(R Z5289 u20 20),Z676,Z676⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7042,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2859,(R (R Z7626 u108 108) u122 122),Z2859,Z2859⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4638,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,Z5501,Z935,Z935⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z7208 u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4899,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1285 u90 90),(R (R Z6551 u98 98) u108 108),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2348,(R Z7338 u108 108),Z2348,Z2348⟩,Z3566⟩,⟨⟨Z455,(R (R Z5080 u22 22) u86 86),Z455,Z455⟩,⟨Z1447,(R Z6907 u98 98),Z1447,Z1447⟩,⟨(R u113 Z2574 113),(R (R Z7519 u88 88) u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3759⟩,⟨⟨Z709,(R (R Z5323 u22 22) u86 86),Z709,Z709⟩,⟨(R Z1789 u36 36),(R Z7083 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2927 49),(R Z7655 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R (R Z4059 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4748 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1010,Z5742,Z1010,Z1010⟩,⟨Z2096,Z7229,Z2096,Z2096⟩,Z3357⟩,⟨⟨(R u79 Z328 79),(R (R Z4934 u20 20) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1302 26),(R Z6683 u108 108),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z7395 u116 116),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,Z3618⟩,⟨⟨(R u15 Z531 15),Z5145,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,(R Z6952 u88 88),Z1503,Z1503⟩,⟨(R Z2669 u20 20),(R (R Z7545 u88 88) u122 122),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3810⟩,⟨⟨(R u15 Z727 15),(R (R Z5362 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),(R Z7104 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3071,Z7683,Z3071,Z3071⟩,(R (R (R Z4190 u20 20) u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4302 u22 22) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z764 15),(R (R Z5414 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1970 102),(R Z7135 u98 98),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3185,(R (R Z7740 u98 98) u122 122),Z3185,Z3185⟩⟩,⟨⟨Z179,(R (R Z4794 u22 22) u86 86),Z179,Z179⟩,⟨Z1136,Z5866,Z1136,Z1136⟩,⟨Z2197,(R Z7255 u98 98),Z2197,Z2197⟩,Z3464⟩,⟨⟨Z374,(R Z4964 u76 76),Z374,Z374⟩,⟨Z1370,(R Z6794 u88 88),Z1370,Z1370⟩,⟨(R u49 Z2518 49),(R Z7451 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3680⟩,⟨⟨(R u15 Z631 15),(R Z5216 u20 20),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7000 u98 98) u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7583 u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4458,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5483,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z2027 u111 111) u119 119),Z7186,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u63 Z3238 63),(R (R Z7795 u116 116) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4855,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z6355 u88 88),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2295,(R Z7309 u88 88),Z2295,Z2295⟩,Z3521⟩,⟨⟨(R u1 Z414 1),(R Z5050 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1410 26),(R Z6836 u116 116),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2540 113),(R Z7503 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3725⟩,⟨⟨Z690,(R Z5302 u20 20),Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7050 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2871,Z7636,Z2871,Z2871⟩,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4682,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,Z5506,Z943,Z943⟩,⟨(R u102 Z2060 102),(R Z7213 u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3318⟩,⟨⟨(R u102 Z277 102),(R Z4906 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1290 26),(R Z6563 u98 98),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2364,(R Z7354 u98 98),Z2364,Z2364⟩,Z3578⟩,⟨⟨(R u26 Z471 26),(R (R Z5085 u22 22) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1471,Z6915,Z1471,Z1471⟩,⟨(R u49 Z2596 49),(R (R Z7523 u88 88) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3763⟩,⟨⟨Z713,(R (R Z5340 u22 22) u86 86),Z713,Z713⟩,⟨(R u100 Z1800 100),(R Z7088 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u26 Z2969 26),(R Z7664 u116 116),(R u26 Z2969 26),(R u26 Z2969 26)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4757,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5751,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2109,(R Z7235 u116 116),Z2109,Z2109⟩,Z3378⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1306 26),(R Z6717 u88 88),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u106 Z2393 106),(R Z7399 u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3633⟩,⟨⟨(R u79 Z556 79),Z5168,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R (R Z6958 u88 88) u122 122),Z1510,Z1510⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z7555 u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3816⟩,⟨⟨(R u15 Z735 15),(R (R Z5369 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1901 102),Z7109,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z3086,(R (R Z7692 u98 98) u108 108),Z3086,Z3086⟩,(R Z4210 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4308 u22 22) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z5432,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1974 102),Z7156,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z3197,(R (R Z7751 u98 98) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4798 u22 22) u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1167,(R Z6063 u98 98),Z1167,Z1167⟩,⟨Z2230,(R Z7275 u116 116),Z2230,Z2230⟩,Z3489⟩,⟨⟨Z380,(R Z4989 u76 76),Z380,Z380⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z6803 u88 88) u116 116),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u113 Z2525 113),(R Z7489 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3686⟩,⟨⟨(R u79 Z647 79),(R Z5244 u20 20),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1627,(R Z7027 u108 108),Z1627,Z1627⟩,⟨(R u102 Z2787 102),(R Z7590 u98 98),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4494,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z5487,Z864,Z864⟩,⟨Z2038,Z7195,Z2038,Z2038⟩,⟨(R u128 (R u127 Z3291 127) 128),(R (R Z7826 u108 108) u122 122),(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R u65 Z238 65),Z4877,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1238 26),(R Z6387 u88 88),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2319,(R (R Z7315 u88 88) u108 108),Z2319,Z2319⟩,Z3540⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5057 u20 20) u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1429,(R Z6887 u88 88),Z1429,Z1429⟩,⟨(R u49 Z2544 49),(R Z7508 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3733⟩,⟨⟨Z694,(R Z5308 u20 20),Z694,Z694⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z7057,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2881 u64 64),(R Z7643 u98 98),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4006⟩⟩,⟨⟨⟨Z88,(R Z4733 u76 76),Z88,Z88⟩,⟨Z960,Z5606,Z960,Z960⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z7217 u98 98),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,Z3324⟩,⟨⟨(R u102 Z288 102),(R Z4918 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1294 26),(R Z6627 u122 122),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u106 Z2375 106),(R Z7360 u98 98),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3593⟩,⟨⟨(R u106 Z503 106),Z5094,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1490,(R Z6927 u108 108),Z1490,Z1490⟩,⟨(R u49 Z2608 49),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3773⟩,⟨⟨Z717,(R (R Z5348 u22 22) u86 86),Z717,Z717⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R Z7092 u88 88) u116 116),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R Z2986 u42 42),Z7671,(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4768 u20 20) u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1046 u22 22),Z5827,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2115 106),Z7241,(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3397⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1311 26),(R Z6734 u88 88),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7409 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3641⟩,⟨⟨Z576,(R (R (R Z5193 u20 20) u22 22) u86 86),Z576,Z576⟩,⟨(R u26 Z1519 26),(R Z6977 u108 108),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2706 49),(R Z7562 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3828⟩,⟨⟨(R u79 Z743 79),(R (R Z5393 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,(R Z7115 u116 116),Z1911,Z1911⟩,⟨(R Z3094 u64 64),(R Z7709 u116 116),(R Z3094 u64 64),(R Z3094 u64 64)⟩,(R (R Z4262 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z792 79),Z5450,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2001,(R Z7170 u116 116),Z2001,Z2001⟩,⟨(R Z3201 u64 64),(R (R Z7761 u98 98) u108 108),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z4809,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z6159 u116 116),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R Z7286 u108 108) u122 122),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,Z3496⟩,⟨⟨Z394,(R Z5011 u76 76),Z394,Z394⟩,⟨Z1394,Z6816,Z1394,Z1394⟩,⟨(R u113 Z2529 113),(R Z7494 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3691⟩,⟨⟨(R u79 Z658 79),(R Z5264 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1631 u64 64),(R Z7036 u122 122),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R Z2801 u86 86),(R Z7595 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4538,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z913 u86 86),Z5497,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z7204 u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u128 (R u127 Z3295 127) 128),(R (R (R Z7847 u108 108) u116 116) u122 122),(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨Z249,Z4890,Z249,Z249⟩,⟨Z1274,(R (R Z6399 u88 88) u122 122),Z1274,Z1274⟩,⟨(R Z2343 u111 111),(R (R Z7319 u88 88) u122 122),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3547⟩,⟨⟨(R u65 Z447 65),(R Z5072 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6900 u122 122),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2548 49),(R (R Z7512 u88 88) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3746⟩,⟨⟨Z705,(R (R Z5314 u22 22) u86 86),Z705,Z705⟩,⟨Z1765,Z7070,Z1765,Z1765⟩,⟨(R (R (R Z2908 u88 88) u116 116) u119 119),(R Z7648 u98 98),(R (R (R Z2908 u88 88) u116 116) u119 119),(R (R (R Z2908 u88 88) u116 116) u119 119)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4740 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z969,Z5726,Z969,Z969⟩,⟨(R u100 Z2074 100),(R Z7224 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3328⟩,⟨⟨(R u15 Z308 15),(R (R Z4926 u20 20) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1298 26),(R Z6663 u116 116),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u106 Z2381 106),(R Z7380 u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3614⟩,⟨⟨(R u15 Z517 15),Z5101,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z6947 u88 88),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R (R Z2645 u116 116) u119 119) u123 123),(R Z7535 u88 88),(R (R (R Z2645 u116 116) u119 119) u123 123),(R (R (R Z2645 u116 116) u119 119) u123 123)⟩,Z3795⟩,⟨⟨Z721,(R (R Z5352 u22 22) u86 86),Z721,Z721⟩,⟨Z1871,Z7096,Z1871,Z1871⟩,⟨(R u63 Z3030 63),(R (R Z7679 u108 108) u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R (R Z4127 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4780 u20 20),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1065,Z5831,Z1065,Z1065⟩,⟨(R u106 Z2169 106),Z7246,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3432⟩,⟨⟨Z363,(R (R (R Z4950 u22 22) u76 76) u86 86),Z363,Z363⟩,⟨Z1350,(R Z6747 u122 122),Z1350,Z1350⟩,⟨(R Z2477 u64 64),(R Z7422 u122 122),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3647⟩,⟨⟨Z585,(R (R (R Z5200 u20 20) u22 22) u86 86),Z585,Z585⟩,⟨Z1542,(R Z6982 u98 98),Z1542,Z1542⟩,⟨(R u113 Z2733 113),(R (R Z7566 u88 88) u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3832⟩,⟨⟨(R u79 Z751 79),(R (R Z5405 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1953 102),Z7119,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z3125 63),(R Z7720 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4283 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4298 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R (R Z5411 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1964 102),(R Z7127 u122 122),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u63 Z3140 63),(R Z7729 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z173,(R (R Z4788 u22 22) u86 86),Z173,Z173⟩,⟨Z1075,Z5856,Z1075,Z1075⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R (R Z7252 u98 98) u108 108),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122)⟩,Z3458⟩,⟨⟨Z371,(R Z4961 u76 76),Z371,Z371⟩,⟨Z1364,Z6762,Z1364,Z1364⟩,⟨(R u49 Z2510 49),(R Z7445 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3665⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5206 u20 20) u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z6996 u98 98) u108 108),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z2774 u38 38),(R Z7577 u122 122),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4438,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5462,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2016,Z7177,Z2016,Z2016⟩,⟨Z3223,(R (R (R Z7767 u98 98) u116 116) u122 122),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z221 65),Z4835,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1202,(R Z6309 u98 98),Z1202,Z1202⟩,⟨Z2261,(R Z7292 u122 122),Z2261,Z2261⟩,Z3506⟩,⟨⟨(R Z405 u88 88),(R Z5044 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1404,Z6827,Z1404,Z1404⟩,⟨(R u113 Z2536 113),(R (R Z7500 u88 88) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3719⟩,⟨⟨Z680,(R Z5299 u20 20),Z680,Z680⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7043 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2860,(R Z7629 u122 122),Z2860,Z2860⟩,(R Z3907 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z939 u20 20),Z5503,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 (R u100 Z2057 100) 102),(R (R Z7210 u88 88) u108 108),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4901,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1286 u90 90),(R Z6555 u98 98),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2351,(R Z7340 u116 116),Z2351,Z2351⟩,Z3572⟩,⟨⟨Z459,(R (R Z5082 u22 22) u86 86),Z459,Z459⟩,⟨Z1464,Z6910,Z1464,Z1464⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R Z7520 u88 88),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,Z3760⟩,⟨⟨Z710,(R (R Z5324 u22 22) u86 86),Z710,Z710⟩,⟨(R u100 Z1796 100),(R Z7084 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2932 49),(R Z7657 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4749 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1017 u88 88),Z5747,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2099,Z7231,Z2099,Z2099⟩,Z3359⟩,⟨⟨(R u79 Z331 79),(R (R Z4935 u20 20) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1303 26),(R Z6691 u116 116),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u102 Z2389 102),(R (R Z7396 u116 116) u122 122),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3619⟩,⟨⟨(R u79 Z550 79),Z5147,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,(R (R Z6954 u88 88) u108 108),Z1504,Z1504⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7547 u88 88) u108 108),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3811⟩,⟨⟨(R u15 Z730 15),(R (R Z5365 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1896 u38 38),(R Z7106 u122 122),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3073,(R Z7685 u116 116),Z3073,Z3073⟩,(R (R (R Z4191 u20 20) u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4305 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R (R Z5415 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 (R Z1971 u98 98) 102),(R (R Z7136 u98 98) u122 122),(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨Z3194,(R Z7741 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4795 u22 22) u86 86),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1141,Z5869,Z1141,Z1141⟩,⟨Z2198,(R (R Z7256 u98 98) u122 122),Z2198,Z2198⟩,Z3465⟩,⟨⟨Z375,(R Z4965 u76 76),Z375,Z375⟩,⟨Z1375,(R Z6795 u88 88),Z1375,Z1375⟩,⟨(R u49 Z2521 49),(R Z7471 u116 116),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3682⟩,⟨⟨(R u15 Z634 15),(R Z5219 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7004 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7584,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4462,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5484,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z7188 u88 88),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u63 Z3241 63),(R Z7796 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4856,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z6359 u88 88),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2303,(R (R Z7310 u88 88) u98 98),Z2303,Z2303⟩,Z3524⟩,⟨⟨(R u1 Z415 1),(R Z5051 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,(R (R Z6875 u108 108) u116 116),Z1413,Z1413⟩,⟨Z2541,(R Z7504 u88 88),Z2541,Z2541⟩,Z3726⟩,⟨⟨Z691,(R Z5303 u20 20),Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7052 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2872,(R Z7638 u108 108),Z2872,Z2872⟩,(R (R Z3986 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4686,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z948,Z5507,Z948,Z948⟩,⟨(R u100 Z2061 100),(R (R Z7214 u88 88) u122 122),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3319⟩,⟨⟨(R u102 Z282 102),(R Z4910 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1291 26),(R (R Z6567 u98 98) u122 122),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7355 u98 98),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3579⟩,⟨⟨(R u26 Z476 26),(R (R Z5086 u22 22) u86 86),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1478,(R Z6916 u122 122),Z1478,Z1478⟩,⟨(R u49 Z2597 49),(R (R Z7524 u88 88) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3764⟩,⟨⟨Z714,(R (R Z5341 u22 22) u86 86),Z714,Z714⟩,⟨Z1817,(R Z7089 u88 88),Z1817,Z1817⟩,⟨(R u26 Z2972 26),Z7665,(R u26 Z2972 26),(R u26 Z2972 26)⟩,(R Z4102 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5824,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u106 Z2110 106),Z7236,(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3380⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1307 26),Z6719,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u102 Z2394 102),(R Z7400 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3635⟩,⟨⟨(R u79 Z557 79),Z5169,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1512 26),(R Z6961 u98 98),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2700,(R (R (R Z7558 u88 88) u108 108) u116 116),Z2700,Z2700⟩,Z3817⟩,⟨⟨(R u15 Z737 15),(R (R Z5370 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1905 102),Z7110,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3087,(R (R Z7694 u98 98) u116 116),Z3087,Z3087⟩,(R Z4242 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4310 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z5439,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z7157 u122 122),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R Z3198 u64 64),(R Z7752 u98 98),(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨Z194,Z4800,Z194,Z194⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z6083 u108 108),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),Z7276,(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,Z3491⟩,⟨⟨Z383,(R Z5008 u76 76),Z383,Z383⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z6804 u88 88),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u113 Z2526 113),(R Z7490 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3688⟩,⟨⟨(R u79 Z648 79),(R Z5245 u20 20),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1628 u64 64),(R (R Z7028 u108 108) u116 116),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u102 Z2791 102),(R (R Z7592 u98 98) u108 108),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z5494,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2039,(R Z7199 u116 116),Z2039,Z2039⟩,⟨(R u128 (R u127 Z3292 127) 128),(R (R Z7831 u116 116) u122 122),(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R u65 Z239 65),Z4878,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1239 26),(R (R Z6391 u88 88) u116 116),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2326,(R Z7316 u88 88),Z2326,Z2326⟩,Z3542⟩,⟨⟨(R u65 Z440 65),(R Z5067 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1438,Z6889,Z1438,Z1438⟩,⟨(R u49 Z2545 49),(R (R Z7509 u88 88) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3735⟩,⟨⟨Z702,(R Z5309 u20 20),Z702,Z702⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7058 u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2883 u64 64),(R Z7645 u98 98),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z961,Z5650,Z961,Z961⟩,⟨(R u102 (R u100 Z2068 100) 102),Z7220,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,Z3325⟩,⟨⟨(R u102 Z291 102),(R Z4920 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1295 26),(R Z6635 u108 108),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u102 Z2376 102),(R (R Z7361 u98 98) u122 122),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3595⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5096,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1494 u95 95),(R Z6936 u98 98),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2609 49),(R (R Z7529 u88 88) u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3774⟩,⟨⟨Z718,(R (R Z5349 u22 22) u86 86),Z718,Z718⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u116 116),(R Z7093 u88 88),(R (R u100 (R Z1867 u98 98) 100) u116 116),(R (R u100 (R Z1867 u98 98) 100) u116 116)⟩,⟨(R u63 Z3019 63),(R Z7672 u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4769 u20 20),Z141,Z141⟩,⟨(R Z1048 u22 22),Z5828,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2116 106),(R Z7243 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3399⟩,⟨⟨Z349,(R (R (R Z4947 u22 22) u76 76) u86 86),Z349,Z349⟩,⟨(R u26 Z1314 26),Z6736,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7410 u88 88) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3642⟩,⟨⟨Z579,(R (R (R Z5195 u20 20) u22 22) u86 86),Z579,Z579⟩,⟨Z1529,(R Z6979 u116 116),Z1529,Z1529⟩,⟨(R u49 Z2707 49),(R (R Z7563 u88 88) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3829⟩,⟨⟨(R u79 Z744 79),(R (R Z5394 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,Z7116,Z1912,Z1912⟩,⟨(R Z3096 u64 64),(R Z7715 u116 116),(R Z3096 u64 64),(R Z3096 u64 64)⟩,(R (R Z4266 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4361,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z793 79),Z5456,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2002,(R (R Z7171 u116 116) u122 122),Z2002,Z2002⟩,⟨(R Z3203 u64 64),(R (R (R Z7762 u98 98) u108 108) u122 122),(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z4810,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z6167 u122 122),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z7287 u116 116),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3498⟩,⟨⟨(R Z400 u88 88),(R Z5030 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1395 26),(R Z6817 u122 122),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2530 113),(R (R Z7496 u88 88) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3694⟩,⟨⟨(R u79 Z659 79),(R Z5265 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u128 Z1645 128),(R Z7039 u88 88),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u63 Z2814 63),(R (R Z7596 u98 98) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4542,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z914 u90 90),Z5498,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z7205 u88 88) u98 98),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u128 (R u127 Z3296 127) 128),(R (R Z7848 u108 108) u122 122),(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨Z258,Z4891,Z258,Z258⟩,⟨Z1277,(R Z6447 u122 122),Z1277,Z1277⟩,⟨(R (R Z2344 u111 111) u125 125),Z7321,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3551⟩,⟨⟨(R u65 Z449 65),(R (R Z5073 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6901,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2549 49),(R Z7513 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3749⟩,⟨⟨Z706,(R (R Z5315 u22 22) u86 86),Z706,Z706⟩,⟨Z1782,Z7071,Z1782,Z1782⟩,⟨(R u49 Z2917 49),(R (R Z7649 u98 98) u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩,(R (R Z4054 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4743 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z998,Z5727,Z998,Z998⟩,⟨(R u100 Z2075 100),(R Z7226 u122 122),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3351⟩,⟨⟨(R u15 Z309 15),(R (R Z4931 u20 20) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1299 26),(R Z6671 u122 122),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u102 Z2382 102),Z7381,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3615⟩,⟨⟨(R u15 Z518 15),Z5127,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z6948 u88 88),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2652,(R (R Z7536 u88 88) u116 116),Z2652,Z2652⟩,Z3797⟩,⟨⟨Z722,(R (R Z5359 u22 22) u86 86),Z722,Z722⟩,⟨Z1885,(R Z7097 u98 98),Z1885,Z1885⟩,⟨(R u63 Z3031 63),(R Z7680 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4174⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4781 u20 20),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1070 u86 86),Z5833,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R Z7247 u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122)⟩,Z3434⟩,⟨⟨Z364,(R (R (R Z4951 u22 22) u76 76) u86 86),Z364,Z364⟩,⟨Z1355,(R Z6750 u88 88),Z1355,Z1355⟩,⟨(R Z2478 u64 64),(R Z7429 u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3649⟩,⟨⟨Z586,(R (R (R Z5202 u20 20) u22 22) u86 86),Z586,Z586⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6987 u108 108),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2745 113),Z7567,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3847⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5406 u22 22) u86 86),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u102 Z1954 102),Z7121,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z3127 63),(R Z7723 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4290 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4299 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),(R (R Z5412 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1965 102),(R Z7130 u98 98),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z3177,(R Z7730 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4791 u22 22) u86 86),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1129,Z5857,Z1129,Z1129⟩,⟨Z2189,(R Z7253 u98 98),Z2189,Z2189⟩,Z3460⟩,⟨⟨Z372,(R Z4962 u76 76),Z372,Z372⟩,⟨Z1366,(R Z6765 u88 88),Z1366,Z1366⟩,⟨(R u49 Z2514 49),(R Z7446 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3668⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5207 u20 20) u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6998 u98 98) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2775 u22 22),(R Z7578 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4446,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5463,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z7178 u98 98),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R (R Z3228 u122 122) u125 125),(R (R Z7768 u98 98) u122 122),(R (R Z3228 u122 122) u125 125),(R (R Z3228 u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z225 65),Z4836,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z6311 u98 98),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z7297 u98 98),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3517⟩,⟨⟨Z406,(R Z5047 u76 76),Z406,Z406⟩,⟨(R u26 Z1406 26),(R Z6828 u122 122),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2537 113),(R Z7501 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3722⟩,⟨⟨Z688,(R Z5300 u20 20),Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7046,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2866,(R (R Z7631 u116 116) u122 122),Z2866,Z2866⟩,(R (R Z3911 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4646,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),Z5504,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z2058 102),(R Z7211 u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u128 Z3316 128)⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4902,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1287,(R (R Z6557 u98 98) u116 116),Z1287,Z1287⟩,⟨Z2352,(R Z7350 u116 116),Z2352,Z2352⟩,Z3574⟩,⟨⟨(R u26 Z462 26),(R (R Z5083 u22 22) u86 86),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1465,(R Z6912 u108 108),Z1465,Z1465⟩,⟨Z2594,(R (R Z7521 u88 88) u122 122),Z2594,Z2594⟩,Z3761⟩,⟨⟨Z711,(R (R Z5325 u22 22) u86 86),Z711,Z711⟩,⟨(R u100 Z1797 100),(R (R Z7085 u88 88) u98 98),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2958 113),(R Z7659 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4752 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5749,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R Z2104 u42 42),(R Z7233 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3372⟩,⟨⟨(R u79 Z334 79),(R (R Z4936 u20 20) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1304 26),(R Z6703 u116 116),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z7397 u122 122),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3620⟩,⟨⟨(R u79 Z551 79),Z5166,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1506 26),(R (R Z6956 u88 88) u116 116),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7549 u88 88) u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3813⟩,⟨⟨(R u15 Z731 15),(R (R Z5367 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,Z7107,Z1897,Z1897⟩,⟨Z3079,(R (R Z7686 u116 116) u122 122),Z3079,Z3079⟩,(R Z4194 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4306 u22 22) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R (R Z5416 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 (R Z1972 u98 98) 102),(R Z7151 u122 122),(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z3195,(R (R Z7745 u98 98) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4796 u22 22) u86 86),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1153,Z5872,Z1153,Z1153⟩,⟨Z2211,(R Z7269 u116 116),Z2211,Z2211⟩,Z3467⟩,⟨⟨Z377,(R Z4980 u76 76),Z377,Z377⟩,⟨Z1381,(R (R Z6796 u88 88) u98 98),Z1381,Z1381⟩,⟨(R u49 Z2522 49),Z7472,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3683⟩,⟨⟨(R u79 Z645 79),(R Z5220 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,(R Z7017 u108 108),Z1606,Z1606⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7585 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3868⟩⟩,⟨⟨⟨Z35,Z4482,Z35,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z5485,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2029 u111 111) u119 119),Z7191,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u63 Z3244 63),(R (R Z7824 u108 108) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4857,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R (R Z6363 u88 88) u98 98),Z1235,Z1235⟩,⟨Z2304,(R Z7311 u88 88),Z2304,Z2304⟩,Z3536⟩,⟨⟨(R u1 Z423 1),(R Z5053 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1425,(R Z6876 u108 108),Z1425,Z1425⟩,⟨(R u49 Z2542 49),(R Z7505 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3727⟩,⟨⟨Z692,(R Z5306 u20 20),Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7054 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2875,(R Z7640 u116 116),Z2875,Z2875⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z949,Z5508,Z949,Z949⟩,⟨(R u100 Z2062 100),Z7215,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3320⟩,⟨⟨Z284,(R Z4916 u76 76),Z284,Z284⟩,⟨(R u26 Z1292 26),(R Z6599 u122 122),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z7357 u98 98) u108 108),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3589⟩,⟨⟨(R Z481 u42 42),(R (R Z5087 u22 22) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1479,(R Z6918 u88 88),Z1479,Z1479⟩,⟨(R u49 Z2598 49),(R (R (R Z7526 u88 88) u98 98) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3765⟩,⟨⟨Z715,(R (R Z5346 u22 22) u86 86),Z715,Z715⟩,⟨(R u100 Z1851 100),(R (R Z7090 u88 88) u108 108),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u26 Z2978 26),(R Z7668 u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,Z5825,Z1023,Z1023⟩,⟨(R u106 Z2112 106),(R Z7237 u122 122),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3392⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1308 26),(R Z6721 u98 98),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7401 u88 88) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3637⟩,⟨⟨Z567,Z5178,Z567,Z567⟩,⟨(R u26 Z1513 26),Z6969,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2701 49),(R (R Z7559 u88 88) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3823⟩,⟨⟨(R u15 Z741 15),(R (R Z5371 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1906 102),Z7111,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3091,(R Z7695 u98 98),Z3091,Z3091⟩,(R Z4246 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4325,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),Z5440,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 (R Z1976 u98 98) 102),(R Z7163 u108 108),(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨(R Z3199 u64 64),(R (R Z7753 u98 98) u122 122),(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4807,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z6099 u122 122),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7277 u122 122),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3493⟩,⟨⟨Z390,(R Z5009 u76 76),Z390,Z390⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z6805 u88 88) u122 122),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u113 Z2527 113),(R (R Z7491 u88 88) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3689⟩,⟨⟨(R u79 Z656 79),(R Z5255 u20 20),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1629 u64 64),(R (R Z7030 u108 108) u122 122),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u102 Z2793 102),(R Z7593 u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4522,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z5495,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2040,(R Z7202 u88 88),Z2040,Z2040⟩,⟨(R u128 (R u127 Z3293 127) 128),(R Z7832 u122 122),(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨Z244,Z4881,Z244,Z244⟩,⟨Z1254,(R Z6393 u88 88),Z1254,Z1254⟩,⟨Z2339,(R (R Z7317 u88 88) u116 116),Z2339,Z2339⟩,Z3543⟩,⟨⟨(R u65 Z441 65),(R Z5068 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6890,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2546 49),(R Z7510 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3739⟩,⟨⟨Z703,(R Z5310 u20 20),Z703,Z703⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z7067 u122 122),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2884 u64 64),(R Z7646 u98 98),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4736 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z966,Z5660,Z966,Z966⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z7222 u108 108),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,Z3326⟩,⟨⟨(R Z294 u86 86),(R (R (R (R Z4921 u20 20) u22 22) u76 76) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 Z1296 26),(R Z6643 u116 116),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z7365 u108 108),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3596⟩,⟨⟨Z512,Z5099,Z512,Z512⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z6941 u108 108),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u49 Z2610 49),(R (R (R Z7530 u88 88) u98 98) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3793⟩,⟨⟨Z719,(R (R Z5350 u22 22) u86 86),Z719,Z719⟩,⟨(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R (R Z7094 u88 88) u122 122),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116)⟩,⟨(R u63 Z3024 63),(R Z7673 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4125 u22 22) u86 86)⟩⟩,⟨⟨⟨Z146,(R Z4773 u20 20),Z146,Z146⟩,⟨Z1049,Z5829,Z1049,Z1049⟩,⟨Z2125,Z7244,Z2125,Z2125⟩,Z3417⟩,⟨⟨Z353,(R (R (R Z4948 u22 22) u76 76) u86 86),Z353,Z353⟩,⟨Z1341,Z6737,Z1341,Z1341⟩,⟨Z2454,Z7412,Z2454,Z2454⟩,Z3644⟩,⟨⟨Z580,(R (R (R Z5196 u20 20) u22 22) u86 86),Z580,Z580⟩,⟨Z1530,Z6980,Z1530,Z1530⟩,⟨(R u49 Z2719 49),(R (R Z7564 u88 88) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3830⟩,⟨⟨(R u79 Z747 79),(R (R Z5395 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R Z7117 u122 122),Z1923,Z1923⟩,⟨(R Z3097 u64 64),Z7716,(R Z3097 u64 64),(R Z3097 u64 64)⟩,(R (R Z4270 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4363,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z810 u76 76),Z5458,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2003,(R Z7172 u122 122),Z2003,Z2003⟩,⟨(R u128 Z3217 128),(R (R Z7763 u98 98) u116 116),(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨(R u1 Z211 1),Z4811,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1190,(R Z6215 u108 108),Z1190,Z1190⟩,⟨Z2248,(R Z7289 u122 122),Z2248,Z2248⟩,Z3500⟩,⟨⟨(R Z402 u88 88),(R Z5031 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1397 26),(R Z6819 u98 98),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2531 113),(R Z7497 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3697⟩,⟨⟨(R u79 Z660 79),(R Z5266 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u128 Z1648 128),Z7040,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u63 Z2815 63),(R Z7611 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4546,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z5499,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z7206 u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u128 (R u127 Z3297 127) 128),(R (R Z7852 u116 116) u122 122),(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨(R Z269 u38 38),Z4892,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1282 u90 90),(R Z6539 u98 98),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7322 u98 98),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3563⟩,⟨⟨(R u65 Z450 65),(R (R Z5075 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1445 u76 76),(R Z6903 u88 88),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2550 49),(R Z7515 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3756⟩,⟨⟨Z707,(R (R Z5316 u22 22) u86 86),Z707,Z707⟩,⟨Z1783,(R Z7081 u122 122),Z1783,Z1783⟩,⟨(R u49 Z2920 49),(R Z7650 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R (R Z4057 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4745 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z999,Z5738,Z999,Z999⟩,⟨Z2083,Z7227,Z2083,Z2083⟩,Z3352⟩,⟨⟨(R u15 Z314 15),(R (R Z4932 u20 20) u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u26 Z1300 26),(R Z6675 u108 108),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u102 Z2383 102),(R (R Z7389 u108 108) u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3616⟩,⟨⟨(R u15 Z519 15),Z5135,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1500,(R (R Z6949 u88 88) u98 98),Z1500,Z1500⟩,⟨Z2658,(R Z7537 u88 88),Z2658,Z2658⟩,Z3799⟩,⟨⟨Z723,(R (R Z5360 u22 22) u86 86),Z723,Z723⟩,⟨Z1886,Z7100,Z1886,Z1886⟩,⟨(R u63 Z3036 63),(R (R Z7681 u108 108) u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4178⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4784 u22 22) u86 86),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1071 u86 86),Z5835,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z7249 u98 98),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,Z3437⟩,⟨⟨Z365,(R Z4955 u76 76),Z365,Z365⟩,⟨Z1356,Z6752,Z1356,Z1356⟩,⟨(R Z2479 u64 64),Z7432,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3651⟩,⟨⟨Z588,(R (R (R Z5203 u20 20) u22 22) u86 86),Z588,Z588⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6989 u116 116),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2753,Z7571,Z2753,Z2753⟩,Z3848⟩,⟨⟨Z758,(R (R Z5408 u22 22) u86 86),Z758,Z758⟩,⟨(R u102 Z1958 102),(R Z7123 u108 108),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z3128 63),(R (R Z7724 u108 108) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4291 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4300 u22 22) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z763 15),(R (R Z5413 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1966 102),(R (R Z7134 u98 98) u116 116),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z3182,(R (R Z7731 u116 116) u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z4793 u22 22) u86 86),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1130,Z5860,Z1130,Z1130⟩,⟨Z2191,(R (R Z7254 u98 98) u116 116),Z2191,Z2191⟩,Z3463⟩,⟨⟨Z373,(R Z4963 u76 76),Z373,Z373⟩,⟨Z1369,(R Z6793 u88 88),Z1369,Z1369⟩,⟨(R u49 Z2515 49),(R (R Z7450 u98 98) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3670⟩,⟨⟨(R u15 Z630 15),(R Z5211 u20 20),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6999 u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7581,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4454,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5482,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u111 111),Z7181,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u63 Z3237 63),(R (R Z7788 u108 108) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4853,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z6353 u88 88),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z7308 u88 88),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3519⟩,⟨⟨(R u1 Z408 1),(R Z5048 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1407 26),(R Z6829 u98 98),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2538 113),(R (R Z7502 u88 88) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3724⟩,⟨⟨Z689,(R Z5301 u20 20),Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7048 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2869,(R Z7632 u122 122),Z2869,Z2869⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4678,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z941 u20 20),Z5505,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z2059 102),(R (R Z7212 u88 88) u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3317⟩,⟨⟨Z275,(R (R (R Z4905 u22 22) u76 76) u86 86),Z275,Z275⟩,⟨(R u26 Z1289 26),(R (R Z6559 u98 98) u116 116),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2358,(R Z7352 u122 122),Z2358,Z2358⟩,Z3575⟩,⟨⟨(R u26 Z465 26),(R (R Z5084 u22 22) u86 86),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1470,(R Z6914 u116 116),Z1470,Z1470⟩,⟨(R u49 Z2595 49),(R (R Z7522 u88 88) u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3762⟩,⟨⟨Z712,(R (R Z5326 u22 22) u86 86),Z712,Z712⟩,⟨(R u100 Z1799 100),(R Z7086 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2961 u122 122) u123 123) u125 125),(R Z7662 u108 108),(R (R (R Z2961 u122 122) u123 123) u125 125),(R (R (R Z2961 u122 122) u123 123) u125 125)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4753,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5750,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R Z2108 u42 42),Z7234,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3375⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1305 26),(R (R Z6707 u116 116) u122 122),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z7398 u88 88),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3632⟩,⟨⟨(R u79 Z555 79),Z5167,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1507 26),(R Z6957 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z7551 u88 88) u122 122),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3814⟩,⟨⟨(R u15 Z734 15),(R (R Z5368 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1899 102),(R Z7108 u98 98),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3085,(R Z7687 u122 122),Z3085,Z3085⟩,(R Z4206 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4307 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R (R Z5417 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 (R Z1973 u98 98) 102),(R Z7155 u116 116),(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨Z3196,(R (R Z7749 u98 98) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4797 u22 22) u86 86),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1154,(R Z6027 u122 122),Z1154,Z1154⟩,⟨Z2214,(R Z7273 u108 108),Z2214,Z2214⟩,Z3488⟩,⟨⟨Z378,(R Z4988 u76 76),Z378,Z378⟩,⟨(R Z1388 u95 95),(R (R Z6801 u88 88) u108 108),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2524 49),(R Z7486 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3684⟩,⟨⟨(R u79 Z646 79),(R Z5236 u20 20),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1617,Z7020,Z1617,Z1617⟩,⟨(R u102 Z2782 102),(R Z7587 u122 122),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4490,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5486,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2030,(R Z7192 u98 98),Z2030,Z2030⟩,⟨(R (R u63 Z3247 63) u64 64),(R Z7825 u108 108),(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨(R u65 Z237 65),Z4858,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),(R (R Z6383 u88 88) u108 108),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2318,(R Z7313 u88 88),Z2318,Z2318⟩,Z3539⟩,⟨⟨(R u65 Z434 65),(R Z5054 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1427,(R Z6883 u122 122),Z1427,Z1427⟩,⟨(R u49 Z2543 49),(R (R Z7507 u88 88) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3729⟩,⟨⟨Z693,(R Z5307 u20 20),Z693,Z693⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z7056,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2878,(R Z7642 u122 122),Z2878,Z2878⟩,Z4002⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4714,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z951,Z5605,Z951,Z951⟩,⟨Z2065,Z7216,Z2065,Z2065⟩,Z3322⟩,⟨⟨(R u102 Z286 102),(R Z4917 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1293 26),(R Z6611 u108 108),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z7359 u98 98) u116 116),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3591⟩,⟨⟨(R u106 Z492 106),Z5091,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1481,(R Z6922 u98 98),Z1481,Z1481⟩,⟨(R u49 Z2607 49),(R (R Z7527 u88 88) u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3767⟩,⟨⟨Z716,(R (R Z5347 u22 22) u86 86),Z716,Z716⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),(R Z7091 u88 88),(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116)⟩,⟨(R u26 Z2983 26),(R Z7670 u116 116),(R u26 Z2983 26),(R u26 Z2983 26)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1038,Z5826,Z1038,Z1038⟩,⟨(R u106 Z2113 106),(R Z7238 u98 98),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3395⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1310 26),Z6731,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7406 u88 88) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3639⟩,⟨⟨Z574,Z5187,Z574,Z574⟩,⟨Z1516,(R Z6970 u122 122),Z1516,Z1516⟩,⟨(R u49 Z2705 49),(R (R (R Z7560 u88 88) u108 108) u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3826⟩,⟨⟨(R u79 Z742 79),(R (R Z5372 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1907 102),(R Z7113 u108 108),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z3093 u64 64),(R (R Z7696 u98 98) u122 122),(R Z3093 u64 64),(R Z3093 u64 64)⟩,(R (R Z4254 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z5441,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,(R (R Z7166 u108 108) u122 122),Z1977,Z1977⟩,⟨(R Z3200 u64 64),(R (R (R Z7760 u98 98) u108 108) u116 116),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨(R u1 Z199 1),Z4808,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z6113 u88 88),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R Z7284 u108 108) u116 116),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,Z3495⟩,⟨⟨Z392,(R Z5010 u76 76),Z392,Z392⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z6808 u98 98),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u113 Z2528 113),(R Z7493 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3690⟩,⟨⟨(R u79 Z657 79),(R Z5262 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1630 u64 64),(R (R Z7035 u116 116) u122 122),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u102 Z2796 102),(R (R Z7594 u98 98) u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4530,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z912 u86 86) u90 90),Z5496,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z2050,(R Z7203 u88 88),Z2050,Z2050⟩,⟨(R u128 (R u127 Z3294 127) 128),(R (R Z7846 u108 108) u116 116),(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨Z247,Z4889,Z247,Z247⟩,⟨Z1273,(R (R Z6397 u88 88) u122 122),Z1273,Z1273⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z7318 u88 88),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3546⟩,⟨⟨(R u65 Z446 65),(R Z5069 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1442 u90 90),(R Z6896 u108 108),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2547 49),(R (R Z7511 u88 88) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3745⟩,⟨⟨Z704,(R Z5311 u20 20),Z704,Z704⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z7068 u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u128 Z2899 128),(R (R Z7647 u98 98) u108 108),(R u128 Z2899 128),(R u128 Z2899 128)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4738 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z967,Z5662,Z967,Z967⟩,⟨(R u102 Z2072 102),Z7223,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3327⟩,⟨⟨(R u15 Z302 15),(R (R Z4922 u20 20) u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1297 26),(R Z6651 u122 122),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u106 Z2380 106),(R Z7378 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3613⟩,⟨⟨(R u15 Z513 15),Z5100,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z6946 u88 88),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u113 Z2636 113),(R (R Z7534 u88 88) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3794⟩,⟨⟨Z720,(R (R Z5351 u22 22) u86 86),Z720,Z720⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),Z7095,(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116)⟩,⟨(R u63 Z3025 63),(R Z7678 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨Z152,(R Z4776 u20 20),Z152,Z152⟩,⟨Z1063,Z5830,Z1063,Z1063⟩,⟨Z2135,(R Z7245 u116 116),Z2135,Z2135⟩,Z3420⟩,⟨⟨Z354,(R (R (R Z4949 u22 22) u76 76) u86 86),Z354,Z354⟩,⟨Z1349,(R Z6738 u98 98),Z1349,Z1349⟩,⟨Z2465,(R Z7413 u98 98),Z2465,Z2465⟩,Z3645⟩,⟨⟨Z581,(R (R (R Z5197 u20 20) u22 22) u86 86),Z581,Z581⟩,⟨Z1536,(R Z6981 u122 122),Z1536,Z1536⟩,⟨(R u113 Z2732 113),(R (R (R Z7565 u88 88) u116 116) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3831⟩,⟨⟨(R u79 Z748 79),(R (R Z5404 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1952 102),(R Z7118 u98 98),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R (R (R Z3121 u108 108) u116 116) u122 122) u123 123),(R Z7717 u122 122),(R (R (R (R Z3121 u108 108) u116 116) u122 122) u123 123),(R (R (R (R Z3121 u108 108) u116 116) u122 122) u123 123)⟩,(R (R Z4282 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4365,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z5460,Z811,Z811⟩,⟨Z2004,(R Z7174 u88 88),Z2004,Z2004⟩,⟨(R u128 Z3218 128),(R (R Z7765 u98 98) u122 122),(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨(R u1 Z212 1),Z4812,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1191,(R Z6223 u116 116),Z1191,Z1191⟩,⟨Z2249,(R Z7290 u116 116),Z2249,Z2249⟩,Z3501⟩,⟨⟨(R Z403 u88 88),(R Z5032 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1398 26),(R Z6824 u108 108),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2533 113),(R (R Z7498 u88 88) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3703⟩,⟨⟨Z671,(R Z5288 u20 20),Z671,Z671⟩,⟨(R (R Z1653 u88 88) u95 95),Z7041,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u63 Z2826 63),(R Z7617 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4634,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,Z5500,Z917,Z917⟩,⟨(R Z2055 u36 36),(R Z7207 u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4898,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1283 u90 90),(R Z6543 u98 98),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7331 u122 122),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3564⟩,⟨⟨(R u65 Z452 65),(R (R Z5077 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6906,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2551 49),(R Z7518 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3758⟩,⟨⟨Z708,(R (R Z5319 u22 22) u86 86),Z708,Z708⟩,⟨(R Z1788 u36 36),(R Z7082 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2921 49),(R (R Z7651 u98 98) u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4747 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1004,Z5740,Z1004,Z1004⟩,⟨Z2095,(R Z7228 u98 98),Z2095,Z2095⟩,Z3353⟩,⟨⟨(R u15 Z320 15),(R (R Z4933 u20 20) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1301 26),(R (R Z6679 u108 108) u116 116),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2384,(R Z7390 u108 108),Z2384,Z2384⟩,Z3617⟩,⟨⟨(R u15 Z524 15),Z5137,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1501 26),(R Z6951 u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2668 u36 36),(R (R Z7538 u88 88) u122 122),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3800⟩,⟨⟨(R u15 Z726 15),(R (R Z5361 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),(R Z7102 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3037 63),(R Z7682 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R (R Z4189 u20 20) u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4786 u22 22) u86 86),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1072 u86 86),Z5853,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R Z7250 u98 98),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122)⟩,Z3452⟩,⟨⟨Z366,(R Z4958 u76 76),Z366,Z366⟩,⟨Z1361,Z6753,Z1361,Z1361⟩,⟨(R (R Z2502 u108 108) u111 111),(R Z7441 u116 116),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3661⟩,⟨⟨Z590,(R (R (R Z5204 u20 20) u22 22) u86 86),Z590,Z590⟩,⟨(R Z1549 u90 90),(R Z6993 u98 98),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2755,(R Z7573 u108 108),Z2755,Z2755⟩,Z3854⟩,⟨⟨(R u15 Z759 15),(R (R Z5409 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1959 102),(R Z7125 u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3136 63),(R (R Z7726 u108 108) u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4294 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24514 ok24514)
