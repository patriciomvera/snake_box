import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s35219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 90167201792036) (lf 57349)) (node (lf 774711505958748292) (lf 954857684640038928) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 47834058006599) (lf 927837185985019950) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194665) (lf 111063493083210) (lf 7584194665) (lf 7584194665))) (node (node (lf 22541666230281) (lf 107213926793232) (lf 8560136024794692288562) (lf 22541666230281)) (node (lf 129204227498123) (lf 1080949679992307736) (lf 129204227498123) (lf 129204227498123)) (node (lf 133605361361107) (lf 1080983764853276744) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259515496) (lf 7305712368694143107080) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570207763) (lf 1135014319756378152) (lf 9002956967253887303740) (lf 5570207763)) (node (lf 7583670289) (lf 783712100559470620) (lf 7583670289) (lf 7583670289)) (node (lf 8389369947) (lf 765693306889125908) (lf 8389369947) (lf 8389369947)) (node (lf 2023615) (lf 828760197366693900) (lf 2023615) (lf 2023615))) (node (node (lf 12550627475) (lf 954876383787122766) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 1116985074618269736) (lf 1531963) (lf 1531963)) (node (lf 15503777959) (lf 93465736896554) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 891794094777991188) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3309929) (lf 765703203366191142) (lf 1597575)) (node (lf 100616656707719) (lf 100059182432272) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 9298122879135705120814) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577880275) (lf 1099005865245966440) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885804043) (lf 119859854393360) (lf 1098976173398655026) (lf 2885804043)) (node (lf 33538124898317) (lf 1080958476085461016) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158293) (lf 134153237332063) (lf 64327135158293) (lf 64327135158293)) (node (lf 1121531563521933496) (lf 846751502910849032) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 46731190542357) (lf 878301994572759086) (lf 1098989367538040900) (lf 46731190542357)) (node (lf 133602945163411) (lf 7822257242551085383708) (lf 133602945163411) (lf 133602945163411)) (node (lf 942187) (lf 105013293449236) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 909804095509397516) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 1117012567442522202) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 9150666016837537234984) (lf 138001260109995) (lf 138001260109995)) (node (lf 132506789388457) (lf 108864470450246) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440955) (lf 9002956945263654748180) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3342709) (lf 1044926380263669798) (lf 4630683653)) (node (lf 2751766537) (lf 1080966172666970128) (lf 2751766537) (lf 2751766537)) (node (lf 7315480589) (lf 131948912115764) (lf 7315480589) (lf 7315480589)) (node (lf 139104933028083) (lf 666607516205088776) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3020038157) (lf 117658683621400) (lf 12348915780) (lf 3020038157)) (node (lf 103365704237220) (lf 131948911951896) (lf 103365704237220) (lf 103365704237220)) (node (lf 12618104422856248573974) (lf 891787499385962504) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 909801897694150664) (lf 2072701) (lf 2072701))) (node (node (lf 116558702747780) (lf 1135002774548742190) (lf 108858899660870) (lf 116558702747780)) (node (lf 64324987297813) (lf 7895981175048344272936) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990819) (lf 90166329573412) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 1098955282677858316) (lf 3375385) (lf 3375385))) (node (node (lf 188431) (lf 131948911722512) (lf 188431) (lf 188431)) (node (lf 4094074925) (lf 1080958476085526572) (lf 4094074925) (lf 4094074925)) (node (lf 16040943787) (lf 103360469106748) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 7305676355290286866468) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 1098971775351947306) (lf 11208302727)) (node (lf 1044928033423917192) (lf 1080980466318344208) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893197967) (lf 1080963973643829302) (lf 13893197967) (lf 13893197967)) (node (lf 8121147479) (lf 738665112927502344) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 954870333855924252) (lf 127555697737832) (lf 5301723143)) (node (lf 131403384938639) (lf 756690502795198492) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133398278171) (lf 860290892316508172) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105000128700) (lf 666609715228344332) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1261025489527685140) (lf 1080971125167358006) (lf 1099005860212703324) (lf 1261025489527685140)) (node (lf 135802102669479) (lf 837761893560385576) (lf 135802102669479) (lf 135802102669479)) (node (lf 134155989721252) (lf 1044926379995160614) (lf 134155989721252) (lf 134155989721252)) (node (lf 3490079) (lf 801722102096216084) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 92362466721808) (lf 319523) (lf 319523)) (node (lf 1564859) (lf 9298239971626505338924) (lf 1564859) (lf 1564859)) (node (lf 7449731119) (lf 7248535620) (lf 7449731119) (lf 7449731119)) (node (lf 3162451) (lf 101166076362788) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 90119) (lf 3178845) (lf 891802893421166628) (lf 90119)) (node (lf 1026915284114751620) (lf 1116987273641295888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 1080959575597318190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194345) (lf 1044950569250971730) (lf 16175194345) (lf 16175194345))) (node (node (lf 79790579942186610048679940) (lf 13086654480) (lf 945853783786160178) (lf 79790579942186610048679940)) (node (lf 8633913991695816810658) (lf 92362466721816) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605361344659) (lf 8043744299713359953998) (lf 133605361344659) (lf 133605361344659)) (node (lf 1693423836756623464) (lf 9002812823478508863496) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10403094675) (lf 819749701120606252) (lf 1044938474891575356) (lf 10403094675)) (node (lf 11216124825265393434640) (lf 7822203199355556839452) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 6241820701) (lf 860290892853379092) (lf 6241820701) (lf 6241820701)) (node (lf 8658067569) (lf 101164465553420) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 1117005970372755534) (lf 14698373275) (lf 14698373275)) (node (lf 67623924949035) (lf 9150512894450206359592) (lf 67623924949035) (lf 67623924949035)) (node (lf 66528037642281) (lf 105015306387506) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 1044916484390289428) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3244397) (lf 7453331373773036159014) (lf 1335443)) (node (lf 6715398561535624495238) (lf 116553870114832) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6107521035) (lf 9298239972726016966702) (lf 6107521035) (lf 6107521035)) (node (lf 16309182643) (lf 6051162634893771505672) (lf 16309182643) (lf 16309182643))) (node (node (lf 9597722763) (lf 138549404860432) (lf 103366441599036) (lf 9597722763)) (node (lf 3020201997) (lf 819750793317302296) (lf 3020201997) (lf 3020201997)) (node (lf 64327135043605) (lf 860277697908342792) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255266875) (lf 909801896486141960) (lf 8255266875) (lf 8255266875))) (node (node (lf 83418980732527781374738436) (lf 107214061240366) (lf 1098993765584617540) (lf 83418980732527781374738436)) (node (lf 1089971177395601554) (lf 981870486714122268) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1925349) (lf 860285396368900132) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 1098955282677530636) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 85763786211344) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 6715398563727063498796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9150666052579048063144) (lf 115461540216914) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3350935) (lf 1044916484659019796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 101166479147050) (lf 11074084997)) (node (lf 101716168335525) (lf 116553870278672) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315628045) (lf 1117005965339246644) (lf 7315628045) (lf 7315628045)) (node (lf 139104933028053) (lf 8559955857719852957704) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 95118293049477) (lf 136347495194648) (lf 1044943977549987910) (lf 95118293049477)) (node (lf 103365704188044) (lf 116553870278680) (lf 103365704188044) (lf 103365704188044)) (node (lf 16577650887) (lf 945830694914506760) (lf 16577650887) (lf 16577650887)) (node (lf 68727329366109) (lf 8560235080896750436360) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 13086818356) (lf 1098987168515063878) (lf 3691192343)) (node (lf 11363716799950764670996) (lf 783718697629237288) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 7852597349) (lf 90167202013220) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 738671707312914452) (lf 3490073) (lf 3490073))) (node (node (lf 1269903) (lf 774704900767711248) (lf 1269903) (lf 1269903)) (node (lf 8389107757) (lf 7896026213243641315372) (lf 8389107757) (lf 8389107757)) (node (lf 1126030764498567338) (lf 1098983325056270396) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3342663) (lf 6936777502612443775012) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 909820590465564714) (lf 11208417415)) (node (lf 1400875) (lf 1080981565829988368) (lf 1400875) (lf 1400875)) (node (lf 1071970524325265550) (lf 1080966172667084858) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130791) (lf 747672311108517896) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 1116999920441557020) (lf 945859281344299068) (lf 11745222791)) (node (lf 1071961176664227982) (lf 8855193845887406506012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855819) (lf 909832137485139980) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 6272631652368769122316) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 954870335869190202) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 1080956277062271016) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047274535) (lf 105015709876266) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 9002812830075578630164) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 927833887449874448) (lf 1368227) (lf 1368227)) (node (lf 175930450870304) (lf 954858784151732270) (lf 175930450870304) (lf 175930450870304)) (node (lf 16175194319) (lf 945864786217418822) (lf 16175194319) (lf 16175194319)) (node (lf 3293523) (lf 846766894463025188) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 945846087875969060) (lf 1106053)) (node (lf 56628540203047) (lf 837765192095219728) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575865442498) (lf 8043708253324154880046) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852679219) (lf 127556167467100) (lf 7852679219) (lf 7852679219))) (node (node (lf 9195012228) (lf 10939334672) (lf 1098976173398458418) (lf 9195012228)) (node (lf 1417261) (lf 981877083783626776) (lf 1417261) (lf 1417261)) (node (lf 8929206032956583854226) (lf 9298239993616737894484) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775554745) (lf 909828288926007304) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161207443) (lf 981879287706239020) (lf 945864778902454340) (lf 14161207443)) (node (lf 32439150206995) (lf 9297942725255005323292) (lf 32439150206995) (lf 32439150206995)) (node (lf 778331) (lf 891794096455729172) (lf 778331) (lf 778331)) (node (lf 1056881) (lf 101164465881100) (lf 1056881) (lf 1056881))) (node (node (lf 18143888187405) (lf 1080980471888609364) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104750433446215706) (lf 8855392010868080934952) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 108807456308923179341512744) (lf 105015306584114) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326259) (lf 891794096254402580) (lf 3326259) (lf 3326259)))) (node (node (node (lf 872488965) (lf 3285391) (lf 891803990382641190) (lf 872488965)) (node (lf 8486322024707295297670) (lf 136347495333904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 1080963973643681844) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727597867093) (lf 7305541231908302716936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476787339) (lf 94568939094040) (lf 1044938479991849020) (lf 11476787339)) (node (lf 7315234829) (lf 954858784151683096) (lf 7315234829) (lf 7315234829)) (node (lf 16443416787) (lf 860285394489851912) (lf 16443416787) (lf 16443416787)) (node (lf 16980599003) (lf 74774039003144) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980840616371656237060) (lf 954870335063883822) (lf 127550597431364) (lf 83418980840616371656237060)) (node (lf 33538661834773) (lf 9298113862040845713436) (lf 33538661834773) (lf 33538661834773)) (node (lf 1925351) (lf 105014366863396) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 909804096717406220) (lf 3440913) (lf 3440913))) (node (node (lf 86321998758028) (lf 3489857552) (lf 86321998758028) (lf 86321998758028)) (node (lf 1548349) (lf 7822203208151649861676) (lf 1548349) (lf 1548349)) (node (lf 1117024664621449384) (lf 12819300460) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3473729) (lf 6936723459416915230756) (lf 3473729) (lf 3473729)))) (node (node (node (lf 738671712145571973) (lf 3539321) (lf 8560136020396645777450) (lf 738671712145571973)) (node (lf 128105521160359) (lf 136347495497744) (lf 128105521160359) (lf 128105521160359)) (node (lf 1495254456089477132) (lf 1135023662652096564) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1135043461982863588) (lf 6272631650169745866760) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 94568470126730) (lf 138551552344088) (lf 111063023190090) (lf 94568470126730)) (node (lf 3154436111) (lf 1080980466318344216) (lf 3154436111) (lf 3154436111)) (node (lf 1761493) (lf 105012488142856) (lf 1761493) (lf 1761493)) (node (lf 114852675792889672658419804) (lf 74774039199752) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429642899) (lf 131954482479156) (lf 1098989367538188362) (lf 14429642899)) (node (lf 1396146124410372118) (lf 7600842277067709333544) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 7315693637) (lf 846767995786592294) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 8560027921910960783380) (lf 3440925) (lf 3440925))) (node (node (lf 104463940632718) (lf 85766739034128) (lf 104463940632718) (lf 104463940632718)) (node (lf 103916399599773) (lf 954857684640268332) (lf 103916399599773) (lf 103916399599773)) (node (lf 8389500973) (lf 111057050353732) (lf 8389500973) (lf 8389500973)) (node (lf 3391821) (lf 8560090981101837107236) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 10938941456) (lf 101167015690290) (lf 1122313)) (node (lf 90068884532267570048622626) (lf 1135026961187029008) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 50033618231379) (lf 9298239979323086733370) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 6936741458422261956616) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973581) (lf 107213658423336) (lf 1098981670956597308) (lf 1140973581)) (node (lf 7583686701) (lf 6862963500321660567580) (lf 7583686701) (lf 7583686701)) (node (lf 137453652033738) (lf 1044940126306500620) (lf 137453652033738) (lf 137453652033738)) (node (lf 1007727) (lf 7305649320498383061004) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 113262784528456) (lf 6107144219) (lf 6107144219)) (node (lf 9076653869361651826838) (lf 7896044225443127574568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040927463) (lf 891806191083634730) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 101165002620948) (lf 3162407) (lf 3162407))) (node (node (lf 88253503491431971867082756) (lf 1080956277062172688) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 614467) (lf 1116988373152989230) (lf 614467) (lf 614467)) (node (lf 16040911055) (lf 1044943972181205062) (lf 16040911055) (lf 16040911055)) (node (lf 3490133) (lf 8560136017098110894116) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1044925280752042020) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 963865983540641808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 8855392014166615818286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577896691) (lf 134153237332060) (lf 16577896691) (lf 16577896691))) (node (node (lf 11275411588) (lf 116559171977232) (lf 9002902918560800620594) (lf 11275411588)) (node (lf 7315234859) (lf 783720896249823256) (lf 7315234859) (lf 7315234859)) (node (lf 64327672045651) (lf 9298276037806919712880) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114409) (lf 101164197445640) (lf 16712114409) (lf 16712114409))) (node (node (lf 7748434236364146507923) (lf 1135014320024813612) (lf 945866977925742660) (lf 7748434236364146507923)) (node (lf 92487031301390908245950482) (lf 1080949679992504348) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 876645) (lf 105013293318164) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 846753701934104588) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569877) (lf 1080981571400237142) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393267) (lf 8855401018067335692328) (lf 138001394393267) (lf 138001394393267)) (node (lf 136905372803303) (lf 1098983324385181746) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506487) (lf 909808494763917332) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1098969576328691750) (lf 1409392645)) (node (lf 57727112241189) (lf 1080963973643681808) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315480645) (lf 1080966172666970164) (lf 7315480645) (lf 7315480645)) (node (lf 112434676557187077582389332) (lf 630578721870413832) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624500363) (lf 13086654488) (lf 111063023042628) (lf 13624500363)) (node (lf 95119232770189) (lf 1116988373152940056) (lf 95119232770189) (lf 95119232770189)) (node (lf 134154714497172) (lf 846751503112175624) (lf 134154714497172) (lf 134154714497172)) (node (lf 16846250203) (lf 891787499184635912) (lf 16846250203) (lf 16846250203))) (node (node (lf 954848892909928580) (lf 1080959579020197934) (lf 909835983628353606) (lf 954848892909928580)) (node (lf 64324987412501) (lf 774711498374479912) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990891) (lf 909832139095752740) (lf 1990891) (lf 1990891)) (node (lf 3227925) (lf 1044912086343974924) (lf 3227925) (lf 3227925))) (node (node (lf 270359) (lf 113254932348944) (lf 270359) (lf 270359)) (node (lf 8389107771) (lf 9297942734051098345516) (lf 8389107771) (lf 8389107771)) (node (lf 7315742763) (lf 103360468910140) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 747687705345048612) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 909820588183814186) (lf 4764803079)) (node (lf 128104447385737) (lf 1117005965339246608) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322920488879339945998) (lf 1117024657037197364) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135043461982748884) (lf 738665110243147784) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1140973575) (lf 783712101566103580) (lf 115461069832274) (lf 1140973575)) (node (lf 11142328842320922066958) (lf 1117024657037197336) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16644751572) (lf 860277698176778252) (lf 16644751572) (lf 16644751572)) (node (lf 114852565098911132447113276) (lf 1098953083654602760) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 963870385950048390) (lf 107214598111286) (lf 1098993765584699474) (lf 963870385950048390)) (node (lf 101717107957927) (lf 8855220874082240544808) (lf 101717107957927) (lf 101717107957927)) (node (lf 6778560549) (lf 909818390569893926) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 828755799856988180) (lf 3359007) (lf 3359007))) (node (node (lf 2214797329) (lf 1116978477548142608) (lf 2214797329) (lf 2214797329)) (node (lf 103916332482716) (lf 8855392013067104190508) (lf 103916332482716) (lf 103916332482716)) (node (lf 7584211047) (lf 6376095812) (lf 7584211047) (lf 7584211047)) (node (lf 3440975) (lf 101166076166180) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40133852209159) (lf 92369915805712) (lf 1098979476094484530) (lf 40133852209159)) (node (lf 96218878664843) (lf 756690501989793816) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438002440724053245970) (lf 981901273039798344) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9150697582724241866934) (lf 8560054936911655288840) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 2214731785) (lf 927848736896958504) (lf 9002902924058358759484) (lf 2214731785)) (node (lf 7583686673) (lf 7895981168451274506268) (lf 7583686673) (lf 7583686673)) (node (lf 1126020317460381850) (lf 860277698713649172) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056439) (lf 747674511205515276) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 119859854393416) (lf 10537361555) (lf 10537361555)) (node (lf 136351858475176) (lf 954855485617012776) (lf 136351858475176) (lf 136351858475176)) (node (lf 16040911047) (lf 105014769713194) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 846758099980615700) (lf 3326247) (lf 3326247))) (node (node (lf 95119098552453) (lf 94561490010128) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 837765193034842158) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 945866978798223434) (lf 1974385) (lf 1974385)) (node (lf 3490135) (lf 909817289648930852) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90117) (lf 3473755) (lf 1098968476817063972) (lf 90117)) (node (lf 1026915284316102818) (lf 963864884028997648) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 98531217821735768226848834) (lf 954858784151896110) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8657969261) (lf 111057922941002) (lf 8657969261) (lf 8657969261))) (node (node (lf 40133852274697) (lf 95668450738192) (lf 846774593728774194) (lf 40133852274697)) (node (lf 102816082649227) (lf 1116978477548142616) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 1117024657037197384) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515496) (lf 801715506637062152) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570256915) (lf 783720904101576748) (lf 1044938474623041596) (lf 5570256915)) (node (lf 335889) (lf 6862972507520915324956) (lf 335889) (lf 335889)) (node (lf 6241869853) (lf 860285395295158292) (lf 6241869853) (lf 6241869853)) (node (lf 1958079) (lf 8560090967907697573900) (lf 1958079) (lf 1958079))) (node (node (lf 14698111123) (lf 963883583041880142) (lf 14698111123) (lf 14698111123)) (node (lf 33539064487979) (lf 1134999473396187176) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908841) (lf 1098983323848310826) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 909808493555908628) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204363) (lf 3342697) (lf 6936777503711955402790) (lf 1204363)) (node (lf 127005875314855) (lf 102258474123280) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 9150566940944269787182) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 134153237332076) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033287691) (lf 131952334995472) (lf 1044932977333436466) (lf 5033287691)) (node (lf 59927477723179) (lf 1116987273641295896) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045637) (lf 860264503768612872) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 8560136001704948105224) (lf 2056315) (lf 2056315))) (node (node (lf 29138736029701) (lf 837765199141748782) (lf 115454895603780) (lf 29138736029701)) (node (lf 133603213598867) (lf 8855274910680699322396) (lf 133603213598867) (lf 133603213598867)) (node (lf 876611) (lf 81371108990996) (lf 876611) (lf 876611)) (node (lf 3211529) (lf 76971988516876) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 1135026965952036954) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260109979) (lf 9298239969427482083368) (lf 138001260109979) (lf 138001260109979)) (node (lf 136904835899561) (lf 108863999959110) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506491) (lf 1044916484390486036) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 9003056034351061729318) (lf 4630814725)) (node (lf 7046766629) (lf 1116994970222805008) (lf 7046766629) (lf 7046766629)) (node (lf 7315628101) (lf 136347495497780) (lf 7315628101) (lf 7315628101)) (node (lf 136905641320661) (lf 7305577260705321746440) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3020136461) (lf 117660831105048) (lf 134152767569988) (lf 3020136461)) (node (lf 95119165653132) (lf 136347495333912) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134471) (lf 909832137216704520) (lf 14430134471) (lf 14430134471)) (node (lf 68727732084845) (lf 8560199052099731406856) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 1135014320159031342) (lf 1098987168514932806) (lf 1237015)) (node (lf 11363464594523139899412) (lf 8855211866882985787432) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8929278100447367282850) (lf 1044940127917113380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 6567779561946705330196) (lf 3408153) (lf 3408153))) (node (node (lf 778263) (lf 136347495104528) (lf 778263) (lf 778263)) (node (lf 4094074909) (lf 1116987273641361452) (lf 4094074909) (lf 4094074909)) (node (lf 16846250187) (lf 1044940129527726140) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 8560054952304818077732) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 891806190882308138) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 1117009263874179088) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040714439) (lf 8855392018564662329398) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 9002749773083725561864) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 963877533110681628) (lf 134152767570028) (lf 5301985295)) (node (lf 855780147877691534) (lf 6862945485923151052828) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961290) (lf 105012756250636) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105000128700) (lf 666609716838957068) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1261021641035644936) (lf 1135014320695902262) (lf 134148204101724) (lf 1261021641035644936)) (node (lf 135802102669463) (lf 92363808997416) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892455) (lf 105014501408806) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 7305712375291212873748) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 819747494782369808) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 837765192095268910) (lf 1564855) (lf 1564855)) (node (lf 110620845065368920025317422) (lf 134153237332036) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3195219) (lf 1044936279626416164) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 155655) (lf 3293533) (lf 9002902910864219226148) (lf 155655)) (node (lf 1368103) (lf 1135001672419213328) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 1116988373153153070) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175186152) (lf 115461539594322) (lf 16175186152) (lf 16175186152))) (node (node (lf 79791760605864921497911300) (lf 107214597963792) (lf 97862709444658) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 927833887449874456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206034056162730178) (lf 9298239990318203011150) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1693423836756607080) (lf 846777894142705672) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 12013707411) (lf 837764099630121004) (lf 9003056046445689634876) (lf 12013707411)) (node (lf 1466419) (lf 7895990175650529263644) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 105013293121556) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056893) (lf 891813890684928012) (lf 1056893) (lf 1056893))) (node (node (lf 8043618171440365453450) (lf 1135020368882270286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11584825526706189451290) (lf 9298086847040151207976) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 62129453998121) (lf 97862910771250) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162419) (lf 81371108769812) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597587) (lf 3309933) (lf 846767995585265702) (lf 1597587)) (node (lf 8486322024707362447522) (lf 117653515960336) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 9298276001523035996206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056519836713138) (lf 828739306377019400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403029131) (lf 138551552344080) (lf 891816092660973628) (lf 10403029131)) (node (lf 7315234853) (lf 837765192095219736) (lf 7315234853) (lf 7315234853)) (node (lf 12544308438262509879364) (lf 747672311309844488) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8255135803) (lf 945830694041976840) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840616371656237074) (lf 927837191689322542) (lf 127550328897604) (lf 83418980840616371656237074)) (node (lf 1089973376418857106) (lf 1080949679992668188) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990885) (lf 105015709827108) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 891789698207891468) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 92361661284368) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 6862972516317008347180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1080992019110461608) (lf 12819300444) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375425) (lf 9003056024455457079316) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 846770192997908522) (lf 10000375941)) (node (lf 92919941079177) (lf 117653516124176) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495254456089526340) (lf 963886874261880884) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 136905641205973) (lf 666607518889443336) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 774704907278172292) (lf 136350381572120) (lf 108864000065606) (lf 774704907278172292)) (node (lf 1433647) (lf 131948912115736) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 105012488011784) (lf 14430036119) (lf 14430036119)) (node (lf 68727329366077) (lf 945830695786921992) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 113262784528436) (lf 945866978596896842) (lf 5838675991)) (node (lf 1499191) (lf 6715398561528040243240) (lf 1499191) (lf 1499191)) (node (lf 7047258181) (lf 1098983323445657636) (lf 7047258181) (lf 7047258181)) (node (lf 3522841) (lf 7305649324896429572116) (lf 3522841) (lf 3522841))) (node (node (lf 1564827) (lf 783712100156669968) (lf 1564827) (lf 1564827)) (node (lf 8389107741) (lf 8855256905078282829868) (lf 8389107741) (lf 8389107741)) (node (lf 7584194667) (lf 108864469516356) (lf 7584194667) (lf 7584194667)) (node (lf 3162443) (lf 801730898189238308) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 93465736871978) (lf 13355901063)) (node (lf 32438747488267) (lf 1117010363385823248) (lf 32438747488267) (lf 32438747488267)) (node (lf 1974479) (lf 8043708259921224646714) (lf 1974479) (lf 1974479)) (node (lf 16712130775) (lf 8560036922513145774088) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 1135014318951071772) (lf 103360267583548) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 9150341751067296202780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410684874907) (lf 945860934504169484) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 828752500785184780) (lf 1056887) (lf 1056887))) (node (node (lf 1946378259) (lf 981891933633462330) (lf 1946378259) (lf 1946378259)) (node (lf 7010591510958326464662) (lf 1116985074618105896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7449927719) (lf 860290894329774122) (lf 7449927719) (lf 7449927719)) (node (lf 3260709) (lf 846777894948012052) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 954855485616750608) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 963865983540690990) (lf 1597507) (lf 1597507)) (node (lf 16175194287) (lf 945864779774967878) (lf 16175194287) (lf 16175194287)) (node (lf 3342675) (lf 7305757420083579682852) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 9002956954059747770404) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 95662343831568) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963883583311200390) (lf 9150512897748741242926) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986896947) (lf 127550328922204) (lf 7986896947) (lf 7986896947))) (node (node (lf 92368171745412) (lf 13086818320) (lf 891810588928819250) (lf 92368171745412)) (node (lf 3020251173) (lf 1080956277062172696) (lf 3020251173) (lf 3020251173)) (node (lf 8929206034056095482002) (lf 9298140915524447191126) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130793) (lf 945857085945036808) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013756563) (lf 981891932693938220) (lf 108857825738820) (lf 12013756563)) (node (lf 63225878470707) (lf 837755296490618908) (lf 63225878470707) (lf 63225878470707)) (node (lf 778327) (lf 909832138022010900) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 1098979473544347660) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477269) (lf 1117009268907638868) (lf 33537319477269) (lf 33537319477269)) (node (lf 11585104749883086422042) (lf 9150539916047970631720) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 108807751456828358694338600) (lf 97862910967858) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424565) (lf 8560181044298291658772) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 91265639677990) (lf 1409359877)) (node (lf 1384489) (lf 138546787024912) (lf 1384489) (lf 1384489)) (node (lf 1053962173196812426) (lf 1116992771199516724) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727597867061) (lf 7453115184498247565320) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624270987) (lf 107213926793240) (lf 103366441926716) (lf 13624270987)) (node (lf 59927477723173) (lf 963865983540641816) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916693) (lf 105015709597704) (lf 14295916693) (lf 14295916693)) (node (lf 16980598971) (lf 1098953083654275080) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108525670547) (lf 963865988708352046) (lf 1099005860212703300) (lf 117108525670547)) (node (lf 64325524299827) (lf 9150666010240467468316) (lf 64325524299827) (lf 64325524299827)) (node (lf 1990887) (lf 90166329376804) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 909804097791148044) (lf 3457297) (lf 3457297))) (node (node (lf 103364630364308) (lf 100059182202896) (lf 103364630364308) (lf 103364630364308)) (node (lf 4094124085) (lf 7895990184446622285868) (lf 4094124085) (lf 4094124085)) (node (lf 1925227) (lf 12348915807) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 747687702660694052) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3187075) (lf 846770195682263082) (lf 1105927)) (node (lf 128104447402121) (lf 138546787188752) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 1080981565829988404) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863572) (lf 6567779555349635563528) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 774704907278172292) (lf 774708756574732316) (lf 111063023321162) (lf 774704907278172292)) (node (lf 25841409253391) (lf 1117009263874179096) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711868629) (lf 74774039224328) (lf 16711868629) (lf 16711868629)) (node (lf 114852675792889672658419772) (lf 1098953083654471688) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159239) (lf 136350381572148) (lf 1098989367538319434) (lf 12282159239)) (node (lf 1396180759362289702) (lf 7822203205952626606120) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 7315693605) (lf 105014501081126) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 738671709997269012) (lf 3473693) (lf 3473693))) (node (node (lf 2214830105) (lf 927827290380009488) (lf 2214830105) (lf 2214830105)) (node (lf 139100906021037) (lf 1080958476085690412) (lf 139100906021037) (lf 139100906021037)) (node (lf 110016824881924623630630956) (lf 115461539381316) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3457357) (lf 801730900873592868) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13745036271623) (lf 13086425104) (lf 891813893235064882) (lf 13745036271623)) (node (lf 90068884478223274941366282) (lf 1117024657037197328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033483997203) (lf 954876376337989704) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577781975) (lf 765686708007419912) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973577) (lf 878301994170105896) (lf 891816086486958140) (lf 1140973577)) (node (lf 385065) (lf 774704902646890524) (lf 385065) (lf 385065)) (node (lf 120410617757850) (lf 105012756578316) (lf 120410617757850) (lf 120410617757850)) (node (lf 974959) (lf 738667310877016076) (lf 974959) (lf 974959))) (node (node (lf 3959644179) (lf 116559171977288) (lf 3959644179) (lf 3959644179)) (node (lf 9076653868811560468630) (lf 8043618178033072422952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577798375) (lf 909820589593149482) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 101165002752020) (lf 3211559) (lf 3211559))) (node (node (lf 88255274378863047984037892) (lf 1116985074618007568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 1135002771930906670) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 108864469827654) (lf 16040911023) (lf 16040911023)) (node (lf 3539285) (lf 846766897147379748) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 9003056033251550101540) (lf 1138823)) (node (lf 100617059377319) (lf 1080959575597105168) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 9150539919346505515054) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846332147) (lf 134148203995228) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 116561319460880) (lf 909824988512075826) (lf 1138699)) (node (lf 33538124898341) (lf 94561490010136) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132995624981) (lf 105012756471820) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641238713) (lf 1098979473275912200) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1220629) (lf 95668450787374) (lf 111056849027140) (lf 1220629)) (node (lf 92487031319405306755432466) (lf 1116978477548339228) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 942181) (lf 81370236551188) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 8560136003903971360780) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569869) (lf 1117010368419266646) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399583387) (lf 9150548923247225389096) (lf 103916399583387) (lf 103916399583387)) (node (lf 132506789404841) (lf 105015978426428) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522871) (lf 909808495837659156) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3178869) (lf 8560181054193896308774) (lf 2483134469)) (node (lf 2751782921) (lf 1135007169977434128) (lf 2751782921) (lf 2751782921)) (node (lf 5033730061) (lf 1116994970222805044) (lf 5033730061) (lf 5033730061)) (node (lf 112434528969722038816768052) (lf 6051198663690790535176) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1155085) (lf 13086818328) (lf 115461069619268) (lf 1155085)) (node (lf 103915460059277) (lf 1135002771930857496) (lf 103915460059277) (lf 103915460059277)) (node (lf 1761367) (lf 105012487815176) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 8560181037701221892104) (lf 16846250171) (lf 16846250171))) (node (node (lf 116558702747794) (lf 1080971124630487086) (lf 945864779573641286) (lf 116558702747794)) (node (lf 33538661720085) (lf 774711499716657192) (lf 33538661720085) (lf 33538661720085)) (node (lf 1925315) (lf 945860936114782244) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 76973062455308) (lf 3277077) (lf 3277077))) (node (node (lf 778273) (lf 116553869885456) (lf 778273) (lf 778273)) (node (lf 33539064504349) (lf 837764092583641132) (lf 33539064504349) (lf 33539064504349)) (node (lf 7181262891) (lf 909832140706365500) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 828755800930730020) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 93464662933546) (lf 4765048839)) (node (lf 128105521160329) (lf 1135020364117164048) (lf 128105521160329) (lf 128105521160329)) (node (lf 12322920488879339913230) (lf 1135039055815114804) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2023543) (lf 7305649318299359805448) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 878297595318222876) (lf 1098993770148298834) (lf 3154255887)) (node (lf 96218744414351) (lf 1135039055815114776) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 860280996711710732) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 6051198665889813790732) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 13745439023113) (lf 927848737836482614) (lf 9003056058540317540434) (lf 13745439023113)) (node (lf 101717107957911) (lf 9150368779262130241576) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443580645) (lf 945847187588923430) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 765693305077186580) (lf 3408159) (lf 3408159))) (node (node (lf 270361) (lf 1134992876326060048) (lf 270361) (lf 270361)) (node (lf 138551150198956) (lf 9150539918246993887276) (lf 138551150198956) (lf 138551150198956)) (node (lf 7584211023) (lf 127556167467076) (lf 7584211023) (lf 7584211023)) (node (lf 3457359) (lf 891813892295540772) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13745036271621) (lf 107213658325008) (lf 846774591044419634) (lf 13745036271621)) (node (lf 129204361732267) (lf 774704900767711256) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020455122562727954) (lf 1080980466318344264) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 765686710691774472) (lf 2039929) (lf 2039929))) (node (node (lf 10035172900632860393480) (lf 954870334661230632) (lf 909830484996472892) (lf 10035172900632860393480)) (node (lf 368681) (lf 8855211860285916020764) (lf 368681) (lf 368681)) (node (lf 6241869909) (lf 738671709124853780) (lf 6241869909) (lf 6241869909)) (node (lf 2056431) (lf 828755799320117260) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 131954482479176) (lf 10537361547) (lf 10537361547)) (node (lf 16644513974) (lf 963862685005971496) (lf 16644513974) (lf 16644513974)) (node (lf 16040911015) (lf 1044940128319766570) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 8560136008302017871892) (lf 3162411) (lf 3162411))) (node (node (lf 125905692598437) (lf 819749693805658128) (lf 125905692598437) (lf 125905692598437)) (node (lf 5704851525) (lf 8043618181331607306286) (lf 5704851525) (lf 5704851525)) (node (lf 62129856946281) (lf 111063492952138) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539287) (lf 945846087204765732) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 891802892347424804) (lf 155653)) (node (lf 8412490009117514285188) (lf 981879282806915088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 963865983540854830) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8657969257) (lf 1098989372571549770) (lf 8657969257) (lf 8657969257))) (node (node (lf 40134926016521) (lf 107214061027344) (lf 9002857882564526833714) (lf 40134926016521)) (node (lf 129205167055019) (lf 774711497837576216) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953375891) (lf 1135039055815114824) (lf 120410953375891) (lf 120410953375891)) (node (lf 1693423836756623476) (lf 8560090965708674318344) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5570453523) (lf 878297596391964716) (lf 103361341521980) (lf 5570453523)) (node (lf 925737) (lf 783712101901647900) (lf 925737) (lf 925737)) (node (lf 68725718605853) (lf 801722103908155412) (lf 68725718605853) (lf 68725718605853)) (node (lf 137455464202430) (lf 801717706734059532) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 12550627467) (lf 981897981551394894) (lf 12550627467) (lf 12550627467)) (node (lf 33539064422427) (lf 7822347321140702724136) (lf 33539064422427) (lf 33539064422427)) (node (lf 66527500738633) (lf 105015709941810) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359023) (lf 945837291111743508) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3391851) (lf 846777896155971622) (lf 1335435)) (node (lf 100617059360903) (lf 4832264208) (lf 100617059360903) (lf 100617059360903)) (node (lf 6107553867) (lf 9298140893534214635566) (lf 6107553867) (lf 6107553867)) (node (lf 16846315731) (lf 134148204101727) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885902347) (lf 131954482479120) (lf 9003056040948131495986) (lf 2885902347)) (node (lf 59926403964941) (lf 1135001672419213336) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995510293) (lf 860268901815189512) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 846751503984590856) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801155093) (lf 878304193596047406) (lf 1044950569250865220) (lf 46732801155093)) (node (lf 837769598262853778) (lf 9297996768450533867548) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 106994141370981130044981282) (lf 1098983322371915796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 1044912086343778316) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736230924) (lf 1135039060579942512) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001260044443) (lf 9298275998224501112872) (lf 138001260044443) (lf 138001260044443)) (node (lf 136905372803241) (lf 111063493705802) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522875) (lf 81371108966420) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 6936777505910978658346) (lf 9463472261)) (node (lf 57727112224777) (lf 1135009369000722448) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241689613) (lf 138546787188788) (lf 6241689613) (lf 6241689613)) (node (lf 139104664576213) (lf 7748299118475156291592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 80999653353768227677749252) (lf 119859854393368) (lf 945864785747656774) (lf 80999653353768227677749252)) (node (lf 103365704237196) (lf 1116992771199516696) (lf 103365704237196) (lf 103365704237196)) (node (lf 16577650899) (lf 909801897895477256) (lf 16577650899) (lf 16577650899)) (node (lf 68727732084829) (lf 909801898767892488) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1677910035) (lf 102265520603188) (lf 1044943972449714246) (lf 1677910035)) (node (lf 11363716799950764785700) (lf 9150359772062875484200) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1876069) (lf 1044925280483532836) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 828752501322055700) (lf 3424537) (lf 3424537))) (node (node (lf 10551960966120767406094) (lf 138546786795536) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 8389107765) (lf 1135001672419278892) (lf 8389107765) (lf 8389107765)) (node (lf 16846250155) (lf 105015977803836) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 765702103854563364) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 8560181056392919564330) (lf 11208351879)) (node (lf 1044936279962468488) (lf 1135023662652096528) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13893165199) (lf 9298239977124063477814) (lf 13893165199) (lf 13893165199)) (node (lf 7986667575) (lf 828753600028393480) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 981891931620196380) (lf 891816085010546748) (lf 11745222795)) (node (lf 1071961176664260774) (lf 756690504137375772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357961242) (lf 76972189843468) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980590780) (lf 8559955859918876213260) (lf 16980590780) (lf 16980590780))) (node (node (lf 1261025489527685128) (lf 107214866546746) (lf 1099005860212736104) (lf 1261025489527685128)) (node (lf 100617327796375) (lf 954855485616848936) (lf 100617327796375) (lf 100617327796375)) (node (lf 7449944167) (lf 91266713640998) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 8560090972305744085012) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 837761893560287248) (lf 417827) (lf 417827)) (node (lf 1564847) (lf 95662343880750) (lf 1564847) (lf 1564847)) (node (lf 16175194347) (lf 134148203995204) (lf 16175194347) (lf 16175194347)) (node (lf 3227987) (lf 101166076493860) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 155659) (lf 3342685) (lf 909817290856939556) (lf 155659)) (node (lf 30239724216359) (lf 95661001654288) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393151111) (lf 1135002771931070510) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990771) (lf 115455969452114) (lf 1990771) (lf 1990771))) (node (node (lf 79791760605869319544422404) (lf 102265520603152) (lf 1044932977064706098) (lf 79791760605869319544422404)) (node (lf 8633913990596238000266) (lf 954855485616750616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043744303020015894674) (lf 8855401042256591503444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775554793) (lf 101164197117960) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161191059) (lf 927836092177694764) (lf 1098981670956924988) (lf 14161191059)) (node (lf 32439284441139) (lf 8855220867485170778140) (lf 32439284441139) (lf 32439284441139)) (node (lf 8389369885) (lf 81370236354580) (lf 8389369885) (lf 8389369885)) (node (lf 8658034801) (lf 101164465750028) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 963886881576763476) (lf 1286173) (lf 1286173)) (node (lf 11585104750433446281258) (lf 7896161319033439420456) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 66527500509225) (lf 891817741525762098) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195187) (lf 1098959680724041748) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 846767996659007526) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 119852807651344) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 100060390408244) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007157) (lf 6936606350433440595976) (lf 2007157) (lf 2007157))) (node (node (lf 11476770955) (lf 107212852920344) (lf 909830491170488380) (lf 11476770955)) (node (lf 4094009357) (lf 95662343831576) (lf 4094009357) (lf 4094009357)) (node (lf 12544308434414017740820) (lf 860280996443275272) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980599027) (lf 74772965261320) (lf 16980599027) (lf 16980599027))) (node (node (lf 83418980840614172431630340) (lf 927848737299611694) (lf 7248511044) (lf 83418980840614172431630340)) (node (lf 8929061901273685835922) (lf 1116978477548503068) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876163) (lf 101166076387364) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 8560181039900245147660) (lf 3244301) (lf 3244301))) (node (node (lf 103914386137229) (lf 94560952975376) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150619963546) (lf 783720897994670124) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117020816129425576) (lf 127556168122472) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408193) (lf 1098959680724369428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 7453331375972059414570) (lf 11074117765)) (node (lf 128104447402149) (lf 119852807815184) (lf 128104447402149) (lf 128104447402149)) (node (lf 1495245658788495372) (lf 1080980466318344244) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 139104664461525) (lf 9002677715489687502856) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85771370446980) (lf 136347495456792) (lf 1098987173078532166) (lf 85771370446980)) (node (lf 3154468903) (lf 136347495497752) (lf 3154468903) (lf 3154468903)) (node (lf 16577650839) (lf 74773166784520) (lf 16577650839) (lf 16577650839)) (node (lf 68727329235005) (lf 9002956938666584981512) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 116561319460916) (lf 945866979670638666) (lf 5838921751)) (node (lf 30239992635415) (lf 6862972514117985091624) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047258149) (lf 765703202493775910) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 7748371182666264117268) (lf 3375389) (lf 3375389))) (node (node (lf 1237135) (lf 85765396856848) (lf 1237135) (lf 1237135)) (node (lf 68723570810909) (lf 9297978762848117375020) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389501035) (lf 108858027065412) (lf 8389501035) (lf 8389501035)) (node (lf 3244363) (lf 7305712384087305895972) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 1044928579286925354) (lf 13356032135)) (node (lf 58827831894059) (lf 1135024762163740688) (lf 58827831894059) (lf 58827831894059)) (node (lf 1966286) (lf 8855392020763685584954) (lf 1966286) (lf 1966286)) (node (lf 16712130743) (lf 747672312182259720) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 783718705078321192) (lf 1044938474622844988) (lf 13892968591)) (node (lf 385069) (lf 9297915703657241051164) (lf 385069) (lf 385069)) (node (lf 138003407855771) (lf 105012756447244) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056863) (lf 6936714439023520940044) (lf 1056863) (lf 1056863))) (node (node (lf 1946378251) (lf 1080971125435793466) (lf 1946378251) (lf 1946378251)) (node (lf 9076653869361651925158) (lf 1134999473396023336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986798631) (lf 105014769516586) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 101165002424340) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 963862685005709328) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 981880382318608430) (lf 565315) (lf 565315)) (node (lf 16040943823) (lf 108864469696582) (lf 16040943823) (lf 16040943823)) (node (lf 3424597) (lf 7453331372673524531236) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 90167201988644) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 927837185984806928) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035941177349128326) (lf 9298086850338686091310) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255332403) (lf 12818677852) (lf 8255332403) (lf 8255332403))) (node (node (lf 92368171745412) (lf 113260637044752) (lf 8560181060790966075442) (lf 92368171745412)) (node (lf 4094009387) (lf 1116985074618007576) (lf 4094009387) (lf 4094009387)) (node (lf 1744981) (lf 9298239994716249522262) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 101164197314568) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 1080958479508570156) (lf 108858899480644) (lf 14161240211)) (node (lf 63225878437907) (lf 85766739230748) (lf 63225878437907) (lf 63225878437907)) (node (lf 778319) (lf 945860935041040404) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 846753700323491852) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 1135023667417153620) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399648939) (lf 9298113868637915480104) (lf 103916399648939) (lf 103916399648939)) (node (lf 108807751488355205487591464) (lf 1044940128856637490) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359031) (lf 891794097328144404) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 1044926379994939430) (lf 2483101701)) (node (lf 2751782949) (lf 100060390408208) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478159274122) (lf 102259413696564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528305913909) (lf 630578720796672008) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11476885643) (lf 95668450738200) (lf 1098981675520393276) (lf 11476885643)) (node (lf 59926403915789) (lf 981880382318559256) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319253) (lf 101164197339144) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315739) (lf 7453376393276635529224) (lf 16846315739) (lf 16846315739))) (node (node (lf 117108525670533) (lf 963877534318641198) (lf 134148204101700) (lf 117108525670533)) (node (lf 29140480991253) (lf 9298239962830412316700) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892547) (lf 891817740586237988) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 9002920912068589207564) (lf 3490065) (lf 3490065))) (node (node (lf 103364630364300) (lf 102258473893904) (lf 103364630364300) (lf 103364630364300)) (node (lf 4094124077) (lf 8855220876281263800364) (lf 4094124077) (lf 4094124077)) (node (lf 7449976939) (lf 134153237889140) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 747687704271306788) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 9002857878166480322602) (lf 1006706695)) (node (lf 101716168319113) (lf 954876376337989648) (lf 101716168319113) (lf 101716168319113)) (node (lf 12322920488879339946054) (lf 1117010363385823284) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1117027414004498644) (lf 828752500516749320) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 94568470126724) (lf 783712100156727324) (lf 1098989372101787722) (lf 94568470126724)) (node (lf 61026049810471) (lf 1117010363385823256) (lf 61026049810471) (lf 61026049810471)) (node (lf 2040023) (lf 1098983321566609416) (lf 2040023) (lf 2040023)) (node (lf 114852675792889672658288700) (lf 1044909887589253128) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642887) (lf 136352529055796) (lf 1044950569250947154) (lf 14429642887)) (node (lf 1396180759362289686) (lf 7895990182247599030312) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 7852564549) (lf 91265841004582) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 9002749779680795328532) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 954848888546885648) (lf 2214830097) (lf 2214830097)) (node (lf 139100906021021) (lf 1135001672419442732) (lf 139100906021021) (lf 139100906021021)) (node (lf 1957999) (lf 115455096930372) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 9002812838871671652388) (lf 3359055) (lf 3359055)))) (node (node (node (lf 22541129293831) (lf 89620666875920) (lf 101167015886898) (lf 22541129293831)) (node (lf 90068884532266470469812234) (lf 1135039055815114768) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222141603906) (lf 1080977167783411784) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 7305676339897124077576) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143082815497) (lf 878304193193394216) (lf 8560181066288524214332) (lf 18143082815497)) (node (lf 385041) (lf 7600833263271384809500) (lf 385041) (lf 385041)) (node (lf 137453652033690) (lf 76973062479884) (lf 137453652033690) (lf 137453652033690)) (node (lf 974943) (lf 8560027917512914272268) (lf 974943) (lf 974943))) (node (node (lf 3959644171) (lf 116561319460936) (lf 3959644171) (lf 3959644171)) (node (lf 136901614297257) (lf 8855274917277769089064) (lf 136901614297257) (lf 136901614297257)) (node (lf 15638257863) (lf 945860936517435434) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 1098979474081218580) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414891845003001860) (lf 1134999473395925008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 7822239238048180518958) (lf 1630403) (lf 1630403)) (node (lf 16040714415) (lf 108858899685446) (lf 16040714415) (lf 16040714415)) (node (lf 3359063) (lf 9002857874867945439268) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1098968476817391652) (lf 1204359)) (node (lf 96218610196615) (lf 1116988373152940048) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 9298113871936450363438) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443662547) (lf 127556167499880) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885787659) (lf 117658683621392) (lf 945853785531105330) (lf 2885787659)) (node (lf 24741897609229) (lf 94562832187416) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158341) (lf 105013293342740) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114361) (lf 846751501300236296) (lf 16712114361) (lf 16712114361))) (node (node (lf 29139004465171) (lf 95662008336430) (lf 1044946171204288580) (lf 29139004465171)) (node (lf 102816619585683) (lf 1134992876326256668) (lf 102816619585683) (lf 102816619585683)) (node (lf 876647) (lf 1044940126843371540) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 846753703007846412) (lf 3293443) (lf 3293443))) (node (node (lf 85835946946058649289785356) (lf 1135024766928781398) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001394393259) (lf 9298122875837170237480) (lf 138001394393259) (lf 138001394393259)) (node (lf 136904835915945) (lf 12819300420) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359035) (lf 9002920916466635718676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 945847187387596838) (lf 4630618117)) (node (lf 7046766631) (lf 102259413696528) (lf 7046766631) (lf 7046766631)) (node (lf 7315628107) (lf 1135009369000722484) (lf 7315628107) (lf 7315628107)) (node (lf 112434676543674628493180980) (lf 6567707497755597504520) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1946263563) (lf 113262784528408) (lf 12348784708) (lf 1946263563)) (node (lf 103915460010125) (lf 4832264216) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104422856248672326) (lf 74773166587912) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846119099) (lf 891787500258377736) (lf 16846119099) (lf 16846119099))) (node (node (lf 116558232961156) (lf 1116988376039227438) (lf 945864780647383110) (lf 116558232961156)) (node (lf 64325524299813) (lf 7600833269868454576168) (lf 64325524299813) (lf 64325524299813)) (node (lf 1925283) (lf 945846088077295652) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 1098955282677727244) (lf 3293461) (lf 3293461))) (node (node (lf 221207) (lf 117653515730960) (lf 221207) (lf 221207)) (node (lf 68723570860085) (lf 94562832252972) (lf 68723570860085) (lf 68723570860085)) (node (lf 109412288176133265261412394) (lf 945860937725395004) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3260741) (lf 6936741473815424745508) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 1044928579018194986) (lf 9597689991)) (node (lf 828755251310133384) (lf 963886874261880848) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13893198023) (lf 1135043453861691444) (lf 13893198023) (lf 13893198023)) (node (lf 8121147507) (lf 738665111853760520) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301739535) (lf 878301993364799516) (lf 12348915804) (lf 5301739535)) (node (lf 131403384971431) (lf 1135043453861691416) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278219) (lf 860285394758287372) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 6567707499954620760076) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 18143619751945) (lf 954870335600754742) (lf 1098993765584830546) (lf 18143619751945)) (node (lf 135802102669491) (lf 9297942731852075089960) (lf 135802102669491) (lf 135802102669491)) (node (lf 15638241445) (lf 105014501277734) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 828760197903564820) (lf 3440927) (lf 3440927))) (node (node (lf 270353) (lf 774711497837576208) (lf 270353) (lf 270353)) (node (lf 138551150198940) (lf 8855401020266358947884) (lf 138551150198940) (lf 138551150198940)) (node (lf 7584210991) (lf 127550328922180) (lf 7584210991) (lf 7584210991)) (node (lf 3490127) (lf 909828290805055524) (lf 3490127) (lf 3490127)))) (node (node (node (lf 40133315338245) (lf 94568939094032) (lf 7748479285549995622450) (lf 40133315338245)) (node (lf 102815948431499) (lf 783712100156669976) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020456222074355730) (lf 1135023662652096584) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440393833) (lf 828760197098258440) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1204243) (lf 963877533915988008) (lf 909830486070214716) (lf 1204243)) (node (lf 368657) (lf 9150359765465805717532) (lf 368657) (lf 368657)) (node (lf 68725718605909) (lf 747678908379611156) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 6936741460621285212172) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 136352529055816) (lf 12550643867) (lf 12550643867)) (node (lf 136351858475176) (lf 981877083783888936) (lf 136351858475176) (lf 136351858475176)) (node (lf 16577781959) (lf 1044928579018416170) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 846758101054357524) (lf 3195179) (lf 3195179))) (node (node (lf 125905424130181) (lf 94562832187408) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681115941660810297348) (lf 8855274920576303972398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584211053) (lf 111057050501194) (lf 7584211053) (lf 7584211053)) (node (lf 3359067) (lf 90166128050212) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 8560181053094384680996) (lf 286725)) (node (lf 1026913085091496068) (lf 1080958476085461008) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217785703672605851654) (lf 981880382318772270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13577380161132323242088) (lf 115455097012306) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 40134926082057) (lf 10939170832) (lf 891810587452407858) (lf 40134926082057)) (node (lf 6862972516324592599178) (lf 783718697226534936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605092909203) (lf 1135043453861691464) (lf 133605092909203) (lf 133605092909203)) (node (lf 1693419988264583272) (lf 801715507710803976) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10134659219) (lf 94568939159596) (lf 1098981670956793916) (lf 10134659219)) (node (lf 925713) (lf 7600842270470639566876) (lf 925713) (lf 925713)) (node (lf 8389369941) (lf 105015709696020) (lf 8389369941) (lf 8389369941)) (node (lf 8658067577) (lf 846777894411141132) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 14698111115) (lf 14698111115)) (node (lf 32439015923739) (lf 7896134297435675148328) (lf 32439015923739) (lf 32439015923739)) (node (lf 66528037642313) (lf 860290894866645042) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211569) (lf 81370035027988) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3178861) (lf 1044936279760633894) (lf 1597579)) (node (lf 127005875364007) (lf 113254932578320) (lf 127005875364007) (lf 127005875364007)) (node (lf 7181393995) (lf 9150666020136072118318) (lf 7181393995) (lf 7181393995)) (node (lf 16846315699) (lf 5460866824533992112136) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033517067) (lf 136352529055760) (lf 1098976173398786098) (lf 5033517067)) (node (lf 4094009381) (lf 95661001654296) (lf 4094009381) (lf 4094009381)) (node (lf 64327672045589) (lf 666607518017028104) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 9002857859474782650376) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801187861) (lf 95668450951214) (lf 115455969345604) (lf 46732801187861)) (node (lf 1089973376620322978) (lf 954848888547246108) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1892581) (lf 860280998322323492) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 76973062258700) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 1135043458626453624) (lf 86322065875085) (lf 86322065875085)) (node (lf 7010609527555859234970) (lf 783720896652492844) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1117024664621465828) (lf 111063023214666) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277117) (lf 1098959680724238356) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 846777896424407082) (lf 10000343173)) (node (lf 7046766601) (lf 113254932742160) (lf 7046766601) (lf 7046766601)) (node (lf 7315431437) (lf 1080977167783411764) (lf 7315431437) (lf 7315431437)) (node (lf 139104933028069) (lf 666607517815701512) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 95118293049483) (lf 131954482479128) (lf 108863999934534) (lf 95118293049483)) (node (lf 846771849111306380) (lf 1116994970222805016) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134423) (lf 945860934235734024) (lf 14430134423) (lf 14430134423)) (node (lf 70926889558125) (lf 945830694713180168) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910023) (lf 4832264227) (lf 9003056051943247773766) (lf 1677910023)) (node (lf 11363716799950764785684) (lf 9297933724652820332584) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 7315726437) (lf 105014367191076) (lf 7315726437) (lf 7315726437)) (node (lf 3473689) (lf 6936714443421567451156) (lf 3473689) (lf 3473689))) (node (node (lf 1269911) (lf 756690501989793808) (lf 1269911) (lf 1269911)) (node (lf 4094009373) (lf 819749695013699628) (lf 4094009373) (lf 4094009373)) (node (lf 15772246187) (lf 103361341546556) (lf 15772246187) (lf 15772246187)) (node (lf 3293511) (lf 828760198977306660) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 891806191956049962) (lf 13355835527)) (node (lf 1044936279962452104) (lf 981902372551442448) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16040714383) (lf 954865381221662778) (lf 16040714383) (lf 16040714383)) (node (lf 16712130803) (lf 747672309497905160) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 1080971123422527516) (lf 909830483788464188) (lf 13892706443)) (node (lf 1071961176664260750) (lf 7822176177757792567324) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357895706) (lf 891817738975625228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980541628) (lf 666609717912698892) (lf 16980541628) (lf 16980541628))) (node (node (lf 1261025489527668744) (lf 927848738104918074) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 135801968418983) (lf 963862685005807656) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274567) (lf 860285396771553322) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 801722104780570644) (lf 3195173) (lf 3195173))) (node (node (lf 1351843) (lf 92363808899088) (lf 1351843) (lf 1351843)) (node (lf 1056829) (lf 927837185984856110) (lf 1056829) (lf 1056829)) (node (lf 16175194343) (lf 909835989198389318) (lf 16175194343) (lf 16175194343)) (node (lf 3277139) (lf 1098979475154960420) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 909817291930681380) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 819750793317302288) (lf 30239724199943) (lf 30239724199943)) (node (lf 127007486173319) (lf 7822347324439237607470) (lf 127007486173319) (lf 127007486173319)) (node (lf 7852679251) (lf 1098993770618060882) (lf 7852679251) (lf 7852679251))) (node (node (lf 92368171745412) (lf 107214866432016) (lf 97863783186482) (lf 92368171745412)) (node (lf 8633913991695749628042) (lf 963862685005709336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 9150666041026793046100) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130805) (lf 891813890416492552) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013723795) (lf 954870334929666092) (lf 909835981346619460) (lf 12013723795)) (node (lf 30240126951443) (lf 9150368772665060474908) (lf 30240126951443) (lf 30240126951443)) (node (lf 12839492372788973043740) (lf 891817739512496148) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056889) (lf 1044936278015803404) (lf 1056889) (lf 1056889))) (node (node (lf 51129237069837) (lf 981901280086278228) (lf 51129237069837) (lf 51129237069837)) (node (lf 11585104750433446281242) (lf 8043735271623384268840) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 108807751488355205487820840) (lf 945860937054306354) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309875) (lf 7748524305053594992660) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1089541) (lf 3211631) (lf 9002857875967457067046) (lf 1089541)) (node (lf 8486322021408760414342) (lf 131948911951888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 981897982089117834) (lf 954863182198259764) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528306159701) (lf 630578719186059272) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624254603) (lf 107213658325016) (lf 103366441795644) (lf 13624254603)) (node (lf 7315365933) (lf 927837185984806936) (lf 7315365933) (lf 7315365933)) (node (lf 12544308438262509764628) (lf 765686709819359240) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980599019) (lf 1044909887320522760) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980840616371454885892) (lf 954858789453594670) (lf 134148203970628) (lf 83418980840616371454885892)) (node (lf 33538661834789) (lf 8855392004271011168284) (lf 33538661834789) (lf 33538661834789)) (node (lf 1876131) (lf 860290893927120932) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 891789699281633292) (lf 3375377) (lf 3375377))) (node (node (lf 846763051944411276) (lf 95660598820880) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227823600260169882) (lf 7600842279266732589100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117024664621465768) (lf 127555697705055) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3440961) (lf 828753601907441700) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 846770194608521258) (lf 11074183301)) (node (lf 101716168335497) (lf 131948912115728) (lf 101716168335497) (lf 101716168335497)) (node (lf 1495254454881517580) (lf 1117009263874179124) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 9298276040563618513108) (lf 6125057697579801018376) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 94567463469188) (lf 136352529055768) (lf 945866984770912330) (lf 94567463469188)) (node (lf 7449468971) (lf 1117005965339246616) (lf 7449468971) (lf 7449468971)) (node (lf 1108003719927611542) (lf 1044909887320743944) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68726792364093) (lf 1044909887320719368) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 117660831105076) (lf 111057922916426) (lf 12282159251)) (node (lf 65424633258023) (lf 783718698971414568) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852630117) (lf 801731999512805414) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 738671708923527188) (lf 3391773) (lf 3391773))) (node (node (lf 1564815) (lf 837755296490422288) (lf 1564815) (lf 1564815)) (node (lf 95509714816837451367415836) (lf 9297996777246626889772) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8389533805) (lf 111063492804676) (lf 8389533805) (lf 8389533805)) (node (lf 3375437) (lf 801730899799851044) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7305658333200028598407) (lf 113262784528419) (lf 846777896961278002) (lf 7305658333200028598407)) (node (lf 90067113590792198824411146) (lf 1117012562409111568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 9298113878533520130106) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 9002758780282980319240) (lf 16577880279) (lf 16577880279))) (node (node (lf 927837190347636870) (lf 878297596123529256) (lf 103361341325372) (lf 927837190347636870)) (node (lf 3154485265) (lf 774704901304713244) (lf 3154485265) (lf 3154485265)) (node (lf 138003407790235) (lf 76972190040076) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007735) (lf 738667309266403340) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 1135014320964337722) (lf 3959660571) (lf 3959660571)) (node (lf 9076653869361651925142) (lf 7822257249148155150376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6912794663) (lf 93464864260138) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 945857086750343188) (lf 3326245) (lf 3326245))) (node (node (lf 1351717) (lf 981877083783626768) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 1080959575597154350) (lf 581699) (lf 581699)) (node (lf 16040943791) (lf 108858027245638) (lf 16040943791) (lf 16040943791)) (node (lf 3473749) (lf 846766896073637924) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1098968476817260580) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 954858784151683088) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 7896161322331974303790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7718199347) (lf 7248535644) (lf 7718199347) (lf 7718199347))) (node (node (lf 11275411590) (lf 113262784528400) (lf 891810590002561074) (lf 11275411590)) (node (lf 3020251149) (lf 1134999473395925016) (lf 3020251149) (lf 3020251149)) (node (lf 51132995625029) (lf 9298239996915272777818) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130745) (lf 1044936277747367944) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161436819) (lf 1135001675037114412) (lf 1098987168514752580) (lf 14161436819)) (node (lf 92484965266054652776169490) (lf 954848888547082268) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 843877) (lf 945837291984273428) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 7453331359479384997900) (lf 3195139) (lf 3195139))) (node (node (lf 51129237020685) (lf 981902379597906006) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399648923) (lf 8043744278822639026216) (lf 103916399648923) (lf 103916399648923)) (node (lf 108807751488355205353373736) (lf 105015306715186) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424567) (lf 9002902902068126203924) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 91266713419814) (lf 4630585349)) (node (lf 22542605918217) (lf 954863182198259728) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241738821) (lf 954865381221548084) (lf 6241738821) (lf 6241738821)) (node (lf 68727329169461) (lf 8559919828922833928200) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624369291) (lf 107214061027352) (lf 108863999754308) (lf 13624369291)) (node (lf 103915460059301) (lf 1080959575597105176) (lf 103915460059301) (lf 103915460059301)) (node (lf 16443416725) (lf 860290892048072712) (lf 16443416725) (lf 16443416725)) (node (lf 16846315707) (lf 7748524298456525225992) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 981880387217866798) (lf 909835982554611782) (lf 85771907383428)) (node (lf 64324987412517) (lf 6420241649148895789096) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892515) (lf 891802892548751396) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 945832894810177548) (lf 3178773) (lf 3178773))) (node (node (lf 103364630315148) (lf 4832034832) (lf 103364630315148) (lf 103364630315148)) (node (lf 4094124061) (lf 9150368781461153497132) (lf 4094124061) (lf 4094124061)) (node (lf 7315742795) (lf 105015977476156) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 891806189405896746) (lf 2617319431)) (node (lf 128105521160357) (lf 963883575726948368) (lf 128105521160357) (lf 128105521160357)) (node (lf 12322848423038629232654) (lf 1117012562409111604) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135041812513980628) (lf 6936714436824497684488) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1171471) (lf 783715955829489692) (lf 115461069701202) (lf 1171471)) (node (lf 61026049777679) (lf 1117012562409111576) (lf 61026049777679) (lf 61026049777679)) (node (lf 2040021) (lf 860268902083624972) (lf 2040021) (lf 2040021)) (node (lf 114852675792889672121417788) (lf 9003056017858387312648) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 138551552344116) (lf 115455969427538) (lf 14429905047)) (node (lf 1396180759362191382) (lf 8043564134837543878696) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 7852564517) (lf 891803992060379174) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 747678906567671828) (lf 3522845) (lf 3522845))) (node (node (lf 270365) (lf 1080949679992307728) (lf 270365) (lf 270365)) (node (lf 139100905906333) (lf 8855364991469339918380) (lf 139100905906333) (lf 139100905906333)) (node (lf 7584211051) (lf 12818546756) (lf 7584211051) (lf 7584211051)) (node (lf 3408207) (lf 846777896021753892) (lf 3408207) (lf 3408207)))) (node (node (node (lf 40133315338247) (lf 107212852920336) (lf 101167016017970) (lf 40133315338247)) (node (lf 102816082665643) (lf 1135043453861691408) (lf 102816082665643) (lf 102816082665643)) (node (lf 102157552558725185994768402) (lf 963886874261880904) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 765686709618032648) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140957193) (lf 107213658587176) (lf 891816087560699964) (lf 1140957193)) (node (lf 925743) (lf 7822194192156302082076) (lf 925743) (lf 925743)) (node (lf 137453651968154) (lf 1098983321835044876) (lf 137453651968154) (lf 137453651968154)) (node (lf 14093889000144529899614) (lf 738667311950757900) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 6107389979) (lf 117660831105096) (lf 6107389979) (lf 6107389979)) (node (lf 12416630952) (lf 927833887450136616) (lf 12416630952) (lf 12416630952)) (node (lf 15638257831) (lf 945849386612178986) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 846758098370002964) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414894044026257412) (lf 783720896249823248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 8855256906177794457646) (lf 1663171) (lf 1663171)) (node (lf 8855513644349823500462) (lf 1098987173548294214) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424599) (lf 891802890871013412) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 6936741474914936373286) (lf 1335431)) (node (lf 127005338443943) (lf 1135002771930857488) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259986953) (lf 8855401021365870575662) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443662515) (lf 127550597431391) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033271307) (lf 117660831105040) (lf 97863783383090) (lf 5033271307)) (node (lf 59926403964965) (lf 954857684640038936) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734814781461) (lf 12818571332) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712016057) (lf 7305757404690416893960) (lf 16712016057) (lf 16712016057))) (node (node (lf 29139004497941) (lf 107214061076526) (lf 111057922768964) (lf 29139004497941)) (node (lf 133603213631667) (lf 837755297430192156) (lf 133603213631667) (lf 133603213631667)) (node (lf 942183) (lf 1044916484390510612) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 891789696731480076) (lf 3350935) (lf 3350935))) (node (node (lf 85837127537679366701088780) (lf 1080983770423492698) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 102816351084699) (lf 9298140890235679752232) (lf 102816351084699) (lf 102816351084699)) (node (lf 136905372803301) (lf 12348809284) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 945837291782946836) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 1044926379995136038) (lf 2483200005)) (node (lf 57727112241161) (lf 963872580610506768) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241738765) (lf 116553870278708) (lf 6241738765) (lf 6241738765)) (node (lf 112434676557187076642734132) (lf 828743704423596040) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1946296333) (lf 116561319460888) (lf 127555697705028) (lf 1946296333)) (node (lf 846771849111306380) (lf 116553870114840) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104422856248672278) (lf 891817738707189768) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 9002902895471056437256) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 954848892909928580) (lf 1116999921649516590) (lf 1044943972181180486) (lf 954848892909928580)) (node (lf 64325524299797) (lf 7822194198753371848744) (lf 64325524299797) (lf 64325524299797)) (node (lf 1990851) (lf 105014367060004) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 1044912086612508684) (lf 3326229) (lf 3326229))) (node (node (lf 221199) (lf 119852807421968) (lf 221199) (lf 221199)) (node (lf 68723570860061) (lf 954857684640104492) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943819) (lf 105015977672764) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 765702101170208804) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 3473789) (lf 93465736675370) (lf 10134560903)) (node (lf 1044936279962468516) (lf 981901273039798288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040714443) (lf 954863182198407222) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 8560027915313891016712) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301723147) (lf 107212853280796) (lf 134152767570012) (lf 5301723147)) (node (lf 131403384971407) (lf 6420223628153316507676) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626206978131) (lf 105015709630476) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980590836) (lf 828743704692031500) (lf 16980590836) (lf 16980590836))) (node (node (lf 10330320810210796666888) (lf 981891933365026870) (lf 127550597431388) (lf 10330320810210796666888)) (node (lf 101717107859607) (lf 819747494782468136) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443547813) (lf 91265841201190) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 6936777493816350752788) (lf 3473695) (lf 3473695))) (node (node (lf 303139) (lf 783718697226534928) (lf 303139) (lf 303139)) (node (lf 138551150084252) (lf 9150666019036560490540) (lf 138551150084252) (lf 138551150084252)) (node (lf 7449960495) (lf 12818677828) (lf 7449960495) (lf 7449960495)) (node (lf 3539279) (lf 945857087824085028) (lf 3539279) (lf 3539279)))) (node (node (node (lf 40133852209157) (lf 94562496643088) (lf 846774592655032370) (lf 40133852209157)) (node (lf 129205167038635) (lf 85766739034136) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410953392339) (lf 1080981565829988424) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926621122665) (lf 801715505026449416) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422724115) (lf 1080971124227833896) (lf 945859283089244220) (lf 3422724115)) (node (lf 925741) (lf 9297933718055750565916) (lf 925741) (lf 925741)) (node (lf 51133398294557) (lf 860280997248581652) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 765688909715030028) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 138551552344136) (lf 14698127515) (lf 14698127515)) (node (lf 16644513960) (lf 1080956277062434856) (lf 16644513960) (lf 16644513960)) (node (lf 16577781927) (lf 105014769844266) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 9002857866071852417044) (lf 3244331) (lf 3244331))) (node (node (lf 125905692565637) (lf 927836086473162768) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 9297996778346138517550) (lf 1630279) (lf 1630279)) (node (lf 7584211049) (lf 1044946171204460618) (lf 7584211049) (lf 7584211049)) (node (lf 3391835) (lf 1044925280483311652) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p35219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfd4208441387ea104a218c3f7086110ce1fb843289230fe4248518187ee460220cc3f50831499e0f59266a573157c91251f783da47da8e7c3e3239d46ae0f491aa8e8b212c3a242e7845208bc2bd82e68eb71d6c0e252b780820ff295ac5330ca11fe640887f88f2f212c3cb52b380ca0742958c5eb0c154abe13b83a6a55b08a411580110a4e081a955c63b07fa1efc41f52a981fe4a1a953c065254608b2952c187235d1066036858108314a8e07480e500590ff61f683fca54314d4010822ca53f1ac4371448f87f2123a94ec52701a94a6e0eb83b702de068294cc4a122454a5e25484a122494a560d087578f6e1d5a949c1770d5611c427252918d660ea27a7cf4f1ff63d2424d8ffca51f15dc2d6528d8bce17942a1484990962122945c5770b513cd621c84471e6945667d3912f093e4562944c6f90dbd4a1e1f68041025a48fc1fe448f8c52123a942c17b018e06ba880cf7f2202127c878448f822e123a941c0bf13854a061fb85c70a850eae1f083aaa4ff012493ec061011d1e0e3d48782a4f70064010808ea4f30184117457f8afe15ec382527784ee0ea218cc1e5063149d61fc810d091d49ce35983aa9e9f49cc7a684971e9d49ce252849f202149c61fc848e90432084393c80f0e4d49be1fa8575082949b60f4857704550eb61f083aca4d70f8435983aca4d305f40da52678b8e02e414652658e0e18cc36a42e987ca0ba2104c1e70abe082277fceff1dfa0a6478e4eff855e0a5477f5187855a461a931c54b0b2549860f1809d04dd497e2dc85bb223d49761728f3b8be617bc2a14f3383c6027413a4f219e423ccc79184391e753cce7908f33086e3c9a92dc4210a960ff292cc1e704920dbc1184f33887a3c867998f3108863c8292bcc0b05ea294292ac04f026d39b6736823d1da9494e21f843b225949461f0861b0c3e0ea2927c1e3014e09d2926c1e7057a490a3dfc80f0f7d492e2af8650a493040401f83410942471c923c73b02591cf6407873ca48b01341005243809a0822920c69d06fd48fe3e0873f8f521cfa91ecec71da61274756523b8886111471c52398a6214cc35f52378a5214ac35f518d8b02463291ac127034120ce42c885b106548ce38583e8a2d7031c8b580650059479e2a7803523cd48c60038764a45f483c382522d8d2a1c12915c2eb016603b42185229814e09ca913c27904f610ca3c5c8530f1548960f3804f040d488e91185570aa644d2911d0010a9e400a910c1170925487e39187baa43b157406a521b87ea019c0768418a4330d648c65217805a464c190836ea42b013406a5213815e10ba908c17f02f610ba3c2c8670f091d3e42d874ea41f1abc3568542840b16fc2fb40d583ce0812068c0d100260352116c1e9045948360578430a31b07a48c6520b8b8610c421680250d6a150a904c6b10dc9481e0b884e6a40b02bc21952038d6a120427a520180961f4c01651ff8d5605dc1c751fd87c21aec8fdc5e50e0947e61f086bd0e0947de3148117065147d630c85430cd219528f9c339095203fc09751f18a9a07d28f7c56f00b610228f6c23723d707cc8f4c08b0ece1c8e42a8722a3cf077c19e82b303ed47960ef87650f72206c0fa83fd0c6a164a8f1c7f510ce1d028f0c24503e5477e38a87b8a3bb090c14981f2a3b71b24253863ca3b3063409751d7819647560d381d0a3a7466c4134829908620a28e8c6cb0c791c6e38d883d0c79473e33b815706dd47362fc846ca397189c35e832aa3931284080812ea38f155c1a081f6a38b0fcc307810108f5470e097873b8ed620c439d51c18d1a1c128dfc14b0cc246f60b291bb8d1246e63a48811109d46de25b813aa36b17ac17451b38292198c1ab868923631e544338844a35f1ac427a41418aba080a09dc141002a04ea714ce2905560aa471c4e299c520ac47304099815a032a04bc0990022025a8d6c6930e09469e1fb91a6a35715dc128835f00d208ba8d4c7d3026d469e2e380b90861469685982492059468e28e85908fa7042408381d08ee31f4c3b851a187ca0b9a8c2c5f508d145ae0d380c703a2041c0f480cd005a069c8b5477983da461238fc71f0ef141663bb87c7901e1f1a3e5c43d22551f0e42987ca8e2b1c543e147d390a6206a3bdc8390fa5001e429877a8007001c00185b904e520762dc85b720b11f9e38d87e68f8b159c20347198e3220723c6c7190f891dce3b988550f19467e42a877285c70f94171519d8ee621543be519b90a61dc28ccc55d22391dfe421877ea32f079c1045195821a12cc09f473390721cca0aac15102aa00b28c9c153029e00b28c8c6b1231f05fc27a518d80da08ba8c5c79d10ce215a32cc10b0651194e32c852b0ca5462615582a905263bfa8c3c2b1052e414a8c2c10b0c3e0ca28c1c1c7036946060bd817f086545fe8bf90d3088e42e28bfc441087643028bec1c9036945ee251849721b53c6678c8f1d088a441278cc44708863c628bbc35906f507ce0ef81f2a2df07a4299831f046124ee8b7893b05ea22928b8d17722e145e6085802d0a7e0caa8bbd17706660cf47e351779fce0cbc83c517585ee45ce1838a10a2e33f5c8378337216945be17b8307110945b6032916b80d207428b4c2f7060e28728b3c04b027d389e8b38e27006200d476d4e27a2ce38ec01d8e26a2cf00cc01c803f1c51) (ReplayFast.packedGroup 6 0x1f5a4aac179026606ca4a9c6f90dc911fe58d8a3108fe25544a981dd06060c1c17e82f516d631645e18bf1263611ac62e8c49017603249898c3b07724bd2624cc4908fe25544a9932f036a30ec0bf92110772315c999c501084a43ea989c17d10d24c4c0d9810b25454cc608684b302794cbe0be886904ee4c4c0d7810b057e013c951532d8d661b92995c66f0e094ca621293278bc21162992c6b70756188e3118704a647013c8cb53218e321d9a989c17d26254c7e0318090a63b1aec1d64b1b946211fc4aa8953060e316418182f516d62fc498d8b1b18b94c6e95885a10b36483c3724b1b94622c6c1838c59017e07541e592f4a6331d3c3d69232a62f05bc1db81a2a62b1684305531384ee4bbc988c6fb07594a9e0b78c558d4e0e4223fc47f1461310e36b8c33905e1eb2561c6b125ad11fe23f82fd17862b0c1eb8c5c95870bf45e183b103ba48cc3d5879d0f5e1d1423f8c43254e0f4461d86a705ea2fc4561808302ca050c0de814b02920e3c62a8c33061619dc10d8372a61f086c1b881cd23694be63fb84c0a5e30b8c17485ef051911fe23f8bc305fa28c2976c7450e61313e0fa87538ede1f0223fca3125f24bb458d81d707a630ec95383b112aa254c17a8bf107ca17ac95885a10b36483c38287530a12140c36f8c4f18ae18642a1827b23420b940e4821b235e11fc33c4753817e05bc0d187530e664bc4561530d8d561094273530b84f61722984c74f0f5a0fa2983c3e9257a0592982d19306e14c0e071845aa6031af427c52ff88024bf633292fb829a130297cd2ed18ba2c6c51880bf03ae0ec497a52f78096033297acac325e24b1c91952f38d6e060419183aea5e311ac6218c490106037407d52ef84ee4682976cc59060e28c2975c7510e8a0582974c7fd0e994b9e3a7875aa5cb1b5c431c75710c54b8e0bb86ab07214b863da9232a5bf05dc27352dd851e0b0a953d2a716d54b6e2bb822ca5b3052c0b252d782fe13da96ac5db08b14b4e2c08416a5a31a9427352cf83121af427b52cd82420682965c74b100d4b261c8826923414b1e39a87b2a58b012410352c38f6a0fa2960c55b0b594afe0249252a57b1d243d952af8bd64682955c5f523414a9e1818a30a52715d42d65277857a49123f3c7e70f7949763df8760a4b71e0c3b15259809e494e2ae8206a493017402f81d0a457003c3b05229838a205a913c01b011d485e2aa92aaa417012410052078bd60b928fdc1170c520caa8f9c82f0db545ae025916aa3cb15548f251d78096475a8f8d259045947b61f1921685cf07a417351dd87ca49728edc3f72455471e01a91eca2f307a4953486d8a9e476a435c1ed22f121a61f092ae90cf144494948658882494a42dc03724b5216635791fa90ab0f9493b485383be4922425c5bb2451210e1fb9226907b144490347c587de1f1241cc03f238d20de0ef91f090230fdc905480f808247ca402c04501251ede2a691dc862f079418b41f183be07c2138c1e304e109d60f1827484e7078c139442b87e210aa201c3ef080510261f784088433078410c421583c2085210bc1e1042d084e0f0821283eb077c0fa426f83c609ba0fbc1df03ed0c6e0f2831a88f30fcc23c440587de1012203c3ef080d102e1f7840a88eb0fcc23a447d87e611f223bc3f308ed139e28884e688b3145422c44e38a22138a3aec7b70eb91ed63db87b48f4b1edc3d2479b8f6e1e6a3a5c7b70e95071640881c48fe320443f8475590221d523eec8110fb91ea640888048e6b204439a474990221d223b7c7a90edd1ca63d487288f231ea43c8400f901e003a405c80f10151fa640787e8906320e441b47db90721f6a3f6c84b0fd91e4e42587928fef212c3fb45bd90b616f2417c85b10b11ffe42d87fe8fa3216c3e8479f90b61e7a40ac86710291c76433871c8ffb219c3fe47f590ce1fd23eac8670fa91e76433879c8f2b219c3ca4825906220f23d3c8310f4d1f3642187cc8f13210c3c4472d90861cb22f1c8550bc51e1e42a87869027214c409471390a61c4a3f0c8530fc11bde43686f6903321a437b481790d61bda40ac8650ded178e41785e28b7b20942de4525902a1492409c8130a491d8e40c85248ec3205c29241c58ec207123afc75f03891d763b181c48eb31d740e2471d8eb20712007c71d001d1c5e38b800e8e271c4c00744e58a22139225ec513097912fe28984be8983144c26044578a2a115a22ac51508a9116e28a845a88f70fcc23d529187c24a4293fc24b24fd4aee37d86e4a4f307a493c528183d64a02939c3e124e548662c09218a487079c921524583ce4912927c5bb249d48461fb9210a4270fdc90952218c524882902c3f72409472e0f691ca8283079c0a0520d87ee48328f7c3ef23dd46d61f291b485cb0f9417242eb87ca0baa103c1e7040d08060f382008407079c101428783d60a1a145c1eb05150a260f58288886b0fdc21a442f87ee10ba216c3f7085919660f6865886db0f8c1b6437187c60dc21b9c3e306e5122e1fc848a875f0f841d743a987c20ea21d3c3e1074d08be0f4822e845707a4115423183d208c2146c1eb05190c960f68324865307b4194449387f2124a246c3f9091908a60f48228882f0fd420b436b87c60daa1b7c3e306dd0cb60f6832c864f07b4193432b83da0caa147c1eb051d10561fa84148823)) (q (ReplayFast.packedGroup 6 0x3846056828e998738742218e10839f073ca208cc31976379e9e5824f1b39330e6618ccb99a24f2c1278db0998710e4661943d199616e465693cb049e35a2665c7c50c1a185c6654cc380864fd4a0c8cc31bce0aac9e5841b046650da665d44704664f2c6655447a88e332e2218ccaa88f010c9fa941907c60f9403082310a4e0aac0f987690ece20a438c86010b22163c2e9841b0cf61b046fb8de90962193aa22cda1083650ca3e2c43900860fb49fa81e50a4a1d8c3c6876f0f8a08cca21c2ab03e51f16a0c83e307ca08a411593cb00a6006c2988cbf198610c420d84530f894fd6a0c83e307ca158c2b3823100c232fa0e7c1cf048a51020e7d41927ea073c6e58ded9be650642218dec839f073ca20cd3128732c6c6a354318a6208c258dc4431a7d073e2b3841f07de506438181cf006a2c6c64f8ddf287250c43b38d6d0e3250f42c88469239950e61f0883703e60cd419782911a1636dc1ec82b5035a338aa01c0350ace107c02c9402963700d42b3841f00b20fbc58d885b28071f043dd87290ede1c6404581f30602164258dc035083e01641f0849528722c6c223943f106e07cc19a832f05220a7c67f8d6b2806336aa1fc567083e50d258dc4950ace107c02c943f0e2a102425d8e15094a125c6908b1b1c1550fe2b3841f07c6206c2c9867b06f636c2a1cc56707de07941f083e307ca50e4a1e8e01087633cca0280ad05220a3c0f985b30a6214e43b282310e2a204c00e84090c2e12ec9388e0aa87b0f841f2943b8b8e02e41475439888e10e4a1c80ad017233a2a1cc3e107ca0a1c148943783e650d63b38719286718042c853f587c20f946f18df71942352c71183ed00861084a188d83088e10e467b8e05015e4fd2a18c56700b207942dc829f03e61d943b687670e2a204c39387190f8a102430b86150c2602342c885930bb64e8c38687f9102d50be2b383ef0e2a204c3e285bb0b72114c2188e00a85b1cf4097542b84924892a14c67b06f63612a13c7130eca07d2a12c5310861508e299832ca84304043078478a83f0a1c6b3541d8512359aa0dc7e90ed950661f183e5282f16040368230a82b0244a09c01b0199504622e91a68807159c201540f80c6105aa06c61d0c9d502e38391b2a8130f841f181170c520cb2a03c8290ba550161f083e527d1500e0d683d8a80349349ffc55f0dbd4ff617a8beea7f7187c1934d63876e30f26aec6df07b5354e6b18d53088635729fcc02302794fde1c1831aa7eb171c14753f38d3e0dea9f8c55b0ca94fbe1f193ed8d3a0dea9f5cb1307722c729f4c0ad050d4f9e20f856700b210229f2c03f025a1cec0fa53e38836159c93153e189864f7e2ba8416a7bb185c0828478a7b7043409e53d983ee18ec9ebc8250ed54f561f083e3064e0c9429593d3802a081a9e8c6110c754f3e02493cd8abe081a9e5c3e307ca018411453c98d4e20529e3c3b9029a1994186835524661e543d547538ea607ca243c533082a121a9e2c1eb03d20b92243c487099d4f0e2d2860a8c47189c31153c18cc60c341a953bf8d4e1b5a9a0c02d25464d020f8c03f03e14ef605f81d503454eee322864d1e754ee68d082e904f6087c2a153b78cc21a02993c0e3264d4ed637f860aa76719840a584c0a763062435e84f4a75f02f40b681a2a75b05bc9d5c6a7071d4ea61e9926aa74f19d41b953a58cca05341ab53a38296198425f53a18f2e1e829cfcff304823a929cec79f10314e6e56e92e5158d4e662ac83fca5cb0efc9725397a72e091c1208fe2a72f3a5c1218e54a72b1a243798606a72704540165201815a07ac90053918292198c1ab4ef585620aac77a538f85620aac775538d9e220aa47f2538ba0320aa479f4c6b8d4e1a946355389971610045ce538782ae133a9c2c6610d092f260a4814b1791453e79088652236111c8a74115822a04440e852278026489a9c1c1db27030f14919537f87c205f40e8537d82fa0eb25b5c08316d54d360a6934ca6f74d648b853798f3e1eb296fc6ab25bd49ce0be9272a6ef187c32a45b182e213fc91a45af8b5e149c2d848438bea4aac07682e91086087410f841708d11d660a68665038a1e641aa474d81d2089417440f182de07543a6819d01e203dc3ac874502bd1d363a8874d0e8a1c74079815ea6cb4d940c18324a6eb015c10c537388da4d3e2fa934ea6e307341b9536f810605929b2d1f726ca0c9a9b6c5c505194dae08f81d303414da635286d6a5d74bac0d253678656472c31484f4a6cb189c27a5363808e02429b0d24901214d7e0bc813303614d7618691fea6b70c341c7535982160c929abc0dd01b6304a9aac49309714d4e95182e8a6a30fe41fb84f2a69f03b4174534d8cca0d520c7c733031e03ea9a5c01d026d4d2631b81271f4d4be697c87d8a68f218c0d152e582de1a9c97281a2a5db059c97680faa68b1d143ac53438096032a9a0c27923414cfe10d82e505c61bfc0e68370a67b09dc955c0ed25551e060078780a6771bf437253398fa604f2992c3e126494cde023924900594cd6085813ca65f06241d5531b8a5214e432a53138abe080a624c27d18914bd60d18c5d8eaa1eca62cc75307f9315e37d92ee98ab0894624c31d005930ee2ae85ac978705bc5e14bf180e205920bdc17902f600b25e1c3bf18a92dae0a481649637187493a4a318ffe) (ReplayFast.packedGroup 6 0x36d2051c341014607d2a11c3e3283f1a7c1be53f587c20f8c9fd4dd3a596109ca04830b01aa327c6e98d0b007e4fd49f18de90147183c250810107e603540f087650eda1dac3f0873d104a11e423d91c9025a18ec31e866102961a94282817103a61c1c34491bf109e015c3d481c50e26028c27353f5868251228e8c4a10c1e47429f1c30b28914b2e1f083e326b109b6108826d102537a611a81f49a1f0f841f28e1099cf110c70c442787c20f8c9ac8426998f018c9b14427a7c650241f083e3084e345466b8cc7093a339a663c3ed01aa15a411c83e3198e3294210885b0f761c64931867b06f6341a673d3fb1a49331e1f083e3064a007441bc04501211ede022804301aa08e441b876d0f7e0ff420d931f1a1d109e9f1804307da03542b48239281207843db88370eca1db43b5873d0f7e20949fa84a910b60ff420d8ce7084e331c6f4883d808a4c7a213c7e10202183c8e4812d102611e423d863d03a6052c21386a50a0620f4965816499cf1f8406a81e119d6328c67381010c1e018c409847908f612ec213841308ba33a29fac3e107c64fd49fd8cf6a7eb010c06a8239106e1db439e93f5283e0f841f183e5015a0a3c29c8326a83f50241f083e31aea360c080849f0c3e04bc196818d2833005401180cca7eb010c06a8239106e03542b483e107c60c9c306861f27e91ede9f1804301aa15a41f083e307ca0d0419283270046183429c861f051e360c3db93f587da03540f08765102616e471153e386160f841f193e326b251241a08d0aa7c750246e983f301aa15a411c81e107c20f8c1f2832526b20c9c0118d0b0c1a14e401f828f106e35b43b288130b72377a9e5c45d08d94aa61668d6c856b0ad40f9521f811620842c84d5399b650f46744cbf8ace1642654c06126c50c5630e927081ab354c18a80d4896b1a642d34409806e0ff490f808a862b0f8c1f2926d04a236741f183e524da09440e7cdab088636c206acd5328320f8c1f281cf25524f2c9f180d5052232a411982491b3a32cc6d0944f07da32fc2b380591b0a07949fa8715081212ec18a85b30a6214e440982310c22185c00e8db51b5212c49384315a832368465980590e2a102425d81e51b3a00dc1f683e307ca508c6da83150136006c3898231020a14cc6d484b501fe341a18acda10e2a101c229800703ca0f841f2828f283e10c46b488131b4a029c92783150e25508ea0c8da11966016438a840903ca367401b83ed0c22508c6838813283e12ec0f28cb32832368402c8d9d006e0fb41f183e50136006c01182310a661c4c0828da9096649c29fac81b27e9508e30881e507da03fc25483fd0f721c5440987130136507e1f083e5051e36846b484070b76114c2188da4a53b0f841f18a2f14820c3451c4ca983d20f8c1f292ac81ab4f8c9e5929d0492367494e824904664aa4a0c83e307ca32fc06a941f006e508c65480cf003608c42939196a84700dca0c92a9197e4a741248233009a32a66d08cdf00b232a294ec3e307ca08a4008929ca83f4aa4659541d93f2500e17a8ba6a53b0f8c1f2929d045532fe20d8421197d0356394882328325074a0180d4a83b50641f183e50a4e08aca01c23304924fd66d88da10ace51123e2c7c51c4503561f183e50452004406a53e3a7c636b29e5d3cb1bb6154470e53e383d20f8c1f2824925594f2e2a3854b1bbd4aa612593ca839f073c954854d0a9634c2954cddb0ab2350a0e7c1cf1aa52cde17a8b36a3cb04143894ded82964e146f3d1b902c1363625d84d89a6b0f8c1bb4d2989524aa2665c3e306f532b602c808c995303dc0454b1b8a721942317c61d096b043425a92708b97004400e813c839f073c2e5944f0c5e2c6c6a183371b292c6ea1c944f28320f8c1f28337008636346cb841b287e08a41199451288518be69883371b11172ea0c85cb1b96376c6988ddf0ace379c65d841f048a00d4a1a81f48b97073ca0c862f1bda330c2e58d471996010c20d824528060ff43e2c4a31c29172e6618b1b0c220f841f183e50b9608cc122822904564f2c3e2801b0a6216e41478cac8c5f073c66183ed283232a469a8d8d1be6077c02194090c5e37a4119860f093a07d43b2876d0ed61efc412885b0c7a4fd42e688129953106c69494090c5e08cc6548d471c16010c24e8df798b207d2654c62f0466502420d856707da0f841f183e50b9634ec307849d195208c42988533065a008c085828f19f2349c02081e30b7249741fe4ca988360fb41f083e307ca014c00d801d00c20cb4654853910b60a3c3dc8d2703c650ba317c3e107c60f94114822b003a508a2e5c04303be106c2b383ed03ea47943b687670f7e1c641fe93e30b2218bc2e58812839f073ca1b94471bed34a6a0c83e307ca36246c68d291b2e010ca1f82290466514441b4df7a8320f841f183e51bee5124a278d291b2e010ca0f8531287e08a4119945103e60a4414f941ca8a308cc2b39434a87f507c298804307c20f9400d8061051e32c46b38245287e0a7c0f9541f80860f841f183e5045608c4119801b00c232c4a1f81f305220a7ca0f544f87c20f8c1f2944d864e0c94299944b803a08c26fbc3e107c637daa24c3e107c65122a23c3e107c6511ca24cde327f63622a23d41907c20f8c20d8df79b1a4fec6fb543787c20f8c71093fb1b29073e0e78cc31bb5))) (q (q (ReplayFast.packedGroup 6 0xf74324837a841f00fc0518d8901fe0cd467186151ada0a7c0fb876d0e7a04bc09681d30ed620943b2878b0762184431e886d070d064e6c48d0b066a00fc0c98ce7035f154c6ef41939b6e362468580ff066a00fc24a876d0e7a04bc0cc8dd68207510405180d5032606bc6c48ce31a16185401f833501fe35b41078d15059a040a10ac023019d08462ab861103ea0c643c587648207040c3b281f50a36145c18c87730429040e8cd878b0205083ea20820f19c618546b680a31b120cd401f8c9f01aa07841f083e307ca0d3c6ce82110ec6378c34e891d17c60de423f8389062608cc3878ddf0d0a154c2dc884503ea20543b2856b10251d8e2538dd68423035467186152551083e671820f0146362419a83e517d1083e30a820d9ada0b3406a41af8326510405181af19ae1d8c0518cdd041e336c07f83350ab2010c1f680d507c20f8c1f28c2f186e2fa4189820d03ea1d943b78210841f03fc19a876301aa0f841f183e5185e30dc1078be88ec7129467641af8ec606ba3d3c55b0c3a1a6432a47638ec634642518d2527de341a3b1c3e3094a12a470c93ed1b5506be0d786151afe110c6bc47518c220c6418d863d0c760d3c95386c70d1221243d0461585765012309d41519a90e1e18d83872632068a1e7c61101fe1d943b6876b0f161cf441283190636203c096863d0c760d3c1c381d30a1a1c1c0d1868910921d42135c5590086035411c8c4f079d083e135820e879f15641f6885b0f6e329216ac337066a3492107c55900860fb40f0820d041e509a0d7c2d51a42365c2ac8043066a06bc14981f6835f0fb40d742d585aa110c68c426d820a09b216ac29f0ab2010c1f6829b066a07dc0d7c1af0ec90a6e2218d9084db185c23d4193a882028c0c98d871b6e34241f680430ab20cd467387651b8a09b421c8dbb287a06bc6b5426d9a1212946df41af81aa07841f083e307ca30bc61b8be9062609b20c9d4410146072c0c98cdd035e0cbc14d82d4862f10e4679421181aa07841f083e504210b5616482d48423084410787630e2616cc04d828e85ab0f84159cbbb076e2bba14dc2b319e5064ea2080a31936342c0c98291053650146b641938146362419780d507c20f940c98d6d05a70e0c1668be2832703fc01f832f0dfa50f46878dcf1bbe16cc294853907e2154c67387650ed21dbc3c5882905a61b0437085d30326180434c8dda85a703540f083e50cae378c30886cb0ec60c641088bf2832700fc1978c9f0aa60acc67387650ed61da4003878b0f4e20a40c98d6d1a1e16cc29885d30c0217e42d38dda832703fc06a83830b7209c413a831b079e0c5c2e982d505a6029430986150e22064c1a692289a3b003418d4cf985f2085a673cde901a9326e1f08c9b19f2340c1978c370706339a67cc3e103960cec61b83b703662c5a64dc3e31936340c2548d9927da361264dcc9b19ce127c25484a51a3a10e47118db11c1635fc30e869d19f2343a68ecd79287a343c7028da50a5214e4689c69d0ca933e6294865499d71a743294ce799fe3366a1e8d130872348264dc32f07060f841fd8c3490571ed44284103842a147c18c40a38146040c64d882b19b1328e38987369057502469d8d3107c20f8c1f2832526b20c9c07e802319f214cc30685390a56187c1478d4b1a4e328c67383db105634fc3648d4699cf1bf436f482b893e0a446a385b919ce0fb406a81e1105620fc3b085d30c7215a42fc867b0b4e350a673c49f0fd211ec26d8439240a34e2651c3e10a720f941478d271a9634ec6988cf9093e0354697833f059a0f9425c8be89937040ca0480d503c20f841f183e525964fd464d8325064e4f54011860d0a720a3c65193e31a4a383c6c183ed093e16e46da825504ae33546758e2099470f841f18325064e14ac29c83e500460a3c9ea8c9b27ea4b2c06a86fd0e06328c66b8d0719fe493412b86e11a12347430586cb059a18046144ca387c20f8c19283270a5614e41f28023051e183407e93d519364fd4081940901aa1bf46518ce31ada49343708dd31b6d328e06a86fd07ca12a4651924d0dc2339c6de8d751ba70b3419f86cb17e5328e1f680d503c2337c66d825504ae16e46518ceb19e1339e25483ed01aa078437e86e119ce366c6b5825504ae16e465b8dc319d7216c2b4925c99cf12a402083e1067e1b2c8e88c3d107e0edca164c9ba7ea388c9658ddf1a4233cc2548c9b1b61332e15c940499370fb406a83e107c60c9c9ea85390466095412b8d0f19a238746bf805710b615a416687b9084f466c10b4103820615542a78dde82070f841f193e30aa24fec71140a38616028c2ac85572891028e21392cb1ba6040ca1a8dd32596109c0818cd7281233ac64d80431a2a028a081c103199619ec8ec93f519ce388a8ecc04307c20f8c25483411a2a07d43b6876b0e7a209431d860d065a03f48ec94189997010ca048ccb1a2a50bc1a081f50eda1cf4a1b818d239236a2a1cc01b019d50de1f083e328320c92a0ac045282950be1f083e3285d345611a80d482070f841f18d1d064e502468a8d0727ea3494307849d06161a7c29c8d0f19fe14ac2998d07193a010c06a81e1046a0b3414981f30eca1da4003919b0fc21e244258d13240a169c2d684db0bf2096c23d847506123294005810303ba03cc3ac8212a86b4fd467b542fa7f6) (ReplayFast.packedGroup 6 0x1d66289875898ab07b462a538b8b7e10ca8f6c53f23d949762a7925c84230cdc1084d278a8e349a77acef527152dae0ec8b6aa693142c9a451db87ca476aa22c11328890ad601d82b4a85f152ca174d0b8072342a994c0e326514c360bb930ca55b079c95642a5854a51b2a34c25328d1513e0a9944e9c4300d47105471847e3272169c04305a54eb61df93ac90b70fb442d484b83c6212a41cc1df10714876024921ca8df03740ee9233258e03eaa36c09d0b7209ca09fc7d3027d51ae023813ca8d3156c34c928ea8cf15c42b98704a8cb198c1aa546384ba1574132546187a2517e13b8d3ea8bb02b405491a0a43b096490e545b8dfe1bec315928ca8b314d429685a6a8af01ac2094487838e06c20a8c01d02a2121aa2ac5bf0869514e2bc8414a8a3019c0e8544f84420dc2a24c4a309523e8a84cc255012d3e5e2b482169ec73d8c19b83351f2d3d8e7b1834121314296a2490a506823d92a24c337066a3eaaa23d115222e1b24889503b8842107481d52bf84b24afaa22c1cb2887188c19548c383b60582460c8c11186150a87dc1d703ba076c4d450e7a1ce110c21c90faa1cf43ac21e90e689ff11c427f8f9ea87f17b42a15437815a0a32a1ac6fb0dbd4b260b481c925914c5e0eb93168633184418c542f88364ada9a1c1ad015a0aec9a1542d8c3e313a8e1c61f0ca107d601f91c303e950a69d19427a70a1fd442254098abe0924103523183be20e4918884aa7f709dc9d453e38a56081a689c55f1a254c66085813e8e771cec98c53d5835a4d0a31dc4a10c754ebe23d850302514e7602083fd0f721e2c07f831927224a1a9c3d3d703e94c6601f812ca5cf466c3904df7808637da969c1ad026d4b2e056828aa58b1ca43e4481f903e163a954c60107060b345fe52a782c249a695e83e8a4bb1b2431c522b8c6a3242910c2cd041d4786011813ea38f015c8e351d9821604da8e8c56900ae08fc10b4e218a9a4782707c54b084209142c94e0b82160caa702c25525890c4e2ac83129bd301248cb4de3857a36926e9c71b0f7936f61d783dc81c3187c19540df81be03843894dbb90921a226d2c55f248536661b9837a9b1f013c1044d8d87ae1b926c3c6ab273a4d726bccc330da935d61668216903f209440f4d6b8216495214fc61101fe0ff43dc87c10f7a1e2c39f829e9aa70fe49104d4b868207d267cc59119f2022a6a1c4c1083e1a2269fc6bd03120eb269dc1e903ce097a69cc06d25a5349e12394329a4b0d648b783289a43016c10b4d19a76213d40bf83dc9a2b345419b83391c75345671e83411ca5343e1c083dc9a170cfc0ca91c89a131ac42784d038a6208b267fc5c70865339e0bf84f899b30e5419544078ace107c02c840699af1e543d583e899ab18ec33d860f0202363423c4ca186b208ba64ec56926e9326e8cf8716989f0d64194491d813e16dc915463f8fd61cfc09643cf8cee4e1a1a7c01b08610c4e02181f685ab0f5493442d3807600d4717426b84fa06141d3420f842e0c243c48774835f08d40f94193a7de337a081d4410146040c0c981af05aa0c4c107832f066a3422107c3130ab2010c24a826b1a12339c07f87650eda1f8439e812f092a12c46de820f1b7d09ae1898559008612541f18ce70eca1db43f0873d05a603fc09793ed04d50b4e06a83e107ca0b4a189c5590086340c6c3833b19ce1db439e83cf12390b562ac804305aa0c4c6cc8ce70ed6209431f8d87092a0f8c1dc834e8c7f361c1f081cb0c7e06cc589463f9a060f3e0cc8d90869f50a431f43138ab2010c24a83131a4a372407f8ce70eda1cf409781991c310c4e06a83e107ca0c4c68482d399b20b4c67f43138c22156402183e30626339c3b588250c7619ec1bd8d9a862703fc30885590086339c3b2876d0ed61e2c39e829f904a0a6e18d880f077e18f20d7c1930206510405181af05360b541d88559008612543db8d851b62035468383cf1b690a6e14d83130f6e0a7c1a7491d892a04bc08084b11b1d1ede2ac804319cd0a7e07f8043092a1d943b687e10e7a04bc135c495096236a46d5820f8a0609b20d7d441032615640218103092a028c1358cdd19ae03fc19a829f19ee06bc39d820e853f0cd41d885590086035467983cf03ee0a7c21c8d5284d751040c98103014609aa309c70f07d20e1e415868484d718542ac804307da125406a81e1070e0b543098d03193a33fc6908d25053e16e430881f704d61d943b58813104a15b42b5863d0c761b0c3638763902a1d4642286888c270e1c16a86150762156402183ed092a03540f0834f01fe1d446c18ca11c460a7c0fb87650eda1cf4097812d031a074c221861300ae056c38980a1014a4b9c9d747518ab2010c30887510ec607dc3b6876b0e7a2094407863d0a1a38523b1c615052635fa3a8c3b10ab2010c06a83cf055607da1e7c61101fe0fb40f087650eda1dac3c5873d104a203c31e85cd102615a41e7875085ab0b5468183411b310e1e1c3829b8536348419a8d9685370c4c19a829a870f1564021820f0eda1cf418981af01fe0d3e14d8d96862734642218d20841f0f841f181f703ea0a4411983db0c920de20d7c49507c20f8c097818d0625064e08184952882028c1f083e31b12338c685803f066a03fc6ce81930c2a35b40d78ddf053e07dc3b6873d025e06341078de30627)) (q (ReplayFast.packedGroup 6 0x114628383fb08a1500ea9185eb153255bca01558b817e0f2ca37556f85ea0764a9185eb0df6562cabf8bad010655bca6d8bb6aadf1bec387956f0dca1d141d887af07d1562e9c187af0e8a548c2f582f503b22eb4041956eab13018404855879d5a42f4a43824f051640cc166905aab0b1934a1a5583935a560617689aea807548c2f59402975f0bd45d7555b8106556aabfc2f517712a6617a8a98aafb379c342557b872a0a22584c11f024a2c22abcc0bf15e555de011801d01dd55d6a9185eb166f2cdcaba82fb05e627daabacb3713ba0bb44ef4b3786060bf459b551b8c12546c836557382ae0dcaab8ca01024a0fec31b8507095d55be0b18165024a052c5d884d1176555b6ab08f4b083e53caab5d56d2ad62c62ab6c11f02423132ab5c125165d527eab5949f15dd55ae08f8121177d55a66f689ecaacf086c12f4f63848e09047b15561a14a3d8e7b1956120354b1602c93e7258a022aa79cd1529e5559636986ef0d0920d630388350d15558e2688b92aac30ce41a08fd0a3df47bc690555f866e3a1297cd2f908b5557617e89c0aab7052caa891e3a3c60592aacc3fb0a123c8aaa8c14b2aa1555e7ff82411d5d55560a494648e2f022c3918716aaa74af4461555188021984260554f905e211a7b1d0a51ea13d2e7b18f4aaa9b0fec28481211f0d552e130821b06f6099aaa4c1c108b554962c39524a94b533ca528bb4aa8f108420f8ff6aa8b1f4c0ac55438e061bfc1b9839f03a1550628386daa68b4d140b0553f8e163f32934c1db023e0f0c9348162aa7b04949c192bd02c554ee08981d0a3e747cc3d651bd8cc605248de5539a3720592a9ad1a722ff45fc85c90c1087a42f28bfd53522fe3c42a9bc6cf0d96437aa9ac4471e413a467468e99088e10e4715920d1d2154ce7178eb108823aa2a98c41d219554be2b7840aaa5b06240c08490aa5705948dc8684aa4711b42fa94cf0bea548c5dacbb5140d54a60ab8370aa4f1d140b155258e1a46caa91c2ff2995109e2138764aa430074048551f9e7e38e420f8f2ea0d710dc83551459daa44c420e9144a80f0f54372482da80e1da2001c827105a001c3b7800303e554768368e7b2a37108482f4d218ade3482a8cc11329d9545e0eb83cb2465536e32386dea1471ffc3d64fa9a1460cd47d453698d3e536a9a3c171268e4da268ac1ef1a2a393419a8e88837306e472455158ffa4c32a89c03f03e506e619a8e8482cf1a2c427874902c7059c0dc816282db06f40d0416b89ae04ea007c16b02da003aa4bc633023e3dfa5a1d4e5292e2d0c1818a06a43728bc53a8a612692275a20cc41924360b8aa88c41501d20b8aa87cfc100da17d4a294fbb85323eeaa86c1491f9953e63878fcc9df73bec78882972091539e78982b121c53bee15882991df5533e17f94e6a60f4064a678e60a1c3438474c842121813ba677494f89f9b076c9834f4ba0163d2c19c8fcca9d30bfca74550b815e033aa84d5012001541e0229360aa0b017c2675503a9fe3bd420d94d72a030ac477754ff9de253f61589008a9cb0bfca7254fb84aa482a8ddc2ff05da3022807c189075d3f0e806900f200210dc80a4fc180da08b2727ce4f047a397a5b5c66323762daa728ce5129820a647e1841f1f8153e67e282971ded53de06794bf81ca52fa3b8c56923a21dc42c854f5a596394673082991ca13ba615882991dd153ce68a8e6299af1c3c0ed8cd6a9e3076c6dd522b8c6648aaa62c1c9298a0b8a75fcebf1dae106c7594ebb88023aeaa77c06b0996105aa76c397065553ae17e8a2ea9d30bf452754e785fa0bb450d54e585fa0bec4f854e38e8a1e5c424946502c20ce434254e19f1251247d554df824a18d41a454dd8e0e18cc34252298cc6052491454c99fb2532472a54d7a9ae4062a53c04b294d46768ce8216a3df1ddc3e391eea9b71a742b054d98dbe0f7aa6bd00908364002a6ac41d1ffd534e231806d0829534605581ab01a5533e2109000a99b134420854cba94a17d423654c1a032530473054878026521a66bccd72721532620e8fdaa98f00cc72c54c5873602d497854c387360a32a60c41f201136ee1f48dbb0f5d52fe05682e2a97b100426054bb860e26b2a5cc6630d0952de0b094b5837a0672a59c1ad027552c6a49884ca95f0c1c4fc54ad883e108488a48219042022aa55c307141152a617c8bb6a94f06b409b802301954bae08f81d325d5529617b830713ed528e1838a0aa94304542494e6d848e39b2a4fc12515ed52763968774a937198c344500da01a3ff421e8ff8a01b10e4221900ca933018c9375497860e0c144ee5043a08608ec76b54958e1a52523b1c6630ec5525633186070d1220d64248834a92720c430354918d3e16ba5dac2f51769523e31990b4a91b0b742fb4bbb97762f3e1e283b3179d3c5e78b84391e29520ea4190eea9170b349735489815a033a651cca3025d521e00d8090a90b44d48a9843b1e812eee5e283b91775520e78e843b21f94b9e01b842100ae4744973808aa9033984a3fc045019d51f622f920ca8f7018c20a431b8c2203fc18d5479892a194aa3bd477055e0ab477b54779dda0ac47f95475809e080218cc0ff063133e602b87b90f821eec8cd87290e3233e2a39c2f90b2151b6295852706b2328400e832ca2d707a48b55341a78a4d029dccf3b2771) (q (ReplayFast.packedGroup 6 0x107489555c5abbe5712af8c8df07862522af7c61f249557b638195eb815602a40e855e98022004c07755e780ce1052aa4c6610802552426055e58b820a2a833c30d269939467288293055641b4833841f1cf5578e05a81d0abc315fc11855df8ae215ec13255978b7e4832ac0c20b05b155be1bd82648ba356bc0a685d125870bf4ac045d1ab5e577c2e8518ba3164efa2e8c14d05da0534a6785e92bba57840ed8a1f2ade1eb441787af0fee0f2450a85d12586565aaf0c2fd0299577e0a682fd2bbe0534ad795dd299e27dc0ed870f1106221494685e7141a0f041f487af286a5704482861f0c3a1364aeb8a0eabbf0bb40a655dd85da0bf450e55a393b2298caa68a50aaff2734514954d144955d6241945a98433054aad8c20a9eb134460254e3823e074c383863315e14e869d0838a83431a94282817103414bc600d80e925e1379e330814b1bce1a229c7c48127614e360908b64a30f033c7745047829653e277fc04d013137a66f482af052a41226f4d047053242ca5e4c2991f792ed68c38efe975f4e3c9c649ff855e0a9c7f249058292198ca71414d9bd2135c0a645b1878616c20a6d5af1bd22ed4aba85a50bd21bfc54c8bb1120a5074092959d09aa27fc0a6814b0d421904a7a957e829b27fc1ba8bc903b6568c0b086650e821fd4a5e8baf029924164828bb4abb74e0caecd32929a71f743d94bb38af2534a501c5710b5527fe50182f5176505364ff814d140557560eb83c307d1568e5d482f513f537a66f495af153137a6ad78bb71bd21344ad789f7176a17942f485e7283a5754ad18a030cc2570438795c92afd57565d782f52b3a556c5d94de9ab5e2cdc5da85e713ee1becaea860909b21b7c32a861f0c3a575c1bd918904be37a413255d78dfe055c1e794d306e55756a0e8bb1287f574cabf4bb5a87e56bc5da55d383b61c3c9c08507078a57243d686ef2ba320bc932416d823e0f0c0b64d43829619840ed870f079648cc7e687af0fee21246a155b78a2a4c3435595b682db074c0b683e8920b179c2f295af13ee568c48282f5120524162f385e52b5e27dcad1928d05ea2412ae7c15709b12ec65d882f5140155feabf8a0aa46b076c1e195a507d206f43d98755246955f609081db0796142c919816d8f5e1ecc3a2875502d9218e2688bdc83430684431926495e30524331957c887f06840ce843f264d0ace15983c307662bc294dc50d253557363289170ab970dbc1b68153045957269c18633070d2a6654c89acab8f01c40af55c584620992a58c70d0c66173ca588682ab871ed49c155c18df6191436f55bf809604daadec1e903da0db2addc5c1259556e637d86e082db05b40b055b78ffe2062adac5710b4d532e0a3858723d300d48f48e20a87f17e4a6545f18be250faaadc1d92ab556ce38386310d0956c63d78793068d56ae0ab95ab079d034e00c802701a5432e86590cd0d92431aad7c5f50bd611b2ad6c481231d46e68dc88c2829b0534a5e47518ea25542ad2c1db2b4912fe42484bf0c5a4e12ad5c62906e556a62c3949aab4f086c1ba9528ab4b047c1e192a6a9ab086c1ba8264a93f0c1c501500783da0fe43148542916722c445985429ec73d8ca7944bf8cca053437d86ff0fee1e5c25f4a9fa9aa401a3a8c6610fea1d420b3c1250c6a059a345d49f15362a7c0938a7a897f12fc9a6846f061618aa343c68b0dd61a1aad1c88110fa150aad0c6610d11567e1769596976f282417a8bb6ab3b2eb417a89fcab3705fc248559981de0742acbc2fd1425565631a8633172928c69868a312651564e0928ae6ab23038c97cc14d25f1563e31b847eab1b13445f5475b8f3e1d6aac3c423264d560e105825eaae31a9c1c6556f879248caab2c849105e548a3f8c50707f6049431b9553095e1fc443055538a0e18dc36d5541883e116aa91c6332ac94be6200866525f1540e3cb8354a9ff0bec1768b4ea9eb554c9c154dba07640d2a01c8651e4139ae12182351cd54ffea69947b04c1462637f94d3046201a42674fb7848e08ec1208fb693ef548c2f586fb231227dc9ff940305da287ca6d8a1ca8074ffc4fb95230bd64624ac182ed143a135c5068a13142e4e0c31b81250a0e0fec3d787ed095d4ffe4fb91892a4617acaa082ed143e284c9ff95232aea16844fb85e90bd614a42939403055653fca7a947b290e51fca8154f5a9ea38a2a7fd5230b4217ac294852700e20984a698e5125963bd420f94feaa8327dca9185eb2312560c2f4870703b60bb41e48a1514260fa42e887af0f5a1fdc41792c3aaa24b0ca8dca1909a2285aa01d5232aea27dc2f585292806546ca43828b28fe3ba2a8dce291cc24b2c1498e7aa983157c89a540380e2548c2d085eb0a52149c13094d329820a4c154951b2596547a961c7070c6255024fbd1890df6500c50589f729b628224fbd1892806282cac289f92312548caba85a12806282c4fe85eb2b061c3c33d81db13ee17a429485270df62804092863507f637b450193ff258601c4a4392690862561c4e484fb25ae28129ffc6fb27fd4b0e37d826704c20deca6983cf08de12b437287f307624b0aa01d1892a4617acac189f90e1617ac4fb85e913fe4e0c1e287af0f661eb43f688490fba20bca018a0909ae55c44fe54038c664c9c34286ef24ca10f4369518985fa500a774d1891dd1) (ReplayFast.packedGroup 6 0x5064adf96470466175481596830156033400c802f009a099c1309177258a1364ab686c4ad071bec05d944f0bca17a490696712d0e5a0481585ed28265054ae285d103b61754b4284f703f21b1406681572bd91b1638396492c621ebc3d987ab10921f74b2b85130cc24e143628814a05717b4a0a85d104665a0c15e82b92c9242bc124902aad0717b4a0994152b8a513c2f49453017659c437d85e5241a5a1ca0c95bf2c8e08cc13382612d0a45dc0b480ab019a006401792c509b25a0cab6c4f1096212042b0928ca58b12ec26886532afe53ccab08f4b2ada4b12b41c1db2d054bae0a592eaad0f26a44e289b10e1e143497a816902e213dc4df56858bda174437d826704c258a48bb82bb1b7958a613382c1015a58a2b41d6492c621ebc3d987f70eaa1f740d1965713a655444e855c586f65712b40c9db14661c3c08f95fd02d205c427b8a70ace327644e18a7708fe074c0d2c11f079a14340d29382a96b18cc38381dd270220ac9c2544f8ba252d46c6884dac9a2134b3893fd2ca659ec383944f2b921344330965aace30c1c426d64d296e594c3879663109a5724ae986612cb22982426d6532cc652dc38785d52ce218cc343884d1062173c303565f86f6597aa5ad64d2ca652d49fe80bb2c9f1c3cb27567f815a0b02b30c3072cc159f642294dcacf70bd4614566185ea3062a5ad653017652dcb26870f296a5982b2cc4d12cb152d687d94b4acf3298417b8a16acef2f8c1dc8bf2aceb1bec96b5673818e59cc0be81ab2c3e0b02b39c26106be1c0c0e856718b0e5952b37c6fb057a1b82b2fc26704be0184afc564f860e0bd4b2f8b0c94d30c1c53454b585ee593c4eb87b3023e56941e18755296958e6b1c802cac0724fc45352b38e06588c9598230ab130114ac44b0f85ea2c3a615c2f51855513e18382f51832574c61450cba83256fa71fd5d517e30bdc4e545ed8c12432c2f686ff17e2513c2b885d10e0624ecb0e85a718124ff40fd88372c9a09740418e9b1caa0d0419b8e3f1cfa042c8b595bea1971824b0e96030bda1bfc5f8944f2ca6595441b90cb296d59b608b8490a1971bec23186df2cc618cc865966b9d3610748614bf18c122fc2b33d5e7099d2fc62f685710b061744b2685a703f6594cb338bf1189159a617a88b7125a556c49a4bf183b61c3c0a491b32936082c427825d0e922fc2b33cc09060e0bd43878b6b17ed54be02d952e9893312451c56658c6618d453256579432295c9948a668bdb18242f65649ac920f141e589ccac93276c1e18a32ac43270c4ec8a772afa298ab00c2f503ba58c453e83cb157524fe17a893eaa870bd445b54ed85ea24a2451c2f7114529a617a8bf68bdb580ca2c85710b4e14bc534852b0bd9312617b8a0e8bdb174406380c904ae094437f837b232658842f682c108ce53b22f6c5ed1c2231240759542a96f52dc50653fd860e4ff2534c58304b60944b0e85710b4e14ac5348c092ca6174437d86ff2c9a0dec04196012b0a1b8426c941907a6055c1959620ac030764183960127fa5994b2b84d12c9204ec9158e4caccb19846dd54b785ee28ba90dc1d3023e52da534c0bb0ba21bec37f964d14d213441bd966102ae0dcc90d86e128320f4c195521b82760bdc90d5663943e0bdc53a54f5a9ea300a918c2cd246130261838c08acc3286c4e58a0d0e22597e08f95a5037a57f2534d6532cba29a40a582f713ae28bc38795a4acbb286c4e58a0d14321c44b065655acaa293ab2dd6572cb329a450c565785ea0c1c60f4a6985ee29a255cc2f51571595617b8a12aca7594c8b482f5184d594e8b48a72ac9b5934183965185ee26bab27ca2f2baa275ab26c9c105ea2adab25c6631b755926183956aac8f005c01280ccac5f1bfcb09836f2c5e4a32b22c2612c7a0884077564386f61bfcb0f9193063e582aa09c01128255906a0c832a98130bd4604563d8e060b0c133826106f60d7cb1e81d0ac7f066c4ed4cbf883632fab1ec39b2c6558ee20d8f4aa9db1c0c37f837303a253b4b1cc7032a77043ca9d4d8d8df63632b1bc71107d158d612a824b06e158ce05a961eac631c3c1f448358b0e1c3441a435182920d42b17c02b065558a615c962906b209827e9cf5306723f4ab16c61f0651580659a9600ac570cdc7b34dbb8e1e36eab14c6fb05760eacb0f56278ace349ab12c05923d700d48f554f18e1e53c2b11c0692bf158861288d98ac3f1704147561d8ab656d2b0dc01303f24b72b0cc0230655585e2bc841080df007c00d80110442464c0375615abf20982a45cd9904c941e61989078a09f42d47b5833920dd40ae7509103209e40aca4590eaa3130f3c1bd918904b9584ea2791ec964b0ecc1e183c51649584685690b3087242a29c9c1e706f609240ab9392ac1f0b0c16483d1051d58360a595a4ac170dec1248372ac1307ec2b0560783d6079c16156058e1e1c446414c5d878657540d2cc5d0349580e38186fb28ce56d429485f6ac03316c1e58b18abff1bec1e9818b09e212c4a1a548f878a523aafec1d70786575462e819ca5eb075c1e192f52ba94e4e38186ff00de133c1fc939296070f0c1d98b0296472c8c58c83b718712c8e1e183b316452cd659a82f72bf70f0c1e28b10966b0f0c1e28b34abf31c0c37d95e0abef16fc21855f5a25e458420d9142abe7161c767913fa27e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc3aa8731115218cc08f960d1b0e134494d8a3e91531c1c2ea8a29144613449e4866114551cc60e992330f5e1e4cabe87070df612fc319811f2c1a361c1a381a109a20c2c9978a66897f179c2f2854310921fdc51484d1145612fc398831f144105b65138a552c1a134452b400f982616c4b24884d0bd206942e882330a5a14bc0fd85a12cbe0b2416183dd04d20e5413e834b0e0e074c2ea86ff24661ecc3d587dd0f0a22a428a8e3f08b60fbc0b682d90416078402d856f06e608640a191930eee0714017800e82db1c1c0b68a0c9c7f070407195a5141922a63838a2702db14340b645b1ac92304c0e9884d0bd2179c2f288a91156287c52d8a330e1e58c4071811f2c1a1ebc3d987ab14da1e4c3aa87851c7e150c26886532cca29941a385b1061655d45384e3f909a06942e885d50dfe07ec2d0965f05920b0c0ab83dd04d20e54ac083729827304c42685e9185611fc1e680bf2589304e615870b08fe583453584d12c41296652c82f5182530ae6158a769b0f04ec3298f7e97f747ec1e74b0b80b60862426c1a50ba21c0c37d8b0b109a0f5c16a86e3036e45f40da87d3096e2fea624c08302c52ffe0a5953927092feeb19813d03f20afa585cbfb2c9a594c58593fd0e1e0bd4586926901ee593a5fdc30716152fae28592cc96175934b29870f296e2c2c4eb8bfb17d629825fdd6532c9a1c3ca5b960d2cb12c2e2e8823316162fc4b2694b72ca61c3c1488e3f05ee1ebc3c988492cba134450b863529be569493494cb0d0d2fae284923496172fc41e194b694d3462c5e149cf94d231222f6c3c30766273a0d2cbfb034a513c2f485ed0ba24694a2785ed0ba206945fd8beb0df617942f4920d25ae36345858a310ba2363455d86fb0bca17a490692d705ea2a9c5578ab5078a4cca55dc2f5157528c64e289af137226fc4da850114612fee5f586fb034a513c2f285e90ba2483496b8d8d0bda17541bd965f057a0ae49be8d8715722fec17a870f15522aec5578aab156a198c5ff4d879366270c4e289b9136226d44df86630e1e2ffe28a83c51b0d2fae2e8944f034a36345f585e90bda2ffc8d2c2bd0356469441b95c12ad9469638194d2984330846064bffa89e17440d285e50bda36345f58b0b1c220b040fd81ef03ce4ffc8d286fb0bd2483496b80c7019202ec37f82f517fe549c31983c527061ebc3c9834506920c2c08d81b3038e582cb17552797ce59dcac58be497ff2ffc5f954d38442492413053ff8ba206948d2944f1b1a30ac23f85e901760f14962c2f51816562c60951a58ba217b40d2944f1b1a2fac37d85e50bd2483496b85e7215a46941d882bd07a206ac9ff92c52917076c387963125661ebc3d98a2d10921f7431993852cad4b1638186ff02ae133cab691fb04424924a4551a5a89e17a42e881a51b1a1bec2f2920d25ae17b48568beb1616076c38792b3145a0f1431993832b921eb4377882f21ce1b4a516ca0d144e288c51683b923494ace5198a1f14b6291453883b3234b4ca4a69963096171c0c37d817d26fa0ae4a838b0aa15b11fc52c8a1d14ee576c5374beb834a513c2f285e90ba248342f686fb17d60decb2f82bd05724df4b3a8bfb05ea4b145ffcc15184a2ffc21283b321ce43f25fdc2f517ce2fb4b3b842521592faea2785ed034a17942f4920d0e0617545f5956f106e017c02e924926fe59d40d5837b17f6469495992c5878a5842959c70f1476296c5228a710cc614541d98d86a34b1c3c5198a21144e288cabf8a2c97f711fc5218a7714de0ecc28090e722092fae0d2944f0bda17942f4920d0bce082cafc9623256601949bf81ab2cbe2fec8d292c5078a2faa962ca3b148a0ecc66b51a59466288451183b919ad2fee23f8a4307662fae87391a49617099cb3981c92c511cc69d1938508de18b4a2d46c5808a03320d2d44f034a1b142f480bb0baa077417a8731157229f45538aaf0e1e575406e8aad0f5e1ecc42487350fba03ec22d841f0d0e18b4a1a47318d8a0bd40ee944f034a5064adf85e901762fac5878b0716022c1406e955b01062c2c07d84d10e622c24a934beb85ea17442f285e9241a02ec37d92c50e1e2fac08f95fd02d205c40b786e509ee0f4c5fd4beb8bd22f9c5f2955b17d61344976d54d17d1317608f8c5ca58b07749ab847f1816047c04192ec834b1744a2785e90d8a0694a0985ed01760bd438792c52bda580453e8aa7157601c43d9850d2b8a1d5497a931702d205c45559685156a0af415c8d3ea58b17a405d92c516222c1c5808b05078a562e041946ea58b1c3cac595fb258a5752ac5cbf317ce2f94041958a834b02ec5878ab9185611fc0ea81a4abff1d3c3d69382abdb0bd453e8abb2b162abaabfc6630a0256da962c7af0f661d143aa921a8d8b4b14a0c94130ba217b4362944f0bca51f42f480bb0df65054ae286e50dbe0ec415e83d32b820384abf89a9135e26e44d889b50e1e43ecb188fc302de1ecc97a95fd0fba0cd4993843d086e423aabfc6fb0dbe18b437283d30762504ca0c95bf0176076caf6956d2bfe062cabf84f108de58c43d787b30e8a1fb43aa921b13aa274409283fb09595706133835f04c155b638195ed2b314b16362944f283256fcb2389c32c06568c815d5852b824a32362d4152826513c2f494530bda02ecb3886fb0bca4834b43968103b6) (ReplayFast.packedGroup 6 0x299e11f92e694bf297c254849f21b5297e86184a12175297652e8e411c8a12747264a5d94ba12a424f8ecc94bb3acc2508eaa94b3127c8094a578c2218f252ac60f0c7928fe7fd8f490942400a518c2dd2bc928b60f69638942b0104254921693b73bbc20e8ef093b318a4b3649d3807e390248ec5512445236e774814c91b3052c3ad48d58e06045424648719f3e12747c348658cc60d4a03fc07f02c90e4e3ce8392909b1074796482b89ee124a25ec66109791e9613b817d07a20eb23c2c7111f991cd613b83d305811cc60ed81d7150517b6086862a8b631b24a49458585ea3034a5a8c04897f0bd45f24145878a0514aea448787ae4822241ce9b01ee3c4a1c3c73527010d261c395d485b31c0c2e0828f2c6602c40e841a58cc60c3437b879b0f4a0686a32816d837a0e3a091c3072cf5003e0d285d1001e05b41a4884d0bd2161406e8ab91b1a2aec38395430baa077409183c5270212fc3d787b30f5a1a9c42487dd105e0684a9141c19e42453c4328449088a447a0d2c16d109a17a42f381a5090607041fc83f707ea0064013802129da03bc048917f2cd24e4c8c441c1890621342e8800f034a581c0b682f51b1a17a42f385e50baa048cb0d81c10a860b6421684870e1e07642d880dd0bda4e0c3d987dd280611622f6cbed17c659dc28083e921464c322d8cbe718d630441e293830a0257443d6448785b21bfc6108bf3182a30942688151084a3074329813d0c6a04947ce4483909a174400781a52c0e05b417a8d8d0bd2179c2f285d52c0630ac52c935708fe4e0c09187b303821f742a1845905b21094611416d82da21c442685e910e617440078d8d0bce17940918a3103820b642a1416d82da076c007884d0bd21bec241848707f20fdc44b8889110a339c9c095d91141121e007884d0ba20694b0385e70bca05b40ed8483024607042a182d92c361c3c6c685e90dfe28b49c083c50c6657243d7948b0cc61e4c2688151027a121c0d89633058607bc1a294df061628dcb0591ce85b31bec16c4483909a174400781a52c0e36342f485e70bca1bec455812303824acc2a182d9ab5a463c24184d8824721342e8800f034a581c2f486fb07a24df4091953482db003c42685d11b1a17a437d8c2b14b228740ed847f270242b43d992d70fba561a0a3c63310564e0a007c5d1034a003c4269607028e05b455c85b12a860d248158731097e05bc17a82d90a122ac216cc70f017e4bd20b6c1470ba20694007884d2c0e1cc42f682d902da1e1481581d905ea1c3c5828b0316120fa495e8c488f0b0bd446d416d834a213400781470bda0b640ec870f078605b4b1842d98ba2581c3c2902b05b11e1617a891e8bdb1744426800f034a051cb039603161e11fc815811f027602fc7738ee108863b8a16cc2d902760bd49768be486930bd455342d985ea2c020e0c1a50ba2236446a41478ba20694007884d2c0e17a43988147135221cc4d789c3137226c44da902b21f60f0cb18816f13761ecc093843e828f1cc42e881a5001e2134b0385e90baa076c48e89d9028e272c43b89d313a217b4b18902b01c61ebc3d989d50e8a21243ee8635024a058caa08686828f076c2f492bb0762047c14882330df6175438796312b4a49a43d787b30f5607040a380710f2621243ee87850dbe18b41a4868703de47a42c1841f0586098422d826904160b6450a49d98ba2213400781a52c0e580c815813b2b4524760ed85e908fe27345068a271112288c81583b702de1c3c1f48a290f66048421fc7550fba10fa46cc84d034a17440fd85a10586587c05894872c791cc62e8800f0df60f4c37241458a1a47ca007c145001e06942e88ab90e620f741628abb097e16c41348bc30f3a1eacb0048d583f60b22415c82b0d0d1cc6398800f028a550c42685e70bca17440d296070a86235418f884d001e051455c8abb0b620bd438385e7154e52d405f850d15664bd4aeb817109062ad246ac00f028a2ae417a8abb154e2aa4b0086630e6b20aca6e4731834a17440fd82c304fa21342d085d103f621342f481a50ba20b24b2f800f028a57b403896448b630bd453e458585ea2aba25fc2f51555051600789a9138a0f2c87d89c30e0e26c49c086330f5e1eb4424882f29ba4e1437789bd24ca134428589ba824721342f385e5034a174416482c503f207ec13e96430a85003e007884d097e2c3c2f485d503b20bd43878b1111aa23645838b01160a037431983c52706020c3d787b30f5a5724a7c874510921cd43ee882f0cba197c0a2814702c61a1c07d84592a46048c2c2891c897f17a42ea89d91396276c4e989cd2c92038c9c187ad105e1ecc3ee87af10921c3cae495230dde0686932843d08b1003e60981a1001e0bd4abe8707097e1c1cb068d4317c912fea7a808324d256345f441a19826003c17a870f17e657ecaea816d8f5e1ecc3a2875524d203dc90d400f982621340d285b1001e1c1cb2481d30bd21becabe92330f661d543ee816d07ba12fc0d081eb03da22544418887075e047c0b4843e897f222444d960d09a2227a0d0c1d324661ebc3c9957d0e0e179c2f284bf0a8618cc08f960d068e0684185873109a2194caba8a5e8e6329749c78a6682db1744398816d115307ac0f382be8e630064015853f111204dc328949682db17a4383957d02da14540e992330f56)) (q (ReplayFast.packedGroup 6 0x150a5d4d54503a12d2e0f78fcb21220cd47c64b018aa2152c2aa91648c0714c429485a68adb0f942f58704868f0f14319834687131c3c0a591b92b410d36946860a84e3326c10b420d87c60f945d3830d1751000e06a83e107ca2ee46ae8d6d041a372c67180a31b122fbc5a58cbb0476000c15e8db707062d3412b8d9c800703545f78b4b197608ec02b8dcb014636246718ddf1aba35b42dc820d17720a4464f83e107ca34c408182c10aa6000c01a81ad2b1a07cc21383dd014a02843b2856d0ad61b04003919b0ba609c4109860307120d3418686f71602075c3ae4bef9b96028c6c48d5d041a377c1f0870307c60f946ed860b0c022ff45fb830d17dd2d2e6e78d5d041a0f841f28d9d04b62d346ae8dcb0146362410683e307ca2d2c1868b489b9f035411a823d27e9372e6ae8bb901aa02ec1618dcb047608f46eb8cba9b9735746b68ddf041a0a943be8787233e2ee414880d51a42372cac58dcf08ba526465d80f7239a0c22a4ccd5d1ada377c10682a50efa467c06a8d211b96562c6e7845d0e06526430593caa7eb34c46ebd2bf1bb535766ef83e507c250ec6e7843d1bad2ee66ef83e11772499ca0295871b9d2ee66ef8d6d041a0a645dc8db707c60f945d483e1175635746c4830d174d357637e83e127ea35725dcc3e507c22eac37e83b107720e0c5dc8d8927ea1b82ac7c023002604daac6cd6d01aa083411a8518ab1711046ef55878882338a960c699258156062f09590aaff078c04e87129cd703dc7355387815a51fa52ac557270e2952ab2c70b24661ebcab287ac88f70404250860f08f51e0604e85198f02146428b919da33a09ca3c0c1f3084e1d9428e800704e5109e21381f282e705cc0ba878104e5068618686630d4e59f43ca879d034155e662c80ed292555d60bf81b28c97192c32185428be70f942f98704830f15d42084183830e060aa87c0452a1d55be2ad85a698671b546199630a48f07c401f80ff248d55b624a84d8aaab0624980848f2aa9557e0c495558d7a0eaaaa7ce0d093e37820c1c1830059310e62183e889f31ac427c530183124c028d8d49b23625552aa3c6b50d72150aaa1c55709321b3419e8a54a3c3004c8f05541809a032a2ddc5150a22029c2dd842aa5a7012c9695539a3ce36e2a9ac29101a154a60c680d0aa4f12a41a0812aaa471444289860f08e9543e057802c8807145428984028fcf1f9ca82c5110a26040423b54f5821a00b2a76c059080906be2ac81aea9d71b2c2a785d297db078c5f654df8c82191c2f854d387c619b438254cb83b202048df4cff817233faa49c06d292552de2cf85990a85085600a8214a0bb005c01280cea0af45b41184fcb9f960d0419b8f609ce7415c82e841f1ce5396e0609578953f396caa38a9ea95f27840418a88a92f2af40408a24a927160420a54919cb6090caaf4e5b9cbe396420d8e5aa91b021c04289b0a9170e749b64fcb9e920ce47e5538f8bd646d49c782e4a8fb14c429485aca8cb188c19353d98aae4f62a29d453132a269c31a8956a8a7513c4c9863312993e6e7d28f8b086e3e6aa27c6312b1d500e8d3939308614ffe15d80d08c4318943108704a7fb19bc3828625099d4e4e07291a0a71f0394146536fa4de15d4af3806d23694d5e12b8140a66715dc11752938d3e4a4a997c61b0c321c12981c65109ae195a97ac24f012d4bb6128928ea5cf157c32b52cd8d660eba963c6a509fa1b42962c133026a4a8a95ed37907194ace3758356a53719a43338542a3e707649b74c87836202ec0814b59a3e62d6417a89f0988b311423f8637190d311631a863118894a5eb309678a4e71044b0b925b8afa1c1291ad4670b4d487e86d85aea31756548c54c099812595290dd66b2199485e9fe94b6a3e70c1c17b89de8c5f4644358862f0dbd47a669c82e90bea585a8adc4970946456a8d2d3c5005a4a8c03082e89827304c94b94e0a31711fc5c9863717492e864f98307174146262c38b689f573eac5c1517daa9e1b4a8a7c5872c95451ea578bc0a1b709742bb85a6a04f409c856c30705fa2f62851d4e913fa0c1c5e9508994e60bf45ef502794c20bfc50050198b0e1a22609cc132265404e0ee80fb258e0fa27e0c2ff29d53ede29995e69f572d8c5bd8b81296a279a049c063012535e61e2870b1af24e0a7cec5c3085905b63d787ab0f2e1e740b683549e9b1bec3054f2d8df604c43054f219c220b02771c59f0b32483a098c59b0b42483a095c131000a04aa766c251292139ae02c86010a8e091c2b3841f243d393e08080ff21112f0e2e08bc2955315645544e4d8d6213da71fc66d2b4d38c633b95aa9b0f178498141518cde054215ac553056931ae33b952898b316047e04c498b7e51f2615c3d524e5309603195048af715eca874c2388c6514a610c999133e11c44c84c158b7e10b2609d15b093e3eaa52ccc1314b23d52609c49d09523d32608c57b04552fb62dd925b10952f0e2bd948c962315c42ae85aa961f0fec2c38425223917de2bc84630bed2c2671584211e112c1e718841b1c6d2c0e210841d228d1d462c3870d0ea12aee25184971d992ae60f581e705812ad67db8e6b1c9d2ace189855900863162557cf6d1eea12747b7423984723a5a555c245046e409a554c5510a964062553c54d0aa615648984a7d8af608b211cc2391cc9) (q (ReplayFast.packedGroup 6 0x3e8e1fa83f91f46106c89d849f1f213e8e8aa849f1f4553d61fa83f70bd211a2a4cc8ad0042006443b8091293152ae498802b004200644c2887711be024445681392933020c722945f1d5a127c723545f8936125c7204e4587f2391476384a51d55261601080190122503c23583f507ee515c1fd945f11422614a4c93bd0dce254c31694ab132e1004887843d222952ae0ee83f507f213541e784cf118a26844af814301061c3c331952aa9333ab404188c4a8bf0fec1fb84fb1d5a446c2128897010622f2a2bc02b00320fdc1fc897112f213ec212914b2236127c09e8f98a81f05fc9a853a987f64ea29dec50709f6268a9d4c3f5259344ac756895d883e444a498c3e711c123ee1fb81c087cf4ea444d83e727ea22fa1f3c16903ba05f44b481c901b605fc4c78511038a213c3d186ab05ea0c1c1818931132223ec8da85eb04364b2495893c312ba0f9c2c1949b1325036e1fa83f701b603749de53f587ea0fe40a4814b27d546160769184a7d725741e7898ca77b26048c28930a75300ac00c813d03654e6e07091fb022646ba9bcd4350c154b8629385330b320d3295ec625091520d62c381db0d0e20d442886cf25c1358e18189fc964b55e48d047318e622c946b14fd58d4e4af27aacf7d1fe60d048864f439e860cf45664f439faa3d541998f429fab0cc419f8fd494d31c142748490877f0efc53444918c4212425a7c2f5169d15f62be8677281d387670e844719e14d1e1dc93bea62b111c21d8e009f9717141ce828e96973f2c5a548ed81c20dca43cc87905ea23b297dd5eb2b314bbe4f082f516911d4e2ac8752967327e41818b38a3c34bbc8f04fff860a3ffa8f0d1e1145d4bbe182830713c14b761818a74a50727cc17d8a08950355ac54081271581478e9418a9296374d3cafb92dc961b14a458d49d793ae0bd458646658cca052c8f192faa5bb469c1725283860627027ffc9ab060e2a4a554c61d09212a9e5538aa92002151c7ff52518c82191c2a1475380861d4c1fe51e186062da25d0cba1060a0c0c5395089a1120bfca5551cd94c20c0c5c851b9a69e469a8cfc3cb0e61459637d82e49f2f0a6416685b91f2e002413950f984aa4f3a879c2f30606285a7e8cf5106623f426ebc5391bad42160e682e894370c1417983031435406606391e09eff17ac0074f69acfe0b2268ec3831a3a09d27afc2cd1cd70e0c5d54df78ab237da72dc0910092097a6efc14d0c152a7654e8ddf13ba021c4d64ddf810a020c5424a9d967627f40408a9c9bb719dcab94b4b9696400a6ebc27b23b9372e72d89fc8f0f1174a2b477d8efa1e1c1844d03886636246814db7806239aa6cec45d2925362667f92ab085d34c60598461085d2fee299852b0b4d2b76117926d00ca468256cc04724f92b56166827095a7117420a4acf866e0cf41a08f5e959b2b3419a833b21092b367bf832f1ed12b1e10d82e8958b198480c4aa382de0efc0d14a8397f6473a466c013008a012496e48cb989a0c1c51448c9860a0c1c4fa486b859a0a92398cb2527d519be16691d0871b332c081407780ee375a0b9d379071501de03b8aa305fa270a03bc0771b3a2a5203ec5330a5616b203bc0771bb60f9446788cb1e5a15b403e81c901ca05cc997928882e711ac796856d2562166c569827b0b920b94217821b235e131433c407d80ee4ac4235936f159e232c4678ddb1e5a15b456685a107ca0ba497793b90436094456386230cde2b1423f8ad5061a10048394077938601dc17e8aa280ef21ac56e8db710d61cc4563829113862b746ed82cb256211ac18185cd159e2b3454a8a8315b20b9410d824d058602ec56283b903ba1a9c46488cd08fe362418687ab28de1e7403e8077071a05cc1c74ad988d6377a56bd1a703812a0e95885a10b36376c566846b26de2b3c1dc83e5119e232c541827b0a864cbc56b91b5039a4ff456a840121f21b248794ad787ca16842cd85430c464cbc976824d22e211fa541c2e5049a0b02435c9c315ba0bf438581dd06062a8c54a8dcb10d62a0c69883cb25064d1c9cd945f15ad21ae4e1830715b20c0c54a82fd1546376c46788cb22ca2b1c1dc886aa2cb1e9413b86bb0d6e0b9410f8ad290d721ac4e14ad3a62a150a435cac7060e2b6417e8aa306062a546ed81dd119e232c569821b0e9a46d40e480e5036a06cc06492c510d635b426c4dcb9bb6270c0ee8add0762372c1e88ac715a6086c9a782e51bbf469c15d81c095a711fc3858ac51b124f1c3d68ad5105e1344aa98ad29b970ec44e181dd15ba1c2c6ed8a83250634c49cd934704ee4bbc56b82e503921af48fc820b04360ebc32d8ac51b120c2c6e54ddb8bd6375e56c83071385373e0b7838a9b971ebc3cb83528e6336743988a949b3b0c0c4e1473184ee367439a82c115ba0ec41e88a830e62173c56c85eb05ca270c105821b158a36243d787b30f2e1d5469893bd037a05c41ab8ad70cb647e26cec277119e232c0fd8d9d15ba1acc1e993a903921b8492893b89b3b09dc6ce8db78b9e2b626cec5eb05ca09349584d89a70211fa6b6c1570cee473c1b98d5d84360dfa698cadd0a1a2a0a1cbc3970659338e02394f48ebb05243ae4cbb8dde0e3a64fc5270a66195a0d0c3bd0341326e05895e2955f297c5574bf78a6214e419595ca97df252423f894b2aa2253a5dcc59d0b46) (ReplayFast.packedGroup 6 0x23a2272c51111ba55cc2358943134a177438686f70e962344ac8897f23e622aa0d2c07f07d623aca07807f12c60fac4758349132a142c4d184fb13461c3c2728943034a17762f085dd131611ac4d241a58a2211cc0d2895689cb55cc4c595150f560fa40ee88aa88e70fdc1fc86a30d56339c4d144298a1a14244ca43eb876e06341f5807f1a1d0fae1fb837da1ce0b4687e90ef086e441203fd58700fe009c00c818d019a23ea03fc7cb069201fc27d82d080ff01fc1a482d191c224c41eb80270032033c47d407f8a161c3c3e581770d56008400c83f507f2240403f880710a2244c986886709ca050c47a83cf05a21ebc3a2837d08d60244a2c88ad2752128446188ba86fb142c387834907ea515c45e895b07f6076c0b2895d29350b46285870f06920b44a2b88bd12b6076cad49631130e0ec4a55407f9232050c03f82d1aae611ac49d407f8a160fd41fc834909b20f3c25d874b0f3614441f583f728ae0fec473911b2246444c85e886f117a256c214847306fa076c0b2807f0eba4e44119805905a215bc13849198e961e6c285851106920fac1fa83f707f2136425d83cf099e1bfc234945707f6239c88d9123222642f443788bd12b610a4239837d03b64e440a4875d046615bc02d807f05a209c2480c7cb02ee073448089138a161c3c3e583f507f2201c428886711ea0f3c267865b0d0a18b41bd955291eb23d44bb49018a22035c1a483f507f213641e7890107f60dec85e4901917625640ed875c91eb142c1a483f907f6239c8918471130611ac61094590b0e44aa45cc50b06920fd41fc88b891d3176cadb47cb91d223d44cf8349131e142c1fb945912f20fec2c387cb223923d64cf8349131e142ca2c897907f6161c89848e991d2244c17e88a091d30d244c7802700320fdc0e080cd07ae261245cc6610cc64faa453c6550dc1142e285846b13120d244c9897d114e503c47389a0914f0d244c9897d114e009c00c88e9019a02fcaac450b8692264c29f852d12fa516447a864f134e22e44d0940f11d2142c015801907ea57d409c8fa291eb561c45c89a091cf0fdc27d842507f6446a467cead1d72106c76748b9a8b225f41a489930042006427d886981224ea21a4c349114e21a44c49573127d21a61a488a7119e21a4ac389a1004200641fa83f709a2266c4be80910106100475b8eb4915b1a14343866312c10d261a488692b0e14fc010852d0a7614d400c83f709a2265c4bb88c1115a11ac44f80911306020c2128ec11d52110c76248ad8a7614d41a4852d0a7e134446089771332161c45688b38042006404848ad90d213444bb94592b0e0fdc44f8ec901063b0a40acf7f0c150d261a488b9029612ec4a4881523e6222240ac7410fea2fbcab9846b123e254417c888886930d2440a88690a7e14b429d8535115a22cc1eb88bb2b0e23141fa83f71b1a1b9c25b81b3039211a445e8401084a443c89b8443227122b600c802707ee0a4406781c086932054015801907f204dc45684b90c5a19843878348902b052c330886911ce20541d8932d076623d4181888e902b21a438786610296076c47383b3076220547bf932d0c16160c8df89650106223a473c1db0e1e0fe41f492a70f5e046c42486850c5a12e240ac1db0e1e052c330851310d20fe4a2c958711ce18b425c811b254e230c1c483b107661d0437186a30d6620542ff896c91cf1c3cb0681db0296198428983f507ee50a49c28ded2a56213c4228851023601c43fc87b527660fa41d883b31202239caf888e5083e57cc20e84dd223924060d9816902fa1c74079888e90ef074c0ec887691bb0fd41fc866115e121a646e895f1232255c4d388d12b2214fc296865100560fe438795db03b623ac25c811b254e0ec41d9896f02fa22ac18382f5060626944a189011efe1e9413b88690df20b941949177261d257e46e8957134e2344ac8853f0a5a19441fc870f03b60f04953811b09712376562853f0a5a1944aec8ac50a7e14b4328870711ba1984a5a95c910e5237629f852d0a7614d446e84d1118123761e286330e0e0fe4ae495db03b61bbc46e8c33281e12e408d850112bd2b1645c847f0e0e14fc296865109a225244a795d70e821d243fa884f17de2b142358950abaf0fe425c84d10236575c4a755d9919e4e0c3d787452bb1576e015801907f2063409b84b8abb30fe425c84d10236266caebc14b11851cbe39780fa9d6f0fd41fc8eb909ba3ada764c53f0a5a14ec29a83f507f223044cd889f1332265c04185871d9257ca069c0d30381256e1fa83f912b60f3c4c155d1883e1084888559187ea0fe40a581492b212bc6331959092c325842c3895891bb0fd41fc86610cc623724afc3f507f237b45788997079e257aa81d5030f4157161e595ff26d556b6352870b0da956ae336836cab4f05f41d3519f8a26144423e4731a33e1cc23c0c03b0f01568e47e840111f15666126822eab2b15640f944098aaa1022585c56f161556464b183cf133913e61fb83f909f12b3e5678accab1b1bfc172558b87ee0fe44b2930112f1238e80b83352141237646e83cf11c5561e1fb83f91a115266470949911bd2a8e05f8aa29d93137476455738bea0fd41fb80ed08d1554e1fc90bd21ae127486f5545838e06ca477c8ef06060bcc44248ef90f60bd44774fa387f23e8c89184a11f0d)))) (q (q (ReplayFast.packedGroup 6 0x34c1e283c31661034e62883cb162d01fe8e68307060a27aa015cfff23c500860108e9d083e43b2010c41d08363a8a00cc01900420c1c44440278aaa0ff200cc8b3004e135c26a807f281e034c00c802b027a009c1fc8977117625d44bc812508e23dbc7c28f9f0d3a128c7d040d3803200ac09e802101a6038c9fa83e711360ec4041878481c7049407180fb0106227c23888a081f7517c72340e387ea0fe47228f8f083a3e12069c0270a7e14b429d853507ea0fe445f88c1118a11c422b8e450d3e1a74ae88c1280ff006401384d7005604f426a853f0a5a14ec29a83f900fe038c06988bf1182049c27f88c52b0e195c9a488d081a7009c26a8877023e55344c693f51136144c0b0808301a61d1c723818f2689038e01384d700fe0064015813d09aa0fe44bb88bb12ea052c43b811f09fe05844bc958b0e86561c07d83bb0e9e2fac4bf4081883e42da010c3eb0042006404880e3010222940418951004e00ac26b813d13223914a2f81251c8d02565a5963b2ac1020628580810baa17a40718095004e13e44458897110a560426a889e89f3038c04a802705ea248449680dd25f2135449a408181024f0c01343eb81c6020401388b3118e169426b88bf07d64ea2071c8bb012a25640a48949004e076c071897f078a1c2c953812509ae25d2071c1db0d0a25c428a809512b205244bd85e11252038c4a4853f00560ca427c88df185619941d989648d0b25ec04080270bd24f0a071c0d701c653d44b844f9823e4d140b4817109f225e2332c949012a256429f802b06520fe4615919112ca25e40bb875b26b917864bd850b804e0fdc040c0950102142c2f088a5004214d4117888b0dee23bc17d8897240e46d4440851504ee035c0e4888f10e605240ed81650e821c740bb86848bc30c0c285c081012a23fc479887b11ee009c45781d909aa11ac47e95a30cc911cea6d903b083e40c204ac02708e60dd404a8081810222bc36888ba812b009c23983750032008404a850b004e11cc1ba852d0032081c34e869f11ee2ad41ac84d7005600641fc813d14ba53cc4a6450b804e11cc1ba8021003202542f087330a1622ba2f0c02708e60dd42968019040e008404a83f50d3e2a7c1fc83cf11e2253c37b82431d76252a285c02708e6076c1fa83750032008404a869f0a5a081c54f869d1d7e0fe41e7850b0682058c3a087450fea1ebc1f486eb0dee178439988fd029652f2399c3f5004e1a7c34e8ebf06ea14b400c8207156a0d64a4846f7aae623ba2f0c8f90606225a040c5e11126020447b45e1810e020c43d450b87ea2a7c19e8ebe88e711cc28588ff118e0084296853500320fd44bd80950b56021c2ee8e8c8a1711cc01383f507f20f3c2f080db254255cc28546d1810a21ca2f0c1cd29ea0fd41fc83cf0a1749ec1fa850b115e21ec47b95a30bc1142e1fa8303113e21cc44b850b11251aae15d948a8a17021c2854685a6a222822f0c0831d1d11ce2398021003222940488473118e0fd41fc83cf004e00ac00c84d712f6264422b808318423a34a07849f092e04e47b8450b88023a3a239c02100320244013866d261e16941fa84730a1622142f08929010617722f0c3f5216e42fc746841f1251142e01385a507ea142c85b90bf1d1a107c17a88928a17009c2d283f505ea224c28585dd9d1e106c74b450b87ea139620e8421219111ce45b82f510e5115e1fa83f9218a42ec20e8e9287d722fc1f584fb2b0e23121fbc5a525610d2615c8266834b108483240fb82ee05bc4bc940f11bd036e336837081a7035c06d407f8056006409c9498804f009c07d83490a7e14b423980d30caa01fa069c3f707f2446c24e914a80ff0fdc8a8402781f601fc28583490a7e14b4013801907ee0fe423980d32602561ca07864f12de18c4066845681a711cc0d2846b01f6142c1a4853f0a5a034c32785dd0c6213922eec9a3084a262a069c07f034a11ac069896b084a259a239c1a501f601fc1a484fb0a120faca55958712d60f544724457a25e10ec79e44298d660f4c37041a5834a03ec1fc83f700fe25b4980899f09f6008400c897b28b221a21f5c4290a0e11cc47541a581f601fc28583490a7e14b41fb83f9034a193c17b83eb260225bc318850708ad0fae29f852d0692193c07d850b277a0fac31884578b9e458a1f5c943134655cc4c588e712fd069603f958701a625ac07d807f0a160fdc17b89252ae651644b28b0f12cd034e35980d3069214fc29688a681a70fdc1e983d501a503ee1a4807f12d203ec4ca86b30a7e14b40d283d3114d06961a4890f05fa226a07dc53f0a5a0d24360864f07f20fdc03f89692602263c28094530bb901fe1a483f707d606942f088e1281e263c280807f0b9e264423581c1130202ec98684251136200c06e87330ef61f6c22b844d03ba03ec20e897480ff06942f0834907d62384a07898f0a0222e428587070d4e01fca2986d110ba212434246a3a90a3cd489084411e5117860d285070a1618c429f852d069201fc32785dd87ee4544272d12f0872458a0d2c07f07ea0fe40d283cf133a0fac475850b0692265423984e51346219c23888010fee4e8c46844e580fe0faca0788ea88e7503c9de41a587d601fc4758349132a503c9de807f07d623aca0789a30a160d2423984e5131606941d888dd0bba52ac4d245dd8e1a) (ReplayFast.packedGroup 6 0x2406299865491ff08f42108cf910b523f6b268125252d23ee008934a91f31a649bb48f7867234a247ac55d049a4892479c5772b3123c616482c304fe0f72477c047026d23ae2bb85aa91d3155c19b8a5691cf008c24947fd8b0e162c57546f783b61bda3eac69f06fd1f3e008943889cf05c4212844d0f9e1f543fe84590de2139a397c1d90e5d239644488b891c33f4c1a0962a828b18cc2e7814491331c2c28680bf0e85225672d8096854b1574152483b8c22153c36585b90c7a20ec003878b1a392246080849f08f11d2e2ad869b2385007e00f846b0e95221e1a08f5c8def052c953468582e21a12332c69d04bd14f60ea850d154503ee26b813c804b1984a6e401f803e009429e801701f6032c21881c0803f062400f80250a7a14dc47083d70cca10c437b8895110e10544488899113b06b40e0489983da079c5a58f4b07f6100444c84d11139238629e8025086241740e046b58396321a244c6b50912463a46fc55b0cad2376035945091b705ec0d848d78172171c14548d38866170c37248d19fea0ce47e448c781d600b2462c2fd13cd1df606480c702a90a9612b922480030004005812c852f0a5c3be82a491871bfc35048c1849251b4103472f81ba052c04185350e5d165e1eb81b68b2b15dc0f4855b23824cbc2e285428a2f165c28b8594917f15e492d48bd8ade016c166840b20b2348200cc01924a122ee00c92e0917300649a948b78032375a45ac01919c522ce00c8bb88c97006432548b18032543a457c0192a8d0d3600c834c830700640c148ad80324692455c0191e5922a600c92c482f700640bd4131803204c2453c0191dc5229600c929a9147006498248a18032537a44fc0191459226e00c902a80df006403745f1803217c244bc01928b5224e00c93ba911f00649a0488d80324ee2445c0192401222600c8f3a910b006462a488380324cda440c01922f121f600c928c90f700648ee4879803245aa43bc019245d21d600c91f490e70064907486f8032464a0aac01902a900b600c802c8a8700642a148698b0e4eda1aac7af0f561e5c3ce835490cf469c6c48c152725201e16e82c311b5200e15482ab1e4d063e308818e900346bc1ee47f583961c123edc70b268d1f2e1d88f428f371ac436f41af808606ba11ccaab04711b46387960c8a83150436844198a8210623c2c0432b291d6e2f58ac6872f044c1cb46ab815a1aaa3a7c019059600a495141458e1605123a1c1db18b91b4633896128a5f1c2cae444198ce247b2176d2ab08310626176874308d6079c0f582c10a5e062429e802508622b0c368802903d207ac4868911084a413416690288e9700a417a88a300511d0e0f381eb05820bb43c280288e6706d48c081c08da31b440f681eb0a5e4a4455c890b07822512368c1e703d60ed41d982c1120d062655c86f703da07ac2979291004a005c43e86d103111bde17a80288a5f14bc176c2ed00511a16282936a8a5f07b40f58ab9122e14bc34283cb074e05f4469452f8dee2ae448b875b0e66150429789070ca21d3c3a1473383ce07a41ba8909120e22c40a483c50e9e4e0c0ed87330e961d0c3d783350d361d14ae382608eb72ae437b80291a761d6c2d2878585ee24523adcab9120e15040f681e70a5e57323a5c02903ce07a40f5874a8e8700a40f481eb0e851d3e399802903ce07a40f583370e973ef41668fb08e8f0dd4ad54743a05e0b3482a4733805207b40f481eb208a0b3481146f780520bcc01482cb10f11b6e21e8eac8313032c0c446d983d207ac90346d5a59a0f62368c88d076e21d2342c3b9121517866ed84d88a7f135c1bf402980520afe0f4934f03d6481c23640298052240c15f802920b90afe0f381eb1dd106765e48ff28313079c0f581891dda0a5c7de418985260aa477e4029805203eeb239606805300a407d846b1256249c55c83d71282246c28385e1125e1ebc26b84d10fee24f445a9551126503ee29f892315720ec41eb894112361a9c38585e10f5a20bc93286850da900a615f80fb033a248c0c488d707ae00a448d83b303da079c8838fef066e41fa014c2bf01f6062446b83d70da224bc49c854100521b64268929f02364d5236cc4d709a224f445a89271266161c1c446d189f64a7c49b41899236062408f88b4831303ec0ce8189124506760f681eb07a64a420c4c91b12721c440b795fd017e220a07dc2bf12821b4446b83cb123617843d987ab0eaa1e7436c893701f6248c1ee93ad033a046c19c81888db305c428295c5116906761e581d702de067405d88a88da3250449c891b0bc2173c29f89230d4e0ee438887ad105e1b4c31986858c6e24f426b892e857f0afc332c5410a5e4c0a2f0d383116914fe0f681eb07a2569a15fc9390cca235c15f83d3124605bc2f08711116a14fc05d9606857f199446b81ed03d64a44491816f1272178438881e7057e02ec45a853f83ae14fc984819c8ccb0f5c55c45e183da07ac1d8929112460ecc48d453f823e246a1aaccbb06a906260f681e7159a3fd207dc18901f514ee36d86e90db114d620087d50fea116c37994bc8a5b17d4afb450b8aee094c93c44ff898634e227cc68f0e09115e05792f687f301642b7823b24410fd614c922087d7129424f90d687cf006435b86bb296d063e19b93d881f707b40f586bd075d038e50d8b5881a7)) (q (ReplayFast.packedGroup 6 0xb4414a80c301320954180896f29d10ab678d897f1e290a5606182d1055a0abc061809904ae092412a8f271e7e0bc42108e388187026414892430a5226849658de905220264921852913424b2c2ae824904aa0a544c8897d12f2030c1778988852b0a54157951d131d26861488099248627dc026945d019d267e09886e4933b3a2c854841d2155266e7158f09083a3c2a4ccc0b101dd264e381860a818726244be80c30842264a4cbc003196e10846e14985a28a52b4758841b1d7906967398985034a39d24c2c41b083a39e24b7c0c305623c6c2108f14818725bc88440c1818603044e8402180422614872499596123c3a4c9c29920a1264682882992211263e14a82af204241b473d82ef20bd262675282991ce125f6825829921dd0c0675282b11c590bc615782ad1c723cfc77c8f2705df0c0417882ee92f3407c14c902c92d3230c9e142d185a20abc1568f10924b0bfcaae42d19e0e0ac485942a7a9060ac478b419da1c643742538f7281330a4404c82a7033a02b44c482af05a251fc72b42d185220b4404c82a7033a02b4492897d13120abc7f48979269e10747f585750822579c26a896892f351fc4bc498985220a9c0ce80ad0132520414882d101320a9c0ce80ad124a25f44c49001269e1074804857524de579ca77801125e24dfc0654989a8fe4c1a4bec2d1124a4d3c0ce809912fa0abc7f48439234e3fb24bec29105a224949a790a3118a0a9c0ce80ad28fe09849b782fb01320b2c7dc90011cc200dc02b90091a421ddc39382fd011524961538099124a263c7f98fe9132226244be8e5693230264153898f1fd22494ac48978931f249414882d107ca0a9c0ce82db05ba02641579001131e15dc4c48e61083a4024a778d3909921c1406885c526fe50da4c7c099054e2494ac49306924b0264492829105a20a9c0ce82dd131e53a42bb8ff31fd223142d080d108723fb42e3926723024c94940498fa9d24ac41684925855e026416894e925622494462498d9cc2402420e9000931708bc0bd886f03a125f620e8feb1b3a10e47f6492584a23f92456c01d11591efe2698d388d4307240d945918df21a820cec09912fa0672153d4770133164415582a70526414c1548f1d05a20a443df892521de4d3c9c38ea5083a43dc2ba841529de579c00892f126fe0262492c3e505b60b744c48ea5273e43bc2bb80ad0ab2107487b84ff29de43fc8eb8f7d093e0404068818d03ea262c7aa47bf8b220aac153829320a60aa478e82d105960a44492934f205a08d48778043214617ac9b790f71a4247bc462877709764f0c3df956d273124961f282db05ba26249cf90ef131a24944c5c5950ab64bb48594989808a094c93e4591854e0aac884829320a60aa478e80ad052226242c890ee93130aac153898b205a0b4488482cb21de2624752830185de0c04533498b85560a9c88482a91e3a43bc4c5841b084243dc752806d106d262e15582a705220aa478e829320a643bc16882db2212090c1f28215131a3df4492898b1bee12948824925924a3df24c6c0ad23ae01a4445498b866a42cca16908293130a4415582a70526414c15493871e39261e66b8a38918b0bec4624985a1ea108474f4983a16a0d047b5497f884238b2191c3230a8525c6452887692d3174417448218972409a168c971055e0b444bf896928ee0a4414a8fc5259614c429495bb1a8e171491685ad04b6398405682871306567c8008531083a402441091fc930725fc1688969052251dc4c28295055e3f146a38982930b0b44a3b897f12d20a446978ff305323ef44c1d5bb259614c429485c5245a169a4c0d32f0a8525fe168829128ee25fc4b88295055e3f14add93070c1646ea4b8c2d105223fcc14c8fbd11ae25c47f6497f85a251dc4bf8295055e3f14148938692ff0b44a3b82911fe60a649c38fbc92fb0a541578fc492f7132c20949799fe2108472b4977a90e51fa177c0570ad2091c01b854b05dd0b4614882a705260aac82988d705a120862648417002252222c8c42128fe3a92177c7710b220bbc410497586b2505a4b8c4391fd125be21090ee92db57ac067496993fe25a24b5c10b005925a67eb82ab2165259e4b389691362049c4d44969824204944e64967937628a408f89d492cb05f40d849638392073408c496181c20c9c0a7837092bf21cc36f4943915e250a39dc73b03e1256e45784f086e3036c1b885730b4d25662ab803f1a95255e9d8943a92a30bd4525494f804622e24a6c2f516a9252e50982f313cd25263118328928b13bc4a1c5c3086913b627687f489ef22bc27b4941874a0a3a49fc3e107ce1c1249ed1fb259e354a49dc6df07c20f7249cc185030200b249bc375267d234656788d11e8d24d6141818526224682499c24104863b5a498c39523f524be38288dd184524b63a782ea9257045c3148c4e92530ae46d249278c1e2242492d10d1eaa12a46fb49238aaa4ada18cc33906312486254880f247e009a48fc57b164a3162438c871123e3e842518f84923f125c24c8f8c90e321c47d3491b886210bc2e184f492330b74b0f491783a205ec8d449158c425282489c1a72351244646e8414921f187c66c490d80c2094c96d490b8a6614ac2d549098ade204a2d4c52b0b5123de2aa88f6814f0fc40f080a715a9241e15c92cb0a52490a481c2b92489) (q (ReplayFast.packedGroup 6 0x160c04c83b100ee1a1c422879d05fa26fc97189b482ef06742c1809907620bf4a788a6f14d6290c0ed851125c605dc46c42a7854e2ebc266846b033a093490391a703820a9e2668291033a16942e8945d019e013412e821b01a2026400881ab042a26541f286ab05b60a9c38242ab9caa0aac74c41fda65e07f2266c4cd05222c1c0ce84cd05224d5c23581c1234e3bea266c19d0b4a577405d85a10b36026414892c31772133423580d1035a040c65d8811175132ee14885d1033a160c04c83b10e0a196ca7844cd833a0a442e880990d56501405692cb27d2235c38293d50a720e6c23580d1042a033c1ea92d7002257a461592fb049613349aa4c878aba4852344c70d0d1131767439097083a423a48ec5550ab2247480e4c558ab61b7491a4c2b8ab64cbc3284c21815e11a2154c2a91c5130562ae932297df3d2c5a5841d29e52fae2bb9056977306742d08bb897932bc41ed4bb9a49a0262518c25d132a1aac0568a3123592ed635591ac97533f0c14982ab20be41ac8344b319f2a107472546bb8d6e1aec4594af187c21c14410d1fd1041276e35b83ae90071be459842a9900610741548803083a276c1558f2e8563266c158897fa18254c474c419d8522067459b829112fe25dc5784b59808a5344a834af195e225fc0ce829116b23ba430594872bc92d664bf8af104aa0124148820912d22d62583cb071dd12cc62e4867493ef1af48074995932a41241498fe4932b0aac7dd497f95e2007c0ce8099052226545d488bb0c1627dc2f4924d232e0044acf841512fd2ae6965852924992656578819d1752182c2f28ab929fe26547288b31184526560ce94ff052256ecaf289950036308a55ccaf10c16179437d801f11760674148826115722ecc00d959f051639425d4caf105222d662e8860a957309841338ab904612cc6148801100360a2c8c3430180360c02592c62124e10a1e1438289002614a48cb4a81aad62a045684b17a65e492a587c8dd082d2c266ce81c085530aa4a7e4b0791ae0702578c19d299d2b563588f9d03812b368fb9126958f246c0e04ac5a8960ca255cc20b01aa0d841ba85d10e092aae33a8704954701941174673803619ca4c8cfe71f8e0ce47a2497f932221364bf8b07084221324cacef5132a38a20ced2b10339286e1a090de833b0674a7249a19fca26847b949959322107ca8f82ab1de12646158898493030b6c1b9497f9e3e3c9420f8e2e92f325e47fe84a7200525e625284a9202d0676958819c929f25fc8b14925894a21c2456c87109524562273c50309cd208635b85428ce70044456439da65619cc2a142afa11e0cd47c542998842107c88891170932444a14ac4d1055d092e26c84cd03a107f631084b8833b0a4414a81fd0496253c4108291073a25e47e082910132378c0d68925033a135c813419d824a067414c8f5892f30a442e891a101ca25e4148804d019d092e024824b05ca27dc8cb494f85220a540fe809907be2084132821f129e4684072954112f30a441cec39d2145253e16580290ba217bc461c0191185208614a824926e50e764ca82b121c10bfe0269488850712c468941fd85220a5404c898103fa0f54933828304920bfc926917e85ff0a4404c83d524ce14a4a1b81c085070a4404c83d524ce0a0c02681c085070b2c01491970a5227dc4a7828c83fb0a4414a809907b60e54142882105fe012402681fd04ca2ae4148809907b60dec1ce828307ca030c29681c085ff208404c829107b60e741ca82ff052a0b2c014919713ee22e400e89790122518a4bcc291232e27dc17481cd124a3f044bc837b21120dcc32d852e92f30a448cb89f712f1208604c829107b60a141ca82ff124a3f0414a82cb0052082c124821f0436087416d8821009e01340fe8a1b0a86049481382ef0c86539c19c90750d9241da410c28305220b2c01483e5232e00b42af87d305220454557882093030a4414a809907b20f7c1ca8285073a2aac02481fd1302099455c837b13222a8a55cc2cb0052535433a85d1210a0dca551c3e506f650d40614981852a2aac0fe829101320f641ce8285059600a41f2821f05ba26045514aab852202641ec839d05220a548cb855f1547026414894d8931326249264a6799fe070252bc621145b04549384a1b9dbe0ac47b942ff85fa0bfc53a49ff93fe129425390c293ff42f425490de93ab128c7b849a7934e3e24724841d1f25269e4d384210836390a4d3ce41083e3e024d2cf911f0e107472346758cea19c42a1498fa70e0b9214ac295131e2eba196c5390659264616580290d2217cc00c4295852a264412f821d106d268e2e1870493230a4414a8045049e53da4c7c295049e4dca14ac291052a263c851429584c2086c13383e501320a44851899105ba0a52401c8032a11268619a907693234aaca498e50931f3bd471484211006540498349898a5250da4c3c019286925fe25484a7225925f67ec8fe308363f6a177c29121120bbc492497987ca030a4b7cb4b29e61084ab0430180460562178c12502c50bbe04c83b105fa0bfc4c342d182321d3a157c1d109b22ea40ac811509710a9e0e884cd02b10a56355837b01871a5c382409981320a440618b368133026414880c302824ac41488b4301870a4415780c3176a235c14a82a6855f030c04c82af04ae0b42157d2b10186) (ReplayFast.packedGroup 6 0x2d3e5a789e696b70bd454345c985ea2d6a140c0af0502172276dc04d24a520b641681f29d333a3474c84431d293b5e2e286be9da71d4c8544bb997720742764c5f501da0baa762d31d0a852b762bb8adc881301642044ec38616473a5fbd16d25b5237e96d801d17ed1a363468877265e237a4c1c9831fad3af6a9d832a9d771bfc9b84a59866a41ea51fcee5066a3c0a468ca59147d1f2e3e588d09d7320ec7f84eb78e1a532a492c6dd28cd245e0d581d090071bfc40148ad8a4e4ad21afc1e906be245a438c8ad10e2129c4924eb5824a1bda751cad7058539e61618e7905913a7e03b82430ea53a5e2df842c977313b45dc4e8baa320cac1cf82c48d0f58b430f8113021e1a1c1934e6588fe39945b18589188139962c691889c5b16fc2194c3fa9c2399471646578c3e195a4d1cac9187e047c59345bf8b7e268a190c32106e52dbe1488b6e9ca357dc7284e7b9f960b2273cc27707b939d608688ee9ce734a41954e719a52038266fccdf088e36c201dc04300753996a709449094a458272dc45d284a51ea555c3e31555395e58d8e429ca320443824e2984f638a2402d2ab24ce461201ec03d100900ee01d803f1dc1391e0be8bc89c8b018c6114e4399fe557ca1d4b6f91ae3ba22d4c5330b512cce5b783b917291ff63fe8b330b1a2ba2719c74d111d38b689984a7225538a611385428ceb19d445142ed98b21604176483b90760cec1978f649077420419a8f7a8f030ccc41d429d853a1e02462c25b0fa90ace46282b294d70f0453548c58782231255cc2bd1571262615d8988924301044904de98e1e52e2434c70d10d122e69e288b89bbf01dc6ef48b78a5222da36cc6d91155223615f888c90f70afc43d430980ee0c2269dc04f1a752c1e3138b06926b0ae477f42ff85720bfa072c0e5126906be03b81ae9baf0e5429582b70a525864146457f841615fa138c1e104e136f60ed92a6841f01dc10743f980ee0fe2149c29324612fb61f88bec8ee308fc3b84d89896250320a6c07702992cfe59f830314010c8e19d833d1ee906060c0832296a743cc4f582f516a5252e181894a9aa70dbcade886e833b06740f4836a9a970b0c694828e9a774f8c7054925893624948944d2f803608b2694c2c3072a0b22619c7071865228eade88a29a3b42f4863841d1d29343e8979143083a3b4a1d7c2b71b7909f613e83ae99f30f4c1474ced9fae09047454ce788724342191c18906460eb2671c00319c6110c2228cf299c738542238cec99b336c4001844719bd32ee30f92e687eb015c2b483f488e711cc7334c438772310a0a8c32502a20c9a621c70b18851a0e38386330d050c8e13f832307551aae38186aa990f14e42e282ef0e0910ee21d8e33087238e221dc44708763b125e4c0b5051d22b68ac88ad253221c25dcc11509212ed6098870492d3169469d8993276a22ec4b4885900310e761ce87048a6b14d45e24baf83b62ea61e2956496b30fec0014b0f961e395411d8fae96272a7c4d3833b00412c3e11a82411cc92c1e1cc832695ff02dc2174a6fa65e4fc229ac3cb15dd05960a581650a6a1d02535c3c507862bfa521d0b11fae09147454a318952128487446d58daa0f7a4cad3b1091e27da4c7c20b045615fe06a857e92f722fc587496592ca0f6a4a7d2110381060e0c184f291b30f041e48b1c918b0ed41e38b12913f0c040e8482ba65e193a402c0411db51aae44f802d022a225a343c3e103a119c6025813e8c0712944a745d1a4922012266c3e30a8619d431195ca8737171438242fb91ba25ec0e842ef8ae619e2158c5a124850a163358158833b19d41b74177839a46ac1744099816a530a03bc17707ca01dc00f819d01320a445a185eb050a167c2cc869310ee2f22142c28500ee0dfa142c285175e0a4403b814103390a160ce82850d3e05dc1f282850522067403b8c8701322d0c2f58bb513290aae4e3808315c90aa64f9808317010a1603b837f0132067403b80970522321c2e88b3728ba4f544ca86ab07ca2d0ca3e807d118a50dc1cd8395050a473c26c946708d64b0425c8215280620aa142c077050a06742c1809907620a441558083010e4a0c4f181db2c950a1617e82fb135505de1488b3700ef0674142869f00ee2ebc0bb8077052202640ce828507ca2d645184077855205dc0ce824d269e0a4414285a3243a01dc8519197002249bc15842a98132067414285a324990a9e2538eac850b0a4414282a702ee17440ce82ef04a20ba4074934f24de096c03b82a921450bbe1428baf054f026414881770ba2067412682e505d20394a45855d07ca01dc91a428582ee0a442e8819d054e0944172809900ee180ca1b839521460ba4074934f24de07341f28b5905de51749ea801f1f820dec5f7855b05090bbe126804d05dd0a1614283950cea0dca177d48905c90a9e15382910ba205dc03b82ef131e0972177c20b04360bba153c19d02ee093403b937282ef533c03bc19d0522133403b8253236a4d3c90380e528fe2b5a03bc4cd07ca0a440ce85a50ba202641538251240e46d4072948b0e0a53142d0801f00ee05dc33b8675050a0f640d888a909b105de0ce82a70b4a0dea03bc3e50522174404c9207236a0394a4587050cb611ac8d3826901ae007c06893d5042a4b5c1bd86770cea19c426c8493050a12e43168177033a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8548ac4949a17225228c3c07728392ec603b8bb092db012c4b65179923613ca8b5c1a9026d458605480ee9ed73dac25c515b893642ea53ed0c3066e41c2452c5eb14f917ce00c88a50be54566025813ca2ab42bc7f0832f20e906060118181051d42c67eb82432161234e2a588d2a28f0bcc50c489f851e2f24058889ea28b04cc43c4d3f86064bba637c9e105e628325f9c2f517e5266616d899892c734fc637492d85d6258c4964f978646382c8b843f584760fd2489c1cb1225234e01b88d29eb308f47cb4f15a6f60c8a458d4131161321e34c8f588f03469c78a42a385461e025e7c3c1179d22ee29b88ba916f0afc45b4945816e25124b5c1ed12d50a5626b829492c3187c4b0498b83d2262a4a7c5c1190d0fd630083f491ff06ac4a748d38ad223fa2ecc0af11a5175e2eb85d9102544e6a518be0a24b0c8c8ec91709dbf3c1c0cd81991dbd3d767ae8f22a23b04d4099802c9ed706cc0bc817f09253c1e7b590af032e3c1a888d17b2185443e0a682e52949441e03b9146a1ff46e446b50fd843631aa3a6c74d044a1bfc45148798416035443c4983a2da08ba191c98306463f9c19f8f44a1ef4e5c9458b0e9da73b4c7eb4abb957648f209fc04f027d43d6a9d83249fdf3de47f78341220d238e4718fa68d4351748d086a1019943ce1ba826105ba57e2114d18d230a08a2874d51903611306330814b284e1302464c8c925ba2e8a834c21d20d1438610e888e994300546278533194117862f0837aa1a706a492442d985b211a207dc04701f5434600a9520984b309426c4bb9898e13145dc439986ba0e6438250c99eee0d0487850bf8cc60524a9550b987c20c92855c27920d5425e7c48335211922c600f941911614216130837ea0ff3edca0b50778682269a740c41b1d01048e0919662a09341240db4fb7a5563eda074d1e901d203b4209503f90f64bcc8354ecf9d9e08ec81f4fb79f6e524c2939510a0db13449aa4f63a37250ea55acab506b23d8a835c74f05c541a616e888e9cdf08f41238e6ea0cb3edc62c505d817e2b7a82cd1fb0971415e57580bf13e5415612382431cb1414e87d9630a0a332641838a76966b2cd490b5023a0460c0c1828a4ea09b4aac67f9184a09731ec1838a48a09304f408481b4a08b00dc0208e3aa07707ac10f82dd12e140c60868a68a05f0c1c630502b818e40a6064802ca047279c1838b7ea04331041838a24a03f0d64a264c35986a0edc58a4ae387662b8a7dbd2ab292621ec7db82e2a01f013ca1585ec9fff013c99a43a981a61cc41d488709fe7086c1304ff19ad6495408383729fdb08c41ba822c85a30b8c0e481cd05a10c86ac683209fa709841ba90568bdb0b9443d82e30dfe1bec3a7810b0bd9398e3a791a098233ec409e886f02160dca190c87b05c60734190874e918f1084731422998b208a4608806508d1039e07388c6963f0ecc58f4fc985a6155c0fb93d711d13f06581833d153d3ef626a837e9f770cec19e8f8c9f63004c9fc44278ad2109a7d7d3590cb2189c9be43a383a20e8c75e4fa390de0dca7d0c4c309153aae00e8ca09a7f456c69f4aed8a12141c5764d3fa24a12648994c6fa2c244ac24e915495772aec75584991d6527668e5918e8c4b0f141d98c6e875334fc4ec83a9074e1894a964f9f82fe13ca729ce630666394a7c9cf51067e406a1cec6f90dfe1c041ce4f918b8648327c7d23b1d6211247174ebf96c20edc5704b039d7e2c0c88b841f22653e1617a8ade9ef70fec5a94ee59dca42ba5acc45d010109fe992827f16b13d6625b93f09e9711944884925924a4b027a1c46b08213b1646e81d11222039c0164dcb80ee56725acd3251d891776085944289cb26144268449088e4b221a7c411082614c41a742b185621394040846b1de2339c90692130a62170c20884150986463ca0944e585620994958894a8103020427285dc818303046e542b18562169434984d709aa16642cf846b0c123bc47a18f4b0572481c67380af12962d4c5ac8e509e9702ec67380af241a20449098e510a721fd427a927502053d0e74c848580ee2a72158cef105623dec02682bd0aba3d647a1859b08d6136467380af085e20447a59575231e121409e499f803e267a7bdc25d1e853dbe09886de94d313145344f5d81ee3ab27accef1056211ac7a1825d057a07e47a580c719ce484c908891b096655d27a5c0cd1e8f02bc6734f4388d63d0a158cef11e8e0ac412e4f478c1211aca3e8f430382500c59b4f43a8fa3cee9068ce69e6b50ec1624f2d892a49c45574f1f8dba13e278ed53721c61b3486e4ed787423b5a49fc01f127e510a78dc5bf2409134e26981fd26a93c462238eac984302a46104e578172395a4ffc2cd0ee127564ff8f6d13aa3dd21cdd405073650da040d0bf01023a32454c8a903613bc67788f11088a111c86e4f119e22110c7864f198d660f6278bc1431b793c569be8d3f1f393c0e78c8f1521de11248754ef986660cfc7ae4ce79e063be42218ce69e1f04cc0d388dd00593c0e86090dd086e434a77fc5c70172250c1ce4efd8c8a19342a14efb8192031c4514ef9a17a10f485c4ef5abd60332778d0c1217a11247844b4f96b626aa4a5c94b169d122e310848a9c6717ac719428185020332776d0711fb20cdc8614ee5a152110c859427f84fe150a771c46101dd) (ReplayFast.packedGroup 6 0x13621afc35f26750d8e1b192bb08da06d40d98953074a25ee95594a486c70534236895f003e3cfc62a81ab042a378c36e87cf0e0a25ec4e489e70962464453d8d31122e05641b4836304be2d0a53dd1852949279e4af86dd0e0a2724236801f1e7e13624e4c46d0356257c36e897b003e3cfc26884c5079e23fc8c8837b240a339a4bdc4c912f5257e0da86e7286a1b7c1eb835f0d621ab410a906d092221c481349458dce1b94480855f10e502660da83d7013123fe29885292636257a04cd43701311cce7cd91a51f0e10f47c1406f86f601bc1bf46b5928a3c6c0d8462f91fe06c22c8c5910d5e1ab4459435f836a1bf4a0086b4813302640d842d5945a0742125ccff2412121c1ea9266836b06d412592090dca1764357873284970f5c0d6814d19c60b540da824b232240c4317424b83520b540da835f25123c7c98d842d08c2092a1afc7051f3a1184716801326710b5609981b5096e12cc8c889c905aa50d436f86fd0d5e4a2437383d724ce06a409a84d11f3a34c4716846b03a2006c0ac89e706be3bc24f3d1db294927260d686e693274344a35489d84be025a0dac89d19ce0f5c0da869d0dcd06d61eb8993036a012c6c6933b0dce1b9425b931b14de4cbc35985cb027a344c9b187d305820dfc70882db04c1264e1eb81cb034e363437384b7265e344c164489d9326071c44e81b50dce12dc85c4993838206b485c896d096e1bf437145918b221b7a4c3c233012e4e5a427c69d26ed20ae9098aff0361205e10a81b08fff14ac2938eab189d1ff62ad8705026220aa049c04904b2024a3efd1f727624d923ecc7b307d10a16a6982848faf082c9a7416782ce29ea36bc14b23e5059e57989c902ce2be41838afb0106076c2358af501ba05920b3c16709aa2bf20b3caf302ce2bec18389c882cf13446ef870f1392020c57b858302ce2bba13ac4b3027500f62dc8274807700ec01e4317a62a0c5c67444e38aae1564861405b8ade016a25ec70b0dad12b69ef91ca889b18248e08a6e82d312f44f6816909aa27ca0b4c60b0bca179c2ea93b51e9a15b44ef846b13d212f44f68993089a27d40b484ad13dd05a63838515084a140499486a50fae1f7440b87ff0cc64b4427189e302d211bc49783ce895b279c26889eb07f6141c25689c702fe4b5c4888c490862489c3fe44ad8a0e279c1fd8631095a12bc09089aa895b1fcc3da9516889b15b44ef89e9003e226c4f5844d264e4ca421189ef1c9a4b5c90484ad135605a44e383b10fe6074c0908509252911364f3801f113627ac1fd85e513d21f643eb87ed0fa212b421689ef09f6109422680bb038112b64f3801f113627ac1fd86df0c5a27844d58125095e12b4284846f2322271a25ed3b51e9a007c3ef89f308d615b430589e713d2277c42784011136361c4f587d90fee12f4237847113de4a94afb8d088fbf261c4fa92b113be182c2f489e913ce10046c387df0f6a442a4c3c60b0bca22ec00f8986a21727849c189aa909f27d442789f30bd227a42ea910a909f27cc330884f29ba2782885c7f90fba55244f34ad38aea2b4a612cc2501213dee126825905610c6e19c831a9d133dec4a54c05aa864462556cc0d05ea294a4a8c9511809258e55682f5136d0a660e491b884532aec14c896283ab46341148a69099d067e0ea80bf033d39b67368e889d4f3a9c8788421221521ae819886b20b5478e48d91dd06f52f6e38283612bc12ca6286850116512f665ec858717b547764018372a3b301dc5df50c9a1923fa2562c5270a562b122e1c5c309d248128ebc1010e2d471654f9077a0ee2c0a8cec4cf22bf12e426c5149a876070249ec4b9098624f2516c4c714593b5e3118ed70e0944ae0ca8f26a22751c481b471787de016438b405b859a016c8ce43af875e0f7a820c2cd20bd2f4603b8bd09b6f0f7c1ec86b30dbd30d634c8c34965b1a645964c358b524fc220bc8bf082d2c7e61a83c3163d304e2999519274d2cb65fd93f0887710eca994a5d9826091c52e494184920ae417147fd9d5a444c791912b1b6e44b205bc45f016d13be23480b7816e13bc3fa40b5816a1fd42e289408b131ff45728b2d0b122caa76cd1351db210748a443a58fea0e941cd48e191c2429c80e83351f59247648e92228c7f18fc8e24fd1a17a0fac7b84fc9816e10c278cc6df1e321b9a277c4ef0865240629389009e7f228478f439d873a133a476c95311da1b9a580c3392215152658085492266153c89845498a8e152489a4e539ca63e2a744ced504764102729c33f226929ae729832f067a3a221e3ca6b078d296652c8fe89d7325fc90d85358d9234721e3c3c70a6920ee41d8fd11d713ce619b8fc89d9334e41758ec92c2d374e2aa8dd29e4b457c7928f3f08863ce28afd1d7226211148af51d78892111c8954801a76220028e5cd3904c50cb61ca832d2af51ae62ab91ea89e34ec4933828d0d7213c28a1d093200a0cdc8a151bba02a3e9419a909ea373073408c80e68bbb2bc42ee4d3f835a432a637cd3f18dd46d6878907b06723dda82ac04d040d3b3e3778c329d53417c04e8f269d0f4154aab4e699d9e091c11e8e689d073a1c2218e828db73ac436d8ea8a34b110c21c8f98976f01dc5db518984364d3a46cd18914110f1e1e388d8a3270534a5283e50e09462603b94a917bd239e4738432a173)) (q (ReplayFast.packedGroup 6 0x596c243c6610a5d0f8e073810b05720af492a807d1f5e21e424395ef0dce2bdc0914363a4aa0dec08391dc839f339c230891a81cf0af400f81390096432c0d380c701ce1f4c99c802d110612dc3738f0f02462bdc26b806e81cf0ae406381a701c6485c0fd8139009607340e7824904ae095403e812301ce007409992fb252e33ac232863716063022073c1cd2662007c09e80e709ae478a0e7c0e3057a031c0fd801f027201f40918af7096e072c9739159091238b467341cb8df21bfc40b413987c651040e581390dfa1b8c0e787c507c20f94091895f0e622be20e7c3e32882000c1b1809704aa073a1b1c7c5027202ec1f1944101461edc4af893b199603544768d83059a0e0c1b1495f81760f8ca2081cb01461f1409c83e515fa485a49dc7b70f8a04e44af83e50d9a048a3dbc3e32882072c001813901aa372465b8dbf0946234c6e182a51b350f8e3db83e306f634d40f780d504161a7c26b899304c11ede49d81ef000604e41f083e300963c543db876b104a4cc46da8d9b1b52550c6d5493b835a04e437e893a95fb38646c883331b7d2be66e486c91b89072e05d80a3057a072a489c38317c51f16381860b0f8a035410583e3012e507c15847c582f2244c119804b00ee000c06780af0f89244e11981790522000c48987c58f8a37ec21c8e149227115ca1e81ad05811f1605d944100061e143b588250272028c2218e231b2e1f1447486cd086e371470081ad08ad04e638181392572244c0bc860a922704e44898de303ce12dc34c89450ca5244e09c89291bc6244c87c83e30ef203541f083e51b3636146d68db1255235a2489c1392572035410593ef04c91b5606a83e5242e1b541668d7f1ace35ec30082f525391b561f183e5139e03541b1830d1962365c6ca85470c021dc21b1c3e107ca45cc5fe41398daa04e469a83631b5a34ac06a8cb31226000a36ac139012d0d8e09c86fd07ca025c34c83630b5d04e636a8699096e4fbc2ad80d504161c04025825d0272309403e940c8dab4fbc57c41cba80a072c0d686d495f702bc72d41398096434409c4af9ab06035257bcf1d216a42bc36490b295eb50c4147413f87c207240be813e95e720dc030889c95df434441b916700be01748ea43b5979e2bbc5e283b518792bbe36083c917752b760be8faf074d2b56893913509423e2a204c7531caa3f6c2048fe6958704248b54a9b9d360cdc73e4a83a2563e2a49cc93924d529ee53d959315c129ee08f938c833b1714a778877115e3b5c0ce49e78aba4afc49242858dfe1be40088015050927261ae894890ab315c42a463b8c1e18ea4c7c59b04cd248e254892292f70934475495382ae41fa499d26f04a24aac96d44b58ab612d2492c5af251e0ac2489c569035e1d9c38c87652336156411a807708424744a3991c69203094c04b48ed91da424247fc25724a523b68538443214123962ae82572525231e02e801112264922455cf4b122d21d6367912e8d472c0c1198875115631647db823312062c0c4558d9d0d4522ae737904290eb24cc74388c7203505468fd83cf02a120b68b69332905709241bf48178e0a13e498d8874900712dca35475ba09e1b6677c90791ee91ad66358c59150518be2238dc489271abc98544878cda3bec8c180da889b3d147ec849f1fbd103e47e921687af1904459436387c64fbc4c782b086bf3ac411d903685d74814162424b9fba10e47f241b59f7643220bcc2571ef502d69478097056101f6125801f00fa02d434c86470c820d3205ac24b0dbe01f400f8099914e3d3203ec09906fe092c03e86df003e22aa04cc1b5049601f436f846b0dfa4a2435886b519cd01f60bc824b01321f3c41b80b509b206d4207807d003e11ac48088ff082a48345618aa9079e0dec11882b082f3092c0da846b0c5e06da05ac24b016a11ac0da84b1232220ac04c840f00fa0d8c0e093e906be05e41bd8ce682f3092c23581b509624644415864d003e226c1b188030e0a1b744399545044623b205ac24b0c9a007c44d809706fe0ac4947860a8133092c03e81b507ae165c6c681b30dca254c05a8f4d133e156c82a82c080fb092c00f81b501320f5c2cb80c9256206cc373899f0ab64b0403e857702f2239204cc1b50496103c2f583e501324cbc2358363003e17e436082eb090e369424982330db21134372856d0c1651740e4874f0762196c2b985830b424fc40178543096216cc48d80771f8617643ad847f29e22a6a3adcfc30e660cd48dd909b086e0aba2ecc5531059124e04c824b0bd60d8c305855b28fa4a3c9c74487849602642f583e5036a06dc0d886dd0392121c226c56d0bd60f94997875b0c16113426882ee890f2494305440f803e005400e821511b50bae175821506550d8e359940685d743a40db4099849617ac0da86e70dbe0f5435682eb01320caca22881685d71b9c12586df0db211ac93b8ad481331b9c1ea824b07ca4a2442c80990dbe1b642f581b506c60bac1bf81c90562541c0d843638dce0f5412583e52512216404c86df0db206d423586b10d5a524c2f583e52342182c0e481cd15ba06c4a83836f042a3ef4836849310e247645f78bd0849706d41b1859708da0704125897a874b3b248c2436388da007c0da895f06be0d8c24383d71b1a03240d986e50bb207240bd86af08d2103c20680191dfa) (q (ReplayFast.packedGroup 6 0x10ba2f1d13120be466c3379037000e01dc01c82730a4655fc2dac059123e44522b7d2771e4e14742da94fb0406375c82f8ea900ee15ba2dad2771e4e147414882b720be3aa404b856f83c600e48988eb1048e03dc062872b233619bc81b892b2432449c4c291d72229159689690ef226a1b9c72986cd1639153e8938ad507e60404651451d84ae1f521afc6091855022681b835f00ae0b340448721000e466c139851d1ae910be38b9114853f12a42aa829e80ab153c30880331776248c50a86c70d861ee402a87ba85af02bc22e80cd2aea10ba06fc0590ade08ec6ba40a19d0639fa02ac92111ee074c3c5831b02de0c6430880ff03ca12a402083ed01be0e442dc881300aa1d742b2922880ab0154050871281bf198c0a480ff03ca01041f687a10f461e7c3cb8849038a20649ce949b01be15942fd85b505ae178a430c16f277e4b941df88612afe01540e2429b89520a6a5e7c4bb09864f9c88a463f820218fa518c039006601047174851946244023aec75d10a2526a524cb79060629225e2c3031f090a6e2aa80ff0c220a6a5ddcdd3004d2cfe3668fa496771b34b1f490984ae30ea1f7c3ef121115f67c784671d5a111c71a402180422c0c19f89a686e715f41b94b0580ee358c59d4aff90e61b9257ec8c726c524e60c48938854b0fcc15248c78272231a57cc54b197d0e9607683a4955b071c609488b8272222a4e4c6ff139109f61ba8096830b061413e499980ca2662534c13923a9258e7e9826687530ec41d44961a1e6099a140c28101a107ae0f58efe8d1b156c34648df91be49b24a8c55b12c1252e11990f68e3b012c78745d587ca40ea2c2ca69164909fe0c4827e8227044c74544bf83d638a222cc0190dbd10fe604894b084a25a42c28aac884b109421f89d100fa1614529443f884a0bd4582807d0b0a3032212cc09129611ac6e58585087e0bd422c80bf1802301c6068503084a20542ea8bf9262e4ba496f443f83ae30244a5846b0b0a294c6e588150baa28f40b783b7148e284c92b870f097e57544b187b3023e10fa2eac3d3133d161625f8585078a1c2c2ea8a490e3a13544b18eb512a11c7692b95d312c5175617a84591806301c27e86370d4a35e44b1458589ae175492b445985ea2f9417a858508b2302a2c2c1dd05ea30246e5870f0b0a303403e920915ee11ac58283b117f2300405f95d502de145406e90130f561c74afe815b12c51616604894b0cf63dfc0ee82f50b0a4e045fc87af23f2212432d94dc95ef0f4c90445d5897e13444a88661070e076c4b1445988b2258a25fc4bf144916161dc86a70d82495c0ee82f5097e18cc6198507180613442c24459929630249e181dd05ea30244a58969181a4e043d987dd0baa1bec2f48c0101ba226458284590846109496b8c0692d316944b4869d26f12b767a6801f0dbe19141a6428985120a340bb8c9a9547012c0d68ef4931f0dec7f9837e9307436c133497b9dbe3c1c78681951ee125b6ac7896a92bf01dc59f4941868244ca49dc2c919f20b0a40bc89504c91f162ae897a8f6f3e347d684431f4d1de611980968dc70114a8546bf97e628ca2f7c699185514be25b813b00fa33aa249c1cd06de2a8a1dac15507390dae37d918f28a90d8e96d82b0852b04e41b180ab0152006c25b836b052a02b409c94a7015657ac1ad83a70096542c068807d076a0df2173d2af05ce263c1184467a25a3b4420e91408747418c73b841d20b50dae025950b19cd0d8e02580ce854b07948f2415382a60daa0e7c1cf2222437a0e7c1cf21ae127485e41cfa2f6126485d40e785fe039c10a804b06c6039c9228249054a363c0e781ad034e4c8c2938c15027241ac1d181d1294a1b9c7a6937d29de0ed40108dca8747039c09c81cd12d90d8e0738d8f264614ac0e781ad054a4914a3183630272069c8b681ad0096569c56e937d12d60d9405483a286c71b9c03b8bbb1dc90a960e781a70272012c9b041cf81a2039e15280e706c60b840e7824903f60ae415e900f05ca4aec675436385c2073c12481fb054a0ae415e801f0096039c4a092ab201e0c8443d82e5297e119c0e487790c86480ca2a8362827f04fc1d344898bde124a0e7c2b9054a039c15e90cb039e119e025914512aa41aa0e7c0c7034e04e402581ce879f1a6432942e1a5720a9415e82e10dce0ddc57b88c885c30b841e781390096432c0d380c7228a073e99c93db039d0f3e17082a505720f3c37f82e501cd0f3e77d8ff085c314fc1bf866d20aa14ac294852725720ae415e801f0272012c99a813b22b24f6c80c85cb1822069cad381070fa647c437392ab05c245e435f80c2854b0a942ae817920a90a9686580c7034e0a941e7813900964ed46a98467012e415415885271305119e15290cb018e069c09c846710f204340e787d288cf04e413288c7106d0a9615293b5079e007c02590cb018e119c8a28fa309ae0dea233c1a7054a4ed47a681390096456499c85cb020e4ac4382846725f50f8e1bd837f049230421e7c3e302160ae415e804b24aa3ebc71983ce87c7007c085813924aa069c063887911060ac21e7c10b05720af400f8139054a3d349da92551f5e4df41958d3b0a6614ac1ba800f0bb9039e07383e301c6042c90b82b9057a007c09c804b266a12dc259964d24aa1b9c0638faf1e1e048c1ba83cf2ca6) (ReplayFast.packedGroup 6 0xc482f808b011243bc1c1819196c20c0c511415b814a3e2c045808921de0cc4729908f02274f3400a80e081f3022c04b80a5011243bc0898a8301f21a742b24113814a3e2c758808921de022c28e9131009a4f341238e5315c2066489640f981160dfa065c34b06b2444a052c08b28ea00c404482e10589027e1c094710eee1dd43e3877f249e447c3c0845308ba101c88a403181160224877851d2262240c7938031223e02e404f8eb1014a013c912852b2982091c07b89e10666423c3ff865912d640dc1a580530ad208641528776814b027c04589030a3a44c405280a79d623c9c12380f713c102967c58031223e171c05c808b12060224877833f0662394ca60908f26261a7430f884f238612c408991af0865027e04580968063022c4818f27013e426404589031e4e0224877851d226202947c59475244a0a44a608031033644b2018ceb11e4e03dc123852b00620314395919b13c20ccc84787ff0cb240dc1a58c9c814b3ac404589031e4e03dc793808921de065408d8eb101161474898824702d2278419f83311ca6530484793130d3a470c2cb85888117147489882330492095481b8eb100ae15a40538033014a032c82f815b0596085c3bb87270116261407484c3224e0fcc08082712822447c04f80f91e4d056e065905f014a095475880a70066046c28e9131049240dc2b4805700ee08cc04490ef120e3c9c541815b01161c84392919b0e5a4dd4062834b013e447c72b87df19fd056e08d90ef15063c9c7588033226215a402b81e1130a056c395919b26ea0d2ca08911f07e2027c38980ff02022b34847415b818a027ca08911e8197029412a8eb1014e00cc08d851d2262092481b805700ee08cc04490ef04d20b3433787770eea1c9c3bf808b1096447c896819904023c9c026815a814b029c08d851d2262092481b856904aa3ac402b80770466022487780f71e4e01340528e5301f2241c82f82cd0cde1dd43bf884b223e056c06540f9a06e0b2c10b87750efe03e417f905e81f30b2c03b826910960b94624911e819703dc793890720be0b345f240a584aa3ac407b8f27009a03cc07c80a70236092481b805700ee08cc04490ef1bc21474898892920be0b3433787770eea1c9c3bf884b223e056c0658385014a09ba0adc2d71309032e019808d02b61d7c3bd844e814f3e2c05381fb0196000c08ec04f03ce1a7425b81cb07c5032e7c582551d620224877913501ce3c9c07b80cb225a1b9c59d40cb81121b9c12a8eb11f16039c79380f7011244d487780cb211e0ccc0c88a328197095475880e71e4e03dc0538089058a14742a491352262092481b856921de032c7ff8495023a0646366912c823b042c1198a7706ea0c9432c82770c1a287c31c82f7103d032e08580a70112039c162826904aa3ac479380f70a3a152489a804f2262092481b856900ae078411990ef1bc219f433f9331224e0fcc307912d13b21b341528a710eee1d8426f84dd23a2177c2de8818814f01dc12a8eb1011243bc9918d8f0a5653040738f2701ee27e4199908f0cb20dd450486330dce282a044c1e5031a022415b80a71f16363c6db40a7814e3c9c0f281972259022604490991d61022603b80a71e4e00c4038905f03c63aa40f2818d0a3a44c404490370492091c07b80cb255a31641ac8985222a423c38b80ff020a3e2c893804f2329032e28e9131011240dc1238249014e3c9c07b803100e23aa482f81e507620b2c065811d1f16065c0c88203041215ec4c2420981ee00c42da808a84071c8439280070f12212c184860507d2112c3e887ac823b09240f2818d244a4ae43ff804f0df62b0ca1a83ae819744c4123807120be078c8d080cb1f16013c3a780fd123e10ba065c9e1023e26aa044c0a71e4e3aa40f283b10a3a44c411f856900ae082c018807120be03dc166866f0112083c3bb877503a61c441f485ff0e4e1dfc3d987ab01164984139884b0fba1e744c2841f02de1aa4291925f08aa0e3c7db845d04e20c445f340a783ca063428e913124ee0af402682330492095406590371d62039c49a80af297e01dc02b85691f16417c88f8033059a029c08e8ba683cb079412a8eb1049240dc02b8077046614748988203226a378c34e8f2701ee080415b81670412004c152877723a20b2c143828b07aa2c32152c0310e4e022c4c2828da8220702101c1e500ee09547588249206e147489882031e4e0af4073804d1f160a3482f82cd0cde1dd43bf884b2a16447a146d24d157226246eb82cb0702423c8e887730635080e00181e500ee09547588249206e08cc28e913101ee080415b814d13f2059c43f82030136027ca45911f0186499c50483d50c66282a101c0310ad2015c0f080c50e56466c38991d126ea03f4165834b061e0cb48474201806203dc05d807720be3aa4337949d0189079628e913124ee3c9c0f28f8b28ea013c9128291056e025ca60905f1d523ac407b8031018a1cac8cd87e10cde40dc3ff908f266244b48938499054a4f7402c84bb05da44520f2c0970ade423c07f92771e4e00e428e91311d62079415b8203040214a429594c100260054146833907020c6c3c7873d0f8e47240979127092a2f3c93841e59d6215bc84780ff03ca49dc79380390a3a44c482f8ea900ee091c07b80c50e56466c33790370bc60b2c62c842f930a)))) (q (q (ReplayFast.packedGroup 6 0x5f491c4193a30a064a209c49108251d3e10c873483c7078c94b8a1715620764235843f181e020c06e816509aa305a0f1ca1703c60c1c60c41e58c66047c3db41e39562300c50b874f181e306c014870f2ab62d4c7bf8c170eba07940f185830cee2dac5fa475d98362ac45a98c1d17d2051c2c188148e9f1d3c2358c188e9f0c1c50b4749860a2c8a39cc27705851cb655f847f19ae30ba395c3110d6215ba393cc4d2456323a392c335248d01d603a91408443088c11088730d491c8655589488e2f264438b87b70e3b0cd44764717866e221a01cce4b007238e2044c359160d000e0018088823b000c08e428980060a221afc00306bd1c160018aa2833b000c0ce41cb8006072a2f7c0030bdd0b9e00182e68e07000c57747018006434a37ec0031155174600185d08dab000c3fe46b78006541a354c0031059105e001841683ab000c0ea46a580062f6a346c003145919c600186708cff000c76b467d800643d21ccc0030731177600185dc8cb3000c44f463980062ee2317c0031de9188e001871c8c43000c7d045858006161230ac00312c51816001893e8917000c24544d38006134a2ffc00314dd17ee0018ec483d7000c0f545e380062fda2efc0030d1916fe0018b248b7b000c75e45b5800638b22cbc0032a75165600189168b13000c728457b800616fa2b7c0031d2d1596001894e8a9f000c62a41fd800607f22a6c003185515260018b168a47000c5f544f9800625c226fc00322d91376001892e897b000c4c544a180062442248c00311b9115600188be88a7000c27c444f80065192220c00325f510ce0018490885f000c99c442780064ff21f9c00328850fc6001923487cb000caf543e3800618821f0c003265d0f560019272875f000ca3343a78006188a08ac00302290e3e0018882871b000c9244385800621621c1c00324590d8e0018876869f000c8e04333800646a218bc0030fa50c46001870483a3000c0e8430f8006295a16ac00305a90bee929801106c50be600182dd0b290bb609382e18c6a1eda16cc077175a27f417c8bd285af0eec06c42a5839a599a151d3a50f321fe43a492fd083e4b62150c30314150a7600185cb01de4ce2145c28711da0cfc7b08e3d08423d92143c33106661eda141c003235909c637c88208407004c101426f8a9a109a11fc3d104ee0864160423d87a2029211dc8ad2add086612481fb03f2035210bc37b0187000c061420f912656e2106c21b267e09e44514209a50a255481481b68407008c8554201a1c222e20f2d3b503c7000c5da860a834717acb0f419b8006312422e81991f220bec26487f4833311741a741958e6202941e34193a8760b620c8c233012e06440c98247047640d20c9ceaf047a399a0c8ce6d088639a20c0c61d050505c612487ff040d056e003919b1eb104e60c48543051e1adc0c0411389aa03a2081c0030aba23942ba824d0f8a15ec69c9579251e463462c84c9255e06748d640f9963610fa07ac41d2c4903667bb8f7d08863de206ac277207d032e28286a502e2075c3d987ad0eaa1ea441781a325a2110425e40c58c1e128466a40a79ea618047a840a584ee0e9c0e4885481470874835409f8d36587204ecf690d8a0b22047c1271511022e34f82608007022c2c180030e060f9467180bb027203140518103011e4264305809d057a485c36a8421132e32c41988ca4813b1c0c04585830c16029a047c08f0116000c04e841b0116160c06a820b112a018c6d0409d87ca10fa047c08b0b06035410583e504ca0ac4071408b8006330c045808f00060f841f2809d1e6a0c5a04ec0cb017604e406280a30206029404f809c8197023c6e180cb011e0364001408b811e000c0458dc3019603663178ce0819702ec09c8103014a366a045c0d507c20f9404580bb02724fa4051810300ee032c6bd8f5f1b29032e0528d6901aa0f841f282cd1cd63612045c00307c20f9470e83172876036421f83fb0196028c66e8cf319b6022c1518cf681970f9406a8b3704660f8418b943b088e35fc6a382cd19be0a7412d805719a1031605d81390719027e06a82cd07c20f946838d850662244a04ec0a51ad1023e04e808f000603541f083e5018a040c05d8447013e2cdc11983171a8e50ec0d78d7f0eca0b348cd829d1a42014c5698df2813f040c05d800307c20f9404f40c5811e031406540d987ca2cdc0bc94a48197029466c40c5811e0f9415e8b3702f2029e38086fd2325029612b9422813f0b0ca1d8316813b04e4671408f8006023c05d8e1c811f01dc06a83e107ca028c6788d95027218540818d7b057a0b341068baa8117064c09c8102811307240bf891480eb3e540cb8f2e8073065c76840318a3a44c4044808b006203e401c80750522569c82f809706ee3ac41a58359013e40da03ac089014a022c877851d2262482c92293131ca6029a01cc03120be022c04490ef00ea491479382a1007101d60458195211e044c89a91fb224e183c28e854902b603e4018905f22620a4401c8f27009a031c46090370ad208f41668b4917da2c6c88f40398062417c04490ef0a3a022c05280f902b6065484791fb022606441c29135224e183c7c5810115aa06340f19131013a00e4685854f0e6e1ce4029919b0fc21cb423c80c501b2023c758807501ea032c3ac8b5e811f0124047419582b6) (ReplayFast.packedGroup 6 0x2c2c721834b022e58b2275d589062505561898027000a12c445883cf0257040c20d8154800b00140954103800a040c095cdd51c1a110c703410382563784081849b9ba2102e21e8dd882070c4c2e18027096204ac2058cbd02060c4c624871510363784b138ddd0c3a114c9f8440b8626521c022802709621874066883721a2566c1c643cf80fa0f3a095c40b0256009c258861d0caa1a7434c8dae881704ac01384b10c3a152c2b3879f0e2a206c2058655080e19ec34e8d2d1c1e32d2205c79f0e2a206c2b3812b004e12c430e83ff062601143bc801f15f2498c2fc867b08da503403e85f118420332203c313004e195482a867b0466164a16ace1f02ab110c709412b82aa0b540958e0285ab10dc70b41558872110c6fe812b804e14a4258861d0626481490684eb08c20b52002c005004e055468684b7025505560aa80052a0a1f8c3c687f91aaa101c013855b0d324bb46cf44078ff2355418985151bba101c65e927f25ea2bca0aac005092a04ac686849b1bb104ae0028313025604143f187e50f1a1f343fc85bb1aaa05546548cbc82ab1fe46aa81e90626012c01385150a2601649f3840b1bba158c960855b0d320f3c2d384d9133e0554382412b8236362c085812a880b51c467e412b862645646864005800a125c24f8495025604143f1878d0e0504ae09587d30fbe101438a8567103610746938d228fbf0c4c02593351b251f4e0138e131b26156c47c412b999a346c86887d2800b00143dc87150fc254143814005804e1444289812b2a0a11dc23a800501fa146c30683fd083610743ef8ca7190e333a3efc7df0fa7200c013412b8fc61e3409587038f3e1fe418980270fa61fd4a348cfd096e1c0a3facd1f195235823e9c405194e009c2978cb482571f8c3c687f9080a009c09587d3199e32ac2ad869925da32d23e9c12b0fc61e343fc87d31ac24bd46d747d38ff224046b28443004e10143fc8ccd28d2357a3d4c41b1c3d1e8603e813a8eff1454288851308d6322228fc57b08610c4e40f83128a1f126ca8243138fa60c4a24cc55b069e0ebc2d6440382fe06c2082c617020a467a189c81919c904ae20d8403285d040e28a851329d9009e3fa877f004e040c24a812b19ca37846ec84a7093234346ea80e71a660c4c3b291e7296636e2189c715062610f46e84313821a012ca8584570f7621e46e687f91aa904ae0818495004e1fd43bf84a3093a1e8470b8cef1c0e039c6a0812b0eca1c542028439104104ae8f394b31b81040e28f881f0206039c3fe812b0886202c025877f0a22542c22b8291031a06b46e386cd067a143c3d483128257147c013881f0206039c3fe804b0efe385c21c8dfd2a16115c14881ad1b82479c19e876515661f8420e812a8207147c013877f0fbe040c41687e102572024a91812b088638343dd880b886e380a095ce171c0e10e43dd8dfc8207147c0138037103e1dfc2aa8071003e1cdc3b287b910b60ff420e812b0ffa20244068e171c2610e408188e5101637f2406c0270a3e01c400f8443086e387c28e8e030206202e15893ca901337bc2218df48ffb21646a0412b8682256441c8087052254a409547df90e6346a28fc7f50efe14446728de11bb21b2421e8dd1015e147c3b288090a1e063422b80cd01a2343402682910ff9147e3fa8ce50efe37846ec843d1ba202bc36485110fbe143c0c68457019a0344686851f009a0a444208d330ede20e23efc77f1bc2376421e8dd10fea3394013880d10161dbc41f851f01ce115c0d6884a8a3f1dfc3f095231baa1c546f08dd9087a37440138d0d0a3e1eec6e6451f8a2a144c02c8407081637742b1851f10da49741a0867b1a6624246cf4027803e1fd43bf8511004e33946f08dd9197a1b243ef843d1ba202bc3718e5b11620a446e6818d10aa143c6868809101a1c543b787f91072355493f8d3290ab14440c681a70a1e0e3440487c30fc216eca9188b51ba91f7e0138cbd1bb21fd4672877f094e126468687df1ba9009e3bf881f004e128c24e87a1199a381c3efd3631cea017c02e8a68804f207c00f877f0fbe385c66680271a36039c6a084391bfa02bc22b81ad034e1b9c6e0838f0d960cf40998c50804f385c3bf8041087237f405786e31cb60a446f780271c2624046af87f90f921dbc41c92bf1a811f7e40f88550886334c22188770fbe387a43bc0450efe01042218027263e37d242ac855103d21ce2218d2290b3110c6a448558886348c57e8cd2909754e4699482d883a10148ef8922904337f43dd8dee903f1fd440cccf5088633ba3ffcccd0886334a2ddc0af015a16ea3fec8391a651f4e3e984491bb11fe628a85132a5d1fd63fa87d3088e37623fac4490fa71f4c6f047df918a36ca3e9c4451c2d1f461f185428b7735bc2dd8dd08f8f377420f8cbc8f03106c2108def0f0233323ddc4c30331009e20d80270807477c20147a98ede20323d0c4a30952346a3cfc41b08051dfe3bf8e248f33151c0c89432880b14542898059083a10123c7c077048207ca3c0d4871cb51dfe6f284431c351dd6026862e8ee717141414761a6fe16f23afcfd9088e3f92312c625186e0ee462844f389e611848bc44e98df6312496b444188c23124274846d08820c44305920704360bba3aec0a9018e02b40a691a105b1124646a957709190f56209841107aa)) (q (ReplayFast.packedGroup 6 0x5902116c57f04590fd623184108703007c43e4029859600a44444005800a1d8a02ac00500a90c4e002886085ab00149e440f1800a03c20e2c00503890a4e36e831084e706ac35b426f84be32a41334263a556219a059c0b309be0982059d54b2b8207440598ee28473026414141c38132534a0c3c69306c5055686f8fe1066e41d2082c46503a102b603e8652813712c418a409386ea2522046c295217100f601e846b030d00f601e800b011a070c03b85b701263ff40e081050aa620f4756824103e61da441487650fc217e42ec86c10aea53bc30484bb0986448c04d80ad225e53ac875811d02aa504c97b905b12663e1c1499032815b156c1f0864f0e9612549ee908a8137002c673403d801602340e180770b6e024c7fe81c1020a154c41e8ead048207cc3b280070bf217643608609003e004c04d801b004602b49f093df0306416c264803d04e60c441c082cd246e40cc976907f07e6473a0e1c43d0119024e04988e502f21574492408d801602340e041bba2a2452ca108f98811b002c2ba81bb1ff202341198241012e1b6a0ddc583233205e42d6408d811a002c03b911b0aea53bc304801f0bf2154c08281f30bb21dac2d9881d104a05541be815b2242550c88c81af89863d0a0adc55b07c2150a0aad3ff023b06ac37e4105806a00fc36d8cc70e650236005911b0d821b241af912080a71b24013cbd51416020c552400b95a6117400d81870992147a004c4c9033100160048005004e156c2ba86990b4e007c18980530c120f842a1800b12b622bc569918f00220a02005c009000a009c2ad85750d32169c9608609003e1dfc26484d10da900160028def000a37d42218dcc801300140048dcd000a2024004c08d1b5e055408e8105011a002c03880090a2a108412281af02b637f421c8e1682b71454288851302b6125c42d87b90f861f8423b8475001a14842158da6835f11746ce826316ed056e21b8df882ab0474082800b00120c4c01385150a22144c6a28d3d1a8210840aa849719f6012c25b8c7312e631dc63c840d08ba060a08ec08d001234b40058071011a047427f8238823b0414046800b00e200242898daf098613fc210826316f504166cf808d80160024013808d0d3a3774699852f1bb234340298dd50a1e1fac3b78404811b0b54013852f0d3a002c029808d02aa346c24b8104811b002c21080091a2e34f470384a51d3d014e0ad802680170024005808d023a1ffc24d805282b712c426184d880a7056c1898045000a009c69b8deb0d3a1de402184b1012e4bd404884d91aae014c02e863900ee003c165826e82b70014013849b1a6e4bd42978d571bde3444287941b035d04760028313196a20f46d1408d800a0234189400b800a0c4c65e883d1b9900260048d9f001200146d1831300160bfc7db400b801601c400480270abe0c4c08e826520a90476013855f0626378c0f385811a7201b411891cf0c3e135457f865080170014189800b011b37c441e8cce80170014005808d198232ac6ce8cc50872334a046c00b24fe00141898d571aca2bec21c8d588017009c1898929000a0c4c0058d711b0232bc57d84391ae5002e0028313001637d441e8cd28017082c2b4800902b610e440d87991b4e110c3c04009804e157c1898de3009a18b437a81bb03861bb487c93cd281208cc4949197052200246678cb909d632ac6578cd3030204742b487371036209c2a385b90c0233246538cbd0b1e174c24f8101008254ac1e58128801300240058313004e24a40269409030202346b081551ab5023616a8155011a35da0aac49f0fce216a046c4210a96234c4ff86012a9d00260048313004e24a402694091bba35546b78de10c020b341fa854701061dc2004c00b0626009c494804d2812157c6f185110a26002424a808d1bba0604689884f0c1a3754080847d0fd61c7c3c881551a9e35346a8833127ed05561898027125201349e6823300ae15a46ba8d6e811b00240058027093e055404681811c110556189804d004e50240c08d5a811b10842a5849f07da12540198313004e24a402693cd0466157c0f080570ad2023439487231046101c306861d0a4a553c2dc8d7680170c4c0138929009a50240aa800b1a3e33f46808d230a96108430089fe80130c4c0268027281200240aa800b1a3e234c67e400b82aa3432004c0270abe0c4c0269197052224a49e694091bc600246ee8313004e24a402694091aaa35bc0c0866f1baa1ddc3f49504801308cc0028009084237c46b08d7d1c3e3edc166843903c637fc2688198801300cc00487c110b60ff42a88e1e801300cc39f87830e520234004800b00ae00040948d4d1aa235941dd803c89d70c4c013804d281224a46558caf02b6334a24dc83d0625101603b8e20820b009c288851310b61ee48cd87e108ee041407e8d052c5a0d2c1ac84048817006c00f92f7046f01ac00e804b034e17ea0aac0e7062504ae025810d25ee21e40674103806a08dc0f94005804e040c00284b10256055420e87ff0626009c0229487079e03320aac1551ba2102c6f0412b820613ac0aa812b09350556002810302aa158c3e3841b083a333a2b1c02709621e9a0aac313004e0014258810311620f3c0aa84eb8f5237820aac313015e51fc00280270a2a144c0aa877909d6355458d87f9117a1f246b7871f0576) (q (ReplayFast.packedGroup 6 0x112477785d90d820d7a094c00d00ee002c08d81790006169400f912d1d623c9c0e080f7032e040403e8f6f0a1e059a080c54b0ac50036005800d020205e448e912d226a129c800823309ee449c03b95130eca466c09490c104a240dc2d28f7f023616842cd801f03fa150c0018eb10b4a166c11984d10a0a445406f8b0b20be0d2c2b2412980063ac42d28f7f0b42166c00f84d92182131426184c704a244542138311206e037c2a185c520bd040e00f93e501fa13b2080c00d2182002c0bc800d200200fc89685a51efe01dc08d823308ae00f424a84b1055e423c727912703e21d943b687e10e7a09b4281812e801b08cc2cd807702020034005803f0b4a3dfc22b805b0b4a153202dc01f0bf21b0477e85b30bb100f63a581ed133d0036080813104a216947bf80770016046c0bc80030b42166c119801f0bf23ff472c8fc31f6600cc0578b1b007a056c1f08ff70b66171c7df80df07f2016c3bb800d0e7a1fa421f808305a63d3c09c81290a36143408142d3803e3624258807d283213b209ccffd02363fec7a793ae820304c412885a51efe01dc005811b02f2000c2d0859b003e3dbc48e81011ffa25e472c8fc320063ecc01986c9007a3fdc081853903fa0f8c1d3920514ca31f47fd84db01062d2c31f4103803e17e42a192810b663efc2e991d301bd04060bc891d003e3dbc09882510b4a3dfc03b800b023616842cd82332a261d948cd8103020221c409c912f092a007c27683e3042a150c45b944f0d7d04e601f85a10b3608cc00f85f90a0e17642d987d0820716947bf811b02f2000c2d0859b16960d048978eb3207210f4890803d074e445c94080df20c10406005823302f2247403b95130ed220a43b588250eca466c01f81df0262094400185f9020604e42e68581020240cc89790eb05a6037c6908b0b07de416c165834b0c220aec845821506590b4e2d2803d288d04062e68179123a094403b800b0b4a08cc364858f0a1a40e40fa803d001a040407f911700b644a4476893120c104e6005823302f2247403b95130ed6209401f813104a216947bf85a10b36007c2fc85d90a4216cc2db85b90c7a448483080af1636481487f82bb027222bc3908e42826301dc005811b02f208cc2fc8131123a42f47ec90c313aa1b2401f9513068217643b585210e35040e01f8eb302063ab2140c5d90a4216cc31e900711d904c62d28f7f00ee05e42cd8233003e17e416986c1026201f40ad82810b6600bc2ec8fd885a716941af41038d9221b429085d88017040c03b800a820705e47fe8f49200240342248eef00a7012c69f846b0731002e0bc80030b4216942cd8233003e17e4235800b02560ac42978f6f123a014c8968eb1226a40dc7bf81030ed61da4412878905a634fc8779543224e1616259810d821a13b2169cf27038203dc8d390410611014e48e82330b0a0b4c0f98765000e2b5c161859308923e3c0298f288b2721ac791458f8d921b3c8784585809634fc48e8233003e17e47bf839921ce1b6c01a81f30ed61da441288290b0216cc2db8543223644841f18c048b031764a7588748733469c160950a801711ac00182331c823e2c01a855307321ccc00581f3234e3e043b28f5b2336037c2128f568ad300d44e9450588d6533227bc03f0a0913b62c285bf086613dc26284ec8acf3bdc7738f411c4e141479b456385863ba4505850d0a02059c2018a048a9711ac8d345258a0a03dc4ac876b104a0d0479b86c910da148403b85d88a0b25643b6873d0eca1f841a08a5508f614148e4447992b21dac412876d0e7a1d943f083410aae04043078a5508f247246a1863a8a3f0ec436582c91415133e46b92810b8e352c3154137808e4d8c3808136854b133c23282a48a2701742ca4003800625dc289400384b2000c28ac2c308d62b5a001c609016a1694022883700be231c28a84d9097218bc001838c8a2b20dc02e805f0c124344022820104a6096c12c8c6b129250542ca82c11c86339a289c25b1de110962d085a504a64bb42d28f7f00ee0ac4a49812b02f216842cd82330bf2109417344418e620df2218cecb083a44f2212cd1d12fe339c22180af08623db42d9803f0bb21b042f78eb885cf3dfc2128ce704360874a2e91a70b1210c490982e70a7207240e684f3098a1102288c609096e115e2d285fe825716942d092ed08d6144467380af08ae484c908812b22f114462d285a125da3bc224dc04b021621e498c40b5816a126c4cf869906bd126e24d8273a90e09cc362449b893602d412c86990a1f0b0c275c59b0ab607047bf83e12501126e24d804529a21ada24dc8c51de102d6462855b0d3202d20e5c01f0ab6072c00f86990c121b5223ec30717e111de18185c8881b0ec4202874907e110165a180e304ee0b021f8cebf07862b8a1b3d17721090c76011831d051d0d761ae836704b90e667c38f8b08923b820f6c40d0c3e10141cc83d306564e6c01181ed06ba11d20f6c39907a64e6c20281ed14ce0b0a0f6c61f07320f4c1958015021e007420686dd03da157c103842b08ee036c1f8881688ef187c1cc83d30656008c9cd8405081a0d9c23ac5b503810e6620283991de110ae0bc834c873301f41ec840d029a0e62206c61f2a321014194802323ee2b1c202868708c20702202c07d080a0f4c068440786ea0972202c61f00fa) (ReplayFast.packedGroup 6 0x18c03694130b2a0ac434e86e709aa11acaba83d4806f1be43358416804722dc33a400d85920b0c1e8914880170f7469483de80130c4445785b4800f092c7ec40058c4a1cb2001c077000a16940298005001a002c0038179000616942cd8233003e13ac0e08f7f0586056c2bd800906be125401d807d02ce008c03a8039083a1d4c0608ef68047110c223805b1de5003600285a506be01f4a9a8007001a010c01180050b3608cc02d81ca801b05e401b8005007a094400380230aa205e42d2859b003e110c3048fc31f6a3f3c22b835f00ee0784258815b001a0e1480885b3104e002430b83ef2009008e0028179000616942cd801f0c12008c7f28fc304a202bc58d835f02b60e14004898d087d008e30480df092a008c05d800b000a001c0bc80030b4a08cc077803d237610dc03b875302520cd462e909b06be1174004872a81df001c06f8495004602ec005823300ee1d4c094800b000a05e42d2833b216626840f6835e81bf072c00240a183da470a029cf7f08ad008e0508053000a008c01e80770176182422b8007046612543a9800509621e143b287e10016000c2cd81290a0a15642338c5d086203fc136850303e9028603b8233000e014c3c287691052156400285a50b361824006835e80a7014c0018179000e008c12880050b36007c304815b08863f0c72e80af0af60024802841d01f1014e0118251000a05e400185a50b36007c7dc8f7f1f8602bc58d815b0af6171c7e282cd001226345f24023804605e401bcfe5004605e47f08443000d008e00182b108d61092006c01f0bf21b040ad85b30ba5002e288800580ee000c0bc8007000a008c48e846b00160ffc22184451f864074730898d1dee469c25180371f8a0ff43dc919b01be00347dc400b88d6001c0bc85a10b36110c7e1800b2011008e00281790b42166c2358fc300464014005c00b0821008e23581791f86405400384471de602bc0018e5d083a03e4006c5a502f2000c2d0859b25da0b9a002c007046604043c2800d088e1d4c029844308721d943f0919b000616842d2859b000a12e426c846b097606ec8d3800b134a343c08183a3124e109481e8ec701be44ea005c4c924de006c2c44005800e08cc0808785001a111c3a98053088617e43b2878b0086077c0bc891d07da000c2d0859b003e160c30483e30a8616cc2ec8023001614144d28d0f0d8e1b0c0508611031e0c643928813236615ac00240a1814210748494023803e166c2d0860907c6150c00380030b4a1364276846b09861314011801d022a040c18880ef084a1714903410180a616842d2859b003e12544388f7f09b211ac26284ed07c60c44011801d022a150c40885c501de0704212920680a70034003844302f2001c00684390202454422380531e7904061198007001a10e400f8f6f0b4a111c0808c450ea504060018179000e0404081804b1a7e11ac1cc8ec1083a44da081cf2b083a15f2080c5a10b3604340958f30801b001c00185a10b4a166c119800d02023e948b18f7f0206455c24e875308ce04340e0812b95a6066422e801b025d04362cd840b08d649ba080c00d0466001c3c2876b104a1d943f080030202128c2228753025204ac08682b1021627242d0859b003e18242ee4129800e000c2d0859b1dce1ccc59880af03321174097410d800e10dc25185a10b3604a40868609020504360bc846b021904a6aa1812904da140447441299e0a34fc841410d9e6e45340258d3f0731040e00f85848203003400380030b4216942cd8233003e1edc7bf8101092a125c086915c82031d4c2228ed9086e3d042058ad322a5003611980070f0a1dac412876d0e7a05e4001859b0c061d4c0068101088a10dc0948ed91e82454c22e8102825310dc27b8129213642743dd8c5c8253203c28688e88203046c3c2876b104a1db439e87650f16010c1f68ed122c646ec84f829b101e063c4748319063603fc39281d30e0e0524189400d8466001c3c2876b104a1d943f08179123a16842cd800d025204048b1915706820312094c01f022e401c2f284ec8203001c1198603086e11142d2800d020211ac26c8753023605e400185a10b36007c2b38609074e150c08184f71d96453404180af03d6246c2bd8a01058219dc1cb41039db2454caf3819a8203003400382330c061d4c08d87850eda1cf40bc891d000616842cd8101088a10dc081856702523b648a98f4308ba02bc097c4c90b1104a627b95271d96063420e941308d6105489e4103a00e123c2f284c302060d0476c410188ce458c42981af22ad003608d800b8b42166c25c90070bca18a408b81790006169400f84d120da22bc188835d05dd001e094800b000600345188077023605e42d0859b0466007c2fc81c1025e3dbc48e80071f1e11240808eef1e52544c25383410a4a1b243b58f39104a0a02003c179025e247400f8f6f001a16940e08f7f025201dc00580030b42166c11985f91ffa44bc7ae95130a3e1d943b490eb000e1e241848ef1059609442c980b9250233fc7e583e31a3104be00681c10b4a3dfc094800b000628c403b81790b3608cc00f85f90b0618b4275815b058616cc2bd865b025e3ff47918f5d20b6176415a8a09052e1d943838681059e001c42282d51e6504be2cd85a51efe007c006815b0b6604a40058003146201dc0bc82330bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x26ec53092970436056451b84d52a4a298a11bc1190966347422290bb1d7229520c1c1e9235601a403a81070466000c12682530aee0464a7780f501ee060c4cd822b83d2041c034804b005a02bc8d58ce6830703dc01a822b1e12012c8ac802d092a12cc85e875d015e42ec0c18b2914a908ae07b8df7092a128c8ac8f0c81eb01dc7f38e9b2186486c86684e31bee03d424a9159090505564a98d388283094c12682c300a241a203ac069039a05042cb836502b201d42bb81cd0b2e0ca4295800309aa169a0a0c577023201d41298141049a08cc8d5857700ee08dc1158fe729de3bb4a64815509461022115d1ab00ea09341298141046e08ac03b82330aee09b4a778eed09c603d4866426da35601d412682530456050411b82330aee155c19b826d29de41ca136c07701ea29f211bc22b090603dc78083371dd508ae54d8e54828301d412691ab03e21c5c083814083fb259c1838a8083e315dc08c41418e2e4b4c8b840758aee01a4117836525b646ac0e681f1046e050476d81fd0db2413c15b92ab23424abc03a41fd839a08dc2ae822b00d207f496d4237a35607c42bb822b00d208bc1b292db039a08dc38b41f18aee08ac0f88069045e0d940a791ab24b212dc8b892d30ebe3baa115c1f10aee01a41178365029e46ac115925922b209b47758eed088a0552115c57700d208bc1b292db235609c4115871684e315dc034822f06ca4b6c8d581cd04e208ae11585eb186909c62ae81410db2413c15b91a1255e280a115c57703d2177c2ff41f1845615dc034822f06ca053c8d581e9012e07c4136812b066a00f473e824104e240ac53d8a79024e2a32138c0971cfa3c0407b89eb024a26aa136c3cf027507c62bb822b03de01a41178365235607c438b422b83de15dc034822f06ca46ac24a826d0e2e08ac53e426d80d24b6c0e682378ab607f6947855b03f908ae0f8857715b24964034822f06ca053c0ab91ab007a0a4425b917125a62a6c1208753083a34e47858445228507f617c864303ef00a48d041f18aee01a4117814f2356456477841e183520742020c043208900fe020803f298d07162988529033504e687e8c5304362b040ed814b03c22c64517807717824d3c99f8c4704d209dc06e8c39164605bc09c81c50dd21f620f5d56b027603620f0d1071582076c87e8c5300fa4cfc62d8a2f04ee30e41dc92330f5e1d1436b8c4083bf0a0c0eac3af0335072e349800883771c3c3858c98835f1a7c001837e83575234a57407987ca57041804033a52e594c90b88fd05c100060ef803303ee1d943b687130e7a01e4000419d86760cf43db419b8b5a000c2d3419981b21b2c59f41978d760a0a0bcc04500920b2209cc16f038a1e8c1c84131839222a2097c077153104ae7b88f6d08863dca094c575023312d400192c0822b194c8c5813b0f6d043631b87b6807b053400f8b37168600f408a810d28fa04640ad84990aee1acc9c7411980fa11ac3cd80d1085a070208acddf1685043601e8b43003e053411c860a807b2d0c086803d166e01dc58284d5012e2a74074857c821b045403b810d168e1214542953d1671045603b895f16862c1408689dd168a2a1423584d1167a556c5a0410d960a043408a858d00ee0c0c4d681471671045603b82a0821b0c0c94141058d220a4c3208647111103fe0e484ee81f303e407f8a7e8207000c305958515b90406a7c8ac081ff04840938abc81f304840928b1481df296c1838c8a81bf000c13040c18ee622ca047c807001d01d63e28bc3058501ae0ee8612806f01ac01b806d8006377a035c037278601b400185e92b2e1bec03a883712d201ac04782ff0eea071c1d68440811f2584160406b80060af4035837504cd01b601b83f700ea4f0c2f38003003e40ac04790d100d9023e00f8075205600dc9e18003011e0b048688960811f00dc9e185e9003e01d406380c907ee45840fd842b011e1a74355408fa786000c1fb84192bf2205a03ac03707ee1f3ca0993c30bca17a4acb807500b6231c0d98e47058242646734075806e000c3e784d528264f0c2f4801f0bce1bec00e83f700da01d417f81fb26fa023c13283750d3a0c9444b84d709d21232047d5970492339a03ac03700060fdc3e794132786179c03685e900360984160899900d24dfcb0f406d857a06ac30a406b87ee000c9e182bd2c29016ea09805f0a2500de01b860b0bd2565c6738037256222ec02d94131fda0644865860b0bd2565c26b873300cf29ec53c808f1519016e01b860b09d200f434e803709aa0324063860b0bd24ac426b829d092221c45a940378c121a7c141803700a73e44673403d807a1a7c6ef403d92ee1f3c15888a50c1625dc10a801f0b32167c30482830d260ac41f3803d0c0a00ec24992ae806f00dc3048c210b3e22ec00f82830d2622bc004904d08d207242e885e3056100f600f86f904e20e6a01dc22b11be133201cce491c823a7c71d403780722bf401b803b034e137437d803d056234e4a4984cb020900f634f860a8077432c01c4037803e19a401b8237282500e626b8039003a506441e8c232786007401b8311003e00540bd88bb00fa182ca77859f0d3e4f8445782b1023219fc83240398072007c6118037062220f401d80030b32167c937869f27be53bc15881d5033a419201dc0391846182a01cc06b00ce) (ReplayFast.packedGroup 6 0x486a016c0170026004488e807f01c6009c00a8fb701d209dc8e780e11c1618a40e74009804e013c02582c90012038c02380170026004488e8377204601fc03e88c923c218dc09780e9098606a4016934f0942327c0e7412f81022cb490d402d86ee46340974009804e013c02582c90026009c027804b001a070458d81a9004e0f440048523026a0b6c01681d0826b009c027804b05850026013804f008e012c00b80130022099c161837b12322bd40e082db043e07441429369001104be81186a9010101d603e80750275024e13d85d480eb01f40088047009e099c12e85770462009c02580150026135c03a802d0e6a0b0c16d879b03160742013c017007a0534049800303a6441c01385a30b3a428c0fa8187020d009e01e80930006009c0e9858300ee04d40b381d7023642243878de709a20562049c047007a013c133814d0126263c30594a48127135c013c14d007a013c02380150236060c297813b00fa093409780272786074a013c14d007a024c1ba8261041601dc0ed826d04562f340a48161004e1d045358795256636f2136c14d00ee2efc4fc8bbd09aa020c2df8aba84571c2c33d807704560f146de8149178d04be4c7812f230e2ec45db807d00ee50fa126c03d0006092e0e99107020e07d48514183808e013c01e826704ba15dc001814d0096005c00994a50496168c0c182832556250c0e0424b807a011c027826700060974a52821b025a082c2c190890e1e46cc0e9423780ee2362117c003012d08462f585e70bd234bcafb41f5842201dc11581f5046e08bc26881472ba62f6211bc487045508be5ee8587028d08ae10881f52111084626b803d029a084428393c3204d084601e814d2786135c8138637024a0fec25795c30fe507d6088803c83e30f1423f41e9857e004ca2e88da825b01dc09689fa83a701dca5d8aa081870534061418f81d202020c1c19726da0a0a0aec07d09ae01420acc077293e2f720a0c8ad00e904b61838bca8223000c40a410780ee44e207ec4d1173903ce2e787090c6603f4a5886070dde03ca07ec6330de61bc48be868281e720cc36940c582de4d6a05ec47f1582411c62940758ab6066a02cc55d0aea066a02ac13b025603e44d1405394a20c1c64140518d1604ec09540078ade0702000c1f1003a23cc28593330466014403b80030256160c01f80011fce39547ec83ed0aaa014c0ae80072992248c20487b90f7a03cc4128059022e1c5c7e38947188230b430893d1053e01542eb949480b33f847ec812b1fce248c3de88250f721f842aa8fdf097211ec49384e118be031419c8758800f23cc6ce800680a70074479850b00a200047f38fd90aaa04ac01f80fd00a64a1c09694c90e6e34e49f087e10976249c7ef4053803a23cc2859333000608cc0008fd91caa3f9c095803f0e2e0c8c08b8b071fbe014ca64926f20fe118c1ca828317f60c9a029c9230f721f043f08729124e32b425d93df1fb5000600e850b266608cc02880770256138c00090c30ea6486c6ce90d50872438a000c077003a4ccc11995130ed620943b287e111e6142c01f857704620b2c07e820b0b060d0439d805300b200043a99071022e42ec27b90bc80b303f41a081f503a63a3473e81171d26183c52a88910c761c1c8df4053831e0844a0588e8800301dc07e83410e76544c3b487890416160c04183090e2211e400090bb022e41c40c791b30421000607e81f5031a00741f6841d000202f402993e128323c2a029d0c51b3a433c21c90d880a307c44ea402f9fa20fac8ad4005820e071c291805900a200bc02981f1005a01d48d581cd04160504088859702b201f411e8aaf0009056623f812b0b062a043868aaf157e46cc617414180d20164028802f00a646ac01681e9028240ac0abc1fd0255050603481072666071c2918059005a0502083c1570436041a0abc14f02ae0144017805303e200b403a91ab0b0616a47968c4d157e28a45b28c4b1d6e11fa029c0690aee000cae7822e805f01440f88059052200b403a8069235607342bb81e90cf6014c001859f012e4b6c11785eb02ae053c95794ef05060c3c4478279097e22bc0178d030c1a2abc524921b27b2532476d81ab0875014e03a8051119607c48d5802d025601a426a805302b2044452f405389aa053c02981f1005a46ac4858f2c80a701d41384051a356060c26b89e700d201644808577045e053c1b492db005a46ac2d78e3300a215b423580528307050c105807509ae041c10d847f0306198c1ab8795108a000c2c184d10456314c38795a08457198c3444183800630c41838a20820f000c03a921680b3016407ac0030079016603a9106805b01a402c92db235600b40e692af11163bc2016c02d009646ac778402da35601a408380590aee4b6c0f4802d0b56157401e82791e8e0b0a02cc25323560164746822b1c56111474a405983d246ac034810704a601d4119824d0aee0464a7780f500b23f640c1804b005a02bc12541839fb2532403b8eeb01ee10242518fe080b346ac083825300ea08cc1268577023253bc07a8077030608dc35c8059216e37dc25190c6846f060c03a91ab00d2041c0018577006a08dc13684d502b209c610d921684db125408c8003039a2fec34681ce846f094c8d5857729de08ac4cd8075046601a40838003049a046407a820b046e)) (q (ReplayFast.packedGroup 6 0xfec04180dd1d1a05947de8b9c82ff05fc07e81d913d62a345ca803d00fe2d4c04b946108d62ccc5bc8b85010651bc05d8f8e83b305fc0ec8b9509f62e7a0ecc5070a022e3a0bfc2890a0203f40bf84d702c21c1c0ec802b03b60a0408d830713c2134431995688503135c0ec85cf05020c1c4f74281aaea0ec426884d702c22ebc732828083b305844f88b6909a252d45cc417f851213440bf84d71f5505fe23584d109ae0584383801f02fe26ac4f489ed03b6554420087fb09821ed436683e882ff03f426884d702c214040bf8a8f296a2a220bfc46b09a2135c0b0870703b2020c0bf8b87208e1b345ff417f8106134426b81610e0e0374aad8b9702fe00f417a8b5528c22dc41dc8fcd2026050c05d813103a10a264fa84d7152e05841838ba309a211ac5c18b9d2ab62e2a140c70703520a043d787b11732212441885cf27290a0633081db071236ec08d83b12ae903f607e828515da2b9c2868b9481fb0a04142850d16da2a5c07e86d105210a1614285090a060a5414489eb060e2e42144c2850a12140c14a9023050a142428182950512025c23684d70b5e1e6c9208b5919cd0a5614a89eb017e2a345bc829702c213545c6872f08d62e1214bc0830e1e49a45b2429585120a544d584d1151e135c0b0866105fa2a1457b83f10f3618b403542958512134426b8161052a27b436889e0852b134426b8161052a2dec3688b62852b1c3c0419269007a2bdc5b383f1208d0a265c78b7d13de2a4404184d709a205845cb8289208d0a4626b816085130ec41db932d16e50a16572828114f22b9c1fd8097055629ec09d8e408503135c4e38a790556025c1838ae9178a4ac423581c506fe3a4213ac699023222b42b98571052508aeb1a80968447255c67f41a79f1e09d2046c2b7201d01be1e2822a8097088c037804b006e1362025c06f04461364025806f085e02340c4c46508d90236025806f031210bc998869d0d3e039c04680c7044606b40d3899308da13cc230884306fa10fc7e092168313012c037846d085e03b4071406f835a25540c481a7052a031c1c7914501ce088c26b853f00de037c236422384460a5485c82238096134499a84d5034e06b40c4877d03a20dec998837f0cee376c11182a480df136488e862301d601ba13ace351e223b42138c27121020cfc476427186622c02136c2c1035a0b0a126cb0f24b20642115c3b91871089e1e183c102cd05de34f8177035e089c115824b80fa3c62115c1af0495089e2a7823a82ef06bc096c14d044e1a7c2d79357038a23142c1828921121c3c0bb830b0742464c1ae812d2362074a0bbc14d044e1a7c0e294a505123b3417481c902ee0eac37c8d98844f3b3488740c5877603120f8c3cd0d09079e008874c8387107cb1340a38022028a0ddc711037506ae2bc83f4806b00d43c74043808615a20d4c1db2c61068e0f3894483172ad49cb40b78af602da0c3c303228d060eb29964d0246273c38391bc82c32e840c18aeb00fa2e9454a89f303ba058404b92330f5e1d145c082a90dae2e6c2688b9307f60dfc746418393e6060c95885c8830707145c089f308d62e240c69057152a025c154872f1736182423b94030db60fecab1416183e22e9203ac8fb001225b2027ca9313e2020c5bf402d8356525c5b1402787b601f41ec401793ca0c1c5ba400b839a2602004c009005a002c013804f0096004c00882c90586005c1b08183030e00347e58075000605820c3c011005a002400b81831aba002a0c1c8bb026a3fb200bc04f004e012c004802d008e037c00b800d02b30dfc09ac69f2561005e00b8009008e013c06f8027009600b473c837f009e009c02582c90586004c7e58009001619b445d94d30c12056200bc0270096013c16182c90012002c00b801307a604d40d181c2826b013c004804701be01d61bf802c801301d49b9804b009e009c004802d00ea39e416182c90016005c1b08807052604d47668560826b089c10d827b09f20dfa03ac009005a009c027804b05860b240058047002a004c008811b1f9604d403a822d005a002c08d80130096011c027802700120054164813500ea0d841618fcb04a205861118159805a013c02580130a5e09d42b084cf038101d66ed8074826b39cc29c8d4a80eb038c1ba82610b06071449d8074812723ac43d4075aca65934b2d90fb02461c1c6f3400b804e013c023804b002204d4005825d04ce15dc001823100ea002473c400b86f6011c09a804f0016009c02580110586258430581588017024c09a801700061a6c2d1859d0d2a0024005943506c5002e09d8093004e013c025813505860b2434a869b002e0f7400588f10d7622cc315848114cd0566004816a812704d4023804f04ce004412e85770462009c0258739009e009c02582c3004e04d4023804f04ce004412e85770462012c1648047009e099c2d1802704ba024c001800907b904d61bb802c825f1b7432385f2805b012c7784009801200b400b801300224474013804f00960054097837505920b0c1e881a9001a070410d918904f610d49b385e0825f009c02780470096097410d800c805b005c0098011223a01fc03e8027009e012c81188c923c218dc01682c303825044023852f0faa2c0a016c0170026004488e807f00fa23248f086372046011c016812f193e0464040412f808e) (q (ReplayFast.packedGroup 6 0xafc851843f0e9e07ae078812c820b4d3c955820b04d24e844324001857e01f40969021214610fc00083750e9e03c61598019018a03c40a4902e818b0c1c6344019946a031451e400180320afc81090a3087e007c12e826704360f5c191871707a6000200cc2bf2042428c21f81eb020a1cd400f80c12ace097c10f88c30031041615f807d025a4084851843f003e0dd4868874f04b60acc1928b1f023e0364082956111c2180463480c518c107ae0f5825b01f107ae15f807d025a4084095811f0565006600c81ea81f303e415f843f06f6462423640f9857e428c21f80f9041e3bc4133807d2829083e03e801f03f607e47789419249a083c100402383f207ec10d802281f30afc825807d1de250648b380f902550afe21f8003256103c608f83bb01e10ad651a8a51144a28f40d08a5285672b2c18389b6855f214406c42ab9a7e563c23a42a9863a39ca153c5870b160582152c40307b90a8e2a391a30bb10a8639880d516690a1e80d90030836402a13ac355270508c624a82310275095e12b82892a9a10fa12bc07d02460494118843f07f6141c7c3423180fa048c24a8009266a08c4073804b035a141c8aa4231892a5294004807d024618dc82483d105021a9c2838d7883ab00249ed412d96560c1c4e84129a5622f22086c1250219046613b89f681ff46d414388ed067e3d82017c02f025500fe01f8f48816b09d408c8533190e04642b88699038a15dc2b98129016a4dcc23680ff025a529406086990ab6487c2d781190ae214dc0e285770ae604a40fc8b2d115a12c426891af265a25441b682990cb20bac234412d8d32046405a846d0b5e156c12b812d03aa22b20cdc1230a1a0a2205ac1af023215dc05a415d823e04aa0a7c57700ca066a053c2510fa90196002825100ca167c1bf40659d9a00163738529000a3bc415d92ab1e750016214855d000a0b0ca1d917e800b001405380030852157429592170e2e053c1934005800a1b9c214852b0aee382c944836f046201940ae40a781ea01f42d784d50f361b7c26b92bd02762abc053414f8436168c001852b00fa0a8494491cf06de13640a7879b2b7e41b2150c42923f6382c43884b9252d00060008324816b02d4158429f803e229c1a740f581ea000c04b81af056103d607a823900064a3c2ae85150aee0464214800300fa1824a09941925b60fcc0d7829f27fe1b9a14fd1a12512124a11cc609003e08e2053c07d0276007c05f879b1e321b7ca1a84290d5e1ab403f859111660dd426a844f0916232c14f82a1054642640fe80a6854750d4373896f056e09240fc892d252d0a865938c5f18ce0314564429f83de238430090a4853b228414941eb889e1c5a05fd1cd02fe0a745978a6115a202fc647829f0542313444c8c90817f2b4405f8c8d053a2cbc3688c4c817f135405f86c1053a1c9c329813b15021eda05fc4d5191e1c3c5688a61053a2cbc6488c4d15020f0c0f583d318da05bc05f429f853a0a7a150cad1053a2cbc1ba8c4d02762a0463183c3018a03641e98c6c853b2b44626829d009e31ec530808300fa324438581dd078a4e0c3d787ab0e8a1e7436b82f5191a078c26a8c8f120a53e463190ad037a35b487e830b047e4eac636429f82762a04095429d8606298205fc0bf2bf903160b781d707860524186835507d21ba4375950301890a6e868954a852f087c9a74295a2de276a148cc3f1606269c25484a712ba2c0c15389a680c7018c20b428f85661acc1e342598276259c09540b1816202e423442538abe41520efc1df1d023a120efc41d084242520c1c0030183025c2368253269e030414781de8183231406090fb290e094c12c829100e2160c26a8c6b038a529449d8182851f521c12c8291075e529473d82c283bf094c9a7948704b22314148811903be135c0e294a51a960b2409b8717242d077e129934f09b252942d18253269e521c12c829105860b247e5828f03bd0306148801f012e2404a438259052a11b49a794a52c1e0b0c29c85c101810a5604b8259290e240414881c5052a4dcca524295a6e6583a148c045120225dca4380cd012e20dc1c6825900be018c02e805b02fa0b047b1819308d90a3e462845f22fd058e161910e809f0a3c5c88a9305222da49c187af0e8a04940278162852300f45d1829107a62e8c03e8ae916ea0a3c09d8a9317220484095837f05220ec44f880f1029613545cc4291974601f45748a93051e2da41e181ea851f03f4027809709ae0dfc74a42258022006c11288a2851311f44eb4281a2ea2ff417a8a40846f002499a42278a720c7c14741d585920b040e281d525da1acc9a78e10826f434409b41d98c0205fe03b805082e308dc2c382d880474cfc13c802282cb0b8c75d82e482bb078447d40c382e200446504051829a01445e08aa101862f7433b81d9044e05fc18886b307b213440f540c39542076c5e080c317be1984368838702c9030e01e805115420dd45e98bc103ea05745f0405182fe01f4061805115422f0411384d703d501461bd8050818705fc03e83d90d660144061837a82ff2f045f0817f1541014655081d917962f4c028816710c6075c26b8bdf0e1e281ca528b6b2ab60a8c3eb8bd683b32a8403e8be1178205fe0fa8bd282cb059c03e8be081fb03f403e817f0a0e27d454b81dd1192025c2358b831716) (ReplayFast.packedGroup 6 0x2a7c048c9a7066a0412031c3c7051e1b92030cfd90682430a02fc04915e5017602d81c10122011c02e8b0d0df60184a43938b08be3f2427a405d80b6070405a860b07c2016c0488061008e521c04b804900ba017ca3c8063049e0b942788cfe80c719cc9b1860b113a559c10f902709a219e418885b50d7a0f6c031405f816a182c02e867326c6016c048804905920b0c67f82770549017602d8061016a011c0248b6f04460b0c05b405b80c2434404b8049008a20dc02e8c490dc6080402d82230581017605a8837071a017402f883d009250544bb805b26fe0b040c9846d0c1617940944091a90e01f43628091012e093c030804721a2521c04d81c109b2035c2da867727d9035e9d880e10bc102de792817100a1026e326809702061914048824f00c2011c024837b02c6070467f9281235e2ab49044091816a023e02480d680c343442588aa9016a011c04b804900c2097c04786b10dca07b42f0408f8962011c3294061a1a212c4554809b098a02d402392f50ca6012457980970d62023c18840478092025c07d84d51a721a7406290d101361a3c0308045008e521c23681c1016e15ec2da93b10362024440294a48123011400f8179119a04bc73c40618092025c048806101f702d43324049a132031493f937321320314868964d242e012403e88ef02ba0a22024d099018a025c90b964d00920244868948724fe048c1c6814f139e054cb2984d701f61354065929682a70684a71828102fa0a220a7d2172c9a017402f804900e231ac0a980db04561504b2d96530cb61d840a587070c6643eca954145866a03620a1ce9d1d4a110c750412d8e56070204cc09902331b9c95d80b50c15026604c810f800600dc40a4099813200dc1bf4099812e01f4a0980d10562026436e810f0459026600f86df1e9a02640a7410f816a4ac2082c1df211a421c20f8e7e81f33d3437240f1a1da4424221910281af2bcc77840cb93aa0c5401740c5812e000ca43846b0c1657dc67340c380060bea04fc183012d01ee12480c280e7233c89f842112b9018e0db897b00ee059a029c3110992018a000c001057e10fc0ac8001057e10fc2f5801f00a6135426b8a49256216642cf80b5050622bc24581ce80a710fc00085eb25620714235940319cd006613b91650f4900061599021000201cc81190a300a610fc00c8277126e057c52993810f661f743aa87af0f2e28d499e823300f60c2c11e8119025a07c4526407b949e291c2ed82cb269a0d4410591ef05c6035c22d4019800201cc52780532042408c119843f059628f41d98019255624dc5238a350bb60c34b1b87af0f661e5c3ee9067056605241a8835523de06fc22d407383b60aca00cc001204209a403982b3146a28f40ed801901960b3a039c43f214640840008a3d0766293c38880532046007c10d837501b6008c159814304ba01c47e6400180a640848519023087e007c0ee830700e603e406283b300f609a413d809f04360dd406d80230566050c000825d190a01c4a9f409f98c2032c04f8c8481970c341d98fd5270101ee81080f9018a0ecc18381dd00a6408c119843f05964aac49b8c7518c2037418680f1165601f464286a727024f1c3d787b302da1e5c3ee86f305660d448f7845a80a703e421f90230196086c03d83072042014c0828c85021e376ca5a8c7e821f4084029807b03ba0c1c0828c85018a0eccb1887ab0f3a428c21f90230196086c1019189061647ec16991ff2ae22cac64082691f3e0dac172410580f60314810960500fa04b4159816f023e57f407b9268819701ec18381dd2042014c8118233087e0b2c63080f9018a0ecc18681a12c6232143d787ab00fa083c3cb879d025a4f048338dcf020a47bc1348fb720e501ee8109605214610fc03d810f02be294c1e28145047a04640968a4d019657520a2c053204210fc81190a300f6043c0af8a53149e05d411f814482eb014c03d9021087e408c851810f02be294c5278175291e0f440a2c145025905d611d95ef053658b20afd3fb07a61acc0e480a50d0e1b82087c07b20420ad404fc07d03d501ee8109023214610fc00f821b013e008c12e80c12acd01ce00490a3204610fc039810b04021bfc03d80f926b101ee1ba820c80e7408c21f807304361d1a039ca4f087e428c81081ad01f2031408d81dd204608cc165807718c20c3408781bd02de05d4595807d190a0acc9c087af0f561d143c987970f3a057c1a183512ae201cc03d8518835b0ec41d980a518d1043e8108c61149e408c07c80c5021e083c1598c85029209d2087ca4f20de043c59581ad026e3c0407b8e7c821f03e40789020820b0c2c1838c612c0a014c21f801f204247dc1e195d501f21ebc0628327064a1e5c0b790670a6614e4295801d021e041463f841507390b4e18583b702de4eac3d187550a7903e621f90a3267a11b204fc077149e27f421f902304360dd4388809f00a60acc51e874f047e294cb24812d20a618cc07c811f2b610b3e529807d13a1027e5278077087e1c4417b83b32046086c8c48375148e014c15985db03521ebc3d987ab0f5a1e4c3ee879d105e03e404f81bf02de274403e8a530c661a9cab882d5068a1b4c32f865d0aa62fb496a40f983b60c2c6ed8a4b0cc21bdc19c8612813f0e2c8ff93ab04d2293452982e501f2027c3cd420f80fa)))) (q (q (ReplayFast.packedGroup 6 0x12bc0b487f30eae067a03dc007022900ee003837e802f2d7417a89f4802b2d3417a89e4801725344f64007800e038c26b8001002a002c00391e1012e1a7434f803d00fe00ec03e88c90c6e1a8c5818fb704ee0adc03283bd002d00ee003807f0002005400591e1012e1a7434f813b00f6013c01d81270226269a03dc00103222974351807b09fe0412005c0b7000e005434b869d09ae0ddc01591e100fa232401e807f021a002411b826d027a002c18b40b7800e02dc027803b02d6001c0158007002a025c34f811309ae01fc0908176816f00541bb800723c2005434f80970d3a05ac0c54015812e0054089809381020002032c16d02e5005601e8065116e001c05b80930ae200540a7813b02ad024e00380b723c2019401e82e505d209a413b81cd01b6059402783f1002e0c1c0754015816e05ac003809723c2019401e8015161e051a00ac90b24a6157400a809304ee0adc195875a816f001c01e8065003202dcad580db039a242c2de40b7800e019405b82e5028e001c04b8b11161d02de01e80650032001c034814d028d01a633e82df089d019603280070f89019605a812f000e47840a4803d0aee09e413d827705b60aec09a80b700ca39e403485bd0e2d04d60a4803d05760b6c16e827b04f2001c8f085770a56054c73c8069026a1c5a034c00903c201a425e4149800e00f48f08149080a3da416082f91f2e0c8c8b88f150cce0024112896a8293001c8f0803d0aee3b6c92c855d058a09ec17c82dd016e1d6c09ac6270505024e4858092825f001c0e4403b860e271a003c03b02f2052c0bc823900761a4c2cf88bb0c120a0c0978037007a04d411782b102b219fc05a8149056e49643ad800713c105663048159007a0b0c957849327a60fca01dc1790c1208bc2cf88bb0d3e1a4c0ac803b056105e60a4800702d104160828339134d05de4d3800082971a4c2cf88bb0c120a0c097803d006e0b0c13c84748293000404b80370292182c0c8821103810526235830305e600dc45d859f0c1205244d781351de105260438ef1087620441c14007917600dc0a485eb2562167c1418693025e11ac003414985ea2d240a583c50291052e45d846b09aa1044000809705ea052c041817725623d343058b5d0bca05e20bbc69f01ea4e24747414b96b62a5c07a92b0829322ec23584d50822000426b814916b62a345478a8b256218dc20080b507f6445a0a4c70b01064e0c7e687af02961d141788b8c828f4784027802b060e051c03e88c9078a013c388830709aa135c4f68eb500fd051e26b825880eb00ac02791e101c605841bf870d060e051c464807d138e047cad286d1025605244f680751ada278a0a3c1db028e18045d44173809e03c430080fd220905b60a1824701e1059601e80e304ee064404b814d161e494c00a890b065505360c891e1007a025c587824d056e02d43ad40eb938e278c0b7871103ae0fa4186817281bf091471093210545010e0958fe1067642ba020c2db111900fe0208043007d033e1978f6080f301e404dc03702220dfa03cc079007a0aec0e4407980f2012c06782bb0136061490b964d04ae135c94b409b81be094412d80cf016a01e406382bd07a20aec025816508da165495580eb0066416404d40df80f2033c06380c9057a0f4415d807d0096037c329846d25560a0409192172ca606844e780d70b2a0534258816c81bf033c06f82bd029b09cc1b340df81be01e406780c7057a012c0b285950312025400040df819e0aec06f40cf80f2012c3e78215029a52940f4947f019e05dc0268ff312924fb4883819baac2076447041658192035c1bd40a99a4a407a03cc0d100f20f4c04c81bf21960af49ff941928265054054825101360c94195837517f5026e05a80010136485c0b293f28137026c5a540a981a201e41e98099037e432c15e93ff28260984000846d2556485c80f896f0dba15fc3528fed001d026e4708bef08862b4c4718fc306821cca03cc079008a06fc86580d1057a4ffc1d880a92832066c05a8261021e50b469c80df013600020cdc19b000209840878d39238a037a0cdc0bb000611b4955869f039d037e0c29216815301e402281bf2196034415e93ff0152037c13080b509aa02ac0c2d2ab08d902aeb2682890246485c0f29652815302ec128810f09aa552cb26819b0512048c90b96530e0e1d0a03cc1bf2196034415e93ff2832504c06680a9015602bc03c81cb049e09440f581851e9a077a0f5c4d5131d077eb268289242e047c39941cb85c6505406f82612c9a048c90b80b5021a134494b4079819a02a40df93ff076202ec03c82e3039e00dc05d81ca80f3034406681bf057a093c1288078839f04440e5d65b03360a24b2692eb242d06161ee8185052a313a0e4c46d2556038a0dfd0cb248207241bf803728320f74a1a86df0d62134c21981be839314fc92090cb27fe50641bf80371f7a265424681bf90e201fa00fc01f069906b600f829c8047007c0114197803e072a0c9c01f032d04c600f81308077007c01d415b803e056a0c1c01f044105ee00f820882f3007c22c4175803e0ed20b8c01f1f4505b600f829882bf007c4a1415d803e236a0acc01f15e1054e00f84f8829f007c325412f803e22ba094c01f02f5040e00f889a81f7007c2f840e1803e224a06bc01f10dd02de00f85428137) (ReplayFast.packedGroup 6 0x7f209cc003027103be00180ee8203000c080419980061f120cac0031191064e0018bfa831b000c88341238006048a0c5c00326e506260019050830f000c1b84185800623f208cc0030231060e00194a48057000c015417d800617da0bcc003242d05de001965a82e7000cb26416f8006594a0b5c0032b6905a600185ae82cb000c4e0416180062c620acc0031861055e0018a4082a7000c61c414f80062ada0a6c003188d052e0018c1e8293000c517414780062b0209fc00318a504f60018c26826b000c539412f800628e2096c00314e904860018c5a822f000c236411180062b6a087c003192d03e60018c9481eb000c63240f3800630a2070c58701e5034e12580cd80760002063c193089d001600b80070006025c1bf80751296261c0028b0e80eb000c03a4067802e0b02032c0171e410136001840d00c9005e001801700fa0ae402682bd01ce5064a09893900ce593490b82890502047c16b4067802e019c15c804d1cc60384b37401780ce135c066801703f6019c15c804d057a039c0698ee50006036424a88ff049209540788321028659340189217023e0a2487384d1018d034e1bd80cd057a3b92018c03111a640b2066c0cd002e019c15c82bd01ce034c03680a302f503961838a3281bb000c522830718e101b6001921700da048a069c0cd057a039c0be81b2819b000c02682bd019a1cc40728b34818f06cc07c9180818b0ffc260406d877a0a0200bc00b04a6019c15c804d057a039c03690550a4e12e408b91fb23ee41ac44080e5002d01b6001806d04a60af40738edb23c2000c47687b704e20cc48868601009e025c0b6406d80da030600191e080db000c08c86331191019e15c804d057a039c0368067018e4f34001807d1976569c973861d018215040c2800302460a0494b9217139e0ef418680d920f6127c83e40c180064b9c30e8cbb28120b440918281081e485c1de80d880cf01b42af804d057a033403380c1003e195430d86e4818332ec135873080cf013403382bd06f902be00192968137000c0fe80d301b102660018289252e594c176921680f70c1c532406d857a1b9c15c80e700da000c15e82b9009a039c063807b081e023e001818480f7000c37387330f6e0664091852d0d4101b600183a901b900ee001810703a607d4883403788c255da00ac003002900a619788ec800700a4001803a805300a4778402d896e06da014c003012e026c01b8e990562000c00585eb28ba01b405a82cb013217e494780010a8a157401494c9243625fc12080350ed21e2418480830a6a03d2014c03d00163edc15d8277005200b2036d3b51e9a000c2b6800a805301ec8b84003821e00a400180010c1611ac088806d09ca13540d5406d80923a8a033c0af0199015674c8055018a030202ac08f1d31011e1a0812a805f25941ef402386ea086c0758023113900a6036803c803f1b9c009c0b50026011c34e8267272e007c324807d00ce04aa009c0130dca1a74023864900fa1bec35880290c420152014c69d024200bc00fc6490f41004e32380131bc6081c00f80470c821a3c14981ad00521a74aef82050381004e347812d035a0a4c02680132bee0702096c013009a1a3c37286b108e9049e90b82572c99048609084530c921904323802907024a5a00fc6410c8e0e0414f801e8243192409081271195048635986dd0c9201f4090812702760372093c0990df61be4235812c82430ecc1e18b20800b156c002404b8096432a051c01d014504660038ba0801f003c00541158436060a082c3b10329040e7ff813e81ff0a2c07f80fd81e210840a140f98a722c347b540f5938a021454b40eb8436101c1ba802281c7485c09186332ca503760fe80d880ab020402a40db80ba099a061c229132621c205bc009027901fe12f804904c901ee1918f150012079c4b54017910a0c7c0ff81f68017001c1bf800a802b001c2d7400b802a0bd4003807f02c201ec00580e301ea005c05a948f18dd01fe179801480f70054179816901c500560058007007a0054071807b143a01fc50680b7018603e450f40b7941a02dc1648099143e0f146768fd7121a08d481240c3878a523c0b693cf216101fe003807b143a038c00a800b0002163408c8a1f141a06bc1e280f080f70c0c00ac9df0016038c2358b5101ba005403e920900fe01ec82e8b5702063a2427340158002002c4ef8017012e2a1c0418143078a2d22005cc6f00160bcc01e80150762002c1e8807d000e0dfc1818a1f142228744d7870f035218cc0d087af141e212435a93851431005600583030016001c00a80db143a030c50f86330e0e57543d7884901d637a450740eb800e287450f863303ae1c1caea87af00761e4c4d7811f1bda0d1c76181868187002c00380e3076200f41e980c306fe001c50e81d70d6a28643308dbb0b1a0002061ca1d0e1e57543d5879d0f5e1e5c1e98a1101320ec41bc8a0f0cc60c341a98dcf041609a406140db85e6002a061c2c3032202de95f80c280ff03d4305401580160bcc4e5400b801600f403d807d07a2005203dcadf05ea271a00acb4f002e0054353800702c218cc07e8d788017001c0b080e3007601ec03f80170e0e18cc0c68b4f21f6047c6f684d1001501fe04c8ef080f7038c0c6800702c200f45a98635024e01ec1e9801502de0a145a98e8901ea)) (q (ReplayFast.packedGroup 6 0x168c0cb40138cf6004a032cfe5008e438a031c71700a100f6468819d055d00ae19180508047024c0b29651004600144e24023804626d413b808e8047008c4d4850d02ca173c38483bf04d2023a011c005138a01441e281ad02e600ac03289bf007a26ec031802309fa18dc4da95ad10ae1e749ae91ff13660c2c71f8d6c807b014400289c509ae270c31981650e1201a426883d1136e26f44da88690cc22114423882f007901960158173035a00144e2805128c226d403289bb09ae270c0d089b30436062a032c005138a008c26a89c30106059402880e1136d008e0b285cf004618dc0284023937a019403189b50d4e020c0b287090da6217442f87f7106226dc03789b90bb64bfc18280770c0e26cc4d589ad0b06008c0b9406580c626d4353808302ca1c244e186310da62174424806480c7018c049c0771359018e031817281070f14028406f936e0fec283849502ca1c242e7806f0fde1fb43bd885d089614ec96387db08460ec44df9555136901be4de89b707f6141c0b285cf095612bc2378471023626fc037877b10be14ec1d883cb2aea26a2037c9b707f6141c0b287090b9e114422580bb0846100c98089a9136a0efc17b8269074a26ba032c6612b650146032830700ca000404e847f028e020c049806f00a202f2037c005024201440378631018101be002812100ca077406880cb018101460028121079201bc028933d02f1034676786128197001428381208127000404e847f028e0194041800502421c2c049804f03ba0534aad817f02f204fc065816109a202fca2790bf02b204e46b6823f061605440a9806f1f6e1a9c08081a904d206f41c987aa8197051c00281212afa030626880be813b0014090870b0126013c0008065028e020c04e8161079605e4060950d02b103061ba8138813b051c00084d7017e01940418093009e027474c84d513264344065409d82f205fc00281210e160dd411f815900de5432049c30300cb0014519806509ae28a428381490b9e437403284d7136200145198a292afa27340498a291362076c0a480051466141c2e782f7141a063411f8a230d4e310a049c00700cb26c423f8149144a00140328a33031a05e404983b10772019c13b8a228127161c38494f103521bcc3d885b1106901960c68065139a11fc4d88005146655f45148a251a861344515406588fe03040bc8065012628844d881db029201a451283b1229d024e4d881492312289c2688a250ea228aa032c9b103b611fc0028a331452194ca2790df047e288c35383b91865018e1e8804d84ee019a01ec6a705aa17f4369400580c600f4996804d0dca1abc032803d000a007c0d182c900c5013601e9209007a4aec373809300c6007c002807d034617fc04e804c8127018c01e801f000a01f406880930dce027405a898e81a3007c0d1409380c6066c244803d022e0a5c2fa86e702b6036a033c0670589018e01e807d00c60344781403d807a024c97a80a7022e01e407a4093800a1e8408b934f00bb049c057403d807a04ac002807d033d00f600287a0802716340df4005807a03bc02e801309a2001405a807d1de2504ca0a8017095a024a02ec0ef0c9a0174702803d002e02d408b80f583821174272800080bb03bc05a86450c9a045c07d801300ba0dfc1bd811504c1030e02e8260807b01f403b8167007a03bc0098117031a06b40c1811f23120dec0614005800a0dfc77840ef89a24a243cd86e700fa0aac03e86df0d5a1abc3cd84b901de239ca0c81c081df1e6ca1a80e589720f8c83640dd801217d4076934f062e137c44740d392823e22064c4b701a5030e09580b780fa46dc12540ad81c6486a045c2a9058501ee1288ef080d7100c03c9574803301f40838195024602b40ed801909ae13440c481ab000201a41d883d12c6203743d787ab0fee1e74035808b026201ec0f0811b1e2d022e15d808e80f7135c0c48123032a041c201935f02ba080405185f504d203bc9719551192501ae03e80ad03b6006426b8189020e06540918069076258c43d5879d07a2037400481f901920b0c201826925c6043c1838a7080d32554ad78201002200240bd401980d601f409184d501d200040ca810701ca072400c807b039604ac34f869d06ea01e404582c300d20252056c111060e2712052c0b50d3e1c5a045c4d501d201244d3851d025501ee035807d00f6048c0ca8107001202dc21790d10116005c05680a4811709b416d808b04b902b6004842f01da07547d884d501d200040fd82b703820dac172821f0332057c22980c2814b0024824401980fa03940e48123020e0f4400c8277014a072c24d8103058d01ae03e807b0246041c0c481cd001202b407293350c6a08f447680dd061a0ecc0358661039e0c1c07a8d6d01f1073e51d8d6d14d901ae035861303b627120e6c07d0ca601f40c480e500f60724170407b80f602fa0e5c123032a041c06c83b3025608fc06e41c983920c1c4e2812514c907260888125017d03960728120837f0a9c027419b99fe098a001c0030335049e001812681c7000c07140ab800602aa0ddc003046106de00182a0817f000c05f404f8006013a0b1c00302c506ce0018982835f000c0ec417f800605fa037c00300dd01460018050835b000c0e940bd800602f2083c003020d06ae00181ba8067000c019419f8006) (q (ReplayFast.packedGroup 6 0xca6b404f80063f0a025d33f0045011e0018f488087000c7f1403f80063f9201ec0031cbd00e60019004806f000c80b403580064072014c21b0045007e0018fea801b000c7fa400b9fd2000e005800900060142005c00d00e9000e00180b50482090c01440038016000c1208d14802b01bc03a4011822e11740e0400d83de000c0088267016a0144005805500190046028800b03de007c00a8011016a00243e54011801607bc41d80f10a5e004200ac00900f2014400581ef006a02d400a403580a2007c0059097006e111c01a403780163ea201ac00b147d007e0288233006a010c025807700a2002c00181ef159e00dc00f803f007a1e1421080390ece1d4c3008719092a037c28b86c10cf6194a021c1ef0592002401e81af007100f619781448073002c841833b1ecd00d62c1807903de000c130800900a207046ce80350001005602a8014806b002c00180908053002c00181b8803f002c001814306760cbc71e401591c21edc5a58337088e3b72008c00b067a00a2005c04300ae002c01a8009008e0142005c03500a2002c004800303de06740b680f11eaa1804027400b80ee002c01a800303de08cc7f9800900a2018402881ef002a1d4c029400b8016010c01a81ef00721254008823703de000c13080b5092a0054203803280231254028892b06b22b1400f803d02164cd400880a8803f4ddc00f86568073002402880350072011e0f780b5033a016201cc1ef000600fc03b823300a2010c01a8261154e25d40f98b130ece1d4c38c8047067600e47c08f8b03863e22030c00303de067407e90c8808f000c0a180f121de070c8724043806a01dc00481ef0086006605a80188087000c0288e9902560cec85480f1084207bc5218ed3094a010a01ac009006a011c02bc69d016a000c0f78366808f00d405a800303de099c9cb8074806b00d403c804703de0144032812b0886286a023c04700a100d601a806103de009e34f8193038a029c3ea8163072a009c193832b0116462400e926f02a21364002935f1cf100d6000803500ae108479240578006069a01ac1ef00c2014448e8071006a1d948cd824100f61a7c05381c5032601f402b8163072a009c193834b01160b2c109407b80a20004069807b0002000c0f7801304c202241ac8bb3042d004e009811880fb40e41a08f5680f7000c83b4071800639041a08eb2808f011c861406183de0144032812b068201842238f1280070024038805b000607bc1648073800a0332038c00300a206740f7805980a63d542218fee80ab0d0438e400380aa07bc001877900ea00be97a88c50185000e0178137290e01440f780630002231404a8003007620f497a837b1bb60dcc3c381c08077044c01d402f826e43440f7805900e201e40f68e71005d01c686880592c5a07b4a43877900ea01c4022805f01ae050448085a3030d01c686880592c5a243c0f78e710ef201d499f818280b3015403c813700aa01c486889c925ea521c1bd805906b60e54498832b0a66089c9a7947b233901c602a92f521a209f4192839500f201660f78162806f07bc01b405580e20152029c1ef036900ee41e8e4505920b0c7e58052806f00dc19d8a58806f033c06c4025826a04bc09681a102ad008e0118173000a048c028803722d24e0c3d78849004a0c1cae9951a804700ec02c80371426173c38884d703c6008c04187f100a101661838036807700140914037806e00140794037829e00ec26b813d00a24e0c3d78849004a00da01dc14f0d82078c02c813d0c62078c0288653024a00ea02cc1e3029e01cc02881250c6e0162039c1e3029e014409280870255016634e803b80121eda01bc4d102950066004802a802b01443e591f7007900360958009801202dc06640098032002400a800d00a200ec05a803700b20974039934322e24494085887880e70054006803b00320164034c07b04b900ee00c826e806f01440478087001a005400c809f1de209748a290ca801b00ec01b837b00960064161806907a200245618059002a070400680b30172086c0c980d71c16074409885e080d3002456193311002299a01bc019006d016600c9363026e231c1644015800e0dfc00a8019130e01d201bc04b0591006604980e70092002405d8069011a006400284d1000235ac92a81c1013a04240fd833308c200dc20980b10bda041415b899c803301a404680bb026601f404980e70092002426b801900020704039809b0aba496402c816b040202b2039c04911ea36744c28b030d9201ca046c0c9017501a605d80c90176039c0e0800911fe0124268800100d24954199803701d21392034c0bb0002134426b8005001223fc0498049003201a40b9816f01c605dc38380c5160501a626b837f03f6024c046806881773ffc05d803b1056178205dc005019a172c0288049001204ec09493db1f62021c06e80010162026c45b855d24b249bc0ba806b09b102c602488f52926020204ec001009249640c7800a8137064403f8075800e01d2049c0b5009214bc95c8265000202d407380491612139201dc4d70b964d8c0498007000a0004035803a81270144043c0af037605ca042c19d1f2501be0428087004501ae08b800109aa03a407692ab209a4d3c14b85f5230a02c410e806f09ae00142728349111601ac1a4867105761a74148809a80df) (ReplayFast.packedGroup 5 0x1cc00280030002001c0b48097002a00f476a80171c6e111c75740058002004c001c009000a000400180510022019c0058249001a02d40fc81fb002e01240038ceb2386194424a802d038218642a481b70172003c0a182ad006205c404880f70049004600680030016060412480b503f207ec00b8049000e0adc0508087000200444c281a500822132008c007000a2c340308548801b000c028800b0492003400080670a3a07ec024800701fe0084002801101220e7c1d0800f08aa09fa008c001000e00e403680a71d4d0036001800b000e004400680908023000c15b81f9002e001c00283dd02ba0704201801b003a023c019938b01c900361e983d10139002e00f8003800602d400380190dce002c01180a700fa00d401b86cf0019002e008800700060064033800b04a2071402a80388033004403c800b8016004400381b304ba018c01585270576000403d8d9d02aa020c08e8007127a0262008c003016a000c005805100320004164802700222fba00cc0690005002e04f80038002000c13080651b3a013a001c02f0052014402d8001107a014c00180790016021419f8019008d00be000802f04c22c24032402f805200bc01490d100a20b0c12782c90002001c01d80951a5239cc49883251c62457a01dc28d058500a6133805f00fe00040e08d9d005100e603781168033106c2218038800f001c00080190d3e0024028837527da00ec0248017049200fc4c28021109a0adc0d2806b00830b342238472807f022c00484d700b900ee00c869f00a20dd49f69609001200ec130896f00ca41fc5d983a700ea010201dc009003201441ba93ed0d3e582412790d1007602548fb8325085234a402284b9009a023201dd487007500a603b80490101006600c801f802e3bc200cc0090256007c0288019014a027c12e807b0f7e2ecc0388029018d007e01f809b04ce010c00f8601026e01dc69c84c30f7e022405f40298b4600a402580a3030e0aec09b81c7000a06c4049401f84ce017c164400b801603c420d801e806301240a180f10c0200c2026c05900ae043403e4023809a008a035c06b00450176165805c81330b2c04c406d859601b2020c0410045029e16580e2814703ac011409d859602aa001c003050d024e73c802280670b2c01940918432008a047c0a30045023606a80228117044c011408980061132043c2d10045020e7db802280fb0b2c091407b8006532203bc00312f901d6165897480e30b2c0c2406fa69e008a032c003153d0186165817c801f0b2c0074059859602ba02bc2cb02e501561658e1080a7)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35219 : (runProg 6 (evenMask 217) (s35219,get4 s35219 0) p35219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h32 h38 h72 h76 h88 h90 h96 h98 h100 h102 h104 h108 h112 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R (R Z7255 u98 98) u118 118),(R u1 Z3 1)⟩,⟨(R Z911 u90 90),(R Z4792 u72 72),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1770,(R Z5465 u100 100),Z1770,Z1770⟩,⟨(R u24 Z2872 24),(R Z6622 u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z158,(R Z3988 u72 72),Z7585,Z158⟩,⟨Z1059,(R Z4918 u76 76),Z1059,Z1059⟩,⟨Z2115,(R Z5780 u100 100),Z2115,Z2115⟩,⟨(R Z3092 u44 44),Z6809,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4252,Z7722,(R u1 Z415 1)⟩,⟨(R u24 Z1198 24),(R Z5088 u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u38 Z2356 38),Z6111,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3259 127),(R Z6959 u28 28),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4624,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1447,(R Z5275 u100 100),Z1447,Z1447⟩,⟨(R u113 Z2636 113),(R Z6343 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R Z7128 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,(R Z7305 u118 118),(R u65 Z27 65)⟩,⟨Z951,(R (R Z4813 u72 72) u90 90),Z951,Z951⟩,⟨Z1834,Z5498,Z1834,Z1834⟩,⟨(R u113 Z2952 113),Z6706,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4032 u72 72),(R Z7629 u110 110),(R u1 Z206 1)⟩,⟨Z1084,(R Z4949 u76 76),Z1084,Z1084⟩,⟨Z2146,Z5951,Z2146,Z2146⟩,⟨(R Z3119 u128 128),(R Z6835 u110 110),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z472,Z4320,(R Z7747 u98 98),Z472⟩,⟨Z1277,Z5131,Z1277,Z1277⟩,⟨(R u49 Z2518 49),(R Z6162 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,(R Z6993 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z694,Z4704,Z694,Z694⟩,⟨Z1491,Z5310,Z1491,Z1491⟩,⟨Z2686,(R Z6458 u28 28),Z2686,Z2686⟩,⟨Z3593,Z7162,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,(R Z7395 u118 118),(R u1 Z44 1)⟩,⟨(R u24 Z982 24),(R Z4846 u72 72),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1934 38),(R (R Z5548 u90 90) u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2992,(R Z6738 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u38 Z263 38),(R Z4098 u76 76),(R (R (R Z7650 u28 28) u98 98) u118 118),(R u38 Z263 38)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z4976 u76 76) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2214 u44 44),Z5995,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,(R Z6859 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4366,(R (R Z7792 u110 110) u118 118),(R (R Z511 u76 76) u90 90)⟩,⟨Z1308,Z5202,Z1308,Z1308⟩,⟨(R u113 Z2538 113),(R Z6219 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,(R Z7036 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4748 u72 72) u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u32 Z1511 32),(R Z5337 u90 90),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u113 Z2739 113),(R Z6519 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,Z7193,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R Z7452 u98 98),(R u65 Z117 65)⟩,⟨(R Z1019 u88 88),(R Z4886 u72 72),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u104 Z2007 104),(R Z5614 u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3024 63),(R Z6762 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4164,(R (R Z7685 u28 28) u118 118),(R u15 Z318 15)⟩,⟨Z1174,(R Z5059 u90 90),Z1174,Z1174⟩,⟨Z2302,Z6058,Z2302,Z2302⟩,⟨(R (R Z3225 u118 118) u128 128),(R Z6891 u98 98),(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4460,(R Z7850 u110 110),(R (R Z588 u28 28) u44 44)⟩,⟨Z1376,(R Z5223 u90 90),Z1376,Z1376⟩,⟨(R (R Z2593 u98 98) u118 118),Z6283,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3465,(R Z7097 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4770 u72 72) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5416,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2826 63),(R (R Z6563 u98 98) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3697,(R (R Z7234 u28 28) u110 110),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3742,(R Z7263 u118 118),(R u1 Z8 1)⟩,⟨(R Z915 u90 90),(R Z4797 u72 72),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1789,(R Z5470 u100 100),Z1789,Z1789⟩,⟨(R u104 Z2891 104),Z6663,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z162,(R (R Z3996 u72 72) u90 90),(R Z7591 u98 98),Z162⟩,⟨Z1071,(R (R Z4923 u76 76) u90 90),Z1071,Z1071⟩,⟨Z2128,Z5823,Z2128,Z2128⟩,⟨(R (R Z3096 u28 28) u44 44),Z6817,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4262,(R Z7730 u118 118),(R u65 Z437 65)⟩,⟨(R u24 Z1205 24),Z5095,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u38 Z2366 38),Z6126,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3266 63),(R (R Z6972 u28 28) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4644,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1465,Z5290,Z1465,Z1465⟩,⟨Z2665,(R Z6410 u98 98),Z2665,Z2665⟩,⟨Z3547,(R Z7134 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,Z7345,(R u65 Z31 65)⟩,⟨Z964,(R (R Z4819 u72 72) u90 90),Z964,Z964⟩,⟨(R u38 Z1880 38),Z5507,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2958 113),Z6714,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4046 u72 72),(R (R Z7633 u28 28) u98 98),(R u65 Z221 65)⟩,⟨(R u24 Z1088 24),(R Z4953 u76 76),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2156,Z5962,Z2156,Z2156⟩,⟨(R u63 Z3139 63),(R Z6840 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z481,(R Z4332 u100 100),(R Z7758 u98 98),Z481⟩,⟨(R Z1285 u90 90),(R Z5152 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2526 113),Z6182,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,(R Z7000 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z703,(R (R Z4733 u72 72) u76 76),Z703,Z703⟩,⟨Z1495,Z5314,Z1495,Z1495⟩,⟨Z2695,(R Z6470 u28 28),Z2695,Z2695⟩,⟨Z3613,(R Z7170 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R (R Z7432 u28 28) u118 118),(R u65 Z64 65)⟩,⟨Z998,(R (R Z4861 u72 72) u100 100),Z998,Z998⟩,⟨(R u38 Z1944 38),(R Z5564 u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3003,Z6745,Z3003,Z3003⟩⟩,⟨⟨Z290,(R Z4113 u76 76),(R Z7657 u28 28),Z290⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5014 u76 76) u100 100),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u108 Z2223 108),Z6007,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3194,Z6871,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4384 u90 90) u100 100),(R Z7796 u118 118),(R u15 Z518 15)⟩,⟨(R Z1314 u28 28),(R Z5208 u90 90),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u49 Z2543 49),(R Z6227 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R Z7043 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z748 79),(R Z4752 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1515 32),Z5346,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2750 u118 118),Z6530,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3651,Z7216,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R Z7466 u118 118),(R u65 Z128 65)⟩,⟨Z1023,(R Z4891 u72 72),Z1023,Z1023⟩,⟨(R Z2029 u111 111),(R Z5669 u100 100),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3049 127),(R Z6775 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4184,(R Z7691 u98 98),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),Z5070,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2338,Z6070,Z2338,Z2338⟩,⟨(R u63 Z3232 63),Z6902,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,Z4488,Z618,Z618⟩,⟨Z1387,(R Z5232 u90 90),Z1387,Z1387⟩,⟨(R u49 Z2598 49),(R Z6302 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,Z7106,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4776 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z5424 u90 90),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u127 Z2840 127),Z6578,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3704,(R Z7238 u98 98),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7279 u110 110),(R u65 Z19 65)⟩,⟨Z935,(R Z4801 u72 72),Z935,Z935⟩,⟨(R Z1812 u100 100),Z5483,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2921 49),(R Z6690 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z4010 u72 72) u100 100),(R Z7596 u98 98),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1076,(R Z4932 u76 76),Z1076,Z1076⟩,⟨Z2134,Z5851,Z2134,Z2134⟩,⟨Z3101,(R Z6821 u28 28),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z447 65),Z4294,(R Z7735 u98 98),(R u65 Z447 65)⟩,⟨Z1241,Z5101,Z1241,Z1241⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6135,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z6980 u28 28) u118 118),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z682,Z4664,Z682,Z682⟩,⟨(R Z1471 u31 31),Z5295,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2670,(R Z6434 u110 110),Z2670,Z2670⟩,⟨Z3561,(R Z7141 u110 110),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R Z7353 u98 98),(R u1 Z36 1)⟩,⟨Z969,(R (R Z4824 u72 72) u90 90),Z969,Z969⟩,⟨(R Z1920 u102 102),(R Z5518 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2977,Z6722,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z232 65),(R Z4058 u76 76),(R Z7640 u28 28),(R u65 Z232 65)⟩,⟨(R u24 Z1092 24),(R Z4959 u76 76),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u108 Z2165 108),Z5978,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3153 127),(R (R Z6846 u98 98) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z485,Z4344,(R (R Z7766 u98 98) u118 118),Z485⟩,⟨Z1294,Z5177,Z1294,Z1294⟩,⟨(R u113 Z2530 113),(R Z6194 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,(R Z7012 u110 110),Z3394,Z3394⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R (R Z4737 u72 72) u76 76) u90 90),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1500,Z5320,Z1500,Z1500⟩,⟨(R Z2699 u100 100),(R (R Z6486 u28 28) u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3617,Z7177,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3864,Z7441,(R Z87 u98 98)⟩,⟨Z1005,(R (R Z4866 u72 72) u100 100),Z1005,Z1005⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5571 u90 90),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z3013 u90 90),Z6749,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4120 u76 76),(R (R Z7663 u28 28) u110 110),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1135 24),(R Z5039 u76 76),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z6022 u118 118),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3198,(R (R Z6879 u110 110) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z551 79),(R Z4412 u90 90),(R Z7814 u110 110),(R u79 Z551 79)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5214,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u49 Z2547 49),Z6251,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3454,Z7050,Z3454,Z3454⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R Z4758 u72 72) u100 100),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1534,(R Z5375 u100 100),Z1534,Z1534⟩,⟨(R u38 Z2773 38),(R Z6539 u98 98),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3672,Z7224,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3974 u72 72) u76 76),(R (R Z7568 u28 28) u98 98),Z141⟩,⟨Z1045,(R Z4897 u72 72),Z1045,Z1045⟩,⟨Z2084,Z5706,Z2084,Z2084⟩,⟨(R u127 Z3057 127),Z6782,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4200 u90 90),(R Z7696 u98 98),(R u24 Z356 24)⟩,⟨(R u24 Z1186 24),Z5076,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6090,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3238 63),Z6908,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4560 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1392,Z5252,Z1392,Z1392⟩,⟨(R u113 Z2621 113),Z6315,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,(R (R Z7114 u28 28) u110 110),Z3498,Z3498⟩⟩,⟨⟨Z885,(R Z4781 u72 72),Z885,Z885⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5429 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2849 127),Z6591,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3713,Z7245,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R Z7290 u118 118),(R u65 Z23 65)⟩,⟨Z941,(R Z4807 u72 72),Z941,Z941⟩,⟨Z1817,Z5491,Z1817,Z1817⟩,⟨(R u113 Z2940 113),(R Z6698 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z4022 u72 72),Z7604,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1080 24),(R Z4937 u76 76),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2142,Z5872,Z2142,Z2142⟩,⟨(R u108 Z3111 108),(R (R Z6827 u28 28) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z455,Z4312,(R Z7742 u98 98),Z455⟩,⟨Z1259,(R Z5112 u90 90),Z1259,Z1259⟩,⟨(R u49 Z2510 49),(R Z6154 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R Z6988 u110 110),Z3320,Z3320⟩⟩,⟨⟨Z690,Z4684,Z690,Z690⟩,⟨Z1480,Z5300,Z1480,Z1480⟩,⟨Z2678,Z6446,Z2678,Z2678⟩,⟨Z3578,(R Z7148 u110 110),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7361 u98 98),(R u1 Z40 1)⟩,⟨Z974,(R Z4835 u72 72),Z974,Z974⟩,⟨(R u38 Z1930 38),(R Z5529 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2986,(R Z6729 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4068 u76 76) u90 90),(R (R Z7644 u28 28) u98 98),(R u65 Z239 65)⟩,⟨Z1108,(R Z4964 u76 76),Z1108,Z1108⟩,⟨(R (R Z2187 u98 98) u110 110),Z5987,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u127 Z3164 127),(R Z6852 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4358,(R Z7774 u118 118),(R Z507 u76 76)⟩,⟨Z1298,(R Z5194 u90 90),Z1298,Z1298⟩,⟨(R u113 Z2534 113),Z6202,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3415,(R Z7031 u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4743 u72 72) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 Z1504 32),Z5326,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2707 49),(R Z6495 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,(R Z7186 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R Z7445 u98 98),(R u1 Z92 1)⟩,⟨Z1012,(R Z4881 u72 72),Z1012,Z1012⟩,⟨(R Z2001 u40 40),(R Z5584 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3017 u90 90),(R Z6754 u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z305 15),Z4131,(R (R Z7676 u28 28) u118 118),(R u15 Z305 15)⟩,⟨(R Z1155 u31 31),(R Z5054 u76 76),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6034,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3202,(R Z6883 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R Z562 u76 76),(R Z4432 u100 100),(R Z7839 u110 110),(R Z562 u76 76)⟩,⟨Z1369,Z5219,Z1369,Z1369⟩,⟨(R u49 Z2551 49),Z6263,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z7070 u28 28),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z763 15),(R Z4766 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5400,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u63 Z2811 63),(R (R Z6555 u98 98) u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3683,(R (R Z7228 u28 28) u98 98),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z150,(R Z3982 u72 72),(R Z7577 u28 28),Z150⟩,⟨Z1052,(R Z4904 u76 76),Z1052,Z1052⟩,⟨Z2107,(R Z5769 u100 100),Z2107,Z2107⟩,⟨Z3068,Z6790,Z3068,Z3068⟩⟩,⟨⟨(R u24 Z370 24),Z4224,Z7704,(R u24 Z370 24)⟩,⟨(R u24 Z1192 24),Z5082,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2347 u111 111),Z6102,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3253 127),(R Z6930 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4572 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5270 u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2632 113),(R Z6334 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,(R Z7124 u110 110),Z3506,Z3506⟩⟩,⟨⟨Z902,(R (R Z4785 u72 72) u90 90),Z902,Z902⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5444 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2859,Z6607,Z2859,Z2859⟩,⟨Z3722,(R Z7249 u98 98),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R Z7256 u98 98),(R u1 Z4 1)⟩,⟨(R Z912 u90 90),(R Z4793 u72 72),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1786,(R Z5466 u100 100),Z1786,Z1786⟩,⟨(R u24 Z2874 24),(R Z6623 u118 118),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z159,(R Z3990 u72 72),(R Z7586 u118 118),Z159⟩,⟨Z1063,(R Z4919 u76 76),Z1063,Z1063⟩,⟨Z2121,(R Z5786 u100 100),Z2121,Z2121⟩,⟨(R Z3093 u28 28),(R Z6814 u110 110),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u1 Z424 1),Z4254,(R Z7727 u110 110),(R u1 Z424 1)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5090,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u38 Z2357 38),Z6118,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3261 127),Z6968,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4628,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1452,(R Z5276 u100 100),Z1452,Z1452⟩,⟨Z2647,Z6346,Z2647,Z2647⟩,⟨Z3525,(R Z7129 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,Z7321,(R u65 Z28 65)⟩,⟨Z952,(R (R Z4814 u72 72) u90 90),Z952,Z952⟩,⟨Z1871,Z5501,Z1871,Z1871⟩,⟨(R u113 Z2953 113),(R Z6710 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4038 u72 72),(R Z7630 u118 118),(R u1 Z207 1)⟩,⟨Z1085,(R Z4950 u76 76),Z1085,Z1085⟩,⟨Z2153,Z5954,Z2153,Z2153⟩,⟨Z3124,Z6836,Z3124,Z3124⟩⟩,⟨⟨Z473,Z4322,(R (R Z7755 u98 98) u110 110),Z473⟩,⟨Z1280,Z5135,Z1280,Z1280⟩,⟨(R u49 Z2519 49),(R Z6163 u118 118),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3352,(R (R Z6997 u98 98) u110 110),Z3352,Z3352⟩⟩,⟨⟨Z695,Z4708,Z695,Z695⟩,⟨Z1492,Z5311,Z1492,Z1492⟩,⟨Z2688,(R Z6459 u28 28),Z2688,Z2688⟩,⟨Z3595,(R Z7167 u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7396,(R u1 Z45 1)⟩,⟨(R u24 Z983 24),(R Z4847 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1941 38),(R (R Z5549 u90 90) u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2994,Z6739,Z2994,Z2994⟩⟩,⟨⟨(R u38 Z267 38),(R Z4100 u76 76),(R (R Z7651 u28 28) u98 98),(R u38 Z267 38)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z4977 u76 76) u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 Z2217 108),Z5998,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3182,Z6860,Z3182,Z3182⟩⟩,⟨⟨Z512,Z4368,(R Z7793 u110 110),Z512⟩,⟨(R Z1309 u28 28),Z5205,(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨(R u113 Z2540 113),Z6222,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3433,Z7040,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4749 u72 72) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u32 Z1512 32),(R Z5338 u90 90),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2743 113),Z6522,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,Z7199,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R Z7457 u110 110),(R u65 Z118 65)⟩,⟨Z1020,(R Z4887 u72 72),Z1020,Z1020⟩,⟨(R u104 Z2009 104),Z5635,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3025 63),Z6763,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4168,(R (R Z7687 u28 28) u118 118),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),Z5061,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2316,(R Z6062 u98 98),Z2316,Z2316⟩,⟨(R (R Z3226 u110 110) u128 128),(R Z6897 u110 110),(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4468,(R (R Z7851 u110 110) u118 118),(R (R Z589 u28 28) u44 44)⟩,⟨Z1377,(R (R Z5225 u90 90) u100 100),Z1377,Z1377⟩,⟨Z2594,(R Z6286 u118 118),Z2594,Z2594⟩,⟨Z3467,Z7098,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4771 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5419 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2829,(R Z6566 u98 98),Z2829,Z2829⟩,⟨Z3699,(R Z7235 u28 28),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3747,Z7264,(R u1 Z9 1)⟩,⟨Z917,(R Z4798 u72 72),Z917,Z917⟩,⟨Z1791,(R Z5471 u100 100),Z1791,Z1791⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R Z6666 u118 118),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z164,(R Z4000 u72 72),(R (R Z7593 u98 98) u110 110),Z164⟩,⟨Z1072,(R Z4929 u76 76),Z1072,Z1072⟩,⟨Z2130,Z5836,Z2130,Z2130⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6818 u28 28),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4266,Z7731,(R u65 Z440 65)⟩,⟨Z1235,Z5096,Z1235,Z1235⟩,⟨Z2367,(R Z6130 u98 98),Z2367,Z2367⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6973 u28 28),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z669,Z4648,Z669,Z669⟩,⟨(R Z1468 u31 31),Z5291,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2666,(R Z6411 u98 98),Z2666,Z2666⟩,⟨Z3553,(R (R Z7135 u98 98) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,(R Z7349 u110 110),(R u65 Z32 65)⟩,⟨Z965,(R (R Z4820 u72 72) u90 90),Z965,Z965⟩,⟨Z1897,Z5508,Z1897,Z1897⟩,⟨Z2961,(R Z6719 u28 28),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z225 65),(R Z4048 u72 72),(R Z7634 u28 28),(R u65 Z225 65)⟩,⟨(R u24 Z1089 24),(R Z4954 u76 76),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2157 u44 44),Z5967,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3140 63),(R Z6842 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z482,Z4338,(R (R Z7763 u98 98) u110 110),Z482⟩,⟨(R Z1286 u90 90),(R Z5154 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2527 113),(R Z6186 u28 28),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,(R Z7005 u110 110),Z3372,Z3372⟩⟩,⟨⟨Z705,(R (R Z4734 u72 72) u76 76),Z705,Z705⟩,⟨Z1496,Z5315,Z1496,Z1496⟩,⟨(R Z2696 u100 100),(R (R Z6478 u28 28) u110 110),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3614,Z7171,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R Z7434 u98 98),(R u65 Z66 65)⟩,⟨Z999,(R (R Z4862 u72 72) u100 100),Z999,Z999⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5566 u90 90),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z3005,(R Z6746 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R Z294 u72 72),(R Z4114 u76 76),(R (R Z7658 u28 28) u118 118),(R Z294 u72 72)⟩,⟨Z1129,(R (R Z5018 u76 76) u100 100),Z1129,Z1129⟩,⟨(R u108 Z2224 108),(R Z6014 u110 110),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3195,(R Z6872 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),(R Z4392 u90 90),(R Z7804 u110 110),(R u15 Z519 15)⟩,⟨Z1341,Z5209,Z1341,Z1341⟩,⟨(R u49 Z2544 49),Z6230,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3439,Z7044,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z749 79),(R Z4753 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1516 32),Z5349,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u38 Z2756 38),(R Z6534 u98 98),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3661,(R Z7217 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R (R Z7484 u110 110) u118 118),(R u65 Z129 65)⟩,⟨Z1037,(R Z4892 u72 72),Z1037,Z1037⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5682,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u127 Z3050 127),Z6776,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4188,(R (R Z7693 u98 98) u110 110),(R u79 Z344 79)⟩,⟨Z1181,Z5071,Z1181,Z1181⟩,⟨Z2339,Z6078,Z2339,Z2339⟩,⟨(R u63 Z3233 63),(R Z6905 u28 28),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4496,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1388,(R Z5233 u90 90),Z1388,Z1388⟩,⟨(R u49 Z2607 49),Z6306,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3493,(R Z7107 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4777 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1659,(R Z5425 u90 90),Z1659,Z1659⟩,⟨(R u127 Z2841 127),Z6579,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3706,Z7239,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,Z7282,(R u65 Z20 65)⟩,⟨Z938,(R (R Z4803 u72 72) u100 100),Z938,Z938⟩,⟨(R Z1813 u100 100),Z5486,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2927 49),(R Z6691 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4012 u72 72) u100 100),(R Z7601 u110 110),(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1077 24),(R Z4934 u76 76),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2135,Z5856,Z2135,Z2135⟩,⟨(R u108 Z3105 108),(R Z6823 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4296,(R (R Z7737 u98 98) u110 110),(R u65 Z449 65)⟩,⟨Z1248,(R Z5103 u90 90),Z1248,Z1248⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6138,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z6981 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z683,Z4668,Z683,Z683⟩,⟨(R Z1473 u31 31),Z5296,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2671,(R Z6435 u110 110),Z2671,Z2671⟩,⟨Z3566,Z7142,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R (R Z7358 u98 98) u110 110),(R u1 Z37 1)⟩,⟨Z970,(R (R Z4825 u72 72) u90 90),Z970,Z970⟩,⟨(R Z1922 u102 102),(R Z5519 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2978,Z6723,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z233 65),(R Z4060 u76 76),(R (R Z7641 u28 28) u118 118),(R u65 Z233 65)⟩,⟨Z1094,(R Z4960 u76 76),Z1094,Z1094⟩,⟨(R u108 Z2166 108),(R Z5982 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3154 127),(R Z6847 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z492,Z4346,(R Z7767 u98 98),Z492⟩,⟨Z1295,Z5190,Z1295,Z1295⟩,⟨(R u113 Z2531 113),(R Z6195 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R Z7014 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z4738 u72 72) u76 76),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u32 Z1501 32),Z5321,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2700,(R (R Z6487 u28 28) u118 118),Z2700,Z2700⟩,⟨Z3618,(R Z7178 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R Z7442 u118 118),Z88⟩,⟨Z1006,(R (R Z4867 u72 72) u100 100),Z1006,Z1006⟩,⟨Z1977,(R Z5574 u90 90),Z1977,Z1977⟩,⟨(R Z3014 u90 90),Z6751,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z298 u102 102),Z4126,(R (R Z7665 u28 28) u118 118),(R Z298 u102 102)⟩,⟨Z1141,(R Z5040 u76 76),Z1141,Z1141⟩,⟨(R u108 Z2271 108),(R Z6023 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3199,(R Z6880 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z555 79),(R Z4414 u90 90),(R Z7817 u118 118),(R u79 Z555 79)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5215,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u49 Z2548 49),(R Z6254 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,(R Z7051 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z759 15),(R Z4760 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1535,(R Z5379 u100 100),Z1535,Z1535⟩,⟨Z2775,(R Z6546 u98 98),Z2775,Z2775⟩,⟨Z3675,(R Z7225 u118 118),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z146,(R (R Z3976 u72 72) u76 76),(R Z7569 u28 28),Z146⟩,⟨Z1046,(R Z4901 u72 72),Z1046,Z1046⟩,⟨Z2090,(R Z5761 u100 100),Z2090,Z2090⟩,⟨(R u127 Z3061 127),(R Z6783 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u24 Z359 24),Z4204,(R Z7701 u110 110),(R u24 Z359 24)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5078 u100 100),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6094 u118 118),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 Z3241 63),(R Z6913 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4562 u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1393,Z5253,Z1393,Z1393⟩,⟨(R u113 Z2622 113),Z6319,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,(R (R Z7116 u28 28) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z887,(R Z4782 u72 72),Z887,Z887⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5430 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2850 127),(R Z6594 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3715,(R Z7246 u118 118),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,Z7291,(R u65 Z24 65)⟩,⟨Z948,(R Z4810 u72 72),Z948,Z948⟩,⟨Z1821,Z5492,Z1821,Z1821⟩,⟨(R u113 Z2943 113),(R Z6699 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z194,(R Z4024 u72 72),(R Z7610 u118 118),Z194⟩,⟨Z1081,(R (R Z4938 u76 76) u90 90),Z1081,Z1081⟩,⟨Z2143,Z5879,Z2143,Z2143⟩,⟨Z3112,(R Z6828 u28 28),Z3112,Z3112⟩⟩,⟨⟨Z459,(R Z4314 u90 90),(R (R Z7744 u98 98) u110 110),Z459⟩,⟨Z1260,(R Z5113 u90 90),Z1260,Z1260⟩,⟨(R u49 Z2511 49),(R Z6155 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,Z6989,Z3324,Z3324⟩⟩,⟨⟨Z691,Z4688,Z691,Z691⟩,⟨Z1481,Z5301,Z1481,Z1481⟩,⟨Z2680,(R Z6450 u28 28),Z2680,Z2680⟩,⟨Z3579,(R Z7150 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,Z7367,(R u1 Z41 1)⟩,⟨(R u24 Z976 24),(R Z4837 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z1931 38),(R Z5530 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2989,Z6731,Z2989,Z2989⟩⟩,⟨⟨Z247,(R (R Z4084 u76 76) u100 100),(R (R Z7646 u28 28) u98 98),Z247⟩,⟨Z1110,(R Z4965 u76 76),Z1110,Z1110⟩,⟨Z2189,(R Z5990 u98 98),Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z6853,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4360,(R Z7783 u110 110),(R (R Z508 u76 76) u90 90)⟩,⟨Z1305,(R Z5198 u100 100),Z1305,Z1305⟩,⟨(R u113 Z2535 113),Z6210,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R (R Z7032 u110 110) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4744 u72 72) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1506,(R Z5328 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2719 49),Z6502,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R Z7190 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R (R Z7449 u98 98) u110 110),(R u1 Z104 1)⟩,⟨Z1016,(R Z4882 u72 72),Z1016,Z1016⟩,⟨(R Z2002 u40 40),(R Z5585 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3018,Z6755,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),Z4132,(R Z7677 u28 28),(R u15 Z308 15)⟩,⟨Z1167,(R Z5055 u76 76),Z1167,Z1167⟩,⟨Z2295,Z6042,Z2295,Z2295⟩,⟨Z3203,Z6884,Z3203,Z3203⟩⟩,⟨⟨Z567,Z4440,Z7841,Z567⟩,⟨Z1370,Z5220,Z1370,Z1370⟩,⟨(R u113 Z2569 113),Z6271,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3462,(R Z7072 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4767 u72 72),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5401,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u63 Z2814 63),(R Z6558 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3684,(R Z7229 u28 28),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z152,(R Z3984 u72 72),(R Z7578 u98 98),Z152⟩,⟨Z1053,(R Z4905 u76 76),Z1053,Z1053⟩,⟨Z2108,(R Z5771 u100 100),Z2108,Z2108⟩,⟨Z3071,(R Z6791 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z375 u40 40),Z4228,(R Z7708 u110 110),(R Z375 u40 40)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5085,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u38 Z2353 38),Z6103,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3254 127),(R Z6934 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4580 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5271 u100 100),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2633 113),Z6338,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,Z7125,Z3517,Z3517⟩⟩,⟨⟨Z903,(R Z4786 u72 72),Z903,Z903⟩,⟨(R u38 Z1723 38),Z5449,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2860,(R Z6614 u110 110),Z2860,Z2860⟩,⟨Z3724,(R Z7251 u98 98),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R Z7261 u110 110),(R u1 Z5 1)⟩,⟨Z913,(R Z4794 u72 72),Z913,Z913⟩,⟨Z1787,(R Z5467 u100 100),Z1787,Z1787⟩,⟨(R u24 Z2877 24),Z6626,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z160,(R Z3992 u72 72),Z7587,Z160⟩,⟨Z1064,(R Z4921 u76 76),Z1064,Z1064⟩,⟨Z2122,(R Z5787 u100 100),Z2122,Z2122⟩,⟨(R (R Z3094 u28 28) u44 44),Z6815,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4256,(R (R Z7728 u110 110) u118 118),(R u1 Z426 1)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5092 u100 100),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2358,Z6119,Z2358,Z2358⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z6969 u118 118),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u79 Z658 79),Z4632,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1455,Z5285,Z1455,Z1455⟩,⟨Z2661,(R Z6402 u28 28),Z2661,Z2661⟩,⟨Z3536,(R Z7131 u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R Z7332 u28 28),(R u65 Z29 65)⟩,⟨Z960,(R (R (R Z4816 u72 72) u90 90) u100 100),Z960,Z960⟩,⟨(R u38 Z1873 38),Z5502,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2955 113),(R Z6711 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4040 u72 72),Z7631,(R u1 Z211 1)⟩,⟨Z1086,(R Z4951 u76 76),Z1086,Z1086⟩,⟨Z2154,Z5958,Z2154,Z2154⟩,⟨(R u63 Z3127 63),(R Z6837 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z475,Z4324,(R Z7756 u98 98),Z475⟩,⟨(R Z1282 u90 90),Z5137,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2524 49),Z6166,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R Z6998 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z697,Z4728,Z697,Z697⟩,⟨Z1493,Z5312,Z1493,Z1493⟩,⟨Z2691,(R Z6462 u28 28),Z2691,Z2691⟩,⟨Z3596,(R (R Z7168 u110 110) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,Z7412,(R u65 Z62 65)⟩,⟨Z986,(R Z4848 u72 72),Z986,Z986⟩,⟨(R u38 Z1942 38),(R (R Z5550 u90 90) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2997,Z6742,Z2997,Z2997⟩⟩,⟨⟨Z268,(R Z4104 u76 76),(R Z7654 u28 28),Z268⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4989 u76 76),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 Z2218 108),Z5999,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3183,(R Z6861 u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z513 15),(R Z4374 u90 90),(R Z7794 u118 118),(R u15 Z513 15)⟩,⟨(R Z1310 u28 28),Z5206,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2541,Z6223,Z2541,Z2541⟩,⟨Z3434,(R Z7041 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4750 u72 72) u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1513 32),(R Z5339 u90 90),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2744 113),(R Z6526 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,(R Z7200 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,Z7458,(R u65 Z126 65)⟩,⟨(R Z1021 u88 88),(R Z4888 u72 72),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u104 Z2010 104),Z5651,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3037 63),(R Z6767 u28 28),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4172,(R Z7688 u98 98),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R Z5063 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2318,(R Z6063 u98 98),Z2318,Z2318⟩,⟨(R (R (R Z3227 u110 110) u118 118) u128 128),Z6898,(R (R (R Z3227 u110 110) u118 118) u128 128),(R (R (R Z3227 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4476 u100 100),(R Z7852 u118 118),(R (R Z590 u28 28) u44 44)⟩,⟨Z1381,(R Z5228 u90 90),Z1381,Z1381⟩,⟨(R u49 Z2595 49),(R Z6287 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3488,Z7104,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4772 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5421 u90 90) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2834 127),(R Z6567 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3701,(R (R Z7236 u28 28) u118 118),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3749,(R Z7268 u110 110),(R u1 Z12 1)⟩,⟨Z922,(R (R Z4799 u72 72) u90 90),Z922,Z922⟩,⟨Z1809,(R Z5472 u100 100),Z1809,Z1809⟩,⟨Z2912,(R Z6667 u118 118),Z2912,Z2912⟩⟩,⟨⟨Z165,(R Z4002 u72 72),(R Z7594 u98 98),Z165⟩,⟨Z1074,(R Z4930 u76 76),Z1074,Z1074⟩,⟨Z2131,Z5840,Z2131,Z2131⟩,⟨Z3099,(R (R Z6819 u28 28) u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z441 65),Z4282,(R Z7732 u118 118),(R u65 Z441 65)⟩,⟨Z1236,Z5099,Z1236,Z1236⟩,⟨(R u38 Z2368 38),(R Z6131 u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3269 63),(R (R Z6978 u28 28) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,Z4652,Z671,Z671⟩,⟨(R Z1469 u31 31),Z5292,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2667,Z6414,Z2667,Z2667⟩,⟨Z3555,(R Z7136 u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R Z7351 u118 118),(R u65 Z34 65)⟩,⟨Z966,(R (R Z4821 u72 72) u90 90),Z966,Z966⟩,⟨(R Z1918 u102 102),(R (R Z5511 u90 90) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2965,Z6720,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z226 65),(R Z4052 u76 76),(R Z7635 u28 28),(R u65 Z226 65)⟩,⟨(R u24 Z1090 24),(R (R Z4956 u76 76) u100 100),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2160 u44 44),Z5970,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u127 Z3151 127),(R (R Z6844 u98 98) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z483,Z4340,(R (R (R Z7764 u98 98) u110 110) u118 118),Z483⟩,⟨Z1287,(R Z5155 u100 100),Z1287,Z1287⟩,⟨(R u113 Z2528 113),(R Z6187 u28 28),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,Z7006,Z3375,Z3375⟩⟩,⟨⟨Z714,(R (R Z4735 u72 72) u76 76),Z714,Z714⟩,⟨Z1497,(R Z5317 u100 100),Z1497,Z1497⟩,⟨(R Z2697 u100 100),(R Z6482 u28 28),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3615,(R Z7172 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,Z7436,(R u65 Z67 65)⟩,⟨Z1000,(R (R Z4863 u72 72) u100 100),Z1000,Z1000⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5569 u90 90),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z3008,Z6747,Z3008,Z3008⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4115 u76 76),(R Z7659 u28 28),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1130 24),(R (R Z5019 u76 76) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2225 108),(R Z6015 u110 110),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3196,Z6873,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),(R Z4396 u90 90),(R Z7806 u118 118),(R u15 Z531 15)⟩,⟨Z1355,Z5210,Z1355,Z1355⟩,⟨(R u49 Z2545 49),Z6235,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3451,Z7047,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4754 u72 72) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1519,Z5351,Z1519,Z1519⟩,⟨(R u38 Z2761 38),(R Z6535 u98 98),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3665,Z7218,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R Z7486 u118 118),(R u65 Z130 65)⟩,⟨Z1038,(R Z4893 u72 72),Z1038,Z1038⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104),Z5690,(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104)⟩,⟨(R u127 Z3051 127),(R Z6777 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4194,(R Z7694 u98 98),(R u79 Z346 79)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5072,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2340,(R Z6086 u110 110),Z2340,Z2340⟩,⟨(R u63 Z3235 63),Z6906,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4504,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1389,(R Z5234 u90 90),Z1389,Z1389⟩,⟨(R u49 Z2609 49),(R Z6310 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3495,(R (R Z7108 u28 28) u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4778 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5426 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2846 127),(R Z6586 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3710,Z7240,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R (R Z7288 u110 110) u118 118),(R u65 Z21 65)⟩,⟨Z939,(R Z4805 u72 72),Z939,Z939⟩,⟨(R Z1814 u100 100),Z5487,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2930 49),(R (R Z6694 u110 110) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4018 u72 72),Z7602,(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1078 24),(R Z4935 u76 76),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2136,Z5861,Z2136,Z2136⟩,⟨Z3106,(R (R Z6825 u28 28) u110 110),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z450 65),Z4302,(R (R Z7739 u98 98) u118 118),(R u65 Z450 65)⟩,⟨Z1254,(R (R Z5105 u90 90) u100 100),Z1254,Z1254⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6146,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R Z6982 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z688,Z4672,Z688,Z688⟩,⟨Z1478,Z5297,Z1478,Z1478⟩,⟨Z2672,Z6438,Z2672,Z2672⟩,⟨Z3572,(R Z7143 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R Z7359 u98 98),(R u1 Z38 1)⟩,⟨(R u24 Z971 24),(R (R Z4828 u72 72) u100 100),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1923,(R (R Z5522 u90 90) u100 100),Z1923,Z1923⟩,⟨Z2981,(R Z6727 u110 110),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z237 65),(R Z4062 u76 76),(R Z7642 u28 28),(R u65 Z237 65)⟩,⟨Z1095,(R Z4961 u76 76),Z1095,Z1095⟩,⟨Z2172,(R Z5983 u28 28),Z2172,Z2172⟩,⟨(R u127 Z3162 127),Z6848,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z503,Z4348,(R (R Z7768 u98 98) u118 118),Z503⟩,⟨Z1296,Z5191,Z1296,Z1296⟩,⟨(R u113 Z2532 113),Z6198,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,Z7015,Z3397,Z3397⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z4739 u72 72) u76 76),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u32 Z1502 32),Z5324,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2701 49),(R Z6490 u28 28),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3619,(R Z7184 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,Z7443,(R u1 Z89 1)⟩,⟨Z1010,(R Z4876 u72 72),Z1010,Z1010⟩,⟨(R Z1998 u40 40),(R Z5575 u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z3015 u90 90),(R Z6752 u28 28),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4129,(R Z7666 u28 28),(R (R Z299 u72 72) u102 102)⟩,⟨Z1142,(R Z5045 u76 76),Z1142,Z1142⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6026,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3200,(R Z6881 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z556 79),(R Z4416 u90 90),(R Z7837 u110 110),(R u79 Z556 79)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5216,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u49 Z2549 49),(R Z6255 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7052,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),(R Z4761 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1536,(R Z5381 u100 100),Z1536,Z1536⟩,⟨Z2806,(R Z6547 u98 98),Z2806,Z2806⟩,⟨Z3680,Z7226,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z147,(R Z3978 u72 72),(R (R Z7574 u28 28) u110 110),Z147⟩,⟨Z1048,(R Z4902 u72 72),Z1048,Z1048⟩,⟨Z2104,(R Z5765 u100 100),Z2104,Z2104⟩,⟨(R u127 Z3062 127),Z6784,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z364,Z4208,Z7702,Z364⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5080,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6095 u118 118),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u63 Z3242 63),Z6914,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4564 u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1429,Z5255,Z1429,Z1429⟩,⟨(R u113 Z2623 113),Z6326,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3501,(R Z7117 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z888,(R Z4783 u72 72),Z888,Z888⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5436,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2852 127),(R Z6595 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3716,Z7247,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z7292 u118 118),(R u65 Z25 65)⟩,⟨Z949,(R Z4811 u72 72),Z949,Z949⟩,⟨Z1822,Z5493,Z1822,Z1822⟩,⟨(R u113 Z2946 113),(R Z6702 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4026 u72 72),(R Z7621 u118 118),(R u1 Z200 1)⟩,⟨Z1082,(R (R Z4942 u76 76) u100 100),Z1082,Z1082⟩,⟨Z2144,Z5883,Z2144,Z2144⟩,⟨(R u108 Z3113 108),(R Z6829 u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z465,(R Z4315 u90 90),(R Z7745 u98 98),Z465⟩,⟨Z1273,(R Z5114 u90 90),Z1273,Z1273⟩,⟨(R u49 Z2514 49),Z6158,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R Z6990 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z692,Z4692,Z692,Z692⟩,⟨Z1482,Z5302,Z1482,Z1482⟩,⟨Z2682,(R (R Z6454 u28 28) u98 98),Z2682,Z2682⟩,⟨Z3589,Z7151,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R Z7384 u110 110),(R u1 Z42 1)⟩,⟨(R u24 Z977 24),(R (R Z4839 u72 72) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1932 38),(R Z5531 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2990,Z6735,Z2990,Z2990⟩⟩,⟨⟨(R u38 Z256 38),(R Z4092 u76 76),(R (R (R Z7648 u28 28) u98 98) u110 110),(R u38 Z256 38)⟩,⟨Z1119,(R (R (R Z4969 u76 76) u90 90) u100 100),Z1119,Z1119⟩,⟨(R Z2210 u44 44),(R Z5991 u98 98),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3166 127),(R Z6854 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4362,(R Z7785 u118 118),(R (R Z509 u76 76) u90 90)⟩,⟨Z1306,Z5200,Z1306,Z1306⟩,⟨(R u113 Z2536 113),Z6211,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R Z7033 u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4745 u72 72) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1507,(R (R Z5330 u90 90) u100 100),Z1507,Z1507⟩,⟨Z2724,Z6510,Z2724,Z2724⟩,⟨Z3637,Z7191,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R Z7450 u98 98),(R u65 Z115 65)⟩,⟨(R Z1017 u88 88),(R Z4883 u72 72),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u104 Z2004 104),(R Z5586 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3019 63),(R Z6760 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4140,(R (R (R Z7683 u28 28) u110 110) u118 118),(R u15 Z309 15)⟩,⟨Z1168,(R Z5056 u76 76),Z1168,Z1168⟩,⟨Z2300,Z6050,Z2300,Z2300⟩,⟨Z3210,Z6888,Z3210,Z3210⟩⟩,⟨⟨Z576,Z4444,(R Z7842 u118 118),Z576⟩,⟨Z1371,Z5221,Z1371,Z1371⟩,⟨(R u113 Z2571 113),(R Z6278 u110 110),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3463,(R Z7095 u28 28),Z3463,Z3463⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4768 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5405,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u63 Z2815 63),(R Z6559 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3686,(R Z7230 u28 28),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z154,(R Z3986 u72 72),Z7582,Z154⟩,⟨Z1057,(R Z4906 u76 76),Z1057,Z1057⟩,⟨Z2109,(R Z5773 u100 100),Z2109,Z2109⟩,⟨Z3073,(R Z6806 u28 28),Z3073,Z3073⟩⟩,⟨⟨Z406,Z4232,(R Z7710 u118 118),Z406⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5086,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2354,Z6107,Z2354,Z2354⟩,⟨(R u127 Z3256 127),Z6935,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4584 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5272 u100 100),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2634 113),Z6339,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,(R Z7126 u118 118),Z3519,Z3519⟩⟩,⟨⟨Z906,(R (R Z4789 u72 72) u100 100),Z906,Z906⟩,⟨Z1736,Z5451,Z1736,Z1736⟩,⟨(R u24 Z2863 24),(R Z6615 u110 110),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3733,(R (R Z7253 u98 98) u110 110),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,Z7262,(R u1 Z6 1)⟩,⟨(R Z914 u90 90),(R Z4796 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1788,(R Z5468 u100 100),Z1788,Z1788⟩,⟨(R Z2880 u40 40),(R Z6659 u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z161,(R (R Z3994 u72 72) u90 90),(R Z7588 u98 98),Z161⟩,⟨Z1070,(R Z4922 u76 76),Z1070,Z1070⟩,⟨Z2125,(R Z5788 u100 100),Z2125,Z2125⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6816 u118 118),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4258 u90 90),(R Z7729 u110 110),(R u65 Z434 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5094,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u38 Z2365 38),(R Z6122 u28 28),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3265 63),(R Z6971 u28 28),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4640,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1464,Z5286,Z1464,Z1464⟩,⟨Z2664,Z6406,Z2664,Z2664⟩,⟨Z3546,(R (R Z7133 u98 98) u110 110),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,(R Z7340 u28 28),(R u65 Z30 65)⟩,⟨Z961,(R (R Z4818 u72 72) u90 90),Z961,Z961⟩,⟨(R u38 Z1879 38),Z5506,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2956 113),Z6713,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4044 u72 72),(R Z7632 u118 118),(R u1 Z213 1)⟩,⟨(R u24 Z1087 24),(R (R Z4952 u76 76) u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2155,Z5959,Z2155,Z2155⟩,⟨(R u63 Z3128 63),Z6838,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z478,(R Z4330 u100 100),(R (R Z7757 u98 98) u118 118),Z478⟩,⟨(R Z1283 u90 90),(R Z5150 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2525 113),Z6174,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R (R Z6999 u98 98) u118 118),Z3357,Z3357⟩⟩,⟨⟨Z702,Z4732,Z702,Z702⟩,⟨Z1494,(R Z5313 u90 90),Z1494,Z1494⟩,⟨(R Z2694 u100 100),(R Z6463 u28 28),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3602,(R Z7169 u110 110),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R Z7423 u28 28),(R u65 Z63 65)⟩,⟨(R u24 Z989 24),(R (R Z4860 u72 72) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z1943 38),(R Z5563 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3002,(R Z6744 u110 110),Z3002,Z3002⟩⟩,⟨⟨Z281,(R Z4112 u76 76),(R (R Z7656 u28 28) u110 110),Z281⟩,⟨(R Z1127 u118 118),(R Z5000 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2219 108),Z6006,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3188,(R Z6870 u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4381 u90 90) u100 100),Z7795,(R u15 Z517 15)⟩,⟨(R Z1311 u28 28),Z5207,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u49 Z2542 49),(R Z6226 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3436,Z7042,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z747 79),(R Z4751 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1514 32),(R Z5342 u100 100),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2745 113),(R Z6527 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3649,(R Z7215 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R Z7459 u118 118),(R u65 Z127 65)⟩,⟨(R Z1022 u88 88),(R Z4889 u72 72),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u104 Z2013 104),(R Z5665 u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3045 127),(R Z6769 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4180,(R Z7689 u98 98),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),Z5066,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2319,Z6066,Z2319,Z2319⟩,⟨(R (R (R Z3229 u110 110) u118 118) u128 128),(R Z6899 u118 118),(R (R (R Z3229 u110 110) u118 118) u128 128),(R (R (R Z3229 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4484,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1382,(R Z5229 u90 90),Z1382,Z1382⟩,⟨(R u49 Z2597 49),Z6298,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R Z7105 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4774 u72 72) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u32 (R u24 Z1621 24) 32),(R Z5423 u90 90),(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨(R u127 Z2837 127),Z6570,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3703,(R Z7237 u28 28),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z7270 u118 118),(R u1 Z18 1)⟩,⟨Z934,(R Z4800 u72 72),Z934,Z934⟩,⟨Z1810,Z5481,Z1810,Z1810⟩,⟨(R u49 Z2920 49),Z6670,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4004 u72 72),(R (R Z7595 u98 98) u118 118),(R (R Z188 u72 72) u76 76)⟩,⟨Z1075,(R Z4931 u76 76),Z1075,Z1075⟩,⟨Z2133,Z5850,Z2133,Z2133⟩,⟨(R u108 Z3100 108),(R Z6820 u28 28),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4288,(R Z7733 u98 98),(R u65 Z446 65)⟩,⟨Z1238,Z5100,Z1238,Z1238⟩,⟨(R Z2371 u48 48),Z6134,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6979 u28 28),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z680,Z4656,Z680,Z680⟩,⟨(R Z1470 u31 31),Z5293,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2669,Z6426,Z2669,Z2669⟩,⟨Z3560,Z7139,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z35,Z3820,Z7352,Z35⟩,⟨Z967,(R (R Z4823 u72 72) u90 90),Z967,Z967⟩,⟨(R Z1919 u102 102),(R Z5514 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2968,(R Z6721 u98 98),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z227 65),(R Z4056 u76 76),(R (R Z7639 u28 28) u110 110),(R u65 Z227 65)⟩,⟨(R u24 Z1091 24),(R Z4958 u76 76),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2162 u44 44),Z5971,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3152 127),(R Z6845 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z484,Z4342,(R (R Z7765 u98 98) u110 110),Z484⟩,⟨Z1293,Z5175,Z1293,Z1293⟩,⟨(R u113 Z2529 113),Z6190,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R Z7007 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4736 u72 72) u76 76),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1499,Z5319,Z1499,Z1499⟩,⟨(R Z2698 u100 100),(R Z6483 u28 28),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3616,(R Z7176 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R Z7440 u110 110),(R u65 Z69 65)⟩,⟨Z1004,(R (R Z4865 u72 72) u100 100),Z1004,Z1004⟩,⟨(R (R u38 Z1947 38) u40 40),(R Z5570 u90 90),(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨Z3012,Z6748,Z3012,Z3012⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4116 u76 76),(R Z7661 u28 28),(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1133 24),(R Z5034 u76 76),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R Z2241 u111 111),Z6019,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3197,(R Z6878 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),(R Z4400 u90 90),(R (R Z7813 u110 110) u118 118),(R u79 Z550 79)⟩,⟨Z1356,(R Z5212 u100 100),Z1356,Z1356⟩,⟨(R u49 Z2546 49),Z6243,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,(R Z7049 u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z754 79),(R Z4756 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1525,Z5362,Z1525,Z1525⟩,⟨(R u38 Z2767 38),(R Z6538 u98 98),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3671,(R Z7223 u110 110),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z139,Z3942,(R Z7567 u28 28),Z139⟩,⟨Z1044,(R Z4896 u72 72),Z1044,Z1044⟩,⟨Z2083,Z5692,Z2083,Z2083⟩,⟨(R u127 Z3056 127),Z6778,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4196,(R (R Z7695 u98 98) u118 118),(R Z349 u72 72)⟩,⟨(R u24 Z1185 24),(R Z5074 u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2341,(R Z6087 u110 110),Z2341,Z2341⟩,⟨(R u63 Z3237 63),(R Z6907 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4512,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1390,Z5251,Z1390,Z1390⟩,⟨(R u49 Z2610 49),(R Z6311 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R Z7112 u28 28),Z3496,Z3496⟩⟩,⟨⟨Z864,(R Z4779 u72 72),Z864,Z864⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5428 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2847 127),(R Z6587 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3712,(R Z7244 u110 110),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R Z7289 u110 110),(R u65 Z22 65)⟩,⟨Z940,(R Z4806 u72 72),Z940,Z940⟩,⟨(R Z1815 u100 100),Z5488,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2932 49),(R (R Z6695 u110 110) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4020 u72 72),(R Z7603 u118 118),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1079 24),(R Z4936 u76 76),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2141,Z5867,Z2141,Z2141⟩,⟨(R u108 Z3107 108),(R Z6826 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4310,(R Z7740 u98 98),(R u65 Z452 65)⟩,⟨Z1256,(R Z5108 u90 90),Z1256,Z1256⟩,⟨(R u49 Z2509 49),Z6147,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z6984,Z3319,Z3319⟩⟩,⟨⟨Z689,Z4676,Z689,Z689⟩,⟨Z1479,Z5298,Z1479,Z1479⟩,⟨Z2673,(R Z6442 u118 118),Z2673,Z2673⟩,⟨Z3575,Z7144,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R (R Z7360 u98 98) u118 118),(R u1 Z39 1)⟩,⟨Z973,(R Z4831 u72 72),Z973,Z973⟩,⟨(R u38 Z1929 38),(R Z5525 u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2984,Z6728,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z238 65),(R Z4064 u76 76),(R (R Z7643 u28 28) u98 98),(R u65 Z238 65)⟩,⟨Z1107,(R Z4963 u76 76),Z1107,Z1107⟩,⟨(R u108 Z2178 108),Z5986,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3163 127),Z6850,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4350,(R Z7772 u110 110),(R (R Z506 u76 76) u90 90)⟩,⟨Z1297,Z5193,Z1297,Z1297⟩,⟨(R u113 Z2533 113),Z6199,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,(R Z7025 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R (R (R Z4741 u72 72) u76 76) u100 100),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u32 Z1503 32),Z5325,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2706 49),(R Z6494 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,Z7185,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R Z7444 u98 98),(R u1 Z91 1)⟩,⟨Z1011,(R Z4877 u72 72),Z1011,Z1011⟩,⟨(R Z1999 u40 40),(R Z5579 u90 90),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z3016 u90 90),Z6753,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z300,Z4130,(R (R Z7674 u28 28) u110 110),Z300⟩,⟨Z1148,(R Z5049 u76 76),Z1148,Z1148⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6030,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3201,Z6882,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),(R Z4420 u90 90),(R (R Z7838 u110 110) u118 118),(R u79 Z557 79)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5217,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u49 Z2550 49),Z6259,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z7058 u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4765 u72 72),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1546,Z5394,Z1546,Z1546⟩,⟨(R u63 Z2808 63),(R (R Z6554 u98 98) u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3682,(R Z7227 u28 28),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z148,(R Z3980 u72 72),(R (R Z7576 u28 28) u118 118),Z148⟩,⟨Z1051,(R Z4903 u72 72),Z1051,Z1051⟩,⟨Z2105,(R Z5768 u100 100),Z2105,Z2105⟩,⟨(R u127 Z3063 127),(R Z6789 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4216 u100 100),(R Z7703 u118 118),(R u24 Z365 24)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5081,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6098,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6915 u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4568 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5269 u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2624 113),Z6327,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,(R Z7118 u98 98),Z3505,Z3505⟩⟩,⟨⟨Z889,(R Z4784 u72 72),Z889,Z889⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5440,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2855,Z6598,Z2855,Z2855⟩,⟨Z3719,(R Z7248 u98 98),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,Z7296,(R u65 Z26 65)⟩,⟨Z950,(R Z4812 u72 72),Z950,Z950⟩,⟨Z1828,Z5496,Z1828,Z1828⟩,⟨(R u113 Z2947 113),(R Z6703 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4028 u72 72),(R (R Z7628 u110 110) u118 118),(R u1 Z201 1)⟩,⟨Z1083,(R Z4945 u76 76),Z1083,Z1083⟩,⟨Z2145,(R Z5915 u98 98),Z2145,Z2145⟩,⟨(R u108 Z3117 108),Z6830,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z471,(R Z4316 u90 90),(R (R Z7746 u98 98) u118 118),Z471⟩,⟨Z1274,(R Z5128 u100 100),Z1274,Z1274⟩,⟨(R u49 Z2515 49),Z6159,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,(R Z6992 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z693,Z4700,Z693,Z693⟩,⟨Z1490,Z5306,Z1490,Z1490⟩,⟨Z2684,(R (R Z6455 u28 28) u98 98),Z2684,Z2684⟩,⟨Z3591,(R Z7159 u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,(R Z7392 u110 110),(R u1 Z43 1)⟩,⟨Z980,(R Z4843 u72 72),Z980,Z980⟩,⟨(R u38 Z1933 38),(R (R Z5544 u90 90) u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2991,(R Z6736 u28 28),Z2991,Z2991⟩⟩,⟨⟨(R u38 Z262 38),(R Z4096 u76 76),(R (R Z7649 u28 28) u98 98),(R u38 Z262 38)⟩,⟨(R Z1123 u88 88),(R (R Z4972 u76 76) u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2212 u44 44),Z5994,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,Z6855,Z3175,Z3175⟩⟩,⟨⟨(R Z510 u90 90),Z4364,(R Z7791 u110 110),(R Z510 u90 90)⟩,⟨Z1307,Z5201,Z1307,Z1307⟩,⟨(R u113 Z2537 113),(R Z6218 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R Z7034 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4746 u72 72) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1510,(R Z5333 u90 90),Z1510,Z1510⟩,⟨(R u113 Z2738 113),(R Z6518 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,(R Z7192 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R (R Z7451 u98 98) u118 118),(R u65 Z116 65)⟩,⟨(R Z1018 u88 88),(R Z4884 u72 72),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u104 Z2006 104),(R Z5610 u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3023 63),Z6761,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4152 u100 100),(R (R Z7684 u28 28) u110 110),(R u15 Z315 15)⟩,⟨Z1171,Z5058,Z1171,Z1171⟩,⟨Z2301,(R Z6054 u28 28),Z2301,Z2301⟩,⟨(R (R (R Z3224 u110 110) u118 118) u128 128),(R Z6889 u28 28),(R (R (R Z3224 u110 110) u118 118) u128 128),(R (R (R Z3224 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R Z586 u28 28),Z4452,(R (R Z7849 u110 110) u118 118),(R Z586 u28 28)⟩,⟨Z1375,(R Z5222 u90 90),Z1375,Z1375⟩,⟨(R u113 Z2576 113),(R Z6279 u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3464,Z7096,Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4769 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5415,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u63 Z2821 63),(R (R Z6562 u98 98) u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3688,(R Z7232 u28 28),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z156,(R Z3987 u72 72),(R Z7584 u110 110),Z156⟩,⟨Z1058,(R (R Z4911 u76 76) u100 100),Z1058,Z1058⟩,⟨Z2110,(R Z5776 u100 100),Z2110,Z2110⟩,⟨Z3082,(R Z6808 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z414 1),Z4244,(R Z7721 u118 118),(R u1 Z414 1)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5087,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2355,Z6110,Z2355,Z2355⟩,⟨(R u127 Z3257 127),(R Z6944 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4588 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5274 u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2635 113),(R Z6342 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,Z7127,Z3521,Z3521⟩⟩,⟨⟨Z909,(R Z4791 u72 72),Z909,Z909⟩,⟨Z1765,Z5453,Z1765,Z1765⟩,⟨(R u24 Z2866 24),Z6619,(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3735,(R Z7254 u98 98),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35219 ok35219)
