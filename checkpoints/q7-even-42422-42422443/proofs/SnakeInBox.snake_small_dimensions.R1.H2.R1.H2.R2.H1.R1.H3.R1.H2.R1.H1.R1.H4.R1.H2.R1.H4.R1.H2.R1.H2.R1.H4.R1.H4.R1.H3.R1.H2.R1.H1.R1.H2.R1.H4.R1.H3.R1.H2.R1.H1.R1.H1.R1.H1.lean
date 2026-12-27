import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s33525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 8560199058696801173524) (lf 57349)) (node (lf 12953329821) (lf 1117012562409111576) (lf 1044938474622943292) (lf 12953329821)) (node (lf 7315628107) (lf 860268902083624972) (lf 7315628107) (lf 7315628107)) (node (lf 16846250155) (lf 115455969452114) (lf 16846250155) (lf 16846250155))) (node (node (lf 1188963496839159812) (lf 107213659275292) (lf 107757508788260) (lf 1188963496839159812)) (node (lf 91277957943850287122169870) (lf 1008908582387449914) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6241820693) (lf 122605479559188) (lf 6241820693) (lf 6241820693)) (node (lf 141303956185273) (lf 1044909887320358920) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 720655664502898824) (lf 981902377450422358) (lf 7305793452179133595690) (lf 720655664502898824)) (node (lf 1405189058732695576) (lf 1080980471015964726) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 68725718605909) (lf 105014769909802) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050865) (lf 1044912086343516172) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111123) (lf 1080980468465827856) (lf 828760193340211250) (lf 14698111123)) (node (lf 96718788228421268288176160) (lf 8265123246295321624660) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990891) (lf 1004418178778546244) (lf 1990891) (lf 1990891)) (node (lf 3227955) (lf 81369229459476) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1335431) (lf 3178861) (lf 81371645968404) (lf 1335431)) (node (lf 1315106069256880132) (lf 1134999475544096796) (lf 990899676335702084) (lf 1315106069256880132)) (node (lf 61028197556295) (lf 1004411577950584844) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 127551134302303) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624254603) (lf 123156577935456) (lf 7785283620) (lf 13624254603)) (node (lf 11289920815357025861650) (lf 1117005968560816206) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 990909030104334484) (lf 122608834625572) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846250203) (lf 7453331357280361742344) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161191059) (lf 138554572562556) (lf 945853783786012720) (lf 14161191059)) (node (lf 103916399648939) (lf 1080987068354265146) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218715) (lf 12818743344) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326211) (lf 7231925394598193938444) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230797) (lf 1008892084880637976) (lf 8560280139982768406578) (lf 121506572230797)) (node (lf 1728707) (lf 9298276023513268551766) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 945864786217418822) (lf 7852564517) (lf 7852564517)) (node (lf 3326269) (lf 765693305882492948) (lf 3326269) (lf 3326269)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 111055640854564) (lf 2483200005)) (node (lf 128105521160359) (lf 1080977170736201756) (lf 108859436433478) (lf 128105521160359)) (node (lf 1728595) (lf 105013292859412) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 630578721870413832) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246853) (lf 864791194952532022) (lf 7231952430489609371686) (lf 10537246853)) (node (lf 103366442500244) (lf 1117015864165466208) (lf 103366442500244) (lf 103366442500244)) (node (lf 6510272537) (lf 14966161444) (lf 6510272537) (lf 6510272537)) (node (lf 1153060609606779068) (lf 909801898767892488) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 117108525670547) (lf 783718703803252752) (lf 1044938474622779440) (lf 117108525670547)) (node (lf 12953559227) (lf 9150548936441364922432) (lf 12953559227) (lf 12953559227)) (node (lf 794719) (lf 1004410481391730744) (lf 794719) (lf 794719)) (node (lf 3375385) (lf 7748515293456293724172) (lf 3375385) (lf 3375385))) (node (node (lf 270363) (lf 131953072652312) (lf 8560172056890246201400) (lf 270363)) (node (lf 14430036103) (lf 1004384089891045384) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 945866978798223434) (lf 16040911015) (lf 16040911015)) (node (lf 3211591) (lf 7231952420594004721684) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 89620666875928) (lf 909828284765110308) (lf 9597689991)) (node (lf 15771984011) (lf 1135039057962696732) (lf 115456506216528) (lf 15771984011)) (node (lf 8043744303020015894674) (lf 909808494965243924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 882780298319003656) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 131954280783936) (lf 945847186716491814) (lf 1187857)) (node (lf 135802102669491) (lf 1080983769014026286) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 122606687223846) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 6789068428839538032652) (lf 2056415) (lf 2056415))) (node (node (lf 963870385950048390) (lf 7084387473004291375120) (lf 990902974870536240) (lf 963870385950048390)) (node (lf 16980091037) (lf 9150548944137946316878) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 882810542942093372) (lf 843877) (lf 843877)) (node (lf 3260709) (lf 1044912086343876620) (lf 3260709) (lf 3260709))) (node (node (lf 1826971) (lf 963883575726948376) (lf 8117513249515194957880) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 909832137216704520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145189) (lf 122609640030288) (lf 16175145189) (lf 16175145189)) (node (lf 3342673) (lf 846758101054357524) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548869) (lf 3514795) (lf 990873288056635412) (lf 548869)) (node (lf 15101075617) (lf 136355548954648) (lf 945859283626115132) (lf 15101075617)) (node (lf 7315529797) (lf 76972189581324) (lf 7315529797) (lf 7315529797)) (node (lf 1639378441399517284) (lf 122609640308818) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 92918464454789) (lf 878307490923020316) (lf 107759924707364) (lf 92918464454789)) (node (lf 131403384971431) (lf 927847087629516864) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045637) (lf 12818186276) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905708339384) (lf 801715505831755784) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 87970662154376) (lf 131955757965398) (lf 7453376411968333201450) (lf 87970662154376)) (node (lf 106115288719529) (lf 1135039059707527222) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725718605853) (lf 107764957872176) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018081) (lf 747674511205515276) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618171440365453450) (lf 9150548910053085855760) (lf 882803390747803698) (lf 8043618171440365453450)) (node (lf 869299194305118368) (lf 9150593983432754987092) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990819) (lf 1044942872669577284) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 81371645378580) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3178869) (lf 91266713174052) (lf 1597579)) (node (lf 100617059377319) (lf 1080963976596471836) (lf 8117513256112264724548) (lf 100617059377319)) (node (lf 131405532717255) (lf 76972189941772) (lf 131405532717255) (lf 131405532717255)) (node (lf 17181843694) (lf 5460866824533992112136) (lf 17181843694) (lf 17181843694))) (node (node (lf 13624369291) (lf 138549740724348) (lf 120954064437284) (lf 13624369291)) (node (lf 12550824083) (lf 1117009267095699540) (lf 12550824083) (lf 12550824083)) (node (lf 5839151127) (lf 12818448420) (lf 5839151127) (lf 5839151127)) (node (lf 68727732019261) (lf 8560136001704948105224) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161240211) (lf 819734300642705424) (lf 882806686598234160) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 9298276008120105762874) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 891817741525762098) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293449) (lf 7231952416195958210572) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682637) (lf 95668786282520) (lf 97864320385074) (lf 121506840682637)) (node (lf 14295801989) (lf 9298276025712291807322) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 990900776048754758) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 846758097833033748) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 127550328537124) (lf 10000343173)) (node (lf 127555698237606) (lf 8265096193911231774748) (lf 945866977925791818) (lf 127555698237606)) (node (lf 102158438020455122562727954) (lf 860280997248581652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389332) (lf 6789068426640514777096) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301739535) (lf 864793393975787578) (lf 7453367402570055188518) (lf 5301739535)) (node (lf 12617924756) (lf 1135043456814514296) (lf 12617924756) (lf 12617924756)) (node (lf 8120868889) (lf 105014500917286) (lf 8120868889) (lf 8120868889)) (node (lf 1056879) (lf 74774039101448) (lf 1056879) (lf 1056879))) (node (node (lf 14295474325) (lf 927833891879370768) (lf 107757508788272) (lf 14295474325)) (node (lf 16980091067) (lf 9298167925027583557696) (lf 16980091067) (lf 16980091067)) (node (lf 1843423) (lf 1004413779926663224) (lf 1843423) (lf 1843423)) (node (lf 3440925) (lf 882782500563746828) (lf 3440925) (lf 3440925))) (node (node (lf 778267) (lf 981884780365135896) (lf 891813886658396216) (lf 778267)) (node (lf 13356277897) (lf 860278797419986952) (lf 13356277897) (lf 13356277897)) (node (lf 1908841) (lf 1004423676739420234) (lf 1908841) (lf 1908841)) (node (lf 3293515) (lf 7748461254658811691028) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 107214597963800) (lf 101162854842404) (lf 11208351879)) (node (lf 1540266) (lf 927837192024866862) (lf 127550597431376) (lf 1540266)) (node (lf 1744981) (lf 122605479264276) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 74774038741000) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175837705) (lf 1135014321366990912) (lf 91267250389030) (lf 26939175837705)) (node (lf 135801968418983) (lf 1135039059170656302) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 1004423674323501094) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023615) (lf 666609716033650700) (lf 2023615) (lf 2023615))) (node (node (lf 2214797321) (lf 7896071233846752313360) (lf 115454224498736) (lf 2214797321)) (node (lf 516151) (lf 9150566958536455831630) (lf 516151) (lf 516151)) (node (lf 942187) (lf 891820491177246788) (lf 942187) (lf 942187)) (node (lf 3211559) (lf 945832895347048460) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140627507527822) (lf 1117005965339246616) (lf 990893080876646456) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 945830694914506760) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712081641) (lf 127556167467088) (lf 16712081641) (lf 16712081641)) (node (lf 3293523) (lf 882786896194338836) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 8117513229723985657876) (lf 77978150488493595035746308)) (node (lf 352291) (lf 837761900137103388) (lf 1044938475428446268) (lf 352291)) (node (lf 7315529741) (lf 105012756086796) (lf 7315529741) (lf 7315529741)) (node (lf 16175194343) (lf 120953527591004) (lf 16175194343) (lf 16175194343))) (node (node (lf 756683911430455428) (lf 1116999920441557020) (lf 111056043720740) (lf 756683911430455428)) (node (lf 1071961176664227982) (lf 131954281611328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785989) (lf 122607894986788) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615675) (lf 7231952413996934955016) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 1135024766928781398) (lf 990885382684540970) (lf 3422724115)) (node (lf 16711622825) (lf 1080969476167958586) (lf 16711622825) (lf 16711622825)) (node (lf 8389402717) (lf 5369225264) (lf 8389402717) (lf 8389402717)) (node (lf 17248821441) (lf 891789696731316236) (lf 17248821441) (lf 17248821441))) (node (node (lf 51129237020685) (lf 9150593946049359642640) (lf 891810590539431986) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 9298276022413756923988) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315726437) (lf 107764958265412) (lf 7315726437) (lf 7315726437)) (node (lf 3277113) (lf 747678907372978196) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3342709) (lf 945849385739436068) (lf 1089541)) (node (lf 127005875314855) (lf 1080966175619760156) (lf 990899677946413124) (lf 127005875314855)) (node (lf 1071978770998050958) (lf 1004423672578670604) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986913395) (lf 6567671468958578475016) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944059559947) (lf 878307492130979886) (lf 7231889380094826070054) (lf 15944059559947)) (node (lf 133603213631667) (lf 131955758006358) (lf 133603213631667) (lf 133603213631667)) (node (lf 999917328870719638) (lf 115455096930340) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329235005) (lf 882780299124572168) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 46731190542357) (lf 1008885487810838544) (lf 945857082320945200) (lf 46731190542357)) (node (lf 9224227823600260169882) (lf 1080977173152120896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053717661) (lf 945860937054306354) (lf 139103053717661) (lf 139103053717661)) (node (lf 3457297) (lf 7748461250260765179916) (lf 3457297) (lf 3457297))) (node (node (lf 121508719730837) (lf 113260972589080) (lf 8560136028093227171896) (lf 121508719730837)) (node (lf 12027736550504854511682) (lf 1135043461646352504) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274535) (lf 108864469827654) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 990873288056373268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 878307490117713936) (lf 909824986230177828) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 1080981568782778396) (lf 8560235117180634153034) (lf 10994736874783047434250)) (node (lf 118211795902611) (lf 1004400583371014164) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936101522781798484) (lf 7748299118475156291592) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745239183) (lf 131953878917178) (lf 882796793678037030) (lf 11745239183)) (node (lf 65424767508531) (lf 1080969475362652206) (lf 65424767508531) (lf 65424767508531)) (node (lf 12691900407449786155032) (lf 1004403883113906214) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 115457138689183988937637950) (lf 945830696323792904) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691192343) (lf 131952670801936) (lf 107759924707376) (lf 3691192343)) (node (lf 1581245) (lf 7896161339924160348238) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 1004418177973239864) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 909804095912099852) (lf 3359007) (lf 3359007))) (node (node (lf 1319067) (lf 1116994970222805016) (lf 8560199078488010473528) (lf 1319067)) (node (lf 13289160840) (lf 860285394489851912) (lf 13289160840) (lf 13289160840)) (node (lf 197920146923622) (lf 111063493083210) (lf 197920146923622) (lf 197920146923622)) (node (lf 3408207) (lf 828743703081713684) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13356032135) (lf 117658683621400) (lf 103359462211620) (lf 13356032135)) (node (lf 1540236) (lf 131953073651758) (lf 1044950569519480914) (lf 1540236)) (node (lf 5704933397) (lf 990896931314827284) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 7453250292487068925960) (lf 2039929) (lf 2039929))) (node (node (lf 44533509398537) (lf 131955221094478) (lf 91267250618406) (lf 44533509398537)) (node (lf 9076653869361651826838) (lf 8043618185729653817398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 122606687453222) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 666609718449569804) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 7822347307946563190800) (lf 7785283632) (lf 3959660571)) (node (lf 1564855) (lf 9298167932724164952142) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 909834883244310596) (lf 1925349) (lf 1925349)) (node (lf 3244331) (lf 1044912086612508684) (lf 3244331) (lf 3244331))) (node (node (lf 6509830173) (lf 131955623100440) (lf 8117450201319434911804) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 1044940126038065160) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052579048063144) (lf 14966161488) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277145) (lf 882786898073387028) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 990873289130475540) (lf 1335429)) (node (lf 1466531) (lf 981877088213221404) (lf 8117477227315245695044) (lf 1466531)) (node (lf 7315628045) (lf 882782499154460684) (lf 7315628045) (lf 7315628045)) (node (lf 16040943791) (lf 127556167499880) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 107215269986368) (lf 115454224498724) (lf 5033517067)) (node (lf 167129056133136) (lf 963883581229940814) (lf 167129056133136) (lf 167129056133136)) (node (lf 120960574963908) (lf 107758515421220) (lf 120960574963908) (lf 120960574963908)) (node (lf 16980599003) (lf 8117396129536604045320) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570453523) (lf 131956429316192) (lf 828760191729549360) (lf 5570453523)) (node (lf 32439015923739) (lf 9298113878533520130106) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 120952655151152) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 990868890009862156) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280076) (lf 92369445945368) (lf 945853783786258482) (lf 85837127663781805736280076)) (node (lf 680003) (lf 9150593984532266614870) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 909835982755938374) (lf 7852630117) (lf 7852630117)) (node (lf 3440955) (lf 765693303735009300) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 101158828245028) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 1080969474154692636) (lf 909835981749305414) (lf 8486285992611741450374)) (node (lf 5436465169) (lf 105012756578316) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 7305541231908302716936) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940491) (lf 131953073610798) (lf 91264834207782) (lf 9731940491)) (node (lf 12685090995) (lf 131956026441818) (lf 12685090995) (lf 12685090995)) (node (lf 6510272597) (lf 127556167467044) (lf 6510272597) (lf 6510272597)) (node (lf 114852675792889672121417788) (lf 882780301540491272) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182981044251920580612) (lf 6862891436130552741904) (lf 101162854842416) (lf 10182981044251920580612)) (node (lf 68723570860061) (lf 9150539929242110165056) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520860) (lf 105015306715186) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195157) (lf 828739305035202572) (lf 3195157) (lf 3195157))) (node (node (lf 8117414157133615939732) (lf 16107503640) (lf 7453367412465659838520) (lf 8117414157133615939732)) (node (lf 14430101703) (lf 860264503768612872) (lf 14430101703) (lf 14430101703)) (node (lf 16577798375) (lf 122608835002438) (lf 16577798375) (lf 16577798375)) (node (lf 3260741) (lf 6789203541226405904404) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 131952335257616) (lf 97864319909924) (lf 2617319431)) (node (lf 11745452171) (lf 1080987066340999196) (lf 1044946172009840714) (lf 11745452171)) (node (lf 133605361377491) (lf 882786897200971796) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 666607519426314248) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 981890282822516800) (lf 891803992932794406) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 1080980470479093806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978123) (lf 1004411579695415334) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105567) (lf 1044909888126124040) (lf 2105567) (lf 2105567))) (node (node (lf 14429642899) (lf 9150368766067990708240) (lf 1044943972181000240) (lf 14429642899)) (node (lf 16980123837) (lf 9150539936938691559502) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095008) (lf 105015709368376) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490079) (lf 909804097791148044) (lf 3490079) (lf 3490079))) (node (node (lf 1826977) (lf 981890277923356696) (lf 990893079265935416) (lf 1826977)) (node (lf 15570862216) (lf 882810539452432392) (lf 15570862216) (lf 15570862216)) (node (lf 16712016103) (lf 111058459811914) (lf 16712016103) (lf 16712016103)) (node (lf 3178833) (lf 846758099175309332) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9739988966106397196292) (lf 16107462680) (lf 103361341259812) (lf 9739988966106397196292)) (node (lf 61026184060971) (lf 131953610522678) (lf 1044956067614490716) (lf 61026184060971)) (node (lf 46734814781461) (lf 81371108990996) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131065) (lf 882780298319101960) (lf 8121131065) (lf 8121131065))) (node (node (lf 82209907429036952849072140) (lf 1008922875703066708) (lf 93465736511530) (lf 82209907429036952849072140)) (node (lf 66524816023607) (lf 8043645207327418089526) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817045) (lf 882810541734133802) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034785) (lf 846753699786424332) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361547) (lf 9150512881256066826256) (lf 120954064437296) (lf 10537361547)) (node (lf 70922862567473) (lf 8265105231896812109908) (lf 70922862567473) (lf 70922862567473)) (node (lf 1925351) (lf 107758515519556) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 828743699055018004) (lf 3211569) (lf 3211569))) (node (node (lf 4362346513) (lf 131955757334552) (lf 8560181066288524214332) (lf 4362346513)) (node (lf 5436432397) (lf 122604674187272) (lf 5436432397) (lf 5436432397)) (node (lf 7181262891) (lf 990907373118521426) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 891794097328144404) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 909808495837659156) (lf 90117)) (node (lf 15100813469) (lf 131956428505112) (lf 103361341423676) (lf 15100813469)) (node (lf 6241738765) (lf 666609717040283660) (lf 6241738765) (lf 6241738765)) (node (lf 15772246187) (lf 122609640243282) (lf 15772246187) (lf 15772246187))) (node (node (lf 92918464454791) (lf 783715955829489692) (lf 945863679390810148) (lf 92918464454791)) (node (lf 91277957943850287122137102) (lf 131953878958138) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852433477) (lf 105014500835364) (lf 7852433477) (lf 7852433477)) (node (lf 140754200477928) (lf 74774038839304) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 79724123619464) (lf 981902379597906006) (lf 882798990822244394) (lf 79724123619464)) (node (lf 12953526455) (lf 9150539923744552026166) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294557) (lf 105015306240048) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050849) (lf 76973061996556) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627467) (lf 9150539902853831098384) (lf 828760195756130354) (lf 12550627467)) (node (lf 96718788228421268019740704) (lf 1080983771564163156) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925315) (lf 990899682979577924) (lf 1925315) (lf 1925315)) (node (lf 3277107) (lf 945837291111481364) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1597575) (lf 3244397) (lf 91262686642212) (lf 1597575)) (node (lf 1368103) (lf 7822203199355556839452) (lf 1044942872669454404) (lf 1368103)) (node (lf 100948774286038799349235726) (lf 909832137485139980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140753663541480) (lf 12818743404) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11476787339) (lf 16107503779) (lf 115455969345572) (lf 11476787339)) (node (lf 12550856883) (lf 963886879764824148) (lf 12550856883) (lf 12550856883)) (node (lf 120960574849172) (lf 111063492804644) (lf 120960574849172) (lf 120960574849172)) (node (lf 16846250171) (lf 846751502105542664) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013723795) (lf 702640708586242064) (lf 1044932977064558640) (lf 12013723795)) (node (lf 102816351084699) (lf 9298167921729048674362) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977949) (lf 1004403883919212594) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178761) (lf 801717704855011340) (lf 3178761) (lf 3178761))) (node (node (lf 121508719730843) (lf 131951864545304) (lf 990889782341763122) (lf 121508719730843)) (node (lf 1613893) (lf 1080987070501748826) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 945864779774967878) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 765693307761541140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 5369102372) (lf 4630683653)) (node (lf 128104447402121) (lf 9150512887853136592924) (lf 990900777458040902) (lf 128104447402121)) (node (lf 102158438020456222141603906) (lf 122605478903828) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1126035163082014898) (lf 630578722407284744) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 702640716170477700) (lf 878307492667850806) (lf 828753596270444582) (lf 702640716170477700)) (node (lf 12617973938) (lf 1135030262674980960) (lf 12617973938) (lf 12617973938)) (node (lf 8120885273) (lf 12818743332) (lf 8120885273) (lf 8120885273)) (node (lf 139104999932092) (lf 945830694042075144) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 14295408787) (lf 819747500822282256) (lf 103361341259824) (lf 14295408787)) (node (lf 106115557187741) (lf 1080983770221985856) (lf 106115557187741) (lf 106115557187741)) (node (lf 778331) (lf 891817741928415288) (lf 778331) (lf 778331)) (node (lf 3424537) (lf 8117450174931155845132) (lf 3424537) (lf 3424537))) (node (node (lf 270351) (lf 1116988373152940056) (lf 882806689282687032) (lf 270351)) (node (lf 127008023109831) (lf 105012487553032) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 1004418179181199434) (lf 16577781959) (lf 16577781959)) (node (lf 3260743) (lf 7305739396888977145876) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134560903) (lf 107212852920344) (lf 101160438923300) (lf 10134560903)) (node (lf 129205167055019) (lf 9298275991627431346204) (lf 1044956066809086032) (lf 129205167055019)) (node (lf 8929188018558074372242) (lf 1004413777510744084) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130743) (lf 909801896485879816) (lf 16712130743) (lf 16712130743))) (node (node (lf 9346855575561) (lf 131954483134528) (lf 990883183661285414) (lf 9346855575561)) (node (lf 101717107859607) (lf 1080987067548958766) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 945860936248999974) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056383) (lf 6936642381429482881036) (lf 2056383) (lf 2056383))) (node (node (lf 31337759285257) (lf 1080966174814453776) (lf 1044946171204288560) (lf 31337759285257)) (node (lf 1564735) (lf 9298122896727891165262) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 882808887433527356) (lf 942181) (lf 942181)) (node (lf 3309861) (lf 76973062357004) (lf 3309861) (lf 3309861))) (node (node (lf 1237135) (lf 981897974504865816) (lf 945857084065988664) (lf 1237135)) (node (lf 129207314800843) (lf 105012487913480) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016101) (lf 120959097602128) (lf 16712016101) (lf 16712016101)) (node (lf 3162451) (lf 846758101591228436) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 90119) (lf 3539297) (lf 1044916484390387732) (lf 90119)) (node (lf 1008911880453062800) (lf 138554572242968) (lf 8560280145480326545468) (lf 1008911880453062800)) (node (lf 5436383245) (lf 860278797688422412) (lf 5436383245) (lf 5436383245)) (node (lf 1957999) (lf 1044956072647655516) (lf 1957999) (lf 1957999))) (node (node (lf 9731907717) (lf 963877533110681628) (lf 909835981346619428) (lf 9731907717)) (node (lf 855780147877691534) (lf 954868685393788992) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 105015306240036) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315186360) (lf 8560090965708674318344) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1204243) (lf 131955758227542) (lf 909820588586516522) (lf 1204243)) (node (lf 136901614297257) (lf 7822284280641524072506) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321749) (lf 108858027065392) (lf 6510321749) (lf 6510321749)) (node (lf 17249018049) (lf 8560054939110678544396) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 1080983767000760336) (lf 882803391284674610) (lf 1286173)) (node (lf 1153027620231151800) (lf 9298167936022699835476) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1597603) (lf 107764958199876) (lf 1597603) (lf 1597603)) (node (lf 3506487) (lf 6936723450620822208532) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335443) (lf 3195253) (lf 882798990016725028) (lf 1335443)) (node (lf 96218610196615) (lf 9150404801462079504412) (lf 945863681135755332) (lf 96218610196615)) (node (lf 113813078204559) (lf 122604942393356) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541480) (lf 630578717038575624) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624500363) (lf 819750800632234030) (lf 127550597431332) (lf 13624500363)) (node (lf 16308986035) (lf 1135023665605214292) (lf 16308986035) (lf 16308986035)) (node (lf 135804116164807) (lf 6375997476) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558125) (lf 846751503984590856) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161436819) (lf 864770297587499024) (lf 891813885987192880) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 7896134310629814681664) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218709) (lf 1004411580500721714) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326217) (lf 7305739392490930634764) (lf 3326217) (lf 3326217))) (node (node (lf 121508719763613) (lf 100066832859160) (lf 7231970454783723536440) (lf 121508719763613)) (node (lf 1026937276495052932) (lf 1117024664016584800) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449944167) (lf 1004423676470984774) (lf 7449944167) (lf 7449944167)) (node (lf 3473729) (lf 882786895388868628) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 7248150564) (lf 13221568645)) (node (lf 127554691580040) (lf 1080980469271134236) (lf 990902974870585418) (lf 127554691580040)) (node (lf 102158438020456222074355730) (lf 1004396185324437524) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250681444) (lf 6936642379230459625480) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301985295) (lf 878307492936286266) (lf 882796791798988838) (lf 5301985295)) (node (lf 12617973908) (lf 1080963977804431406) (lf 12617973908) (lf 12617973908)) (node (lf 8120967193) (lf 860285396503117862) (lf 8120967193) (lf 8120967193)) (node (lf 1056863) (lf 74774575972360) (lf 1056863) (lf 1056863))) (node (node (lf 14295408773) (lf 954855489643642896) (lf 990899676335603760) (lf 14295408773)) (node (lf 12685107357) (lf 1117024661869101120) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 105015709139000) (lf 1827035) (lf 1827035)) (node (lf 3473693) (lf 891789697402585100) (lf 3473693) (lf 3473693))) (node (node (lf 188431) (lf 131953609588760) (lf 891813888537444408) (lf 188431)) (node (lf 15637995657) (lf 1004393985495842824) (lf 15637995657) (lf 15637995657)) (node (lf 1621361843598311524) (lf 1044946177043005514) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3375437) (lf 8117396136133673811988) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355835527) (lf 105564055535640) (lf 882808885621522468) (lf 13355835527)) (node (lf 1392780) (lf 954858789789138990) (lf 127551134302288) (lf 1392780)) (node (lf 6241820755) (lf 945860935041040404) (lf 6241820755) (lf 6241820755)) (node (lf 16577781943) (lf 6789149491433807593480) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361882121) (lf 981897979403911246) (lf 945847188998209574) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 9298276001523035996206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 1044940128051331110) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958111) (lf 8117234002149041668108) (lf 1958111) (lf 1958111))) (node (node (lf 3825410057) (lf 8265006115321614434320) (lf 120952453726256) (lf 3825410057)) (node (lf 516143) (lf 9298140911126400680014) (lf 516143) (lf 516143)) (node (lf 942115) (lf 891820484734795844) (lf 942115) (lf 942115)) (node (lf 3309863) (lf 8560280119092047478796) (lf 3309863) (lf 3309863))) (node (node (lf 2214830105) (lf 1135020364117164056) (lf 1044936275868319800) (lf 2214830105)) (node (lf 981897982089117834) (lf 1004418174752014344) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803241) (lf 127550328922192) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342675) (lf 7748515297854340235284) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 8560235087493820203028) (lf 1106053)) (node (lf 417827) (lf 864783497901375516) (lf 891820483728162884) (lf 417827)) (node (lf 7315628101) (lf 860285394758287372) (lf 7315628101) (lf 7315628101)) (node (lf 16175194319) (lf 122610311331932) (lf 16175194319) (lf 16175194319))) (node (node (lf 1138699) (lf 95668787241006) (lf 1044946171204288548) (lf 1138699)) (node (lf 8781505959233624260750) (lf 1116998271979421760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785941) (lf 105015977410596) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255135803) (lf 7453313342881852227592) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 1008926174237950042) (lf 1044928579018293290) (lf 5570207763)) (node (lf 136902151184553) (lf 9150449853951027707962) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510321693) (lf 12818448432) (lf 6510321693) (lf 6510321693)) (node (lf 9482761497348356702400) (lf 909804095509233676) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 85835946946058649289785356) (lf 1117024658647875600) (lf 909824986633027634) (lf 85835946946058649289785356)) (node (lf 565315) (lf 8265123247394833252438) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 107759924928580) (lf 7852597349) (lf 7852597349)) (node (lf 3309881) (lf 7748380189865518874644) (lf 3309881) (lf 3309881)))) (node (node (node (lf 872488965) (lf 3252619) (lf 93465736462372) (lf 872488965)) (node (lf 100617059360903) (lf 9150422815860589019164) (lf 1044942872938086468) (lf 100617059360903)) (node (lf 1071978770998018190) (lf 1044940126306500620) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 6789032397843495747592) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946263563) (lf 927837191689322542) (lf 828753594659766310) (lf 1946263563)) (node (lf 133602945163411) (lf 1117010366607327318) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553951382) (lf 122609640030244) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68726792364093) (lf 7748515291257270468616) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182728842672787832836) (lf 131951059206160) (lf 990893079265738800) (lf 10182728842672787832836)) (node (lf 1548349) (lf 9150512907644345892928) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 1004418177570586674) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3490065) (lf 8117396131735627300876) (lf 3490065) (lf 3490065))) (node (node (lf 121508719730829) (lf 116559507521560) (lf 846777892263657528) (lf 121508719730829)) (node (lf 12027664488512300269574) (lf 14965792804) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449927719) (lf 108858899685446) (lf 7449927719) (lf 7449927719)) (node (lf 3178821) (lf 1044916484390125588) (lf 3178821) (lf 3178821)))) (node (node (node (lf 882786900221427845) (lf 954852740864573456) (lf 97861903990820) (lf 882786900221427845)) (node (lf 10994736881380117200906) (lf 8265123215508996046876) (lf 8560280153176907939914) (lf 10994736881380117200906)) (node (lf 133605361361107) (lf 860288693830090772) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250566740) (lf 8117233999950018412552) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892722831) (lf 927848738507571264) (lf 882796794214907942) (lf 13892722831)) (node (lf 30239992635415) (lf 8043708253324154880046) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248285167640) (lf 860290894061338662) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105595) (lf 8560280116893024223240) (lf 2105595) (lf 2105595))) (node (node (lf 5838675991) (lf 1116985076229275664) (lf 909835981346619440) (lf 5838675991)) (node (lf 12953559197) (lf 8043735292514105196622) (lf 12953559197) (lf 12953559197)) (node (lf 6510321745) (lf 990896933730746424) (lf 6510321745) (lf 6510321745)) (node (lf 3408159) (lf 7748542315054057996300) (lf 3408159) (lf 3408159))) (node (node (lf 1319063) (lf 1135009369000722456) (lf 909828287046959160) (lf 1319063)) (node (lf 127556637982856) (lf 1004400582565707784) (lf 127556637982856) (lf 127556637982856)) (node (lf 197920146923620) (lf 111057922941002) (lf 197920146923620) (lf 197920146923620)) (node (lf 3457359) (lf 7231970434992514236436) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 117660831105048) (lf 945859281344233508) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1116988376374771758) (lf 1044950570056351826) (lf 1433647)) (node (lf 51132995625029) (lf 990873288258060308) (lf 51132995625029) (lf 51132995625029)) (node (lf 8658034805) (lf 765686710691774472) (lf 8658034805) (lf 8658034805))) (node (node (lf 44533509529617) (lf 1117005968225271886) (lf 882798990016774186) (lf 44533509529617)) (node (lf 9076653868811560468630) (lf 1080966177364590646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 105014501474342) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 76969035464716) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 7896134284241535614992) (lf 115455969345584) (lf 6107144219)) (node (lf 1564847) (lf 1117024662808625230) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 1004413780731969604) (lf 1990885) (lf 1990885)) (node (lf 3309867) (lf 1044912087149379596) (lf 3309867) (lf 3309867))) (node (node (lf 2214797329) (lf 1117009263874179096) (lf 8560172059089269456956) (lf 2214797329)) (node (lf 5436432453) (lf 1044909887320743944) (lf 5436432453) (lf 5436432453)) (node (lf 1925227) (lf 7785406544) (lf 1925227) (lf 1925227)) (node (lf 3293529) (lf 882786898610257940) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 990873289667346452) (lf 1597573)) (node (lf 160531180961796) (lf 1008898685977493532) (lf 8560199085085080240196) (lf 160531180961796)) (node (lf 12249052440094292082700) (lf 1004410478438940684) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040911055) (lf 127550597431391) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 116559508168788) (lf 120952453726244) (lf 9597722763)) (node (lf 167130062790672) (lf 981897979739455566) (lf 167130062790672) (lf 167130062790672)) (node (lf 990909030104334484) (lf 122608700391460) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980598971) (lf 828737105475076104) (lf 16980598971) (lf 16980598971))) (node (node (lf 10134659219) (lf 1117015863829921888) (lf 882803388063301680) (lf 10134659219)) (node (lf 67623924949035) (lf 8265105217603160948794) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 127556167467056) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 1044912086343614476) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663780156267462668) (lf 819740897712504856) (lf 990889780731052082) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 9298167937122211463254) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1004413780866187334) (lf 7315693637) (lf 7315693637)) (node (lf 3506491) (lf 6789167512429386874900) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 103358119936036) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 9150449837458353291292) (lf 909835983628353606) (lf 8486322021408760414342)) (node (lf 53331750412305) (lf 76973062479884) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 7453115184498247565320) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 131954482987054) (lf 91266713255974) (lf 10537246859)) (node (lf 12416606357) (lf 1117012565630582874) (lf 12416606357) (lf 12416606357)) (node (lf 8120885333) (lf 127550328922148) (lf 8120885333) (lf 8120885333)) (node (lf 140754468946140) (lf 891787498379329544) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10182981046450943836164) (lf 7084252365015470014480) (lf 891816085010481200) (lf 10182981046450943836164)) (node (lf 68723839311901) (lf 9298113881832055013440) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135028616763703452) (lf 105015306780722) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3277077) (lf 8560136003903971360780) (lf 3277077) (lf 3277077))) (node (node (lf 8117414157133615939724) (lf 136350717116440) (lf 882806687403638840) (lf 8117414157133615939724)) (node (lf 15503843527) (lf 630578720997998600) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 111063492853834) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 801722102901522452) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 131954482741264) (lf 846777889042399268) (lf 4764803079)) (node (lf 15772016811) (lf 9150593952646429409308) (lf 111058459918410) (lf 15772016811)) (node (lf 120410953375891) (lf 1004410478975811604) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798647) (lf 74770012209160) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706439) (lf 981891934036115520) (lf 909818389563260966) (lf 13892706439)) (node (lf 93696104730988573316399126) (lf 9298113871936450363438) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398212635) (lf 909832139229970470) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105535) (lf 74774576201736) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 7084369458605781860368) (lf 108858899480624) (lf 12282159239)) (node (lf 1548445) (lf 8043744299713359953998) (lf 1548445) (lf 1548445)) (node (lf 1153045214564941984) (lf 122607895412792) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178789) (lf 909804098328018956) (lf 3178789) (lf 3178789))) (node (node (lf 1269911) (lf 131954280759320) (lf 1044936275599687736) (lf 1269911)) (node (lf 1663051) (lf 1004410478170505224) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 122609103437898) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211601) (lf 7748479269057321205780) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188959098322862084) (lf 16107724824) (lf 103361878130724) (lf 1188959098322862084)) (node (lf 26941189316623) (lf 1116992774421282870) (lf 120954064568412) (lf 26941189316623)) (node (lf 64327135158293) (lf 122605479493652) (lf 64327135158293) (lf 64327135158293)) (node (lf 8658034793) (lf 909801896485978120) (lf 8658034793) (lf 8658034793))) (node (node (lf 79724190736521) (lf 1008922877850550356) (lf 7231952432688632627242) (lf 79724190736521)) (node (lf 66524279136281) (lf 1080969475899523126) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321755) (lf 891817740988891178) (lf 6510321755) (lf 6510321755)) (node (lf 8658034753) (lf 882782497342259212) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 9298086833846011674640) (lf 127550597431344) (lf 12550643867)) (node (lf 96716463925156082222497824) (lf 1080981572540874836) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990887) (lf 122608700489796) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 846758097832935444) (lf 3244337) (lf 3244337))) (node (node (lf 6509830161) (lf 1117010363385823256) (lf 8117477222917199183932) (lf 6509830161)) (node (lf 6241738821) (lf 105012488208392) (lf 6241738821) (lf 6241738821)) (node (lf 16040943819) (lf 1044950575089516626) (lf 16040943819) (lf 16040943819)) (node (lf 3490139) (lf 891794097865015316) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 909808496374530068) (lf 155653)) (node (lf 12953329809) (lf 1117015860944044056) (lf 103361878294588) (lf 12953329809)) (node (lf 7315480589) (lf 1004384090159480844) (lf 7315480589) (lf 7315480589)) (node (lf 1126030764498567338) (lf 115461539659858) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9731907719) (lf 878301993364799516) (lf 1044942872669356068) (lf 9731907719)) (node (lf 91277957943849737030778894) (lf 1116994973444538426) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5704818709) (lf 122606686879780) (lf 5704818709) (lf 5704818709)) (node (lf 1153058410315186360) (lf 74774575710216) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 87970662170764) (lf 1008923975214694486) (lf 8560172049193664806954) (lf 87970662170764)) (node (lf 12416639145) (lf 1080987068085829686) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 105015708942384) (lf 8389369947) (lf 8389369947)) (node (lf 17249050817) (lf 76973598867468) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698111115) (lf 8265105194513416765456) (lf 7305793456577180106802) (lf 14698111115)) (node (lf 106115557171361) (lf 9298140914424935563348) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925283) (lf 990899676537126980) (lf 1925283) (lf 1925283)) (node (lf 3309875) (lf 1044916484390027284) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1204363) (lf 3285391) (lf 882796790993436708) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1080959578549895196) (lf 107759387934788) (lf 10847144907794593103878)) (node (lf 100949364644900102929465358) (lf 909804096918732812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541480) (lf 7785513055) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624270987) (lf 136350717468792) (lf 115456506216484) (lf 13624270987)) (node (lf 12282388627) (lf 1008922876038611028) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 111057050353700) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 7748479262460251439112) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161207443) (lf 92368640606224) (lf 97864319909936) (lf 14161207443)) (node (lf 138001260109995) (lf 1117024661466447930) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766869) (lf 882810542271004722) (lf 139103053766869) (lf 139103053766869)) (node (lf 3211529) (lf 8560090967907697573900) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 1116978477548142616) (lf 1044932977333436466) (lf 88521223348365)) (node (lf 11953940565910645915652) (lf 9150593986731289870426) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 1004418178912763974) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 801722100888240148) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 115454224236580) (lf 4630814725)) (node (lf 128105521160329) (lf 7896161312436369653788) (lf 1044943972449714246) (lf 128105521160329)) (node (lf 102157552558725185994768402) (lf 860278798225293332) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867123) (lf 666607514057605128) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171471) (lf 131953610481718) (lf 828753598149492774) (lf 1171471)) (node (lf 103366442500244) (lf 136355549347960) (lf 103366442500244) (lf 103366442500244)) (node (lf 8120967253) (lf 7785406500) (lf 8120967253) (lf 8120967253)) (node (lf 140754468700348) (lf 990866690986868744) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 10537312389) (lf 837761899331797008) (lf 103361878130736) (lf 10537312389)) (node (lf 1548475) (lf 9150566950839874437184) (lf 1548475) (lf 1548475)) (node (lf 778327) (lf 1004411580903374904) (lf 778327) (lf 778327)) (node (lf 3375389) (lf 8560172032700990390284) (lf 3375389) (lf 3375389))) (node (node (lf 778273) (lf 927841584031383576) (lf 882806689819557944) (lf 778273)) (node (lf 8486466157489704943750) (lf 74773166325768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 990902981514461258) (lf 16577781927) (lf 16577781927)) (node (lf 3293511) (lf 7453313349478921994260) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 11275624472) (lf 1044936275599491108) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 837765199477293102) (lf 120953527566416) (lf 8633913991695749628042)) (node (lf 8929206032956583854226) (lf 105013293219860) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 74772159692808) (lf 16577880279) (lf 16577880279))) (node (node (lf 26939175854093) (lf 1116998271643877440) (lf 1044926379995037734) (lf 26939175854093)) (node (lf 135802102669479) (lf 9298167915131978907694) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 1004418176765280294) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 7231790286609372577804) (lf 2023663) (lf 2023663))) (node (node (lf 1677893641) (lf 9150422809263519252496) (lf 111057922768944) (lf 1677893641)) (node (lf 532543) (lf 8265123242996786741326) (lf 532543) (lf 532543)) (node (lf 876647) (lf 990896933999181884) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 76973599227916) (lf 3326245) (lf 3326245))) (node (node (lf 1564823) (lf 1008919572671741976) (lf 945857084602859576) (lf 1564823)) (node (lf 120410416439435) (lf 74773166686216) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835899561) (lf 120952655151184) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195219) (lf 7305793440084505690132) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 155655) (lf 3162467) (lf 81371108868116) (lf 155655)) (node (lf 303139) (lf 1135043453861691416) (lf 990895279363031100) (lf 303139)) (node (lf 7315628113) (lf 1004393985764278284) (lf 7315628113) (lf 7315628113)) (node (lf 7449731119) (lf 1044956066809110620) (lf 7449731119) (lf 7449731119))) (node (node (lf 11342520453) (lf 1008913529384468508) (lf 108857020432420) (lf 11342520453)) (node (lf 1071961176664260774) (lf 963875884648546368) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 122607492284452) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754200363192) (lf 801715507710803976) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1543675923) (lf 1117010366271782998) (lf 909820590465564714) (lf 1543675923)) (node (lf 12953526441) (lf 7896071256936496496698) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 111063492804656) (lf 68725987057749) (lf 68725987057749)) (node (lf 17248952545) (lf 828739301008605196) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888187405) (lf 9150566924451595370512) (lf 891810588123512882) (lf 18143888187405)) (node (lf 9445602264933595545760) (lf 1117024663211278420) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8929278100447367282850) (lf 107759388057668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 7231871355800711905300) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597587) (lf 3277173) (lf 909820588183601188) (lf 1597587)) (node (lf 127005338443943) (lf 7822257242551085383708) (lf 945863681672626244) (lf 127005338443943)) (node (lf 1071978770998051014) (lf 945860934504169484) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17181843688) (lf 6124949611188743929864) (lf 17181843688) (lf 17181843688))) (node (node (lf 7453250302387237781643) (lf 837765199141748782) (lf 127551134302244) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 981902377785966678) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 14965932068) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 846751504521461768) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7748434236364146507923) (lf 927820693310210064) (lf 909828284765110320) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 8043708263219759530048) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 909832140035276850) (lf 123709890928797) (lf 123709890928797)) (node (lf 3375377) (lf 7453313345080875483148) (lf 3375377) (lf 3375377))) (node (node (lf 103914386137229) (lf 102265856147480) (lf 846777890384609336) (lf 103914386137229)) (node (lf 1630279) (lf 1135039062526099552) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1044943978019749958) (lf 7986815079) (lf 7986815079)) (node (lf 3506497) (lf 909808493555744788) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 7785021476) (lf 10000375941)) (node (lf 127555698237576) (lf 9298113862040845713436) (lf 1044946171204337738) (lf 127555698237576)) (node (lf 120410953392339) (lf 105013292957716) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936103172250681428) (lf 7231790284410349322248) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9731956875) (lf 927843788759089210) (lf 7748515307749944885286) (lf 9731956875)) (node (lf 1499191) (lf 1080966176827719726) (lf 1499191) (lf 1499191)) (node (lf 1549304248956272724) (lf 1004400584578973734) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1007735) (lf 8560235080896750436360) (lf 1007735) (lf 1007735))) (node (node (lf 954848892909928580) (lf 963862688898400272) (lf 1044942872669356080) (lf 954848892909928580)) (node (lf 16980091067) (lf 1135039060378615872) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 122607895183416) (lf 1827031) (lf 1827031)) (node (lf 3490077) (lf 8560181039900245147660) (lf 3490077) (lf 3490077))) (node (node (lf 778255) (lf 864793387331960856) (lf 909828285167910968) (lf 778255)) (node (lf 15637979273) (lf 860280996443275272) (lf 15637979273) (lf 15637979273)) (node (lf 197919140266084) (lf 1044946171204460618) (lf 197919140266084) (lf 197919140266084)) (node (lf 3457357) (lf 8560117993903508357140) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208417415) (lf 107215269134360) (lf 891816085010481188) (lf 11208417415)) (node (lf 12617859212) (lf 963865989043896366) (lf 7785513040) (lf 12617859212)) (node (lf 5704933445) (lf 945837291984273428) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 747672310303211528) (lf 16577650871) (lf 16577650871))) (node (node (lf 44533509398541) (lf 1008919577168183374) (lf 990883185271996454) (lf 44533509398541)) (node (lf 9076653869361651925158) (lf 7084387493895012302902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 1044926379995160614) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 8559955859918876213260) (lf 1958079) (lf 1958079))) (node (node (lf 84626873552489231146975240) (lf 1080969473349386256) (lf 127550328799280) (lf 84626873552489231146975240)) (node (lf 1581247) (lf 1080987069696442446) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 1004411581708681284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 990868891083964428) (lf 3162411) (lf 3162411))) (node (node (lf 2214830097) (lf 963886874261880856) (lf 101162855268408) (lf 2214830097)) (node (lf 1053955576127045770) (lf 990896930509520904) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175145129) (lf 127558314950736) (lf 16175145129) (lf 16175145129)) (node (lf 3178841) (lf 8117450179329202356244) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 945837293393559572) (lf 1138821)) (node (lf 1368227) (lf 954855490448949276) (lf 891820486144081988) (lf 1368227)) (node (lf 6241689613) (lf 860288693293219852) (lf 6241689613) (lf 6241689613)) (node (lf 16175194287) (lf 120959097798748) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885787659) (lf 107214598897718) (lf 111057922768932) (lf 2885787659)) (node (lf 35737416622097) (lf 1135012670488936512) (lf 35737416622097) (lf 35737416622097)) (node (lf 117112149942421) (lf 122608163455012) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599027) (lf 828737103596027912) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570224147) (lf 131956026400858) (lf 1044928579286925354) (lf 5570224147)) (node (lf 1116998273120780456) (lf 8265069188806141919290) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057693) (lf 115461539381296) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162371) (lf 76971183046668) (lf 3162371) (lf 3162371))) (node (node (lf 85837127537679366701088780) (lf 1135039057157390352) (lf 8560199075189475590194) (lf 85837127537679366701088780)) (node (lf 581699) (lf 1080983771698380886) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 122608700784708) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 747678909252026388) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 93466273333284) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 7822284264148849655836) (lf 1044942873474957380) (lf 6715398561535624495238)) (node (lf 8781650092016033906830) (lf 1044912086343999500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 6936606350433440595976) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946296333) (lf 981880387217866798) (lf 882796790993518630) (lf 1946296333)) (node (lf 133603213598867) (lf 1135024765116842070) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553853078) (lf 120959097602084) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658419804) (lf 8117450172732132589576) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83418980732527781374738436) (lf 1116971880478343184) (lf 1044936275599491120) (lf 83418980732527781374738436)) (node (lf 35738222026781) (lf 7896161332227578953792) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008927827197329564) (lf 990896933328093234) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3522833) (lf 8560117989505461846028) (lf 3522833) (lf 3522833))) (node (node (lf 6936696433977169445004) (lf 117659019165720) (lf 846777892800528440) (lf 6936696433977169445004)) (node (lf 12027736546106338197510) (lf 12818571312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 108864469893190) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 81371108605972) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 954870333050617872) (lf 990889780730806308) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 9150566931048665137180) (lf 990902975944425546) (lf 90068884532267569981440010)) (node (lf 120410819158163) (lf 1004403881905946644) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 8559955857719852957704) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 954870336271843392) (lf 7453376409769309945894) (lf 11745222795)) (node (lf 65424633258023) (lf 1080977171944161326) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 882810541465698342) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 990866692597579784) (lf 2105591) (lf 2105591))) (node (node (lf 5838921751) (lf 1134999474738790416) (lf 108857020432432) (lf 5838921751)) (node (lf 16980123837) (lf 8265096221399022469198) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471084095471648) (lf 1044940129259290680) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3440927) (lf 8117477196528920117260) (lf 3440927) (lf 3440927))) (node (node (lf 1319055) (lf 927847081589604376) (lf 909828287583830072) (lf 1319055)) (node (lf 127556637982856) (lf 860288693024784392) (lf 127556637982856) (lf 127556637982856)) (node (lf 136905372803303) (lf 122609103372362) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490127) (lf 7305757411287486660628) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 123156241842200) (lf 990895278289027108) (lf 1122313)) (node (lf 26941189349415) (lf 1135002774884286510) (lf 115456506429522) (lf 26941189349415)) (node (lf 51132995624981) (lf 1044940126843371540) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131113) (lf 801715503818473480) (lf 8121131113) (lf 8121131113))) (node (node (lf 82208726765350394861289480) (lf 1135020366734786638) (lf 909820588183650346) (lf 82208726765350394861289480)) (node (lf 1515577) (lf 7600923349557583544374) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 122606687518758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 801717702841630732) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107389979) (lf 8043708236831480463376) (lf 115456506216496) (lf 6107389979)) (node (lf 1581121) (lf 1135039061318139982) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 107757508788287) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 76973599457292) (lf 3359023) (lf 3359023))) (node (node (lf 4362346521) (lf 1135023662652096536) (lf 882808888305942588) (lf 4362346521)) (node (lf 6241787979) (lf 105012488142856) (lf 6241787979) (lf 6241787979)) (node (lf 7315742795) (lf 14966227024) (lf 7315742795) (lf 7315742795)) (node (lf 3342681) (lf 7453376399873705295892) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1044916484659019796) (lf 1138823)) (node (lf 160535408844834) (lf 131952670900252) (lf 909834884116725828) (lf 160535408844834)) (node (lf 1695823) (lf 891817738975625228) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 127558314983528) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 117659019796566) (lf 127550328799268) (lf 10403029131)) (node (lf 1466419) (lf 1008919577503727694) (lf 1466419) (lf 1466419)) (node (lf 120960574963860) (lf 108864469516324) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846315739) (lf 828737106011947016) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403094675) (lf 1117015865977405536) (lf 891810587452260400) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 1080981570796044346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369885) (lf 12818677808) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 76973062094860) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736230924) (lf 837755296490422296) (lf 1044932977064804402) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 1117024663345496150) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 108864469598278) (lf 7315693605) (lf 7315693605)) (node (lf 3522875) (lf 6936741465019331723284) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 107756703318052) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 8043708243428550230044) (lf 990900775847329862) (lf 8486322024707295297670)) (node (lf 6510223377) (lf 122604942622732) (lf 6510223377) (lf 6510223377)) (node (lf 16846315731) (lf 630578719991365640) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940485) (lf 1116988376039227438) (lf 91267250126886) (lf 9731940485)) (node (lf 12685041813) (lf 1135026964140097626) (lf 12685041813) (lf 12685041813)) (node (lf 5839167513) (lf 12818677796) (lf 5839167513) (lf 5839167513)) (node (lf 140754468946108) (lf 909801896888844296) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10182981046451145187332) (lf 1080949682139791376) (lf 103359462211632) (lf 10182981046451145187332)) (node (lf 1423205656265465884) (lf 8043744292016778559552) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1135030266232471708) (lf 122607492825138) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3293461) (lf 7453367388276404027404) (lf 3293461) (lf 3293461))) (node (node (lf 8117414155484147122316) (lf 138549740404760) (lf 7748515317645549535288) (lf 8117414155484147122316)) (node (lf 13893165191) (lf 1004379691844468744) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 111057050402890) (lf 15638257831) (lf 15638257831)) (node (lf 3342661) (lf 801722105317441556) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 1116982327450206224) (lf 882806686598234148) (lf 4764852231)) (node (lf 12550758539) (lf 9298167905236374257692) (lf 990907372917112912) (lf 12550758539)) (node (lf 133605092909203) (lf 1004411578487455764) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 828737101985251336) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 1008913531800387648) (lf 8560199068592405823526) (lf 13892968591)) (node (lf 101717107957927) (lf 1080981569990737966) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 1004413778718703654) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 666609713080860684) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 1080963975791165456) (lf 108859436351536) (lf 14429642887)) (node (lf 2072765) (lf 8265105228598277226574) (lf 2072765) (lf 2072765)) (node (lf 1153045214564941984) (lf 105015709433912) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195173) (lf 945832893065330700) (lf 3195173) (lf 3195173))) (node (node (lf 1269903) (lf 1116998268757737496) (lf 101162318168120) (lf 1269903)) (node (lf 6107553867) (lf 891817738707189768) (lf 6107553867) (lf 6107553867)) (node (lf 15638257833) (lf 115461539381328) (lf 15638257833) (lf 15638257833)) (node (lf 3244369) (lf 8117414150532183326740) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188963496369373188) (lf 136350381572120) (lf 891820483057057828) (lf 1188963496369373188)) (node (lf 61026184060967) (lf 864793394311331898) (lf 127551134335080) (lf 61026184060967)) (node (lf 6241820741) (lf 105013293514772) (lf 6241820741) (lf 6241820741)) (node (lf 8121032761) (lf 74772159791112) (lf 8121032761) (lf 8121032761))) (node (node (lf 88520417976457) (lf 131955623747668) (lf 7453313361573549899818) (lf 88520417976457)) (node (lf 66524816023577) (lf 1080977172481032246) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057755) (lf 909832139498405930) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 909804095509135372) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698127515) (lf 7896161305839299887120) (lf 127551134302256) (lf 14698127515)) (node (lf 96718788228421268288241712) (lf 9150548947436481200212) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892547) (lf 945863686705791044) (lf 1892547) (lf 1892547)) (node (lf 3162419) (lf 882786895388770324) (lf 3162419) (lf 3162419))) (node (node (lf 6510092321) (lf 1135024762163740696) (lf 8560199080687033729084) (lf 6510092321)) (node (lf 7315480645) (lf 74774576095240) (lf 7315480645) (lf 7315480645)) (node (lf 16040943787) (lf 1044950569250971730) (lf 16040943787) (lf 16040943787)) (node (lf 3318163) (lf 909808493958610964) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 945837291111841812) (lf 286725)) (node (lf 15100813457) (lf 1135030259721961496) (lf 8560235109484052758588) (lf 15100813457)) (node (lf 6241787973) (lf 105012755988492) (lf 6241787973) (lf 6241787973)) (node (lf 8389501035) (lf 115456506323026) (lf 8389501035) (lf 8389501035))) (node (node (lf 11342520455) (lf 864780749122306076) (lf 107759387836452) (lf 11342520455)) (node (lf 96218744414351) (lf 1135009371954053178) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433429) (lf 105014769303588) (lf 7852433429) (lf 7852433429)) (node (lf 140754200477880) (lf 7231925392399170682888) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 87970662170760) (lf 1008923977362178134) (lf 882798992701292586) (lf 87970662170760)) (node (lf 16711622839) (lf 1117024661198012470) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 105015977410608) (lf 6241869853) (lf 6241869853)) (node (lf 17249018097) (lf 747674509326467084) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698373275) (lf 1080981567977472016) (lf 882803388868755506) (lf 14698373275)) (node (lf 141300197728441) (lf 1080987070099095636) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 1044942878508122180) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 81371108507668) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3482023) (lf 91264834125860) (lf 1335435)) (node (lf 10847144912192639614982) (lf 7084369465202851627036) (lf 107759924805700) (lf 10847144912192639614982)) (node (lf 100949364644900102929432590) (lf 105012756348940) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175186152) (lf 14966227052) (lf 16175186152) (lf 16175186152))) (node (node (lf 11476885643) (lf 136352529449080) (lf 120953527566372) (lf 11476885643)) (node (lf 16308953267) (lf 131955623788628) (lf 16308953267) (lf 16308953267)) (node (lf 5839151175) (lf 122609103093796) (lf 5839151175) (lf 5839151175)) (node (lf 2072701) (lf 8117414143935113560072) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 783705503086870544) (lf 846777889042399280) (lf 12013756563)) (node (lf 138001260044443) (lf 1135039059975962682) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733455517) (lf 1004410480989077554) (lf 121510733455517) (lf 121510733455517)) (node (lf 3260681) (lf 801717707270930444) (lf 3260681) (lf 3260681))) (node (node (lf 103914654638221) (lf 1134992876326060056) (lf 1044932977870307378) (lf 103914654638221)) (node (lf 15369674949) (lf 9298167939321234718810) (lf 15369674949) (lf 15369674949)) (node (lf 15571132612) (lf 990900782491205702) (lf 15571132612) (lf 15571132612)) (node (lf 3408193) (lf 828743699055116308) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 120952453464100) (lf 9463472261)) (node (lf 101166412513416) (lf 8043735265026314502172) (lf 108859436662854) (lf 101166412513416)) (node (lf 102158438002440724053245970) (lf 1004393986301149204) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 666607514862911496) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 1116999922186387510) (lf 846767994779959334) (lf 3154255887)) (node (lf 12349489300) (lf 138554572603516) (lf 12349489300) (lf 12349489300)) (node (lf 6510256153) (lf 14966226980) (lf 6510256153) (lf 6510256153)) (node (lf 1056891) (lf 1044909887320621064) (lf 1056891) (lf 1056891))) (node (node (lf 117108525670533) (lf 864783497096069136) (lf 909834881834975280) (lf 117108525670533)) (node (lf 12685107357) (lf 1080987068756918336) (lf 12685107357) (lf 12685107357)) (node (lf 778319) (lf 909832140437930040) (lf 778319) (lf 778319)) (node (lf 3391773) (lf 882782500026875916) (lf 3391773) (lf 3391773))) (node (node (lf 221199) (lf 954863182198259736) (lf 7453376419664914595896) (lf 221199)) (node (lf 15637995717) (lf 122604673597448) (lf 15637995717) (lf 15637995717)) (node (lf 15503777959) (lf 990902975072010314) (lf 15503777959) (lf 15503777959)) (node (lf 3342663) (lf 828743700665794580) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 13087604760) (lf 101162317971492) (lf 13355786375)) (node (lf 12684976269) (lf 864786797241565230) (lf 120954064437328) (lf 12684976269)) (node (lf 8929206034056095482002) (lf 81370236452884) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 1044909887320260616) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175854089) (lf 1116999922857476160) (lf 91266713518118) (lf 26939175854089)) (node (lf 100617327796375) (lf 1117024660661141550) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139083) (lf 990896932522786854) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023647) (lf 7453151215494289850380) (lf 2023647) (lf 2023647))) (node (node (lf 3825410069) (lf 7600923328666862616592) (lf 111058459639856) (lf 3825410069)) (node (lf 516155) (lf 1080983771161509966) (lf 516155) (lf 516155)) (node (lf 942183) (lf 1044938474623066172) (lf 942183) (lf 942183)) (node (lf 3162407) (lf 8560235083095773691916) (lf 3162407) (lf 3162407))) (node (node (lf 1564815) (lf 131955220398104) (lf 990893080339775544) (lf 1564815)) (node (lf 129207314768011) (lf 945860934235734024) (lf 129207314768011) (lf 129207314768011)) (node (lf 15638241449) (lf 122610311200848) (lf 15638241449) (lf 15638241449)) (node (lf 3277139) (lf 7453367392674450538516) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155659) (lf 3195235) (lf 81371645739028) (lf 155659)) (node (lf 319523) (lf 783718704608559132) (lf 1044938474891575356) (lf 319523)) (node (lf 6241787917) (lf 860280996711710732) (lf 6241787917) (lf 6241787917)) (node (lf 16175194347) (lf 120959097733212) (lf 16175194347) (lf 16175194347))) (node (node (lf 11342585993) (lf 131952335355932) (lf 108858899480612) (lf 11342585993)) (node (lf 1071961176664260750) (lf 1008911880922333248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 105015708942372) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615707) (lf 801715508247674888) (lf 8389615707) (lf 8389615707))) (node (node (lf 1812111379) (lf 1117010368419266646) (lf 909820591002435626) (lf 1812111379)) (node (lf 16711688377) (lf 8265006138411358617658) (lf 16711688377) (lf 16711688377)) (node (lf 53332555767837) (lf 111057050353712) (lf 53332555767837) (lf 53332555767837)) (node (lf 17248952513) (lf 882782497342357516) (lf 17248952513) (lf 17248952513))) (node (node (lf 33537050976269) (lf 1080987065535692816) (lf 7748524321546269409330) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 1135039061720793172) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876069) (lf 122608700719172) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 7453232284685629177876) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 93463857414180) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 8264979100320919928860) (lf 990899677409542212) (lf 100616656707719)) (node (lf 999912930287337614) (lf 990896930777956364) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 630578717843881992) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 864786796906020910) (lf 7785512996) (lf 1155085)) (node (lf 102816619585683) (lf 1008923975550238806) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553951430) (lf 115461539381284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366077) (lf 7453367386077380771848) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1220629) (lf 963849490866044944) (lf 101160438923312) (lf 1220629)) (node (lf 9224227824150619963546) (lf 8265069192104676802624) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218653) (lf 105015306485810) (lf 139103322218653) (lf 139103322218653)) (node (lf 3408145) (lf 828739302619283468) (lf 3408145) (lf 3408145))) (node (node (lf 121506572181645) (lf 105564391079960) (lf 8117414170323392626744) (lf 121506572181645)) (node (lf 56630687948871) (lf 9298276029010826690656) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 1044943972181205062) (lf 7047274567) (lf 7047274567)) (node (lf 3522881) (lf 81369229557780) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 89619861536784) (lf 882803388063301668) (lf 13221601413)) (node (lf 1400875) (lf 8265105201110486532124) (lf 111057922818122) (lf 1400875)) (node (lf 133605092925651) (lf 860285395295158292) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724918087124272316500) (lf 666607517010395144) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731956871) (lf 1008908582051905594) (lf 8560172046994641551398) (lf 9731956871)) (node (lf 31339772796967) (lf 7822284274044454305838) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549291054145634328) (lf 860288695038050342) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1007727) (lf 945830695786921992) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 1008898685172187152) (lf 107759387836464) (lf 1237015)) (node (lf 139100906021021) (lf 9298276011418640646208) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827023) (lf 945860937456959544) (lf 1827023) (lf 1827023)) (node (lf 3522845) (lf 891789699281633292) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614215221262) (lf 131953878056984) (lf 8117477220718175928376) (lf 86441664369572614215221262)) (node (lf 15570878660) (lf 105012487651336) (lf 15570878660) (lf 15570878660)) (node (lf 1621361843598311524) (lf 1044957722653294666) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359055) (lf 828743702544842772) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 116561319460888) (lf 909830483788398628) (lf 13355901063)) (node (lf 12617859212) (lf 1008901985317683246) (lf 990907374527807570) (lf 12617859212)) (node (lf 7852433491) (lf 1004418175557320724) (lf 7852433491) (lf 7852433491)) (node (lf 9150697582724241866934) (lf 6789167505832317108232) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 26940249612297) (lf 1008919579315667022) (lf 1044926380263669798) (lf 26940249612297)) (node (lf 9076653869361651925142) (lf 7822257256844736544822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 105014501408806) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 666609717912698892) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269787) (lf 9150449830861283524624) (lf 7248412720) (lf 1269787)) (node (lf 1564859) (lf 9150593980134220103758) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 909834889686761540) (lf 1892581) (lf 1892581)) (node (lf 3195179) (lf 990868891620835340) (lf 3195179) (lf 3195179))) (node (node (lf 4362346525) (lf 1008922871206674456) (lf 882808886426894396) (lf 4362346525)) (node (lf 1053962173196812426) (lf 990866691188293640) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712016041) (lf 7248535632) (lf 16712016041) (lf 16712016041)) (node (lf 3211609) (lf 8560172037099036901396) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 8560280123490093989908) (lf 1204357)) (node (lf 1400995) (lf 963862689703706652) (lf 909834882237677636) (lf 1400995)) (node (lf 7315431437) (lf 882810539720867852) (lf 7315431437) (lf 7315431437)) (node (lf 16040943823) (lf 120954064461916) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 105564391891008) (lf 111058459639844) (lf 5033271307)) (node (lf 167130062790702) (lf 954876381975183438) (lf 167130062790702) (lf 167130062790702)) (node (lf 121510330671253) (lf 107764957872164) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599019) (lf 7748461248061741924360) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570256915) (lf 131956429054048) (lf 93466273873962) (lf 5570256915)) (node (lf 33539064487979) (lf 1080980471284400186) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369941) (lf 120959097602096) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 945832893065068556) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280084) (lf 9298275985030361579536) (lf 909824989048946738) (lf 85837127663781805736280084)) (node (lf 614467) (lf 1080987070233313366) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 909835989198389318) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 747678909788897300) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 97859890708516) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 8265006121918684200988) (lf 107759925035076) (lf 8486322024707362447522)) (node (lf 6510223439) (lf 1044957718492545036) (lf 6510223439) (lf 6510223439)) (node (lf 7718199347) (lf 7231754255613330292744) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720907) (lf 1008901984982138926) (lf 891803990382477350) (lf 86321394720907)) (node (lf 8929061901273685835922) (lf 1008926174573494362) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 120952655151140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 882780301003620360) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182981046451145187346) (lf 756690508969115664) (lf 101162317971504) (lf 10182981046451145187346)) (node (lf 68723839311931) (lf 1080980471687053376) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 1044940128856637490) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3178773) (lf 828739304498331660) (lf 3178773) (lf 3178773))) (node (node (lf 8117288054694580748428) (lf 123156577386520) (lf 7305793459875714990136) (lf 8117288054694580748428)) (node (lf 12027736550504384708614) (lf 107764958093380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 108859436556358) (lf 16040927463) (lf 16040927463)) (node (lf 3227973) (lf 81371645476884) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543577607) (lf 963877532305375248) (lf 97863783039012) (lf 1543577607)) (node (lf 12550791339) (lf 9298140883638609985564) (lf 1044946171472969802) (lf 12550791339)) (node (lf 133604958691475) (lf 882810540257738772) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147479) (lf 666607518889443336) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 963877535526600768) (lf 891803991053746214) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 9150512897748741242926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 1004410480183771174) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 1044909887589253128) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 1080959577744588816) (lf 990900775847247920) (lf 12282159251)) (node (lf 12953559197) (lf 1080980472626577486) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 1044936275599810616) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473695) (lf 8560199054298754662412) (lf 3473695) (lf 3473695))) (node (node (lf 1564833) (lf 954868679756480536) (lf 945857082321141816) (lf 1564833)) (node (lf 15570878600) (lf 1004403881100640264) (lf 15570878600) (lf 15570878600)) (node (lf 16175145191) (lf 111063493148746) (lf 16175145191) (lf 16175145191)) (node (lf 3539279) (lf 7453331363877431509012) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9739988966106397196292) (lf 123158389325848) (lf 1044938474622779428) (lf 9739988966106397196292)) (node (lf 26941189349391) (lf 864791195288076342) (lf 1044956067077619804) (lf 26941189349391)) (node (lf 64327135158341) (lf 1044916484390510612) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 828737101985349640) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82209907356971112272592904) (lf 963886881576763476) (lf 93463857463338) (lf 82209907356971112272592904)) (node (lf 35737953558553) (lf 7822284278442500816950) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 860285396771553322) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 828739301008506892) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 1080977169930895376) (lf 120953527566384) (lf 10537361555)) (node (lf 35738222010417) (lf 9298276019115222040654) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876131) (lf 107764957970500) (lf 1876131) (lf 1876131)) (node (lf 3506479) (lf 81367081975828) (lf 3506479) (lf 3506479))) (node (node (lf 6509830169) (lf 1008923970718318616) (lf 882808888842813500) (lf 6509830169)) (node (lf 7315529803) (lf 74774039224328) (lf 7315529803) (lf 7315529803)) (node (lf 7315742763) (lf 990907379560972370) (lf 7315742763) (lf 7315742763)) (node (lf 3359067) (lf 891794095449096212) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1044916485195890708) (lf 1204359)) (node (lf 1315106069256880132) (lf 1116985077034582044) (lf 909834884653596740) (lf 1315106069256880132)) (node (lf 44535523139655) (lf 891789698409218060) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 127556167565416) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 117660831776854) (lf 7248412708) (lf 11476770955)) (node (lf 11289920813158002606098) (lf 131955221135438) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 117112082825364) (lf 108858027065380) (lf 117112082825364) (lf 117112082825364)) (node (lf 16846315707) (lf 7231970428395444469768) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 136355549307000) (lf 97861903990832) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 1080983769819332666) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890978005) (lf 7248535600) (lf 123709890978005) (lf 123709890978005)) (node (lf 3318163) (lf 76973598965772) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 864776894657298456) (lf 97864320155698) (lf 86322065875085)) (node (lf 1663171) (lf 1135039061855010902) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 108858027147334) (lf 7852564549) (lf 7852564549)) (node (lf 3277117) (lf 7453250299084138692628) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 108856349163556) (lf 4630618117)) (node (lf 101716168335497) (lf 8265069172313467502620) (lf 1044943972181082182) (lf 101716168335497)) (node (lf 1513262256791076880) (lf 76973599350796) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846315699) (lf 8559919828922833928200) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537279629) (lf 1135002774548742190) (lf 801732000922091558) (lf 10537279629)) (node (lf 12685090965) (lf 131956429095008) (lf 12685090965) (lf 12685090965)) (node (lf 8120967255) (lf 7248535588) (lf 8120967255) (lf 8120967255)) (node (lf 1153060609606779068) (lf 8560199052099731406856) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10537312403) (lf 9150287701274697891856) (lf 990895278289027120) (lf 10537312403)) (node (lf 12953559227) (lf 1080981571198697536) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 882810542673657912) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 882782498147827724) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615890572) (lf 864786790262095896) (lf 8117450199120411656248) (lf 8117414157133615890572)) (node (lf 15503909063) (lf 860268901815189512) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 122609103142986) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 6936804515414115024916) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 1116999919636250640) (lf 891813885987192868) (lf 4765048839)) (node (lf 15772115115) (lf 1117024659453181980) (lf 1044950569250865232) (lf 15772115115)) (node (lf 8929206034056162730178) (lf 909832138022010900) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 846751500763168776) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 131954281570368) (lf 909818391442309158) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 9150548926545760272430) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 105014501179430) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 666609713886167052) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 9150404794865009737744) (lf 111056043720752) (lf 14429905047)) (node (lf 16980091037) (lf 1080981572138221646) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668512) (lf 122607895478328) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227941) (lf 990868890010124300) (lf 3227941) (lf 3227941))) (node (node (lf 1564827) (lf 1135012667535654936) (lf 101162855039032) (lf 1564827)) (node (lf 7181295691) (lf 1004411577682149384) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803301) (lf 115455096930384) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293521) (lf 8560136008302017871892) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1188963496839159814) (lf 136352529055768) (lf 909834881834975268) (lf 1188963496839159814)) (node (lf 25841409253391) (lf 954865386858905658) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852499029) (lf 81371645861908) (lf 7852499029) (lf 7852499029)) (node (lf 136905775456441) (lf 990866690986606600) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 720655664502898824) (lf 1117009268907638868) (lf 828755797172748330) (lf 720655664502898824)) (node (lf 1405189058262908952) (lf 9150512902146787754038) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 53332555816989) (lf 990896932791222314) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050873) (lf 76971182948364) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627475) (lf 8265096187314162008080) (lf 7785513008) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 9298122900026426048596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 945863680263340100) (lf 1892515) (lf 1892515)) (node (lf 3195187) (lf 909808493555646484) (lf 3195187) (lf 3195187))) (node (node (lf 10805813393) (lf 1008926169741606936) (lf 990895278289190972) (lf 10805813393)) (node (lf 5033730061) (lf 122604674252808) (lf 5033730061) (lf 5033730061)) (node (lf 16846250187) (lf 115461539594322) (lf 16846250187) (lf 16846250187)) (node (lf 3375457) (lf 8117477200926966628372) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p33525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe361b6838c87130db41c444f58a9613d2278c54b09e113be2a584ee89e7152c279528f873e4a3a2acc5490ab1155e2a485568abb15242ae5373873a4e6a2c5c58b26e54b162a692c4a59b0dc4966462d842a18b241ac10700d208e23a1c8350e850a3e11a823b0b820a3a3a9c753039d4e9e02183a48f1320d43c453a58c2a18929d1c64f27430e943dd882ea1d704443a34f939f2643aa9cfc201071d4e7639e882ea73701c42e383c4a733086434d8695056d4e5e06c80d5005d0e961c983a4a51b060c9465395a716188a866c46f090e120c7f544638742118a7c6c48709063e327c9d3951f26123c866539588f611dc7c6539383de0cd49c8c171032d48a623d92288e9f1ec43a7538f898a12ec557538d8992131425d89f6a7171844307858c93574e2c4d782f913554e2e17e82fb14ed4e262de85f0a70f019402480909eb70ff420b8f5aa70b3fcc238922ca707406c918847924dd4e0636a86dd0d751d1e1c9804302721d1c1d244638c82118a53dca7b13754dfe1d0839b093d4df60bc80bb03694dee38086bca6f3153433483bf096943ae7cb90eb08f2434a9bbd1511f6e11e48ba44638256118a9bac39f0c0616329b9c57d004608ea196c36f065929ee54982f714f54dc60908464a6df006c0118090a6db007c048536b80ca08ea2e2c5c50b821bba9b4c25706550a7e109829ea6cf0e840908462a6cb1a6c19653638742118a9b0c5af00b6173c9afc07d103a1ca63fe8728a6bb08542de8236a6b7031c141432f86de0cba9acc1ff017e0412148c37305214d5e1b6820107114d562ca85cea6a30a3430cc61d0c321632269c4a709a5157e386855e87231c441c8534fa69e4d447a183fd1ed94d469a7935107f63d1a9a9c59507494d46200934f9eb23d542098f3ca69b4d3473b80eb1e194d3607680f11c653e6e7d381651ced39be73781651f354d2e36e86d30d154d2620183ff245d4d1e108809904a51eee3fe87baa68b044c020847b258e201e96081388e7b1ff439e47478f7a1cfe3d1873e8ab71bf419a81ef02ea0d9c3ff8801100e211c41f88090f2a1d1c3d6855b032e49fc14e812f05ea0b1294cc5c725314d0e1b6871104120e329a0c71104120e3a99fc0d102094cf6382838ea6771bdc1bf5339840a0e3a362c0bf01761b14034802ea66f166499ac037043d4cce3b6875aa6634c2c37f86eea65f0e742a7854d07894cb61039306a64b1c44992532b82d605947e0532982ca121c09c477d81320942084c8370ef9040e08481d502054c9e0b28faaa64b1524104855e8203034c0805323a64616842ce9236a647421c2cc9088a6434c84912859f24d94c862cc859b244d4c7e095846685af0da416b531d8e4a1ed298dc39d00d603741e2531985ba4a6298bc0a107d54c560be817907d51dd64238774a627075c0f38100a62315042aa8195261f2004986c83f0e8d4c2e34b86950b194c26102930781a2041a982c5fb0c4108e610a8238a60702841f65299842a4a62980d16f07fa457a97bd301244a4bdc90b5301a6020ffc1fe8f62a603493c20b8f50a5ff17fc1f683e9004e1a742c652fd9d623b241fe8ebca5f70db41c852f982e6137a97bc40507fa3cfa957c54f01ba4aba97ac0a107dd10c61ce8291086201c41e252f38d3a114c27852f18a520d8436152ef9d623b2420b8e3ca5db4bb491284151ec54bb620984191e7d4bae7af9265082e4882974c0d102054b8e2a081fd25c61554973c7ad1012201a972c205020d4b8e0fe83828ab71a4c0ba831c837f1524296855a837b06f40e881bea5c316d402f83b6a5bf087c96ec07b25b71d74392c8390e494b6630a8628a5af081c38892b6a5ab1354346c6a70a751a2634686d50d114b4e356848d0ca14b46106803d04411ede3db88239066208a967c6af0ca14b36336815f05dd4b2e2c3857307554b2623d811302754b1e2d08220a58b19b40af84b2a58704ec960c7610e77209439d52bf8c2618a295ec1d503a60a4437282f0a577185414852b983b2074c25986ef089e18042c652b78a92157a95ac39f256918b62de824105c601b411d46278c4e1b5c31652b58c0602ac1f652b38ace173a956c5650b99001e003800525594ac608e811b03d14abe30f8430a5130dcc14746c5833e069405d81e902364a22361c6c30da61b12944c215018600bc0cf81a525114ab631a829ea557153c21847c58ed61efe3fe87c48e2f1c5c3df52a9800e00042d882248f9b209c3e647e78bee17d4816476d906e1db238dc71b0fcd00260048001254f16bc1da48178b9e1c6638c88168c93173c2b386488f071c6c3c147c18e321f02952c6751e3d4a8e33a85ce8f9300dc0198efe8ed320e43b4428b86e60a2a38fc71f0f9141ae3b488390edd1e067be905d057e41aa3b3c8370ecd1dc63c088330ee14a864028731904e1cc294fc15902ba00ba94ec15b02ae00ba1c7c36d071d4a6e34c817d09e14a66038823aa52f1e54423883a87030d941c040838106022401752958db61b5c12c828ea527131c26284b913f54a462098ec4a51f05e40be83ee843f083410f528d8db61b4c12e832e91771b6c369817b0659216e47188bb052a216a945c069251301b40f45287809e0eaa942c46d08fa4042941d281250600cc01b8edca5074a04722803d1c514a0601a803b008238aa93fc1fd06fd) (ReplayFast.packedGroup 6 0x518a9f3d3e7033151b63a6879aa7d305c434893e9033151ae12c9288a8d30d9c3ca8721063a053c14e82eea8cf077427954658e322032a30c229051a0a2c3729460a8c708a4148946183c60bc2a2fc44d2589501e1a09406a8bb095c9dac0dd276950061019400a8b7080c1c8542986de50a29b4c04926d200baa2cd3690121515e0ee8106a8ab081c1c844a98f4605cc34781cf09521372a29c3bd085d51469868198a89f061c1965301a6024522a26c2070e064adaa25c3bd086506560988194a89315c497a5447870251160cc94438e9a1eb2a20d3ff074950fe0ea92b6a87b1c0496c5407a816095c1c781d103aa501aa1dc6df27d550e63879338a78b1c0c9e25437849e500e0b8940282f305dc0bc802ea8070ce4a01533d840a4cf2a1ac7f90fa150ce36a82f0a86305dc0a081b8a85f1994377542d87ba50ae3068424a8531a7c196863b0ddd509e10094258e1e0e3aa11c5cf28431c643ae541f82a20b62a0ec6d7052150260bd9408a837180413254198d460cbaa0bc6990a421b02a0ac171066a0662a09c33b0dee0e029f8c1ed281a0ce49f85411818e0a5407c540f853a0b5aa06c5150dea1552a05c2570da61b5c19781dd27d5502612b9407a7d61b7c197540582e2500e348831ea8031c342ae53ff8eca1ef29fec69307ba137a044c089017a040a9fdd29d05e14fe60478102a7ef1a9427a53f5817a02e401753f389ea13cc226853ca7e305c428a81f110024c3405a8198a7df013406153ed819e041a9f5c25725114fa635c93e78e9e210a9f2c0d3020d4f8e0ba84dea7c3099413553df849e09aa9eec0d126b14f6e1dd858ca7b3019411c53d78b7a08e29eac203256d4f4e0be84f2a7a3061c35284f2a79f0ee421753cd8262065a9e5c3b908664f2637284b48e671ccc3d653c781a24a229e2c52f27754f0e06893b6a5cf4b9c2aa53c188123c3a987c199261e15529dfc2070ab94ef610392b6a777080c2ae53b981a2095c9dbc61525114ed630f9288850718341415377a19a4dda9d9c0f703321cc43a553b18e361ee29d7c68f09b908261b68208a75b1eec3ab53ab8e421ffa9c2c20125f54da6030806303d1204e0e78812a6b7184c2195353803a02429a8c59f27454d261dc84b4a68b1a3c41e52bb8c2618aa30ec291257618742f8533b81aa0a2a994c04327454c4630a828c8f3b1e7440552b9842e4ae2362c04d0d8910c61b984308ab713fc2ad46498b261922147c215051d4bfe1b99350a5f307c498852ed806e4b7a975d0cd27094b8e01a9328a5a7166496952c78b424b3a95ec36525c54a9e97692eaa4ff10149a44a7b80724d4a1d5c39f075521361b5935a90970dcc9b44849935629ea423c3652675211610693448efb17e43be483f8e1e18a241ec54325f120e60eb92bc906f0e54953483380824b1a413c5a1043d20261cf92fe8ffb1bfc35f47fb8b2e087a10dc20d04350e0e1b2838285030dac14042538422094a12ac21104a90946108825087c30e5c1f045558a8215521d8c39507610ede1ca83b685b30da416c4227841e089a112c20f04490a0e1b5828285b70da416d428586d60a1210ec20d04390a8610982a08f630d9493f437f86ca0dfa1bec36506f90dee1b2837a888f0e6422343b3872a0eca1dac3950769110e1cc844288970e6422544458732111226fc54309bd10962a384248f5f1ec43d7479d8f621e7239ac7b10e69073e40481ce8e9b20243a647d590121f523d1c8090ff51cce404873280231e8c00847a18f461e823b2c7a30ec91cae3d1872a8e3b1ff438e47f38ffa1fca3efc7fd0fbd1fa63fe87e88fa7209c3e9482d907e20f23fcc83f0ff11e5e41f8796901f211c4074721908e1c823fbc8470fed1f3e42387ce8f2b211c3ca4787908e1e1a412c82510591fc641287f08f3f20943cf4791904a1e423eec8330fb91dee419877a8fdf20e43f747db90721f6a3c7c8390f1d1de641c87788eb320dc3ac4715906e1c523f1c8370fc51b4642486d090272134368481190961b42407c8450da115b6408856c901b203c2b64759901a15b23abc8130ad9073e3ac81ce8eab1d5c0e747518eaa073a390c751039d004639080108e3b1c7400847158e2a0042110c20d0b320882942c051092e4e6a18ec36706390c7e1b3831e89bb150c26e44238a8e108a213c547084d11261cc84488abf121494243918a92157a104c20907214dae10a936aa50f0e6c9435375842e4dd29b2c36f26c94dc61d09370a633171c98c53478bf24d1a99fc205267d4c561cf9314a62f0e7c98b531f8c824c7a97ac39f25e94b462ce92d0837f080c0df5303873e4c0a970c39525c14b2e02792caa5e7152c97952bb86e64aea94dc52925350a361b9828c85270dcc14944358a9e10d29d4c39f250d13b62a584eca7370e6c1d543f1873e0fc21f5c39f07d50fa61cf83e8885f153c217442d8a9e10b2219c54f08650bb61b882ec85e30dc417842f386e20bca22fc3a108bd0cc61b7833086570dbc195432986de0ca211dc215047508de10a8236847b085411e44678742119a230c3a108c108d610a8234896f153425b44b58a9a12d2259c54d09650bae1b882ea85df0dc4177529581aa4a5215bc219056d099610b8264878b0e741e243ed873e0fb21f7c39f07dd11961d08464895f153425744b18a9a12c21c5c36d0715)) (q (ReplayFast.packedGroup 6 0x1574376862b1a2e03c44bb898f160a262a66dccd303ca1b8c36d81df0dd24a1424a84f109664dcc66a8cdb1bee369c6e284a7083e2d7c66f8b6119c717a43414cdf9c2a0dc41b9867519be382c120935c99bf385433c8d5299b710341fa8dd099ab0dc41b983e907d615e400e823c99a71bb40f3837106e610cc1dd83bd0479094e1298ce719be10346774c45803a030a605c765043d094e1298cd519be1024677425399be094c62286ed0db61ba49428497199633cc2b88cef19d6188c20883f71816336c97a84e119c61a0c23786751719333e0b5807c999716949424cc9a882087a641c5af0761094ea9b82529793138497a4253aa4e320c02095410eb61d8c3b081090e7a209409d8139179233cc12981ef19921944327833b0dee0bf4669837f199e1ea415c87891996530c14f4bc999060104a9395410ec61cf409c85a30b2e335467583cd17915506a7e8c82aa7f059c09c5537890e33ca129cc8304a633ac2cb95370082087c3b0882519e63324a9ec675090e193aa9dc48f074954de1298ceb19e619d4641825319d6165c10e8761104a3114a9b8cf319920afc669864b0d5e33baa9cc761104a192aa9bc2530dda1b6c1b695370c4a2a42a9bc24904a7320c129859d19dd094e1298cf2999318d46648ccaaa4f044c0888ce32a66332a129cc8304a6010410f8761104a1d8c39e95272a6e332c0888635090e320c020837106da193c09c8671062a09145e4c165179154de64182530082087c3b088250eb61f8c664953319c611ec42281132a6b193ca96c4c3088d549e6418253025e333c163953319c621140b18bc92a5a549c605553386de0dc4a98c12b0c820adaa96c3cd19aa102c66f55279906094c0209527043e333c3b08825025e0b1c664952caa4f11a42478cd52a4b16949434cc986de0dc43178633056e04ac6714253990631141298cf30b4254946058cc9043a1d7c3bd804d06b633bc14d80e10186028466d83f719bd5496622952519dd208e05793de84a7320c1b7837104a6332c15d811f199e33cc15b85a10c5e208ca93821f0ec22094a96c6790c9d549e6418037008a54c45e4482386de0dc408f82b70c82338c2378cf284a754b412982452a4d1dc6411860884a70a741614003800600141298771054154c61e68cd4aa4b106420b8ce719aa1694a92552f96960bec57d552daa5a549e6778cd30dc61b6c1b6952719e554b66418cef179200dc10d8761104a334c37186db06da091c1888cf30d7a18d496386af13be13245a7552ba73a04e2a94c139273a193aa93c6bd0d5e2a52a92c417250a3352a91d2ab0789548609c92c10ff5547e2d7805b076d547602081392582087aa8dc6db0dd21a2a9aac5af26a9546631b8119088d545e36d86e90d0d545610f864f2a2720943b055118c6a193aa87c6db0dd21a0aa86c37106e6542e0328234aa130d9c348880eaa0f1e1c3d253ffa7fe087aa82c217042a0a32a81c45d096d540638385eb0c491ae634886b8a9ff0ab4163546b805e4e5ca3554fd8082086aa7dc0b503da0662a7cc70d277d53de944829104b608b42c654f58aba53ce36a84b4a9e31b5c95b54ef819650aaa76c6d529d71b9431254e9806e1684a73c07d29cb4b6c10f54e3830e1a9427854e18dfe1a1aa6fc7090d0d534606680cf005d533e29694078e124eea99fc1710d220c72590c66b05e52c1627d83dd086e492a1abc357071d162e10280d10b16533c944458b840a524499f933d01a2093ca68822329ae162c05f8267280e4d041c4830317562eb452c8b2114062c1419c940529861e663c48798a9bb14749f4458b840a5244a6b94cb0b1626e2a6dc205297d53662d183a4a9230c3c38592fa8b17132c2c5933f049e02bca6b80bf280e297c0fb9490a7d30ce49f45491964a0ce452f8b250a2a50140b89490a9af0d44a1c458b840a162c18194bea9ab132c2608ba0a9a74a7401782a505dd534614894cf8dae2c7a984c2a90659162e99f94cb01a208141a8838f0dae0a44984836d0db2011c2c58217013e0194017812925321c2c36a933d099613042578ba0a99b4a7c25a54cb840a0c34a5f54c989862e6aa63ce9b02ca3f3aa62c5090a062e2aa61c2fb02a2530632c82d8a97f0d441c454bda97a47ac33c927ca97b19d433e91eca977130c2648b78a973057c25b5219a69e49fc90c841724a904a6094812503d152de22a8538a96b2a0c5639405143952ce288851309f6295aa58c44d095d52be226849ea95b050c0174b1f86a20e3a347c6910d1e2c7aa55c30d0dae4bea99ec355267952a6101852d0ab1529ea538991086e25e2a53c43d08722dbaa25c0db0c26512aa52c6d30c51528e4b7843b16655286a4a8baaa93f187c06e8432a93b0f241e3824aa9370f241e3824c8f2f1e5c3d35499811e041aa4bc5ed0c4d525621b8b72a927264c21e8baaa92351b40cc40f9816a07b421e940d254203e2a47c0d904660a423a8c44d09651d0e0b8836703da523c0c980e501d21d443a1816ca91f1d243a287430e42039c0b654798c3e51e2a46c28b03c60bcaa45c68f0d715226a368196a90f144428e8a5aa90b055c17554838fa62012a40c15f096951fe06480c715ad51f69cb8290a8f70e841cf84eea8f30374148547782f606e2a3ac18103d151ce36986d709e651c60ee92aaa8df0c2497d86d50dae) (q (ReplayFast.packedGroup 6 0x2fc411e85790af60adc012811f04ca31046438043042217dc9d683a497e30e4c1b7837106e6015400e801f00ca0adc5e1858114f609943d98c8704222fc2494c3a512521ed2645cce71a4a34a46458cfd808a33ee63287fa812f025c6778d8699ef027c1324cf3836609a2677ce19081237a204bc09719862f74627cc4f043933ae022897317bb339c1b883730b5216bc11e806517b9025e673809699b7011410f87630eba1ca43dd8719074a0dc41b985cd0ba616a411e8055099201f2669c579047931d601c85af00b61efc39487bb076e01f425e83a498e300dc2a94c658b5e313a62fc0370eb61fea613c36f06e62f3630180ab04c925ce627821e92531c642e640979b2236d46618045012d154e2a987bc812f16bc02d821f0eb61d8c3ae87170e521c641db807d0986173a04ac25319ce0dbc1b88373012a15bc2c785710ae6169411e8055003a007c0328265056e2f341d380971b6a387c69d8cc31c4634041ca85af042600dc2fb821f0eb61c5c3ac83b70c6e12949b18e04812f0dbc1b882b706e6099404b8d29191634dc67b8d39072a16bc10680370bee087c3ad87170eb20edc3198972812f0dbc1b882b703ca1ba41098635096a4d8c04b8c27125211bc6d04c278cea0dbc1b982650b5e309c2e78c8717e2205204bc6351b5a32e46fd8037094e11bc08c821f012e111a5f8c5af072a1c5c3ac88370bf217dc20e83ed1ba12f463ad821c979b2fec5fa8bdd17e22f0c5e68bd10bee0e542d78675041a18d4a3285ce989f50842e64c498bee1d62613c5af0b9e307640f8c138eca2612494cdad193a34a46da80370c6a19d432795130ff5249e009939a8aa71d943fd4099802e4e6a04ac2530aa6025404c89271251303e08880b3273a4b8a059c59301652f8e1db8567088d2f8638d87c29313165ca1187fa930b00dc3fd492999ce0dc41b9892926ba0f5a494cc270752339c6ce8be300b6079c0eb837106e60f5c2de8241020e32a411e8d4b006e00740b5807d01861c940a4875d29fa3192493c55319ce54341e6823f1b3a37a46a58ca90b5e19f43e9c5970eef173c11ac81f0eca087204cc2530aa6025467386e30dda079c0ef8099250a125427882348eab130c2658984863b262449a84c1132102661298553012a02bc1b8837301324d741e685ed18ca2f8c9898d1302ca03a4499409981323192142c6db06e21ba41b68be0831b164c33a93608133094c37686db0dd20264a86823f0c5637a46a5868b02ce19f4504409984a602645f88ce717ba16bc01d8bc30b2e087c3ae87190b9e19d45fd40998076094c234809902ca304c02d807d0e461c9c3b687170e76303c60e810f021a04f40578363031a063c05a892712520a1441b8cb8850b151c065860d18661d543bb878b0f361f4c14282db28561b3418e93469253079c0eb837101fe24a2619c5470196073a493c1e703ae0dcc07f8926983b00ec09c4c0f8076303a609cce71939303e088807d0e4e1cec09c4c0192520be449542358866378c66a84031b750266673837106e608d411e80550132059401d807d0e4a1d743fd4099807636b40b2809900fa1584a7242358b5208d404c8dac97c31a0c18a409982ca016c1ca803b08d201f43918717076e129c6fd9533013234da11ac57b007611a411a8be10ec61fea5f0c05b00762ee6394871d82ca01f211ac36f06e2059411a8d29056e042ca90423582225482059c6352a790266106811101321fec10f85a11c3d02663ad87630e2a1cf4059813a812b339c1b786ed03ce0dc41b9939b0026005400b803100a2012c0278235047a15e42bd85a90bba099404a843307d9025e3f48762812b0dbc1b882b703ca1ba404c8095072e025c5f08bb90e3a36b467d8c9d1a52165c10885f9043e12d43ad93630eb218dc6d04bb9872e0dbc1b882b703ca1ba45e18bcd17e22f4410685f90b2e12d410f93630eb62ee45f34be1872e0dbc1b882b703ca1ba463a8c411892313c2cb820d0bf212d410f93630eb631ac5dcc6370eb11c7602d836f06e20adc38e8c8719160844088871502ca1c8c03e471d80b60dbc1b882b7041a1c7438b8715076e044c0888973894a4d8c698471d8eb653f22a9cce706de1bb40f3837106e610cc2a9939b0026005400b803100a2012c0278235047a15e42bd85dd04ca0fb415b809907f2025662f8d9719fa2f846518d2d072a084404a805b02221c74a7e40999866300460e8c1318462ee46038c0f072a084c088805b01321fec38ec71d0ec5154e673836f06e20dcc6698cdb0aa631c49ae85bd048208f400e801f07da1604496c2b7058d154e66d86db03ae25cc2ae892d07ea154c6388ce786e20dcc66fc5c700e208f22a9cc5f03ce075c1e68be1020e34342a9816501e224c24b9ccdb19a607940f386db03ae0dc4374837309224adc259937318e24d741e682410bde041ca5389730cf2353c5ea8d471a86314c2538165083e27824b9c1d703ce041c6908e051bae36d45fd80f1094e107c4b94c718db6075c95b8cd30dd21a0c1eb950d011e08fca538c710cfa19e470f4c719aaa19d46ae492d9b8a337c6388cd303ce075c1e683c717da369c0838d1702ca107c078892c99bf0dc466f92992a1a0f5a66fc1e703ae526470586db03ae157466986e919be2fb411f868b1aa619f4a534cdf83be1b8c27986db03ae) (ReplayFast.packedGroup 6 0x20a441781090f76001c1d24d31842a09221a4c34926c91d563aa831c9a5b164ca9e4c6b8e7a1fa46354d2980be0892686c7e90f093406a75868299fb302c3f54cfb8cea1332677c5510a7933ae34c84ec99b7083423d86330226211466d883299cf4b0c10f4cdb8eb61d843f188252a6933561068832999315e411c4cc38c060fba65ec59119f532e61358271068a0992657c17d09e9328e16e823a99271a6c35e4c578b5e173a60bd4050dee1e5c1bf4c07857209325dbc80725a12b6e0b28ebe959f1b7436a86bc8ed319b4a5c46ab84ba060c194439382320a841c9821e86371da43ae42d589c24dc2169c04529b109ee19c8650841f314c13d820f08d20d8a13dc20f08d2314c5f6807b1a4a315c56782d305aa0b246038d8b1b2201045f68d250222305c1338cf9043e1d8c39e813b027207ac3af877b0ec220943ad810906662edc03d863505421944969831906361aac6518d0904f60a5a567c1110082288c6c8420f98a6324c657820e9447168431a821f053e0e4e084875a841f305c1338cf917da349462b8111066601ec107837306da32e465e8393159e36441ad835d1066362c5118adb0eb607bc356810919450e4e1338cf9072601ea65ecc57090e364265cc6351b2132be6578c52996b1c843d24caf86c612142418c7c995307bca234ca3853e0a8416783190332510c4234c9d82323272616c5a31859327631b8448977301142d18bb9043d30e61fe8c3899272fb41644c8f859e0bfa645cc271ade0fdc6bb43638b462fd213dc07b06c609ec13e8812990f1bec1c14c758e8a06625f6cbed18a7314c64b4c6baa5a04e2629ccbd081232a2620c76704492fb65f685a3180f16846c84bf188e254fa5f6cbf117da301c617c48517e930b6022821e982b005c01280c2980f011410f87630f7654cc635846d07492fc65f68bf118ad2fee23d8633259d2fc602095331afa087c3b088250eb61f8c0898d9108f618cca9a884497db2fc42c082bd17f6305c5f6826897f754cc5ec8bf497db0dbc1b98cf697b3120c2368e0497ab19dc3274bc3808a51043fd4bbf808a1fec5dcc7630f7612141d2439384ea3422001c3170005094e2d785cc812f4b6ca7e4095822604e203dc25306e20dcc04a809726ba090c5dc807b07262efc022803917852efe66185a3043e1d8c394837106e616f411e8055177e01f41b8837326ba090c5fd4bbf86e20dcc9ae824302d62fea1c9cbb906e20dcc9ae824319ce35a464b8bd9006e0e4c10d47a18b0209921c9c7630e520cf60b5877680f72ee41b883730b7a08f400e805500264d741218ce700f60cf42cf8393193a2f0c620803902c6123c3bb931d07490e4e1c9816b02ce2efa3cfc6710c9d0e4e2cf8045043e1d8c3dd872900fa54ec5df433d992e2f646848c570b4200dc0b1821f0ec61cf4394807701c203a460b80c3031621140998d7d022254cc692407b97720dc41b985bd047a007402a801326ba090c03d8c9717b234242d08037043e1d8c394833d072603840748c17035e030a19ec5a117b200dc10f87610f3e1d8c3948d09003a01540098d830f4205ac03b80e10186062c0d6833d1ac11e862d08bd9006e087c3b187291a12015460b80e9072705ac03b407b86e20dcc2de823d003e007402a801326ba0904121859f07261e84234848908ee32d45f68d171bee0114a99821f0ec61ca40a6807b058603a40d68c2e8f43167c5ea8039074a2f9c3de80e10eca1e8460a821f191203a46034c158186062c0d6821f1926322465a833d86ee1ac419e4bd58b3e30521c9c59f06e20dcc2de823d003e007402a801326ba0904121839317aa06bc06180e117ce30565fa8bc297cf00e45f34bd58b3e2f546448bc3180e00e40748be7874a4c7403d4bd58b3e2fd21c9c59f08d211dc5ea814d0362314c022821f0ec61ca41c98c1517cd0e4e1619533185a0e4c68a4c53995e3056a9982c297ab11a45ee4bb986e20dcc2de823d003a0154009935d0482090c6738c8f1a7e2f542d18045043e1d8c394807b182a0384061837106e64d74120824317aa323c0228ce70b46087c3b187290f760e9460a8bb9035e11f46a94bb986e20dcc9ae824104862f5464780450b4616f411e805518a62ee43b1821e8eaf1efc3ab4c718e5601f260acd431a0a305402d8392812f025404b8c710b2e165464b4c719b0e168c65c4097812a025c1294c5f8b5e4a8a5fac04519912fc61b78371023e0ada5eec1af029929ee24790ea8eef016c03e43df8082058ca73439381d201ea04bc09719ce0e4c6b48d87192e16bc1ef8bd9006e25ca1efcce71ad216bca86823f1a7e19dc3bb4393812e339c53d8cef0726327466d8cea872733bc5ee8cbd008a0e4c5fa950d047e356410f86770eba1c649aa4393808a16bc31a82130726016c62f8c710e2e1d641d283b5091211dc20e83df1c1e37fc6e884e119a92f76677863519fa2f745e185af04260e4c1fe8ca3184e321c2fb8c750ead2f7637686db0dd20dcc1b6950d047e18946448c8f0d0a19dc5738b4b011e0a544c94a7b812e29ec65c8d37008a54cc6808dfa94f70e4c6738bf1193a34a46d8820d008a54cc6d0863308ee087c3ad87630ec21eec4128a7b0ca22f74303875897e3322ca998bf1197a37fc0228d0188ee33225f8d5330b5e0e4c1b7837106e633f4657863308ee)))) (q (q (ReplayFast.packedGroup 6 0x8543624431a63610c21c9c63707252ede01e8bb6a7fb5414a3553ad8c3253da9d1c6df294938763328e1c97ab164c5ea4bc38b2a2f0a9cec5910b99388e2418e22940b4e3450253658082087a9b0c59104a530ce1b58c32a6ab13fca625347819650b299fc34b28114cce0ba93fca65307e4a084dbb82b636ea98fc6652a054c4e19c933ea5b707bca0952d383e250323bec2110ef91ec637e87b0a59f034c9ad529b8a964a6a961c1d103ba041295ec5af0b62435a949c439019207e4423873301ed43ae00c801b271534ae23d8d2a9c4f17dc1284e238b3e0e9270fc4e107dd38762c48587253e00bc1e084b49c3319b4a40435784020d5a6fdc5271bf50b5e32c82d69c17095c69c4e03813e026c9444dff8aaa520c2134dfb889a37de0be84f09bc3080c2ac4ddb8dca1b7c321938a9b8701ac0f44dbb845e0bc211bc307062208da491c5b1044921ce2a780d303d121c643888730b19246e0f781f903ea248a486c90d0982246a5ccc5410a8a2e62502d293140a4a4c25e8b989b6b185c2c64dab8dfa4af26d3c6ff0d05360e2a594749aef081c0824d59890e12146ca419783e2065a6a1c1ef2829026604c84609a5701046ac4cf18c6a0a7a637cc6f00f133a670984111bcd339e3f1844699c3129ca8c4cdd954612fc5524a498082339a27ec4fd149133665ab8b8708762602419c20d10664ccc3be4c859b8637841fb8e02989f376c6dd8e2698971efc3b14a0194022f2e2a6854f190928065008bcb006e165c10f8cf50b2e0fc4606cc4b0eb9136e2a6854f09b52fc69608d44977f165c5df4a01940232841f88ba98b2e313a523c041080528062a7854d26e633841e48cd7081233c24ffc11317e1135e23d864e8807165c4b943f18b5e16c46a18cf507e236d46bb8daa87e3100c2d785b119ea19d437385c90db21a0c6a184d707e227cc24b89fe89af100c2d785b119ea19d437385c90db21a0c6a184d713fe12444f949ff8a9628042a48a0509f633a226bc4030b5e16c467a86751a8615842b3864f105e1cf46d28dab02263512201c6e70b921b643418d4313fe16bc2d885a91b4e34ac201812f02ca303424f8bcb0792336411f80651945100e2d885af1a56369437385c90db21a0c6a18da719ea19d44ff86e10a96100c1f88a471b560afc0a48d771b6a125c6d68ce90d7e337426b8a550a3a2ea26bbc6750ac2159c6fb4d2b8b5e16c467a86751a8615842b3854d0a9617241d0931f181a0fc46d58d831bee36d2606c5af0b6233d433a8d430ac2159c3278829021227fc2d48165179635dc6da83c919b234ac6f68111181935de33a85610ace4ca26a2c0410271350e2d785b119ea16bc2d885c908de11fc2438da519d236e41f849ff8b5e16c46a18da513fe11bc67a49ff8b6216bc6a18da519a217244ff8dab07e2100c52385610ace15242a58bc31b6a36b466e8cf51a8a20a441887e30eca087c002844909ae33a40d78d769a8717244ff8dab07e216c42d78cd10cfa15842b38d831a8633d46da84691bef01149d149ff8b6216bc668867d0dce172436c868b0a9a152c2a7816710fe27fc08981111b4a4c7c6959373199927fe2d785b119a2059c37385c90db21a2c33e8549140a15344fd84b90a9615842b3854f13fe337498b8a4719ea00eca95953c9b4b15342a78ce526e636926a2c5610ace2f525e5c54d0a9e2f7c9b98bca99a315342a78d4526e63342523c54d0a9e291a6f6c23f26d51c8e3b387229b5715342a78daa98df1cac3e34c4780b2539a1f8c3f118f530161d0931f059120362cb85cc87e3100c602854b0a9e37b4621820d186e165c1f88c47190231bc1cb880d18971c6495143f18bea17dc63183f1189537b698b8c6298df15342a586330c6a31466378c2118a1375e40a85ca989308442c88c489b8b13ec5d44d9b80b24bb26bec49707d1100e20183f1194f02bc1354403986e100c6cd8ca70b2e00f46608dd71b8a1b8436c86bd1af937162a4854b1b89375e3b187bb08d2125c1d28d73080a363a660c03d0ff5329e6538cc09b9f107c6cb4ca7880a329a6e2c1b10a691ed640b87b49b770fdc6fa4db98926350a6d5c5b10b5e321664293731941366e63183f918d1311e2a6854f0b6216bc623937318b9100e6d58403081e36fa66ec54d0a9e16c42d78cdd26e6366a6dac54d0a9e16c42d784db99ae4dcc6b644d989b613644094db1a6e60f5267ac54d0a9e33d49b98db89b5737242028e1299d315342a785b10b5e33a49b98daa9b5b152c2a793169b4f369c2a4854d16fa13045c44da78a9215346d0c4cb2975365e02f85b5076935663198d59259130de6f68d97186e104470e4d978a96153c98b8dcf07ee38726b0c18b1ac114ce37086d90a92152c299853503661af204cc5730131361e2cf87469b0712546a14d7d8a92152c2994d77892e14d21f8c54b0a9e02ac30183f09ac31a9c29c49ff8a92152c6b083dd13fd35862a4854f1ac135be1af86bc87d3152c2a783eb07d200542b8939a9ad31b242aa4d6193ca12fc4f44d5d8a9a152c61049ff93fe12fc5004d59a73a1942118c2ef05e20a9c118858c9aab1fbc3da4033806603a46a7d4e50101351e13a82249a8715342a5812108c130861d0931e981b0b3414f4a4798424dcc60644fd949a13f45234d398d4a061c19749cd86760ce44e64d378b3e) (ReplayFast.packedGroup 6 0xbd42db860b060a58b426484c303e658dc2f3963d15f62cdc51c88df0cb2511cae08b4d0c422cc4379851d0bfa151c1348333068a2c440b8950918e958f60f982951172289456c94472b822ba456a833b108e4a4c28e87ad02ca1d340cd563bac3a58d465a885b05ea16dc30583052c5a132426185e712da257442c893d1302261cb0186fb0cb2511cae089950c4225dc19d88470bfa151c3d282692a120d144b15639930e58de56e8295167d32d665a830d2c3a17b4b1649c393ba0a544e1563593262d2c14a8ae6ac5b276c4998295138132d62f6962d2c3a179c18694c50dca56a42db962f2b8218842fe8269196a0f1c1ae82bf2c6932d619982f5096a053c1a2835d196a132c5a3cae3168e0a544c755c18dca57046da5635893e128c2268538ac6709a41c7809f03a2584ab16c2452c5958c604f80c2ac5f006401380c2ac5b5874b13962b8bda5502b14d2fb03a60bc2b13d609188b004c62249919322265c28a893e9337267c17c899a90d3576c17c8868a89f0d14a27562586ba09c2463c8e705ee231ab0ec08f2c391aae1a282a30d55588e1a5826cac430d6c1384cb59412297c5d88b2516e62d2c57381eb02e2211c1b38547019632d26e2c0a72c152d266e29620961f1bec1bf4a37946e2c3c19c8b48ac43521c5d74dc5a90e3712b0fc1210299587608195d30dae4ef4a4b86e52a8256a49bc84b509660ee41e086210b0a4fd422894c4aa835504b0e8a03097e27e2b0ec4cb09862e5a2dfc5bf0789586e1ff8ff0ac2f585c27a561981a610bab0bc4f308aa14f2b0ac0cf00e5584e36f8267065a582ab08c05b25d9583e4e582f913b554be583952ea5bb00dc96e821aabe301b4af8560d88a212ca6ddcdbb29a5582e2fe826481ff074c07f56098496093418295f0ac0f17f41345605969a28e419c8b10ac0707bc0fa89a2ac033ff480683fd1fd157fe1ae937aa99b56a4a6642b38432163415993f4aba7074cae955fd842e09aaafdc59d1a9d57e636f86e50b0e190c22b802eabe31bb436f86eb0dae57c2afbc5fb07d957d604e809b03d157ce21e8437129157c62e2823cabdf12fc4f6545783a2515aaf6c1db05dd57ae1d0839b093157a6ad2849eaa430e84a9055e791ba10dc46955e5804a0532ae8c1d32ba1578e186838aabc3074c17755df82420b221a3c34728570aaca1555b58a4e56d2aeec4bf1519576e43682fb1185523610b821504325232aecc215048d575e22c86428da3151c99986930da1513e155944eabab0bbc176815b0471574e0f18106aba3078c08255cf889e12caae6c3b9095d572e0bd83472b930a8c19655c7842a08641764d6f8dbe1b5c6b7483baa121a4419c883b0d6d1b463fc86d0ab8b16dc2f855c3a6260ce40b89488ab830ee4acb4db58c3636d2adfc6d70dca56f62f78682ab770aac19655b98dda1bac958814cab6f0c44a6f55b588a637daad9c08f265956c618282292b5556bea22837eab5b01340a655ab854e0bb2ad4c3a1073a12baad3c15f05e64b14ad2c219074219042c6546f83a64f2241cc30928de08a441c55a38bde1a2a1aac30d06aa0e2aad0c2a705dd567e36b86e5060e1a1aa32d4650f65567610b82152845566e7bf83fd1f0d566614e8642ab2f113c2575595875a37faac9c58d089e4b12ac8c0df03d155d625a9575095d563e56184cb159156369999435a86a4d1a41ad3d91069562e098819aab1314a49e9558788722b5aac2c15f05e5509e1a99426ab07144c05a8f5eab0308a4124557f89822aca3b5c76b1a5155f62658abeaaf70a8c164557983a213c2583c2fd05ee2c1aabbc305059555d60ac8464aae708a41828248aae32afcab7c4cb13710b5e0a882d6a5cf1bf497387b0a9cb14842794077a9ca01daab6c5af131155ae2608b7aaad30e9c2d34d4f806e353aab3c2730479559609381e8aac71acc35791e8a0d709d4694906b0ef955860c3817f08c9557e76d88331cad5576aa9821eaab700dc4c2805b25b955660af82f0aaaf12f49704c4198821d6aaaac30d04991dc63b8875eaaa751943ad4bd18eda2f42950d2a101ed34a62da8d28aaa3074c25a554f83a64adaaa6d2571ee20ffc919554b8ef21d7410f554983de0cec42341c18ff21e9a0cec7f72665066e0cd81c10339551e36f86d70d79551608892e2aa874dcc98d828aaa832eac50484c1173954fe19082c6aa7b2a7c21b8abeaa7701b411d553793722a4417b8a78aa6b421c78183ff212954b64dc8ac509862ac2a95c9b9154e131c55f5527a826421c2058f02aa43114401754c5a98a28245c684c71755541e5a384371661540e0388238a94b01b4a5254f7899624caa35c0d528d5520637d81f5290153ae4bb8437131d511e36f86d7288d5316a628a03098a27c2a62c4cb09922e1aa5dc6d70dca1a2aa5cc65902a2204a3dfc06500c60bca112d06b04491dae3b587bf25c15296171823aa9330ff4731508ba0fa0ff4845548389864b82a40d4c32a0e0dfa856c679215951d6a3a8f849cc300d4730547582ca399aa35c09f051551963b6877c81ff078c07f54478a561aeaa20c20525f550b636b86e50d0550ae0bd832ca847034414554158512188277ecefd20fe101477d4efd882e0ff477e54138812104477d5411a102105c77f540da46e496c1ff8f74a813010c247863526a150160888cf08d8b)) (q (ReplayFast.packedGroup 6 0x5cc0b88af0a767047c0a6538d91ca132c435534f83d60652987cb7d098227ca982c5b113111b36366831e93df36849c695ef13dd08c618295c704612c8e12c80b904d528be5918337067628ba591cb23066a2972950c12b093d49fe12b817b06960cba90cc257069a09a2515ca2b05ee26926e2c257068a09a25a2d333168931d60478246982f0a24123479da5a61e74a014b298ea214e2531c1812c2d231e463887e9467298c19b833b1465298e5318335165116de2db82ca969b114c29e4b418a221552575c6ed0dd617f41328dc5014607a256fc5250d752b5e2f68248938705c44cbc43d03f6265a20ad34f243249fc20c84152439265e05a8513261d257679780e91d2924fe1ee8f509027074495b431da92e0c72113c05f044d13765e6826a863b137418e96208d1f05240de44dd8dae24b418e96252c3a58b426e893f2c3a58d418e83050d1e26344ae96051472204c58849918a364f32409d61d2c6a07cc3798ad110261e6c3a6851d02e253ea4aec3050d1e07cc17e8295144a2b3419d88470f4a1e544ae496192ba1e6c28e874d02e20ce4a7d44dd863a5894b0e962d127e2654b0e89772c6a5904182868f09ba25b449e895712c60bf44238797102705c434883670c161b949899403053a09dc96682ef2c72053c2a28657102525769ef940292771e54a1b44dd89ba24ec19c8960927f1b5c496895d2c3a58d4b168611127e0ccc1a2835d131a265c51c8b1115a205c44c887452c95265e14a8a25016a50aa4c8c7870f2a530c13a940292bb5874b1689772c6a184417d893f06660c741a2835d132a09ac127896d127a305c4b1493f863a09c2308c61112b924e629193d29083011c061431da92e0c7226ec337067624e218ec31d2c3a1b5c26e83572c751b4621c8b6c89bb1b5c49686d72c3a0c7449f89912c3a1b5c49f899709ba1b44b1681f3015e31144e196092856011c5a68a3901861bcc050809b162258140b8869108721474a7d8b3127d21d34217840907ee21041e4921b0cea1ada4cbd61d132a58b436b893f09ba02bc4cb89c3988a1b7cb0480470186027c04e8958932f25dc4b682fd127a4c144b146d18da2587418e86d706ae2d1c36b93d48da30c74b0e86d7127e1b444c8c6d7125a0d745a3962d1322265c264898b93162cda4cbc35d13221b5c496962d099226024c8c6df0dae14ac35f497783ea07ac49d46d18dae587449f84dd12ee1b424c6cb4d052a2ba24bbc6d7125a25dcb16498b852a2b624bbc1f30dae24b405786df188a582403a80470186027c04e895928562d3451c8b112c0a2b440b8851d018e4eca368c6d10dae24b2368c6d72c3a137418e893f168e58b4368896d05fa25968ed867523bd1b46b16885b2c821b5c305830512ba0da432c84c90986261cb138047130258bc46f83452ad257042ab84f70a3e25dc4b186d11315257e04f826892b30d14197493f925a58d218ec31d09ba189a42fc3fd24990c7636b892d06391846b1e8afa863b5874a23961d0dae24b418e89c312690c7636b892d063a5874b1a96432c7e184437a861328fe07dc30586e5127e030405d885f0982257c14a8b3312b22d024afc6f50c161b9456b8adf12b31444aca94cc927f1b5c496961d2c6a58fc30886f50c2651fc0fb855109ba02bc62294872c1201d442e885fa9460a54ac3485da5421552308caeb052a2d3a18ed61d0dae24b4b1a86110aa2137437686eb0dca217c4ac885d127e0934124804700ca08f46dd80bb013a026c10581e902be0c7249fc85d2c7e265c309897901961b5c496896f0dfa0dac0fb860f0aa2150405786df0c161b9417a830512be054449f80c101760d6c1f694a70a221554b2487ff10160eb43e787210f5e4d1c0b7837f131a0cdc27a84f312ca149c19694cd08c524fe49f84c71306184c4bc885d10be07dc2a886df132231d4ab4938a834f069c10550ff877238624adc12b08c9137636b84dd125b0d44af148dfac6209a22dbc3451259137646f85b7015e587437285e70bda216cb1a962d12b658fc87f868f09ba07cca158b4d14722b44b028b11018e1a440b8851d03321d143ca94692626151414e92cd2c6d50ae0f9829505fa2ba45128acd260b0cec28e8d4321fb510c58744dd89ba25b2347c6df0dca0d1415195ed06591376b16963505fa07d442d963f21fe265426184c9130e260496692c528be24f4151844113160cec28e868f02e613740e08b0e92b758742f6962d2c6a216c2f3960711be16dc36b86e521fe256c2619637188a08f412383cb2aa24ada4adc5ed12da17b4b16895b0b6e179c42d90ff2c7e265426184c9130e57c487e50ff8dbe50aa87ec85912ae257449e898106765704a408621260a09d42fe90fba1fa43ec1fe90feac971474a7d5607ac3a17b4a2755f18dca0f341e382472be212d2a15c35b2c0e50aa600d64b1802256e17e82fb12b5592e4b7893505ee257ab24c6f51bfd591e2969400ac8b07442ae564391ca0a5445e56418df625b2b1fc6df0dae0d7435e563d852a2b2a46fc5ed11bd50ae1ad942b04d158ee9ea8b4691bf1b5c46f961d27aa1b5c1ab944fac6a2d1ca23c4cb2c5950ae10b8cf72856163246fc5ed11bd32d613a883298eb0bd418295ff12be265c0a8833b108e1eb43a68c331a8605cc4b2944f1319237e1868cb5015e58ecb0e963510b6) (q (ReplayFast.packedGroup 6 0x20a464c8bfb087d5ace2a38541198203b4b5956bd843a5aee3ae87190cea174a5fdc0e10ae2163c0508bc91afe2fec0618031043d5ade33c9514ad6b4a7c25853b19bb236342068d84a6e30ee41e852df8fc6364a6aac5450a82120c33a83a51aaa13326eccdd91031389603383ce9bb310246ec4e2189264dc26ecc58f197e011471084071bb1388623b8e209bb3102c1f98dd89c430e949d88d929bb315c46dbce111876374c5e48e009b27150c2a286330885358e07e887297f706bc0d98c5917f6358a61fc6330a86151461f4c7f814200ba61fc46f08852ff604f802e90332064b5a8d929033206463f8dd917fa4b7c61f4bfd879a2ff42d285470a8a1504027939b078e11a40b28db71c0f133c02d87ed0e2e0eca6ecce2117fa206463f8dd91c0e11162a2854102ca11c426784451c2f1f8c3f64dd9ad6e15c47128411081a0fdc61f8e1717923762b5bd2df187e013cb5b939a9c43388440c8c7f00965af49cd96bb1c0e5ade24896b6ad7b388440c8c7f0ae23894208840d07ee30fc70b8dd91792381cb5dc3c91b6e11c46418be108895ae604d80a12555320e2a38545190511162a1854502261112662c121005d304e38685569033304c6ec88191989304e1fb8e2490335adc96f8c3f10320284b5a8d9300a2151c2a081af1996030c71080e1079210fc5fe8c130fc14b7e2088e24903336dcb5a8d9301424b7c40c81af2d6f385c2068e24a5bf01442a385430a8a158c2b0858f07624e6c3e18469092a1c6c2218e0690335ad46c98051018603842a3854125be2ff41e68e21087e094c3eec7dd10314b7eb5a8d9300a2016c96f56b588123892b59c43f0fba1d7ab58c0f11b350a7e31b829ea5cf19f42e947058e0a0e2a96fc0370186038496f41fd83fa4b9a661c0ab198517562ef85d50b194a2e945823cad5f19a425a546d82e2500ca3694faaa2b1684a8a548982e25224a015019a0323fc41fd900281ab4ad406a83ec8c7318f431c86eead5b1994377863d096d035606a9288ad5733043af877b052d552eaa58296ad5316f411d52978de61a44a0192970d6d5a9e97a86a30c060cbab52c13f028a4e5a141c0cb05054f7e19d93dead471c3496c56a18bde0c4412653858e160c3c9c2569f840e1c4497d569d8a56155ab4dc6610d055a66330969787724d24b4ac1e308655a4e386862aad230ee41eb568f8bb2178c985568d8772527a040c661096901fe040800100fd5a2e3848556ad1329c44a8829515215a1e4c58980ad0b5414017939700ca0a42149c21505255a0e0fc8380ad03010410f8133a58204cab3fc5870b1253fc017473383f203dc399837eacfb14c4361567b8dbe1b4c31256798bae1784985567799ee09a2b3ac6d30dba1a0ab39c35d0d8504f638492b6826f04f4002813694230cdc508567181562f34984802eacdf284c54a833914f928de19b8a60945f28bc51b565d891e0d8a695c5a11a552fee2cc8bfa8bfb0974b2e45c18bfa1702b18c5a32c6157b60d795ec92ef07cc4bb55cf8cca573aa72c69929c90d563828354ab43199cad055b18cce56c216bc2fb05ad565e33295969c4700e4711566d8e124ef2adac69d2b690d1e34f8346ab131a64ac455598cda5562a81c5c72a054c7e0ac931ea573075c95c44d98a861362254c543095131ae0898c6aacd710441fb8f2ca5ef05646c14f59a5ee3cf67ac840908220fdc79e5669acd259ac20484111e5159ae7978417237559a68ee91c308163cdaaf7c61f073e59a4afb51b987ee46e2987c48306c52e2633c867d22f924362438bb690fb4c3c5c4487590ea243443e4875abde21d42618904abdf132c25f8870831313940c4521dabde120c2428fb69eb33d641fc840b24393d667a383f31eb159a60138618a74319d49d0566795822abc26189b6a5d7410c866c3632291405697590cd090a11b480a556baad62e1ab32d3710a52587ab31c21d2a26194ab30c0652c2d597e0ed84f0acbb060c4ac4fdb8c663f6a9d0c59f0086123c9d08652acb7081c080565984ae2562ab5d56b13e2595e25c89f8aad7131cab5557faafe26ec25f89b4aaff132cabf565589822ac2a0ac4bd155d49beaed8a908b831704a0a503588e212049375011890e11fc2379010a06340d481584772061594e10b8268aca34bac866846d21495906b208314ac9f13045af564d90f2242426089169143219444e84c11141592e08984790e8d592616593b30585590e165964185ba0b2203bc03700ed58f62d0917eac77165c93e5637803e08ea97ed2fd07e6102476056318b36165485556278b2e16742d19232ac3b0fcc86f56178b8208e2b04d09f07fa4242b03c03926a13b46768848f08f24792768d1c508f646f2728ced11c9a394423b8e589da3581c24784791da1581e75c847b1d6557c631a8650abdf45442438faaabdb0134249961eabc718cc32855db95060cd450e542b866a50aaacac61725ea58624e2c2f9138948aeac3923708de48aaac3c46d090649d2aa8c043091e4d4285bc05b00b242da4adc64112b5528e0208e4ca90f167410f54478b364c8aa1bc05b00b2435a8a3c3f70812451aa15c17119512bd617d8af494573cdc1fc91d29337266c51549cb8b3a366a4cdc2fd1335231e17c82fd139521a643488c6a7bf05cc27f8196a79b223c27f891490d321a417e95da95e3) (ReplayFast.packedGroup 6 0x78c3728432820307fc0804195832a02942a38543039a12cc0e992b70e1a2d9c0e680a52b99073605286d5256e074c258855709ee4f549de8661039a4c941dc85470a8607240e286cb165a28f44ba89e316d22dac17e833b0fbb53ec3a5d44306fd073605288191b461c0c95b81d3039a35ac25986610772151c2a18d8c839b1f642a18545120624045ca8913261657fa052c0a5032b15142a18aad292e2e52052c0a51032151c2a18ba3077212ac6cc81950fba1c2434185ef153506562a1854710321f640528b5b17460ee46cc8b5311d64c9459684ab074214fc0e481c5039a1b2c9e28703261628f42ab93bd256e13dc4ba81d70dde278c05a8b67032a18543a5930d15a61cc43d3829501ea05ac1c14d99903202945d183b90a8e150c6cc8b6b1b471c0cb4e4d998a8e20643ec80a516b62e8c1dc8543295228f49928b2d06763664103897503aa113c47584ab0742072436580b50a3a2d9c654870d27160a5495c93b715a536662a383b90a860e445b34ba38a8e150c6b58d9907224adc36a86d7174612d26ccd4a9264a151c2a181c9038a074c0ea8207096a020436a86e50aae5a7421984f716d62cb45b489e3147a25d419d82fd21fa53ea6b5c5470a8635ac0e981d5096a020437284331b1b2d4c5b484c913c535ae09e92b70daa1b5c38184b52d2a1f725adc913256e1b5c1c885470a862d6c9bc83bf1747078c2198b6696b715ec2bc85470a8615145ad8467077600941f7842c9227151c2a1854503a607549bc8b5b0776186c21947dd8a8e150c3ee8b5286bf120c6c440a58a82150c489854716ca15145c983a10fb232940528b812b8210cc0f193490daa2e8c31185ed156d02962a0854310322e8c2348ca50a8e150c2a08b650a8a2e4c309935b085a5a640f180a507de2e949a485ff0c8e1b545d393810d7a0d7c29a4c5998b235fc2478c6c98b311dc62c4d678a8a15045cb4d558d3213d262cc47b18b1347e216842f0dbe519a68cc4ed09de1b7ca384d0f830e4fda60cc5410a8e28fc23489e5184a04c46b88c5907f205340268c18997f13d40ee842e96c3151c2a28b60993f1c0c64f4cb79b9a0fcc6c447dd8a8e150c3ee4c9f8a425914a724c9987ee3632612c40708ee102c1f9848f1b8e309463095ed1b811a7634e86a10b1930ee069843296c32d445b0864716c53026069935897f70064015814c97770054af247f58b7219942c647dd96d2191c5b543ab90321fd420485930b921f643ee83f7177610345fd8d1f1ad6366424883ab00960f5a5fdc5931a3e36a25ddc7dd10321fd42048bfb187630245dd4c3b88fe30ea3eec8190fea10243ee8bfb193210345dd4bfb8a8a15046bf867508de2fec2664c998fba302263cc04f0142030a604c7d91032302461ac48708de4a146364c09903219d42c98c090fe21fbc40d882b0b962fbe2b3864e977737e42378c348fbb1fd41fb88190812103420887dd1ae2361460c84e1179216047108c59193e32623eec7f5082220642c98bbb0fea103440c86750b261f64027939b079212445f787dd1a3131ce06d802e9877359c38b87e31906364c6d14c359a1e37e25fdce171b252fbe2348bef181212443f692df17d12d6633a8b5897ef121c63947f597f6384461a88190a8a150433a847f099a1fb438b8c831b661fd41e48bf68feb20642a2854117f6384423f8675099a1fd43b28985197d2fee61a87d9103215142a0928518f219d424384cd0fda1fd43f1876517f64e6c01887fb197d30d665b840b196e206461d8d5508ee364c3f287ef186935566aa83f31ba5355620383db1c02164c7088db709c216047108c7900863552687cd930fca1fbc6044cb79032164cb5e8c98994b151c2a185450a822e4c1dc8b64993f164c24380411812302c3fa4c1f816e07fc08247db8e06155a3ecc7db0b4a189c3ec47e18e0e5a6a3ecc7e1103219d43ed8c1f0b4a15bc2a385450a821f6464f8b972d222db264fc04f07ae327ca16966d027a1c240ea82030d06030c62286610142548a64fc5470a8a2dccb488b9c976b1c24b4d47d99032163c2b887db0fc2307c6eb85a50fb219d42bb8575081a0fdc6878d1926064bd4050804f0a8a2f2464f85230186034c04280fd2cda4fd45da92f71739327e2a28541172e0f24b5a47d98c4e5af43ec4bc5846a174a3ecc04f0a8e150433a87dd178a1f6421f840d07ee038465b8ca501424bd45e480c30a4e32c4291846f170d1f663ec871719060f2464f47dd8a8e1504078843f0fba174a6ebcc1f0b1e19d461a85d30fe2206a67dc01f029930d6604847f08de121c7088e012bda31e2604c5450a8233ea5ddcbbb1811307e60f8cbf0822302260fc58f186a307a6b3c5450a821fb467d4c1f98762eee60f8bbb006e5aeca434c1f8792307c68fc5af190619d465dc7171bad30d6b5984111a3d2fee23484911b2638023f0c7db0b4a1f8461a85a50822386a3f0c7db0b4a32ec70d857110322fec3f04c3f8a4637825fdc18b081a0fdc7068dcd179206bc0d98dfd18ee359c3578d2a8fc31f6c02785a51976386c2b888190a8e150c2a2854117f6030c070843f0fb21f843f1876519aa31dc20683f71c1a373424b8bc91bfa18cc225810b02992fee05083f71b991f6e2b888190a8e15046ec93b11b1a10441fb8c191ae22f246bf8c3f0fd61f943f187650fb6))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c2174195815202943ec88190a8e15141af83b10c8e06542ab92b70a4207545b183e52555065640c83b101521514386870303290f9605b8912876302a405285470a8a0ec45a8851f0aae1c345af43b186be02a405287d90762147caf585570ab251cc38681d103aa0f8c97984330a8a24249ed43b1814a02a42a283b10e1a2dea1d8c545264a2cd40e481c50d96155c9de93d509ee14844be8a4516fe02d44f6833b05fa56ba1afc6710152029440c85450dae155c290851f16c2184c5bd81958c8e2e7a054c0a90a8a15041f283b9032a20641d883ab06be27dc2228b990bde2aba222c4c903290f960548819014a0ec40ca8913085a10bc372861303c64d246b34195876202a405287d90a8a150422284eb073a0ee41de83bb120a2de434e8499093e065427b85250a4e04bc5cd8a4f0a520f940a594ac8a5315142a08905038a343c9558b1b0dca36d4acc95c289d7111405485450a8207345bc80a907620f3c1e885410a8a073424f84eb26b62e5a275c0490a8a150406980db012217b45cb4445876202a405287d90a7e15142a083a10a520f44222890516f211542298db5085a10cc1f284eb09c207540f39369094514a61d083b1015202941d587d90a8a15041dc83bb120a2de4229858d07c632dc5cb85ed155d0ec605480a50fb215142a0839b0a520ec447c83b9077a24145bc845508a60ea40178db507ca035c95548f9873615142a08445120a2de422a8453075212446da8d1f08660f94639444588b2113447c842a876302a41d5852910320ec422287e50eba364c5f48cb111df168499a44458a8a150405487d9075602942948819076211141e381cd16f21f043f784cd11de175c5cb48ef8a8a150448283c707361a7465f8671075215142a08905078e527c1cd854707c60f942c688ef00aa036ca2583b3086617c418e8d0a91df15142a08905073600bc0c092f3092e0ab4afc9695025911161cd85450a820f5c5f98dfd088a0ee41de83bb18ee24145bc869d092e014468c84f107ca24021d8c5470a8a15041e483cd293e36bc6fe8d930fca1f043f783b125c213342d48ced0cf24f6411f8d568a5320643ec80a5015202dc1d5852911da0f1c216842f0dca078c9a480a90c26359a476c48718ed14a623489e287cf1b5c21640b788d24e6c028847f17ee1384243846f18d902a62a385410fb20eac052854516ba23b447780b70a5202a41f38b551032121c23f892717ee278e028939a924f151c2a088ef11da1f642a28b5d014a0eac29480a9016e0f9c943928518060fe463043e7889a0ea447583bf078e1a745f98dfd09da111424b8c76815314a405b85470a8223bc476854516ba02941d587d907ce2d5422683a911d60f041df83c70d3a2fcc6fe844518ee4a1427880a91203060401743e78a5202dc2a3854111de23b42a28b5d014a0eac3ec881912020f5c23783c1077e0f9c6fe49018fb214a423485470a8223bc476854516ba029440c89e31202249c1f349018a82151c2ec890093c714a41e385470a8215145ae84af0cc224064f189e487cf116c22c84e10b1a0f9c017805108fe2fda294c0b70a8a15042a38b5d014a1f6440c83d907a216ec1e0890116aa14a4489c48308fe11bc6c284e11afd14a62a3854110321f6405280b707b20f442dd854516ba0f044808b551536206451e85470a821f6405280b707b20f442dd854516ba0f044808b5508fe2fdc489845b0a5128f62a3854111de02dc1e883d90b7623b43ec854516ba0294489845910320f04480869d147e00540c284f3147a59945b84a3d8a8e150451e8b54947f151c2a088ef016e0f441ec85bb11da1f642a28b5d014a244c22d8819078224045aa802f028a3062489c5470a8220643ec80a5016e0f641e885bb0a8a2d741e0890116aa23b4477869d09da13d40ed8181096619845b786470a522dc2480c5410a8e23b4477869d0a8a2d742268499093e37ec292890109ea298c0c2814b005d24062a385410a4a2dc427b89010296151c2a088ef11da52b2480c5410a8e23b4477869d0a8a2d746fd8a3f025e11340e283e70b1a1fd4321829d0556570c58a40b78a8e150447788ed0a8a2d7405283ab0fb2244c05b844d093e012447583cb1b12102470d40b790321f641d580a51226151c2a088ef11da15145ae853f16aa0d7c1e58901016e12c42578c5903b6074c0f281590fea13d41f39368816f15142a0854716ba029422d8b5510321f6448983cf016e012423f8bf709c214a454dcb71147b191c5b789758bd22db205bc8190fb202942a3854116aa244c1e789010a8a2d7422c88ef11da25d40ed929f13ca02dc27983e70b1a17644f1c4c916dd24062a3854111de23b434c869d16e2176448040b78a8a15042a38b5d11de23b45aa8975253e057440c87d9014a244c1e7845b09c214a45b8864716de17bc04889e3016e3d624f1c5470a822d5460c88188a530294294881892eb20643ec80a5122615142a0854716ba116c25a80810daa1b745b7864716e225d427085298a5230624bac5470a8220645b786470d762dc2489c5470a8223bc476854516ba0f2402588eb273524063238b6e91d71134acb94b109621b7433481db253e16341f384f4885736d4216843307c6078cb57858c832b077421584f4814b151c2a185450a8202940ca8b9316ca32940e6c4b1095e) (ReplayFast.packedGroup 6 0x9244ed962d0452231a645c3cb0c4d31fe05d8bba98ef185418e4c7386a22d4a636d325157d257e4af8270965b19f41e590ac93af2cb44eb4c6b879631ac1e491c10cf248d2635c3c90cfa19d48e24c6188e231aa42fc85f24d1316623683629883184c2df4c35a2e2120c8a44c3181a20a42612c661096513fe0f884ff0aa9306638385e9274930363369584980713844ad49ed877230ea4bdc25b25fd24362c892e68f8f0164667458f92f64dca008c471002102c620b80b10822461a2b5d2b504d5139e1f7813519910b562ff84e707dd04d666193b507d502c609a80b10822101420c919b1f76464c94284971996163c2b9919f233a0b548cc83b7894e16bc33a846f0ad6003465d83b6826b10443e38591233e414c33a92d10eba1c642e940b1882202c409a87c7a33a0f1c8c641358b221064208890d016204d4234803b231a0f248cf89ed1d1104d68cc8491233502c648684690822306424880b1026a4664089856b8c6616bc2cc84a70cea111c40b87e4826b4664008919d079a3a22058c411233d00460b28113073200ec02d84a7180615ac2b383b70f8e1cfc3958011026a02c403c4c0382ca044c01d805b094e111c60687ea97ef0e6402d84a700221fac2234bf3816a04da4f6c67502ca2df2486c40508322fcc4f68017021600949cd857117ee0594601890d232e387c8d14c03a0aa387c8284bf793da005c5f9939b0b4a10448299199233a05942388bf693db300c5f9841113da414c8cc816502262eda606c73f0e5604d405a807893db30644f68411080a303260cc4110832466a601c9ed0822101420c84711806466c606cbe92325300e208919893db104420284190b0215cc9cd801513da11c48cd91931c3e46624f6c573273600542c08bf30822101420c81651806466c8ce9193078e387c1f6918d2332073425389ec98072fcc0b2841120a62fde2c8803b130a1d8c6a7873d0e5202d403e800d02692fce2088e8908220f341e49053233a46342ce85af233e30349684be989c2119249dc51d17461d1449d8268974705c419c81989737005402393e09733125c5dd4b958a9a50ba5c9c9bb292e28225bfc4a31c3e127a5bec633022654a25bac3451c152dc6a978a0896db01246624b6b890211fc7db4b67940610dc4f34b658dee05cc2848ca896c7199c15382f296c31c2c189835107152d6e187838a965b2cb44d94b538e1e0e2a59ac69f2b752cb6496870f13e11c161ac870496370814a484b158e1e510257cc4e308bd2ab65568f751e9210247b24ad3881e10347a3429f82320a7a557c59704392ab6556840b082e49b2556d2370822489a54dca9b0816105c9344a9ba46610449114a9788ee0d8a531c5db0bca1632527c6dd065923ce20488f2948b02fcb104a3fa7360f242b99574947b102c20b909e93eb11b42418f6893d749a41fc925686bf27ac25d835e93d72dfc26189f493b315e42b885f0939315f42ba85f092fb15fc2bb85f08527085c149497ba58a4a624bcce192a065562493c3730e1a1854377491386e2055cab289058cc60bba480c2a505d523d64828901041e09a415f8d8b192e1674480890517da349467c85f71a1223d403d8d3f059e08743ad876d02123644128800f19e1241665389019916362a47cc5b10b9923d603d827519f123ce1d192a70816101c7b648ed91da36b46e48de707ee384a476cce918612156089847b0c661122429c04f018520660c0812c844b089412848078eda09423f0cc41043d1f760be82030a4606e23ecc661095d06ee0ff80bf03751b2e18693428c571c0c2908556830b06144804529808e31fa275d3e70d6d11161038558885710ac17e82f9139110ae4ec82fb15f10f9605a8ca8878753f40208111100d0d7e26489fc8393075c95b41c5830e1a9419640b78cc24d22054c3b90399029640c87d9014a02a405b83c3256e07540e281c907ca4f3a0e4c1c501520f0c95b81d703aa074c05285570a3e4ef405b87d90a7e072442a8853032a0d7c3728db508b212ca1afc69d0dde4aac33283e30b1907260e280a907864adc0ea80a50aae147c29084f727aa02dc992842b088a07241af8b8e888b0d7c59b442b94960d7e1dc935a83930724365833b016a32a495f968d1315071605480a50786155c28f8547038a2d5ca4b8a96838b02a41e192b703a602942ab852109ee4f549de80b7264a20642a3835f1c32020422281c516ee13244f541c58a8e07240e286cb0c8e2ccc52189e915fe0cec17b87dc86bf13ac40c87d9014a02a41e1855708564adc0eb81d303a2148405b85470a7e0e741af93790c561a7427a8459095614a2315c8f30c8e23d21afc0b706be1f82294d38b0ddd13ae05483c3256e074c05285570a4202dc40c854709d61984040868306bf0f1c40c87d9014a02a41e1855706be10ae2708c3512250f0e05280a9016e1b5421583c30e1a151c5ab80a907861c0c38687091032151c275cb750c8e2dca222c97b0c8e25e2215c51f0ea2074c2ac43c3816e0ec636b86d52d2d06562bd857f078610aa05bc0a90a8a065405b87090e1a2e7205bc0a9014a20642a385450aae148428f80b716c22d7c2f48d00816f02a405285570a3e06542a280b716fa2dec1d5c6130bd218aa05bc0a9256e0754052855707561f6440c80b712260d7e6128c991ae102de94280b711da)) (q (ReplayFast.packedGroup 6 0x16c47c844319f02409c840909d090a010c2d88928830300941e483cb00ce0e745b68bc50302420484f9411182a06bc209909a8303060440a881f0ece1d9410f8001008a432c49192228303060486588f9244506065fa846d1b6623e4870416d80ce36240b6813507960f242a985c71bda0c1c3138ac5153619d4556416d80ce011c04840f7826a06042a980170796189c033843101ee02440b68abf264a59b418a416d8796189c07b89b92caa04d40c083cb0c4e03dc21880670aa6005c0ac816d062a363468f416daade0c3c56240f7826a0f2c31383c9075a01d4047885d02da27e44e0962d12660ee406393250626279c5018a090c1a10ec0fd86f9084e37fc3eb84f70e6a03dc05792a682db04d418683cb0c4e023c42e81350302154cb1c816d0e822d1a409c93d052a28923c3c35b05911d060ac84cb098e204cb1a41f7857e36620b6c1350302154c04783cb0c4e2174b1c84310c2205440fb82f5079201d43a0816d025e1e1a409cd8d2d0d1e1e1888d571afd1d0609a81810aa6023c1e5862710ba58e40ac84310c221d043c3898f2c6a35fc16b845102860a74259812d0daa204a4c7c3110269217609a8311011e04d41e5862710ba0c34b16485d894a130cb1a93252a8107de0fa81f703e6263c992896c886304d40c085530796189c218885d011e0c241858b2dac7258d4261962c90bb04d40c0855308620f2c31389b915620c1c2618ac48863303409592c4830308fca8141358796189c42e8d91173a023c6e98b9d079609241148d9110ba189c59684311bce05640128b9d0796023c1dc8d910c4e0f24635813507da4ad4afb818108b61a8494484b309e2075436a92b7298a149c60a96689bf315642ab81d50dae4a22635cb9d079609241148c6a9bcf0e740338b9d011a36bc01783cb049208a412c826b0a5231ae1e58b9d011e10c41dc8d9110ba189c1e48c6b16e62dc44c98439237647746ecc3fd23992c8e591802e973b36441e586271bcd10c66c883cb00ce10c42df861f063a2e726ebd2b5051910c621883cb049236445ce4431a6e610c49578dd72a0510c62188dd89bcf31ac5624dd99b220f2c5cec6272a5910c69b985c71b5e019c1ce808d1bae4ed40558603005e36441e5862700ce4cbc1e48c6b17262e7425e8b8d028610c2596cb2d16e1375e0478d9110ba0f2c3138dd398d658d26e6c4bd173937262618b7a9b8f1c249ea4dc184b609a26dbc4c7172d36ce938840924bd30962288c249b5f08540158552984b05646124da9979a0d14b384d99818609c26c8c3cb0d113636330960c9b17030c7ac4ca99eb202ac1354bc5ac4e58c48438591210921761e5868919524c941e483cb00ea362c5e296310e0a189ca62954108d20ee442e8bf520c619f484e485d93262ec45b980c910ba2eae1a8827090bb2eac37a8a0903e602bc288885c978b46ec84092232c4e19f45e24d8b87964c94654862718d6524a6c4c017012132a699294410e160f2c313808f19523616abe8ac49aff58d4b1684c92d0d35c6b1684c12c7135ae6b58fd309063f8a6b5c485090e47da6b3d4792569355e228849e9a7f55fcb334d25898a12e45594ce9a37a11bc8e24bdd9fe611fc7f6485f890a120c810481d8e3223e22a9cce917ba102442f8bdd19d21654033839d0aa640a42d885cd102a20743b387bb08163c0c5fe903304ea4aa41f98407074a4254853846d0a52028485185851c3d154e42f8ce90b2a01142a983a5090643c4680c5b108052f7642f8ce90b2a349484f804527fe165468083a5008e11a4242847d201a2f749324d258b2a0f2469290270b62173440a876d0ece342c8178bfd282134962ca8045043e1d8c3ae87bb0e320e942e684830b6243a268fc0912cda54aa680c5951ec600fc1d2848324d933a642f83c919d243442d88d01220e2ff47a390871a132034a108cc09a03217c1e48ce921a216c41e58275210e589c4068815103e1d9c3b292a9043d2ff610b8067073a011c5fe4ce999d20f2468082172102342468cc3f720fd340642f8ce91a0216442d885cd102a1db43b38d0b079240aa685c2750bee248c00582509a130f248408067073a14a4a094d0187924092674c85f0b220f2410e875d0e32174c2e685b10cea434a42fc3c907962a6c1e483cb19d2589c033839d008e3404017885f17ea085c31392231a1256749da8859087223c242fc2170c4e342c146828b2b3a1b5c0ea92b710be488c42c843d122d217e2c485772bde217a685c5891a12217c6858409090649aa685c46908da11f49388be924ed342610b8627219e441413a88b89a03028442f8cf9a44633b6667923290bf217c66783f324ad2a6e54d8f71153633b47b04ccf8812333a676ca9b08123d12674c3cb0792421484e84092155333e1fb921a99933fbc2439234998b138429c4cbf8e0e340265dc53d0a7232de270849e996352dc29e4b2f88722cba53dc59f14f525ee2c0897a88632dfc2184ca7873a0efcac94a9d88722a72652c35326ad322ea7b898e88bb0e741df8159096611742c64c6b8796189c5968c6b1916329426484bb08da121423e89f90772279c6538439126632a604789b8994f47648eb95ed1f8d32966358b2d06c63266831840920cd325e832867520d1322e1e49668965b31ac1e58671165a0d8c2348c8b099253144dc9325011e) (q (ReplayFast.packedGroup 6 0x485c1d0846d249110d621a819d91c606744334421873e0e846aa419d90a2067446e84b70d7213dc297835311d21c0401188b10842236cac688cb0d360d3435e4421804600a42c1839f0742343c9f0419d86a623a40ce842111a51ae668f852f86a623a4014801b01860d84297967d11a914be1cf835311d2562446d852f18261ae446e452f90da239c1a988e90a5e131446e486d86a623a46b79501113112de21d84b690cf067446946b9873e067458288d286a70d4c46e88e307360e7435c88e7107317a41e7435386a62224101839111c51ae6265886c86a70e741a988390d724b3c47146b991ba07c437a851d004622c41cf83a111a6579c2aa87ff10021f3c986882d268e53bc46d8d0f11962e8c20286b890730d4c46e81f10dea14740c586a700520e6c00d839f07422144061843d082a155429c88011a1e4c3465788ca896f234c0ce88e2886b51544714353831600a41cd801b073e238c7ac9455018506761ce839f1b11008e011858b11c6067401183530b162224b5188dd2786093c47484350f3a4ee446544358046162cb5184352bcd0d4e011858b287a238a0ced3dd00470674675883910ce008c440830d041222342658b611121008e1a99385059a008c2be839d07424d049ab939f061a1b5411d8a31096e235c44f84bf114d219e431835326ae0c34433483999d606744428839060632944404885910a0d4c9ab830d1129358e0578ba299d7062c6c5493f87360e7c7ac48d7923a21dc261890689370e6c1d081490935230e1fe924a8f9b0e7c1d08cea8df31c3c96c46b59ede3b540749178833b067430a88e2833b067446e96a311c510864288439127d0676428843511a610e41cd839d073e0e840fd8d6309ee067446d8d0f11961f3437c88e90dea1a442aa8801261a20b4461842111ae239c65788890a4e235432386b507fa4852657c0b51745235e47185e911ae238a461cd6309ee214421a88d3087207ec37c88e90dea15543ff83a1073e067446d8d0f1196238c2a395091186306447348d78e0e4e92461c39d0742196432b88c30ed2235a37cc3a1073e067446d8d0f1196152c6b184f710a210d4469843911c60dcc380929b0d32149444486ef11aa02d40b88caf11ce1be497c813110d932be33084b911ad1f360ce88db1ac613dc42881fb086a234c21c80c90052006c1cf83a10f9a35a420d8caf0dea36ba657c851086a234c21c8d6309ee03240fd87cd1ad2106c0ce88db11c600a400d839f07421554400930d195e36be474929b0a4a030c46a846d1ea532be1d0839f1a1e232c27b8ba31112149c65788d50da64e942f484c511cd35a61cd839f015e3d623e6c7cb0f9a1f3c4028d690849067621a88d31ac613dc42881fb0872238c064819d1b6615546d787fe9b671bc437c93a50bd2239a6d7c43511a60f743e787f7084a4ccc36788cb107a095cb118888833b21440fd843511a610e447180290036030c0ce92d89ac710d46b188d2833b13ec21a88d30de21b4c2aa927f0ffe06744654d6390a210e4014801b073e2c1446d8d631112030cac14d9985460b0a6c5c0290736006c1cf8d8a9b2312c446b493f90a200a400d839f278a327c44480c311b602d449f46b986721ae221ac61f073a0e7c06e84349b1b1984ad44d898c2610b26b1c17d28f5347e1cd839f0829346626584c11a3223fc33088f69a331304ad488f699db0a8c4824c6b86a20c0c5a94c2faa7e0b2a60fcefd2a692fd6a0187972a912ca6594853c973b18e42324b5b85460bca593c41707fe3742591c5110a162aaa54dc70b06a22d6a51bd5f52b2128c60e981e3283a0e3a159c2ed05e20accae8498f877e19b4ad3497395262a1419b8ac892532494261894c81ef131407b4923860e1a222dfc6d30c85154e33194e083ef1bfc3454135936e2b042648aa481ef26cc2658aa881e7019c1ce8daf01ee03cc0458b2301ee03cc0688daf07920f2c033813528f2508c14885bf04b61b942d3845c826b04d42e38ded060e019c99780f3011e529498c80f70b1607dc06883731b5e0f2c31383c9073a248c96181050aa609ac138812d040e096c1ae85a70e2618e42c6492380ce171c997802501a2023c1b980fd1b0604a4273858fa55e163a2a9c28904d507de079808b01ee36bc033839d1646050c07b80f301a2023c0458373026a36bc033839d03ee048408d811d027e0afc13880fd1ac656e42c7829083ef00bc60f814c81e704d407980670092024411f8553027e04d407980670092024411f8553004a07da42ec2bf04e10606b02818114620cec5934181866a28da0b6c1af1bc103ce0b680f7026a0f2c3138181047e254407980ed087a10e442e8abf153e1034992861f01ba4abc9da8a9127d6330c1278a830c5630fc5638a1d2bb651b242ec951087a10e455f8a9f264a187c06e92af276a2a449f58cc3150618ac61f8ac7143a1bdca6e418182da03dc1e583c9178a154c012818108621cd639a908707e6425239ac4091a310606012843103021cd420483f70faf43247f387418b62291a39ac73507e62fd424290028e6b43443a08ff0830306046764431a8f257dc6eb418188122fd4242901c82db03dc13981351b5e0f2c1e48bc502da08fc2a9818108621cd49118c2f20151cd639a90cb1fd21d062d8804112e51cd60228bf5043e1d7438c85cd090a) (ReplayFast.packedGroup 6 0x2b7a456c09f2c2522ae1838cec914f18f457c489f807a209a44cc59726c922562a489269127055c48040a5814a319a448c0a51af122360528be4911702946f54889814a3792442c0a51955220e0528c28910302946f7487f814a36f243dc0a51bbd21de0528df290e302946cf486f803609cc0aa939690cf0da4a5c48618af657a242cc3a325f9213eaca8c3a909b0dd44cd484383d626423d5c48720691cb617b94808d934ed4aa14659919e10dc4664637a31202c479044d981a64aaa1edc1f90e5a1cc43ba87ab109a1b2414a838287271c0ca0b427d83f207d442780bf10c105d632c815106d6150c0ba81cf29721e2c13e82d8856717b4125429388023ad20cbc3910a71000e31b8003072505560cb82b302aa5674149843b108621620aac19702aa085410b959d262221620aac155032e085410b950505161b5c0ea83db163e225a1edc197056605541ed84d91a6221ac26585ef11c91366188938c87b7541410b821505160754a5541558566065c10b82931086219c06481fb042a085ca82828b0dca182c36f81dd03c65234462815505ee21e20aac6fd06ca1ec40fe87ad09ee1f542138425075a0f6c25a84f31212245432e815509b10a4e1498215042e4c444784867866609a2159c2b3032e245c421c215042e4c423a7c40108323d4235bd3cd122d17ae348850507ba4f8a168c3372d050a4e06e861f05250ace0cb959d2a0a210c36b93bb2bfa085c6794197aca60ccc45c886710d2065c45b870d06ba22fc1a288ad00361a442f588af0dee22e435b888303de0d9401085770b0a08542bf95fd257e18a405788b30dca182c6a185470e8a4c343ca880f0f4e4c4c1bf82f505a20acc4554197832e0d7445f419790ce0ccc35b88830bd622bc1a288ad2bfa02bc6a1930d0e9e1e9c0cb82f50f6121a635b884286f74c343d3837a90cf1adc44188b909ee144c45b94f9108758bcafe479989ee500235bc35b2ca517ae1a8965286630b5c3cc9312832f145437a884304320cc43d6874d032e04bc163433184320cc4456834505850cc6aa4833b0d221adc45c86790c4e22f42f58892832f0cec28a81f100464f7c0cb88ad116a05bc198486390c611b42388fc090c73f2424291bc90b7012c51f485786b60b2a428c61f2bed20f64a9894d097e253a41cc5bd04864daa416c6351a6e193a3fcc01b0dba5a3c6d347d1861a32923cbc1af0f1f02849f74769a71e33722e7c5b10b2e173a35ccb6b1f6104ce66a804102651a6e8b491711f5e211482145d580361a7c35185d48a1f140c28d850f174d0cc610c82170d4a0cc22c3c5ef0622160e047824c8afb1c1c67145758f1e1d722afc7092b4512de33182f08937016c96e44998d360d349bd43a1ac7e18a21ced40d1eb6487c2028f4887370c74216438d98ee1892016c7e31052578a014c34505460b12011c3392721006e1cd83a1004600a400d849910d1006e014801b1b1a215a014c39d0742006c25881d3004656a436a855d1b1a0e6c43b891d09921264431401b8046161c2ba85830afa00a41c68871120e006ca03849b121e132447b401b80460e6c1d08499071a222c2c1857d0aea161c4388023005a0e6c00d83a111ee0534098839f8abe3fb42358fea871b008c1c695eb2d161fe21c6c02307360e841c6887f09761264437438d80460e6c1d08499097a12da014c0232bd6219a011c39f00520e3401184c110f500a60148919073f00a41c680230fa20e7c43b84c312390e7e25f84c110fd00a6428839f071a008c49f802900361ae4061818b10791ae61cd839d079e0f4404789c8873f371c440438d9b1a1ae41ce83a10962074c3b495a90daa24fc0d9838d03c61b941cd839f079e0f4405f936f048a090c2f6838f0522216c894912f07e644b235cc93f0052006c06195a90dca1b546c6839d074212c41cd95d3079e023c31489c880471e5c0118839105a038435c482d905a362a41cc79706a2008a416c839127e06bc483937f10cd1e5e416839b073a1e5a440c93f0052006cb3680c2905b160c2be85750b0e21c448784c9099623dc483852b0a5a20b448848398a5a20e447b486d99d2120c23691e490af131c42b48699a3221ba433c5510b0e15d42c1857d0ff223dc2638870905b161c2ba85830afa21c4445882d121d21461cd839d28aa0f441e785ed26dd20f6428887f097a20f2428c4bb09862142431cd1911f5215e262887e90a3218c296886e907b23fc2968890907320f42c385750b0615f441c8870905b0cec0f786fb09ee132c17e89072a92147c3d687a712061d343d1882d02e606649a28405291520f647b85870aea160c2be890f099221c241cc4c71b8e241a3fcc7f911f6130443747f9897212f443b47d187360e7441c47cd93ea3d042378f488f2f0f3c2f4890a8d8f1bfc64944a986ca12a43d692da8d73242ca1c88568a5f0f749a2438d85ea0e3227fc797262512de26188fe886b078437744218cc60bb21c6c38d10d10d4e385838a869f167c5f342278dba1b4c34341bb8b6a089a0cec6dd0d79008e0ce8023073a0e7cb0c40238046236c1a988e90842076c3e6852511aa10d446e839d074212e46c84023886a579c46988dd033a0d4c4748023116213ec1ee93472b1a1f443e788cb0ff21ffc27f8889069e05ec0dd8531096e235227fc83d0d8e13fa25bc39b073e)))) (q (q (ReplayFast.packedGroup 6 0x1f8c39f882925923584af1418d8e4e078449a84690e4e063421288ed099e0a840f0854d07d227ec0b28c8087d304e4663857d07d104e621288ed092238246638c810226129c01b81650271133e0c6842511da268426184cf0f6612447048cc71902044c2538037027304e467a87390e4a045a3d9c18d1342130c3d984cf884a23b46dc84971c12331c25384ce9343109447685490a9a26844fb816519020a8624b82a0934315342a784cb105f278421b8df48f67331c1f4cd951902127c2d187471aba30a2150cbe5198d09ee1e885bb0be1063639383e905760afc097818d03c2109447685490a9a281443e8497029220bc6428c8d1936325408c80391c464d442cf87b30f7204243f188250542546413d84c3097e2682417c037105e0fc661b83f10cea2622417c54d0a92078469f85490a9a58aa1f4c3e9031a07842a4854d140a21f424f882f006e16845b0821f0ec2209432786752c5630da5b0c54903c2153469f482f988632cc01a81650226025439b873d0fc620bc2238d2d094e2d825e9c2cd06292d8665083c7186d137e5b08c8c87d31094476854d0a9207846dc887d09220fa426f8b619886326c370c16514f5137e0f083e9084a23b46dc854d0a9221f42488a0509be15f60b2857c89bf15240f0854d140a137c2bec36318b5137e2d085490a9a2814088951c87d31094476854d0a9221f42488a051aba1104646836309bd07662b985f0831b078421288ed0a9215342a585630c5e30ac31a863316c22f4c502887d02ca2f2c0c684670922042c3a386ce831b2d845e98165006e34cc6728da505720b740ec818d186d076636c81d904820e3c18a41e18dc21b640f086e7060e0c441f4857d0d06158c3178c2b0c6a18cc2ec8b6117a605945e58c471a66339410c82b9194608dc4cd801f19d20ada623c54d0a963574233963719992f4e2a6854b18a12d8621288ed1b720aec69943e9884a23b436c86e707d22d846408683198e178c9428be496c32f4c2f48b611be92f4e36c86e70d050fa62348bd707d2313a2bec6710db21b9c341857d18aa311c234846f090e0fa45e98c6918c60fdc63d4bd3884a2f4c4764c85884a23b46598db91885311e6238cad19da2d846214c478ce2311a62acbd72c0e326c623c0372a29302e605883097cb0d8c6ca4bd7884a23b46ac8bd71b2a32042368db91c112f5e6ac842511da120c2378c5b1b7236025e9cdb919092ece01b89888e4f2ecc5eb8c9117ca00dc5e98d41188e1c9c39d8b6d1aa2044c238813896db109447686d90a921534373849116d9311e01b81170eee33425e9c5a32c9635446ae8d5f14f6348a5d9cbb318a92f2e01b8c46976710944768db91aa232445d98c591a812ece21288ed1afa35246ad83f71a99205e40b882a926b15242a6887c8ce71f1c393872b0e761ef44ff83a50b3631ea29fc72b0cf5134e2a6854b17a630845f544cf9b2a2ffc67a803729b24c7408bc03700b201f208acbb30c66109429f8bcb19c6016c26984470766133c03c8673022a045c064843b03f64eac2aa4931a63a19ea497c931125e12fc49a4ced884a332c4764ceb9a4a2b02674c263065d338e65984a7179502566598095188533762a6854f195f16ec1e24cab894e2f866498be12a310c5e1f892a280070c5c0014c93894e4b8263bc03d2a29319e2d095f0985718cc31a8cb31aba3232614c1111a792f960b2816717ad2f8e020898896db1a1c43e4b658e5219ea5b0c5490a9e05945b34a0180b2016c50047cb80b61fb2367c6330c6a137e6c08d5d1a4d109621284df081a10046df44df9baa0fd46f844258a96153c98b8425187a103c6f84425881a1064615441b82e60f7420d87cb0f9e1fdc21286cf09bd2c7e2888daa8503032430682950501273637286d70d0d26764e6899d066e267a582c04728b12be62f78688874314440fe41358e020e8207bc13501ee2aa426389ba95bf0a545374a63aa0638623f6c4a702ca044c26787ed0e2e1f8c5f14a3f8cc21a1a48ec509123928c60f6851d195d27d622684b0939350d4297487d93de281443e406f80de370a4cdc5e30bb216324c8c1870d4a0d14ae4497b830e1a94a718463065924fe06d802e8ffb1fe43fe4927818202ec43a491d82e64ebc0e095489233000400681388eaf1d5c1da49118d321af238ec49326cd174e28f855d03a61d422e8c0f100fe1cac40f85618ba615842e8467b806a1c720b4c67b0ba503be077816900fd1f163e28d288037006c6d4490f803651f2485c01b12f5242600d8b6c920f006c5314529803614a234ec01b0d39065600d819491d7006c47547f580361fd2481c01b2729061600d81849203006cb424179803605e247fc01b2d1d23ee00d96a491ef006c9fd48e9803659e2118c01b0461239e00d95c091cb006c6dd48e3803636d246ec01b1bb5236e00d93fc91af006ca6848d580364eb2469c01b29a5186600d8618919f006c9b448cd80364fd2465c01b271522fe00d92fe8d8b006c36248bd80364cc245cc01b261522de00d929c90eb006c94f40838036020a017c01b005d163600d858c815b4b0c056457f8b1215dc2c2857f10e922d602088b38c6a54521d5c7070755108610c8215060e108221ac1df086921862b9886084fb07bc13e474f881a1d3a168c6f705a114be282852e91630cec5b248af8d32) (ReplayFast.packedGroup 6 0xffc71d83fd1c810ffe20b83ff1d8111760538264805700ac22e4c63a706318c914839e9b2b35eca6b83149b2314f4271849e9b1f0a9c4654b95972a0fc26c6c22300f60194a2b86ee96c3090411f8b608d831c043604d8b8bc216326c0d5d1020a0bcc0668219054a00ba6bec6af1d9535ee2f48cbe828b04fc0a2802e8feb1b743fa4d799d660a7c74347718ee2087a269c07b09a535cea818c8494c7298c6064a1b8a22286a6b7c2c91adb118c80a4d6986e222dc01781e9024e0bca6b0c789283d338e6718a8e9abf2ad44de84c115853576212814c9ab7128c24f81a309ca14e26acc6fb2855286e28e8a1a8a97152cb57858c9aab010c76e4ce782b2339a6a8c6152cc13536821914917723eba6a4ce7f07ea39ea52bc2a502ad13e627c8a569a871094094849e9a830fdc7ab4d3d916e0c5269bcedb08ee3b3a699d0e72c3a4342698c3c1005d349e86583fd21b534961f68f5897ef11bc5fb4a2ba13e3bfc2029090922359ac515468b8cc60c1c34546858e0e53b4342466f922214f22dcc5b90cdd269e4ce89a69a472cd49ba4be38b622f8a68fc0431eed34662ce963c9a1f059c0b58e4699eb078c316829099db18142c64ceb9966091a674cd3f01ee339e22884b099cb387422e931e99c726bc2608a8c969b2d3429c4cdd8d461a7c4cd4cd7810a4fb2668c59f0b46511c8574ccda62e1812663cc47203532ce2de84ea995b14cc24f4ca385720afc0964ca18cda1b1264dc6e903ca12d23fac6050fe932560a1802e98531b74302892e8c4b1c043124769803a30a21f4c76907d1324626984ea97bf092c126830517bd32362cb9680978f00745e34c8585e20ae41794c8181e60f3a63dd58f137931a621284de8917122c1cf4c63873e123c9c1441b8a0e106a5e3c013178d2e565ca86690b193176074807e98b71a74aeb4c55ac36400a628cee51dde0ff47734c4f966e27c417b8b00988f12142438481246124be33586670b191d563aa892e8bff17fc1f84c43887a53aa131c2630b1930f65ca9374986f19d40b28b92985727c42658b86985300940b04c1b9e6a19d479c4bff83ae079c0834bf98146037a5f8c1d528392fae95a8f5883ef2f5c36e81f697cb594c38088e90d7923eeb2981dd03aa23ec0da4bdf99be0f525edc2fd2a0d2f5e37f86bc978f007c4804bc183ba07540dc4bbdabba2a4a5cec1a9034207a25b8c241271114fe3de800d0a7d2dbe2a884cc856b0ad42c64b6d983a094a5b0ca3707ad2c16102810495ff0b7466f4a37860a337a502c11f005d280635686b3228927ee1b782a90a9200ba4fbcbf129f912e6b1f84b893df075c0f3810489db1a7427649e18daa1b943144737822627fc2538ce70e6d2686091816092eb54bcb078b70926b2ccc17b8afe92271acc358926c91db23b47e484911f9523b624b849523c123962ce85a12041233ea718bcc917b21d4258482f852a29b23d9c69d09e50c9e19382648bab0dbc2ea83f08e970ae41384183830605fc017473f8ab2155c0e994f28e734c04393d14722ca0fcc8a7415782ae04b2392c7f529991bbe036806903d11bae0ee9315251e185c21946e78b3e4e9a36cc0dd26b51b3e18886888d8b0c14472467387da0fac2ff84f08c7318e40b581651ef118e672e81671c8902562ce821c80df02540374623812a51622e2c095160915f604a8a368a9f02545ce454d812a244a2a5c0952d59152604a95f48a67025431c44eb812a4a2a094c0950251137e04a88ce89b70254a1444d3812a1712267c0950d8912e604a88bc884b025495843f1812a1bba0f4c09503d10fa66758aa8876f05c434884ea862f07bc19a874b27250a861508317154a13045514317898e5052150c9b3136a12e44db41398b26205c32740958542025409c840907e63752150c0950272102c2048dad18790786032824327ad04e604a813906c632b20c6c33b03f904e604a83a317ad04562c983b6812b045404a83cd0db21b9c34186eb0c4615242a69540822b045436c85490a9a1b9c2a7813916ba27942618b6f12ea1a0a09ccd7b17ae36543678095027235b40338cdd186e164c33a864f10561c6418b4139883e35cc6d68d8f0822306a08ac1151af610dc04a86d90dce1a0c1e58d6d0d0e19c45eb8d950d9e0c1c41c8cd71b2e1f0c412864f0b42326a08ac6eb0db215242a686292a8102560f0818d012a109447685490a9a153c08a846902d60d8c1508d95092e04e441789f6854302542348363084a23b42d094e917960034500805b2a3a30dc26d83c7092e317208ac6e7031a0bd436c86871269025604a8c43178e063417a842511da1b642a4854d0dce1a1c663887d140a30ac33c84972c0e326a04acbc7025e045404a8d5d09be331a04acbc7031a05ac08a8d59193600d40978cb3012a044cb2586730e6e158c6718ce6822b2f1c01a818d02d60bd45b68cb308e227fc39b87390e2e1f8c39287ef0f8e0454663418d831a07865ff81e1178e15242a682a11782121c02089ef07d218d431984d287d354545e342a1978e16840f0842511da36e45f5863308de0a8432788310eca2f1c21288ed0a662ef49688bf8854315242a689ee83c32f1c2348bff03c20d8c5ed41e1978e1684234842511da125c2488bc117d60104319811303c2111c2538bdf078e0fc20f0c469084a23b42a4854b0fd6)) (q (ReplayFast.packedGroup 6 0x3cd4045808525863d647a0cf0d04d53cd66ed80f301aa5a241358f21a93e2faa786d2b51876527c36f801a9dfb10c47094eef985a387410d480990120fc2773c2b91dcb27b41b18f77206e50248264b97a942130c5cb843716bd3b3e29d8c21093d3ad687f887c9d673cbc8ee840523993a1e19187a18f420ada712c66311a527e625d89f89be726e46f98a909b6f527c95a4d559c4a024263bc4690541280e63b9657140531de25e8db6902f03cc1e68c77211e415c8578f87215616bc2c98817016531de6aa8c77007a01047774c77931255b42b3924718ee3d3a6aad01d24fa22d48d2403f807e355270ec03d00823b9222ec17b08b9386e7d7904322e2447c24388b49c2f45ec7da904b17c642ea709ccc3038a2f32582c8d7160938462198e0d8dca1b7c32188e29c13010465e41d98af60762540c337150138064d6833713792dae53f8a8b066e2aaa23cd1291f4e11e489849019ab637ac4809688949b085c095953104ba00ba516ca2d149a0cdc51a46b996d61ae42439178995742e48aa911f195645a26ffcb89226a19d489c4dfd91c610ca6fac619052137ce17e8ac49be30b9c1634defa91e236a147d50d00ca542c068828e9bd7005c9b64de78946127c28f84669bcb540c2e386c89adb11a46b647b58b2a1ed26efc5972a951ed63da83a49bb30d4418a41b583a606d22eac7070ba902b606680ac87b70a541ed490faa0a243a485c571121506562b781949b5f14746d748618b02218246acdbf11a922fe45f8dbfab3a21a2349c4e1092215c41f780250ae61192284c08d010e023c434802e89a7088c26941758d2605d2254c50909512df623d8b7c931f263c70c4db986724a5a6dac339291136be19c946c91a7571c4694d959f4e44a481c965d22712d760d481a10b89279621c843d294e2d744f24d6f9b6a44ba6adc01526a533b667684091bb133b68e983f323b9331e04f826719ee00bc15ac17f05692f760a493ee834f11f40d34bc7988e2f725cdcd951b7d22b6a98825f2b491efe36d86288643115c4348cec8563099c7ac41a78906331a06ac6270bc2115c43480d5034e078641f860f11960d44a12827104d2074459a8cf6834f115c0d380470122078438693d51889078631383cb0bd2115c43481a7008e2784048801d1b75069e31385e9034e212418a8dae834f189c06a81e10bc2278422b8869034e1c3c1ab883f119658a4158826b008e311404842b18c1e0dc422b8321284a09c40e888ad056233da190c341070a2e6c22e8622834f189c06a81e1079a0f2c2f085d713c2115c4348321034e1c341c8862903a62d8c46541a79c3221a40d38bc71ab6011c133809f012222dc00f87bf16c60aec6b78db9018535be6b7868a9b73127c251852708cd356e13883450db1069e1b8826904d6069c642804703b6188a5e3c8691bb6011c04f88b716c64dd439c43218c4e0dc40f083cd13c2115c17682f103b6074c2e2826b06421b665e68f5881ab189c1e683cb08ae185436c8bc70122011c135825b01a935466ad887c81ab03547ac468b8d162a2a4f6d151223640f445a8faa8d17252c14a8a6a88af515422b448b8f7e35a222bc48b13da115c383868a891717a422bd497091627b431393a313c236e44f68457017a02e46ef9653116e122c17985bd0bc235426efc4570916525c4f68267278636e65318d3e9aa327b42458457017a594c6dc8615291e236c6a8858c9bab104c8b54d0d993a343414f4d8f85de571c45b44f389ea13cc248853c96bb130c5ae445788ae189a6a8d5df0c85115e081949713da574424589e105e60bbc2de92c327b24f0c12c8db92bfa09c415f8d51002e055c1e585e10b1a1c9422b887c9aa3122cae889ed13c2525c17985bd1aa24f649e18259011624022efc26b06420992245cdd50e0e08644f686270c52177c6c7447588ea122c9164ddb9bb63c749e08f149bb7376c8a4841722dd376e208840b229d3756a4b82191baa02f405c89ed116e27846e84c7b98f644ba6cacd95080e10348e14dd7893a4e6a190c26b064209c26eac74b043227b4ae8810313c2189c17881e100ca4f0c12c808b11a5374e5478ac105fa26da6e1d06306c646ea6dad12d07f23c3247bd5c711ed36ce27a84910f651ede3db86089b2b47748dd841323b131ee89b8409225127b64f685ed13da36542c14b1586ba2f5a4f6c13513da36cc9e182671ba527b66bd8d95162a212431389ed0c261b949ae8d7b1b6602f405c8dc304ce31ea4f6c9ed1b2a2c546da49ed93da374a197d1b3235a10248d542b5aca60ad41974dd393c235ec6d980bd0172189c6e1d6531b86574c6e8cd3f01ee533425983c12a41370e1e58dbba99a34fa4f6cdb304ce189c9ae89ed18f727846bd8db3017a02e405f86271b2a31ec6dd95d31b860f1c25a8d3e9b8734fc5948a1b1b7f479c8df840923b136ee1e683cb1a7e03dca6694b102aa4c5c6dd49ed9af627b26dec12703d127b64f68d3e9b7743ec39c82752186431420490c09b6736cc0814db984b64f0a6d9cd95162a36cc6dacd7b109136ce3138d951b5f0f34b344a87810a2332508ca112cde0cec19a8a86942328845088a129b5b510c0cd4dabab9e163215ac25f056a0cb26cad4971b2936a62dc83f09a47348c5e64da599be092a6cfc875096533b64658cec968b2c4c5a28b3287ff) (q (ReplayFast.packedGroup 6 0xe3c16486d50da60adc2fe94cc81f7077407d85c480cf022c0ab806701fa52440ab8067011603ec07e808502fe03ccb3680bf08ae228c4668689285a543c17a82851876048c0948a1d157e54f43ec851305920ccc3a7417f82ae1a24045806701f603f4042815702fe0a1615f96532a1e2baa0bfc17f0792055c033966d011603ec07e80850ce250b461d950f08ae0a1417188cc850b086414242e388ae048c142d53d1c3505fe0ab868900ce022c05c80fb01fa02140bf82bf2ca6233448484251a2a23d46908a9718a505fe0338157010a05fc142428f8d3a13c2142c08b01f603f4142808b015e083c07d80fd0ce248746a6889b119a048c4f684091c2d0a1622b8285093e04a467440678116011c048806702ae1c2c1ab8c4480cf022c0ab80671ab6011c061950f18c5019e06a808b008e0244033815700c602040308d5b02fe19c40618dc7285a24042198f4f22da42e48218be31f5d05fe045804700ca024407e80fb2a1a08544668123084a055c0bf854d09160a3a0bfc08b008e019404880fd01f6543410a88cd024610940bf828f04ce0b220bfc30702ad05be2c7950282af022c23a80fd02ae52fc23c8157264a022c23a83c9008e05bc05c8f451bb21b54b298dba82ef04a445e416f8606055e045847501f603f4042845708f20f2402388a302ae23340b78177109205fc22b86db0dda352c9de84332a7905fe04580fd01f6115c05c88a30792011c09488bd2a5905de1b88123290905be22b88a301720c5470c8d690daa4ef4aa0415788ea115c451808b01f603f4042950d119a10940ab816f113a542a0b7c08b01fa03eca8684571146233409184250172011c6c786e50cd64f6424593c682af022c23c83c908ea03ec22b88a3010a233407e950d062a0b8c6c1884f084a04a40918e19008e115c45188cd062a055c0bf816f05ea02e405f80af02ee4ef422286f109ee0b2419989b9143a07ac0cc8745261a1fdc3d3837f168a130c5868b3d26662caa0bbc87d05920d740bb849c88eb022c0238091188a11e423a93250116011c6ad886907920d5c36a8dba88eb022c0238d5b10d211e41e48c5508ea53347a94c558116011c0488c4508f2315406a8ce301160f245ae8de11aa221248978dff2925354670c8d3e98ab022c023809118aa3112614c6e51851315623c831501160f2470c837116ba378469f4be9994a030a432c6d5071511e65f4808508f231546a894db10923204a6d808b01f603f46828865084a594c4664d5188f2022c5f480fb01fa021422b8371084a33a645188cc98ab11e40458be901f603f404282bf2ca6315418a836d15d5315623c82bf2ca6022c5f480fb01fa02141b88aeb884a233223ccc8108f1227604580fb01fa011c1b98dbf15d6027c01781230917099c160447997d211e424594da8b17048c017448b97d211e42c5836d011603ec07e80850606542c05c83512ca6233409182691dfa1ce2091c1231b7911e60458be901f603f4042848b19c62194b2988cd02522274424912908f2315244ed653119a225e15282c090cb022c05c80fb008e099c63d884911a61b94335928927b2224c46688a510ca0bf444b448b97d2022c05c80fb01fa0214023831506e2122cb298d3d119a360c1348cc30e71122e18a837117d2022c05c80fb01fa0214023835d0572227469e88cd03d2360c09492c50e72139c24586d5277a354244ec215181a229443284c311391ace35990a899c70dc44248d04996f3114631c047033e06943114c5586c640e2628c20318892fa604580471aa911d604580470dca53b4480439f98c60e7c246847496ff314462a8405082e3f9a501ca032ad52c1670f858117d12bae147942282ef0dc445b8d8303d205dc29c4a3d96fe127c2c083e308cd27be8408a3d1dfd205e21e8b86901332dc251434186822f322ffc5fb0bfd185eafb88088a972afc21e895083ff047c9504105885e10b4a4f81d503c62baa066cb4d093d02b618a85b68117185c04280ad0c2e022c02583c925863c4a056c6172ba2022c1e480ad010259b41e6854b0d120bd430b80cd020a07fc045804b004e009458283c92c3203541388333143a2afca9e85130e9f07f4671454b8c2e0214ae8808b079202b4040966d0ce24b0c7a0804b079a57f4138802f054231dc0a186890e96328c40b84910e9e152c92584051ebd152e20883f71ea902b630b80852ba227bc045804b079203546748025004e03340568b051aee03dc1d3962504c21c4caa093c90a9533a60458617009633a41038d77277a4c9406886d5197215e49ec8d8110920c54488c9111d6533a630b95d10116012c1e495fd19d200ba7a8c4b1096a124436a93be9e830fe430b92c30116012c1e480851e2757f47a0461781aa022c02583c9079a024403086171e262eaca1689009e270fe4a1684330ad50fe67a88f1307f23c72789c41107ee3c4a7a8cf1522be10148b746178116012c0488063079203547a893250c2e240437284b52a593d5e1a284dc8c2f022c025809100ca0f246ad8f57086201847ad84330c2e32e27adc56b1eaf3d4499280d51eae37cc6b74f5781163d449928315079238647a9c0d52a593d4606a8f4887f30fe48b24f4f96ce53ac36884372c9d3d26ab88ac49c3b011470e4f45862a376499c4f358a7a52bc29c408b975603546ed80f31146) (ReplayFast.packedGroup 6 0x2d3e34e84f491ef01642d888f6967f19e433e8f7292f3136c4bc8a7a967354c4352895a961b0f8c29a48b991721af2051c06f03d2028c0174a7b89b629ea015c02b07b12c0e58182f716712a8e17d82fd15ed2a364928439136128eeab191ed0d62479a516d14522861ab489f4a279dbe03ac7d74a0781563bf24fec1af27dd1f163e28d96936b251c49b833b12a900ae2f6802a909b2134513899f05f628ea22ac4551bed25ae6138c3c9263016449844bf93fa281c25f8a0c91ef4d7c2e644ad893e12b4516402b8056189a417c0c1017623da3f6c54901851ede98b832085e338044d7414b8f6e2492015c5e902961c3422b8869041200ac2d2839105e2074c31488492b42232a178c02b078e16940a5870d08ae21a41c881d313c24b6431484b511960bc4ad0935c85e31c3495f862925b2155c104845705e24a1c9cd80152bee1fb46b742f184121544234849709220bc43f6c9290f6e09842618459905e2a32178ce77225644c47d390b70fd900ae0a5870d25b200ac0a582090722074c4f0884912d60bc2015c5e102961c34314860f256e074c95f92d913c24f542ab820908ae21a446583d1154600ac6578c452cd100ae259802b08b226d4ad696250a752a8e28f8b3e936b19044da8b0d0d1526ce55189b309862aa25a2d39b002e153a59fd669262e274a494c92912a52a7607892dc945f18546f749ed84be25624bcc25f0b19052e2f4814a8f6f26bc14a89a88e9f04fc267426195260a54539414b81ee098463988491a7e38641e385e108ae21a44bc866d1c32329ca2f90ff0c2a523c4f6825b0296014c9d18ccc84c3098407b459b8b361edc1d2426193c211a42eb82611a7e1d3c32983c7145d194e70c865293db234c4dbc02511b509864f0845704c234fc4db83c7092a12ba4dbc149167d098663985d70bc2115c4348d3f0e9e09844db86150522242c4f642619a7e1d3c22b8869026a4e8c4f085d70bc2531c5a283c70752565c25794cd1196124413080bb15392d163a78469145d26de4db89af124a26c44d4843b052a44ba517c4571466370a302c44f093d0986acb88eb299a163429c82610c0a0284517840d08223cca59fc9d30f1e59a254eca2f146757cc54e894e945f47748ec89df88323cba4e9cced238646e48dd49a7945e267426580fa933b26744d389df066a274a07dca3301f52cf68e8867523a92cbe74a81651f8d15d61808575043d2cae2d2939a936b3e6c4da4b2982920b2a58cc363235501ce1e08072962b396c1b18e78962710cc06d93d692bb4d344ae912e961b27947e0848723892bae2d2938895a724bc1784a87924a254c17e894694f750642c64a2d893e128c2558b2893df343c7cd49ed83c636aa0c4c01d003e062403749e5890612147e849b59f4e44a489c8a7b223105be0b783d692d7540c1e84967971613245d74901a9922eba329d53b0969193621295ac8ac7194c2b1864c91e747b471191c2913b016c1a7489b8f7a003463847d9829632523a7c45710d2512c30983b90866339c1e880d7075200ba385c6ef27ad1436471842c89f3143c28684f881f703ec5898339169d19ae1ce848716fd188eb3a8b14834f069c5e3458f8b1e28b459d833916151716953847991e611e22c7ca2d06760cd458c454d868a55ea260c4c1087a10dc4b344c1965e25aa245c9e50ea911e6569922f08223d0a23ac46f090e3e0a230c46124e611c480f446188de121c809438f84b624ba181d07117c6431a171c6612c7e1bfc3fc83f0850b13244da41b5967e2d2c26189da83574244202909e8347426423b90a082ff19d45f14157aa4e27ba094c4c3171903ee5198a3a81ab387410f408b83b606d2042d2af26e5019e0d581a303d1018e04580af00ce0f341e580d502ae018c37481d70db6079c37681e500f62fb495b8433096a04a407d8085114626e455f8c772a7a24242608d2f1b3a2f846ee40fb80ce018c37483cb03ca12d40f386ed0866075c36d92b706e60db406a80fa8253019c031808b015e0f3410740fbad1202b67a78d1280c7018c06a88a280c7022c023806301fa02441818067079a022c02380ad00c603f41e581d30102024417180d5188a371c5014063815a019c04583cb079a03ec0318a870252350c3ec813d0541018e0458047012232dc03383cb015a022c023809100c602043118deb01aa0f340bf8c4502fa11841c7417f80ce022c0238091079a05fa056c08b008e02b407e8091050a0c0e0d28c44850b022c05680fd1bd6019c06a81d9079a0a141819363071f405455343038606022c02380fd0122019c06a815707965334372890104023112181c08b008e03f4048806701aa0f341818c5110f90c0e90e81d503a64f2c6a68c5119b102b60458157008e03ec0568425150e32dc01741578172356a056c08b01f60a1403380d513b20f2c02380ad256e156436986d70e0610cc9818157010a02fc543853b025205de0c284f482af022c2ac804702ae0242056c067011603ec14283cb008e21f405680b902ee2a1a056c067011603540ec83cb008e37ac05642858116011c14280fd012232dc045804701fa024403383cd05c7128c0d48c44850b019c04583cd008e03ec6a18a870122188c142819f18890a16045804700ce0f3407d8d43150e02440bfc4a302af2d7462240adaa8238642db80ad1bb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49827f5cb57086e2e1a7f1ccc304d13f26752846f1d593dbe83783f720f110d638186bc87ff5824840432787fe3dba053c0a7086a18041934ceb88c60b1a668cceb0499223e66893228d6f0854038802e8cb31adca838659111e245c37e83169f7752647344de38ff22f5a6b9ca531bc532c69768cb10b3a49ea658c5a125d9310650e8513157d2ef62cb85930b2242ba5a6cd192096164482440038bee000a51ed66d0a7124768a787b786c6412a302c1e3025a24fa2a6c25f04d112b6474967a83c3101c8a7418988123902066d6171779028e05182bb057e3eea051c0cd10d2189c2f081e10bda35ec2518063062a0f441b8818906b6588405d81a9034203041648d3d03fe028a0c4c6270bda21a42f081e11af60c542a6806307a2033409a818904ce027c16480c310c243ac314870d095a34fa0c4c3710c4e17b403183d10bc24e8c4f084a304e2014c3028cbb031118161c8889503a635ca0c4c49f094621a41058b4d196212b40c4891c819b04d4135826906b6189c2f6806307a2189c2f085d72746127c60a8c45019a181422683b90f6d033631384a3195e310495f96b9147a1c342eb85e101991a66078883c819b033429c869906413eee138895f17ba0b220f0c6f903c13e6e76d84131da90a4e75b82931d5d3e0e20983fd1ffd3dbe75b8eaf080a38da787c6751e1d3db601284511b3d3c3e8a8836320993036114947889df19cc2774bbd8dca3034179815b1881267e73c80eb1e1d246e48d899e938b27144ea4ba7986a4baa4d9c5af0fa50a1614289b294db3b2c7b280e922e10ad601282b504c929762618a6c9437286c7b68a2094a72e9ca598a5d0a0a294a066c0cd0a7907f60fe8bbc92ff163c540497192e225fc21c8b5492e310dc21e89709edb144c5614efd8282133a743c0e91dd1389663f89fc97f30a1c5fc4df5995e0f426d9c5270d1d36460b2811687770eec6fe4d818e52003403e42af855e3bf257ac0512c9124d657a89348f9711c43e54ce5988a36025d3c513174d331e0538e8693db0c1c71246699b7e37d206dc0db28a50efe33483be864b180c19244558a4e1152351c6a313d9242e6df890a97ef0c14031441589ee1052502c2191409245e4348457122d248643484571241223e4348457111d24564348457122923c6434845711e12346434845711a123164348457118921e6434845710f123f6434845711f9228e43484571145085e10b8cc68d331a646c8417585f605d24fdc63317ed20b62b98ce48eaf0e543ab401b842e006a3fac6e50fe91cde34e8db28b3f08644fd450188e21cda27ec59f105912a60f784a889f313f427c85008a1b143421782ad127d3da62ee858c923b24746574af585fa2bd27adc3bd1b991dae871876b2479051e0a38141005d3d5649f92aa9ea7090411f83d89e9f059c0b58e4e974b3ca41b18ef695ff2bfc12546678af6199caea486f90de186494444cf844601ec2674b8b8daa2e2a52dca5b0a0e2e924b2cab312c922fe9c481d9117d2c664d48a7305fa299a559c6790cfa49aa13dc27b07b1295658c905a925f144c27d8a548c43367c43a8620846324bc11844bb980202d44264285850a2acc25e89ba850b12ec1424ba78a3a2e9a1dfc3bf095d385e7ec8ea302ca385a23ac475214a11c47c4461b8776186c2164e17a0e23a8c9028e17218d3d169008675240930f695795031879247649f88e325551106220891c9897312c6e74f43930e130c5afc99308722dca4c3c98708722d7a7a0cfaf22e239f482190b90b4205945e54f1388e2121c9044efda51a00ba0bfcfaf22e2410c8b6817f21713ace8b383f522f1394e72984910e7d394e25784b10daa553a722c4d31a25386e9528f1a9c2f16845e5428984560a2246dc22b11b5380609088bc97e3155c5f8855890a351e44284d298eda1d9c3be91011a5242c26fbc31100c537765d6843d1329373649f84329b8752a4b434dbda29a0d8c8244185830a2d3a6d5c08d0a1231c612c8cfa90a331c442846218daa18826d2cbbb2c3e367a6ced5390439360e49f8529085d36064348c150a51023e0478062870f0e1c3894d77946e092a6b7c98d132903ee07d858e9ad34c9c73c4d67930210e45ab4d5581e203b471b4d51866a2c5a6a5c4c91b992e9e2838ba6820b2f34082406b80d6037a196ccdd0659350e47a8d3986c6314a697cd6717990d3e96e9081069e4282687c4eb049533ee437828a85130a2446d4ccd999a3ec2676c3091b4933a681183632169338e50f80b512a5336698d8290999b394c0748eea996f246c5874ca78576071264ad46f256d021604283d298ef3054ad64c71a56a4cea631caa7158a13244dc4c558072010c722464b8cea192a2c5c22300f6085c143822b04b2162a628c0bb18870304017474f844601ec3a74a37946e540a61ec42f085a036cb0b44d39886134a613c229049508e611e830b04712f8e83b867520f51b4673283631d61134e36894ea87e3134c1f8493f81ae24fa5f0d5130ac5218615d88608c432e2c25944d389a618825e3c5b10fc103ee4ce84c901f52ebe45b82f28a33146428b8a20950341d41b191f08c7b2b0c5408a8e865734e44ad832b065218f4ab0450194ba14045294b95802633ea5c5c6dd0dca1ba45ca4b5d92b60b22192c0ab064a0992033c0670a7915f60d481a10af9) (ReplayFast.packedGroup 6 0x205438b8767255209cc1e491911b9e0ed48cb841d014231e403086eb034a31a2528c99d217e25fc8d385b108064162503c08f01c2267485f897f234e41642cb8d9b1d1d272e07892ec933b46a482c897f234e165c4ce9191046b08d4129499d93962674892919f01e20f2474749cba31610248cf499da0b244944bf91a713962674747824d130a556c3af91910ef60a644fbc273146d26764e5899d12fe469c047823f23062be433e8992939726744e58e8f011e25424e5d059224a25fc8d389852ab61d7c8c8877b2a0609cc14c499d8c4e25fe4ce8e8f079a25fa4ced125133a464402d90592352167497680f1233d26761e3897fa33e462c20491a892f3099c94449218b2e2db248fc59718ca4d9248ec05b0369245e2708cc2922b4b0409b46ef8dde5aa22bec0bf0af923fe25988f1aca6249c04548d992be142245cc93f279d17961b0827106c21b0c0d7967d159e4bc445c9653278a369c2f248c3aa8e189245cc8c306c21b0cb1281af0bb62b3c978967d2ca64f142f2c2c912b602ec0608d0e8bb7594c37f85db0bca22e2468d4cd11933db469848c386c259f44618c630b7f594c2df48c581824e6a461c36117c909b697a826c918317b403147718b3a1dc243cd0191f063fb42008fe690d71aec43586970d2a241a43ac24900c521ae9a586ba90a3325c33e90ac8de31bc442840a388ae028a0a3c14710f919360d7864c8abf198c2af485187720ec4a1f84328de30ee436b8c948da34fe432cc0630205041e03181068c0b131c55346019bea0f622e9c36d06e221222dfc8ff17ad00fe70e803e89ff13fc96d459f964e30e4611457f8b42367227ac5a10b464712250c5a1043a1d84412864f2a2218cc8cc42258b6a089221ad225242e100491043878826230a1bec5e32d350bce122806284fb08fc031422d8a3e11342e9855d0dba55e20dac03729cd037e15f8ca680c3018406f417583ba1812062c3110189055636a85be818b031408140cf98520bca062c22d0482031415d81b5009a02e413480cf2172281cae9965308ae038423487d910ea585406d83c702ea2e5c5b340cf857609a450380bf0172594c0268207020e033c46b87d9024205542bc8571030a09f429d844482ab4cb405f945702a908b606281b5009a02e4134824b045a42e40a1834f8d6e0f5a116d457049602fc05c82bb060a594c1038b61265a36342bc87d902ab055467b81c5069214ea0dac2bf018905d6368834f00b2409c1b190ca818b0c440818175045a031413481b50bba179cb298241060a0b24456838701c20df444793771a9a2c5448e8ce91b36102481e4175845a031413481b50bba179cb298241060a0c3416488ad02ea0e1e45c86d508ae574c259954082eb09a42ee85e7059222b405f965308ae0384389837d111e272ca2b8387063a348c0ba8979169e1284529897e870f371461888510dbe13d45298539150212842c7437d817a02fc1e3939b1bae515cae996150a723c3439b41b5845a03140da427daca61c0c45c41b5aca6081c66b88cd021602fc2ee85e7015e090416482a9055a04ac2c6844528ae09a4301860109ea10d49a080e10a7611a424f83c71ca609f40da899d1ede27dc725859f1f1506d622b8387098606d452f8bb106fa2c921c3c457036a29445cf8b1d06fb07d449d427d88ae060470b41758a7a1c4c6564155a8ae02f4b298207265a4efc0838cf70da64c2446b40c586ba040c116824101c2055444780c5243a2c546748d9b00b22f9c81e40c5845a0554120826728460d6c1a2830d06220c1419982f508ae0c741be82071ca211149de810719ae574c1e886f10daa031465784b302ea14ec22d88cd123e23f4264887882eb115c28f8d57119a247c435827d02ea0dfa1bec457070e32b4a624155817a0d6c1a2822d0bba179c186831104820bd41e3939b28ae574cb0a81551e820df432c8539092227d4651857f119919661e380bd2736574ca2b865901a6213cb0c93cb07c64bcc2bf858c8cb302f49cd845716ce221c67389f5119a4c5c32c81651a91221e22b954086fb574ca2b834506660bd47288f51088a4ef4248851f0de2328c466817506fa06d20bac7ad0f4623c448a89210bd623420aac2412ba65854133942306b60c34188830508ae038418e8c3b02aa550467389f5119a14e45298cb116ce42c448b4155aba6515c1ad834508ae081c22293bd020e124428f86f1018a328c4668155123e21ac13e891511a221e40ba88c490d7055444388c110d6236446481eb02e936a622d853a99633b1484d9437196132b6251849f195a14e4271844d1b51394610393e49a1f367c43e49cb9f26394402c89ca96c3081c9968d0e939759449768e508b3f3f844e58f7a845b08b415c83050496167c5b0824b0206086418880d10456233415688d52ad242e622b94c48b3f081c99682692ba6040c12580891a1e36342cf857919ed42c62659494845b092c1168b60a14b0fdc8b0508f89224e6a116c2c90206099c05c824b042a0224188822d045600bc9968457278e1b9410a83d70d923db4a6250859066495a837ce691d82557c7394a5b925e296a43ac875078258520dac457036928063588a0122fd41968bb86af22f1416e4048cc2a0ab0c9c0b28b7e844b09d402f8224a06b16642c8917c8cdf19bc29a4d0fa8ae343a809c46b08fe)) (q (ReplayFast.packedGroup 6 0x57b40b78ec7011e31da0b7cde900ea38940708d9b16c205bc87246dd8b3a336a312c0372d6d100608e840107ee498a2a7c7170fc60ecc1ee844289e704741fb909c8963565c25792c5117a12c467386d50dba027404f81d310de324209dc46f2bc504769268ccf0aba1034929811d0a9e13cc09d900089e7594c0278497035e14f4279853a8a9f333c2ae840d24a6047402781b30276400424b89e30a7a14ec2bb81b309e713cc60a814c89e74ef4af68b950da605da09dc55d24b21664243813b01c2424c0478041043e3afc3b181650e7a01de48c807689c721543f584658eca335209dc3f7212601041fb8ccf081a494c92c8487023a1664027821f0ec61cf41a4925109224b2c271867109e6062c0d9813b026e47f408584cb0d5e1194291896689e721a460a93631172189c6b344e3892249642cc821f0ec220943b187f30ac622cc357919523fa256c23181b309ca138c27984a516dd0d263b088250ec601043198c6109ad04761fb840d24a6333c2a784572c7e136499e8959023a40041a4852b011e2b6c5b3434981c249642cc92872126023c2b78ebf1b36437422b8dcb16c220d4103953c823b02fc22b804f1b96125c9d9814d023a023c1ae834916c2576c8fe454f87ee333c20692532c7e18942f29259009e372c60a80c32d72134c64f87030a56153c6b3925108f60534800495992b2115cb1f84d9166125661fb843912b2372c22b808f16c22a424acc62712d915762ae84111a8115762ae8f60905b1604416483596da20d21c3c409070d162600b8f6c804300844ac450b8b12142a5b5c70d257d00fe1d1803e80d301a45fc4127824e331a286c2190a192a765fd8da494f733b41264a61808e360a52cd65314f520b62c4882c92b3004c7ad486f9b7e21ba196d6530659192e2c9864a8a1715ec28546a5830e1a944ac41f786220d740fb4a2d838e265a3cec51525a61e74400824f261a358c1354029860a00a24bdc523069625ea1f9c409080e0fcc92a49a78bce3da2495c1eb03da07bc4954669855a0b0a068c0d10cd1267606888d490cb042c089936324bd207601b80411c9d165640e909d0b2a420240ec5970b46488a406c2c7185e54c2096d021025a207234cc16b1a9d04b609683c71ff6219472c8f8900b6403c54e8fb6825b269c778901f025a39647c483c9011e3fec807902107ee401463c8699081a33cc80d47bfa95230fca24939a8d3316bc95a841d101a32f41dac8150e2e0022096cfb7025a03c4807412da03e269c77890210b2201d434c812d12a228b47fd900f14a23f447c48037130a353c1da875f0eba1dec38c829907ee158413990050992322c6e18c78825b403c80f89a71de201d41eb80752ba6515c8108591009e31f45288fd1018a228c1fb840d200a406c3df939b1f121a4c09647bfa04231f403a80c51146574ca2b859109223e24096c7bf133a4c6409649a7934e4082516d55b1f11269e208900e8d33189c34c8ef12042269c20b8ff2934f3edc34c8ef1145a39647c488e501d20f1cb088ffa8d333edc5168e5908ae21a44d38ff3009e296480280a118f2189c2d283c70bd217b49cd900f13c25334a54869894b340841fb900e945b21943134a0182d606d24d3d00f08124082432d021079a20767f98409201d1b8e2cb80370dc61fea3dfc0371a023e5a371c81d0eb91afe07592ec8abb1014926438d8e1a0e32289c22300f63114034806d1739064693c8f730322407a0c2c01501420612285c66518b512269b982ec88e728b4500906485d7056c17541df861221946c740ad815a314c0ef80ad11ea1b6c0eb855d2bda2f641b141df83be57b405688f517b234e20efc0ad11ea077c68b84131a39077e0568c5311ea01340ef81ad0a16144c234848908e6587c7024513815a350a285c26700f602b447a8c2d0eb61db402280af17da385469a8cff04ea383c15f85f71aa60944167800f1445077e0ef80ad0f7e35940578bed1c2a1b6c37186bf06e60db42858d6f0d5e383a285c0bf1aca1b6c37186bf06de0db450882c30622269a0efc6db0dc61afc3df837306da077c2858bad017e147452c450b8f7e1b6c37186bf0a22144c2858b8f029229820efcb470a2235ba056c0ad03be079c0eb810683bf072405687bf0dc60dbc36d837306da5a2469081df035e06b468b8d070d7e11fc0a48b6a83bf1efc1b9836d015a5a2437693ef2d7239120e4c6db039102b65eb87bf0dda079c36d81d706e60db40ef808f07924adc64d8433289e02b20efc1df03ae1b6c95b8bd700f6088c0f286e910fa527425a41df83ae1b6c95b87bf0dc6077c24a8497029213c45ff86e30dda079c36d8c792556134c35d8d7297af1b6c37495bc8f7f1bb43df4b9fa7a2506c9e94a3b947646d48d786ad23652e5e669826496db034408344fb89f61414561489d86c6397482f889d20d12d86062824c969f05945be4b27962a31d258ec08f162b2ffc062484b807a4c12333c2a70ccd176ea1d884a89af18cc26b41f78bb607da256c4ad26f52a060988dac8dcf123c3734a5182d619f42e84a078b4a278a4cec0e1119a0154976497f98ae547c2618776876b0dd467682731bbd018682c899d217e25fc8d385b100c23a3c01b840280c34164528803d1e4e01047de8045231600045038869133a42fc4bf91a70b62165c8cf8d3b0b9a) (q (ReplayFast.packedGroup 6 0x2b623d5c7ab202204b240cc24b146e0932258c4b10816105c87344b19e121024783407b80f612c23f6c07b1ab91ec603d8b608c9b01ec326457d80f615f2377c07b0ddd1d3e03d8b448e4701ec668470b80f61fb21f8c07b07e1019e03d80668ddb01ec385412380f6048a171c07b05c512e603d84b88c2f01ec30b45ff80f617fa374c07b1965152603d85488a6701ec29944eb80f613aa371c07b10e5137e03d84de884b01ec21241e980f607a236dc08f270d14563a8844d2cbd01be03d819f028a0694037450fa3f60fdc9064205840e081438944f989f24d542878b850a2a2e0230cc4572a79136e30c93c684c7185426d85e10bae098c52c46cda0f20d8c8fa46bf802a009426e44e7802a139a34fc29d05ad176e2cb8bc68ba70bf4587459f88b6206216cc7a90f4a1e243ca86cd05b106f6101852d26fa50c462181bc8b131d3cb1044e7804a31c226ec8db121d063628a818c889316246d484b287f70d14138895f0a9a1634155834727de0b221cac311068a36620c7c18f122a227a1c3c62709a50dce2418485025903f666f92c526e503161c3924f07f64992041c613293e2c4a004cfd91fc200241fb8fd6801300247ef837301fa3f4c0628fd90b4a3f847bd859d01060f1c63c80a127520f347ea8e4b00b628047df8241081a3f74289852709cd0dce7c58fa91fb23f847bd859d06e65ac4725437380123f7c07e83cd1fa5031677180c51fc100260048e4b1ef604b433a8c1d0ac1002607e8fd307923f647f08f7b0b3a3f542d780090b9619d409640098b5e0e547f080fd1fa620540048f9d18920fdc2068fd71fba04047ed812c8013205438b85af1ef63f8420183f706e600221f6c76d0ece342a1b9c41d256a3f5a15ad6530b1a099434f82b4858b00acb44408381063f4c07ecfe108123f62041c0831fbe023c72580e11fc20f1c7ea805b1ef6167497640839fc2020c7eb83f71fb1020e7f080831dc603162088fd8810701ec05c80bd08ae3f847ec840d1fba020c1f693170ae24e6c047851f1c962d9c0b58fbf018a54f2041cfe11fb210341b980d31fb202e405f80af08ae020c72592e51ca203f454889b9143a2afc0cd930d0f4e05ac3d840fd80f6392c7d480c514a23efa041c07b2ca6018c07e8083047e048c162437386e63e2c3718f7a86e7023c725432984ae0ca40ee85da86df0474855436d92be210413842139cee44bc89b9119216644e4895912d216e084c31a85b50b32112217cc36d1546271c17c89d686db2c0c4f9420f8e4606ea0f3c59d0b2e45ea0f2d04b07ee41020ebc5a11065072649a89c513d1041e2ce8bca815b12f45d0407b815a01ec11186ed0db60dcc1b681c9020e18a40eb824b011e2d1c1b7944e83af1bb436d81070c52083c03d8223293a02b40f286e906e60db41e685ef17fe12d45964107815a1bb40f386db03ae0dcc1b681070c525a221b8c92b12ee246a1b7c6db06e60db4b4d8d70815b348464480ad189a168426e8d0506e20db4243836f1a3633543b1876106921cf44128d152a66340c088951125c619c45e7824506290dbe64480ad189a168402087fb0ec20d244128d15016654cc68140ad9a423224056859f1a360dbc608459f815a3044107807b1a4216841e68bcf1a26016435f44dd89ba346c2cf82f52a2d167e17a820f00f6088c1e682470ba513762e482f52a3601ec2e482f5044609242e9436f80f619d4425420f86de02bc107436f91ea0dbc1b984dd0b3d083e056820e903b058c6c34757a1423b2c9358921248110be49f842e81d73c74075916e8e9303a40788f628d27115c4dc466f8c4e254232dc0f100fd16ce32d87490e8a1e2440785b305b1157635793a089e707bc64344b781461a2a048c08f012111ee0b289b88893107c2fa8756880320747c080351cc90fbe18384b68233209496340b18006104420c816f24d604648059263250a125c349909d24be18cc23792d10eb61d843f18825258e48040d882bd0162327496a8c668233104408c923f07923b1a08cc119090e0594208841902de498c92f84e1092242744ad8bb7022202c208cc41108f6044c0b28bb72139000e780816f1ec210347b580031ece040634984912736005400b8b0480073dcc00186dd1dd9000e0018f4d00a23d842068f6b092e4a140b7869302023c947b38f7308de33843f587650129000e7b0840d1ed605bc7b98051092e4a143498f670202000c0d88f25023218cc2b883c91c7e00dc237813b089213545dd83ee8277167467e40039e4a167479d86af00063c2c70992b5293e0f2471f813b2a264cda001c59d000504062bb8f731ec210347b5816f023e0af479d86af080213cc0558cc3005e0084a2586d70c3e551cb0581010de225ec9d941019bba19bc047810089e70af41374401a56a09ba0b7c55d023b04741fe813307ee488a099c11d07ee100493584f30b3a04cc24b84912016336c92f4133823a0fdc200926b09e616740b7900b090e04cc763883582ca20ce0208cd52a3a36043b14133823a0fdc200926b09e61674965816f2016121c02092870ade023c1e4923f0dba497c09984a51c3220d490081b304ce31148b69113196a20ccab390e4906b49ac11086af0eb61d8438b882525c2158c8728ded12c904ce243886526c6118c453845f182a467449c818b116a3684099416f835e) (ReplayFast.packedGroup 6 0x7f643483cd078e16942ac8a331e825a2443885e90bae4e8c3d9832114a6565c0fe417b82f6114c43483c7009e0d6c63c8c15085d05ee22985a5078e527c3cf868712be09a4082825f042e05ec30d8d890be105ee9d48c791c260c9437596a717ba572c293817b0629085e1e3810510d2527c02785a519ba17644cd8217068e31e406d479f809e0b2c161850d275202845ee46878bba21a41e3949f009e16944af8269020a15344d382b5068e31e42174105a93e0412229c3c718761694a4f9619109e4ea437294b108a630ecb0c93a90dca213ca5886d7277a221a229c6d7277a1b94adf8687060e22849d486df0dca028447184530c860ab415c82ab0f4209a23abc6ad23fd1d567b2803d24d61fec3af877b155a1d5453681030eae0a64337879b84e620623aacf65007a49ac3fd875d0e3249b42ce83c904a6490238dc04704e1110e2f692d90e021c3c38686d51832185422b85fb078e527c38d875504d6095c1278051256a24440318457046628cc7a784428eab1d5400e89b68eab018c43494cd0eaa2574424948f11a51c6e96c85ed183217ec1e3870d0daa185422b88691c06013c6dd45fb8bda018c015431f82e2073c3cd831e86d30da41b2836715d9110e4cc8925137a36bc4d6441daa3a1d8c0068b64800b3f1c448879f083a2234770882f11163f040028fc5078e3f0c1e68e4900b616949d48469009e13dc476812d094e18cc1d987c30e36338422184471f721354085821925ea17ec6e6479f911a3b84417888b1f8200147e283c71f8616949d484690142013c98183eb1f9e161426a88eb112213dc28f852711da04b463c84a70c66166422b84430fc620a43cf954091233f3c2068fca800b222c7e0882f0b4a223477083f5079a4a1c4768e49078e11a47e1812d00b6107c25386330766153c3e1875b0e36111c00288271ef120be7d3888b105e3f02446c4111f9d222e2048fce9113139c21845f98bf20892417cfc7105e392402583c9011e21a47e7862707ee10342088fc51f963b8463c810101421efc3448883917a5502417c6271f8e03c47e6812d0d1219d45628583132505ee100817a8ff303c46a74685866e0e82212c04d084a1ada2e1c35b2c42257c06086c48467525c1194489a59a0f142e1848884670bd444186850ff20bd4119888329da20bcb1042338ff2220cb3d95cb29da115c119886906b658844af82690182582c45b96931ba108ce17a87f90466115c434835b04d209640a282c1054a3144b104885a4ca1abc93348838bda0bd4031802b0bd216942f6845710d21fe44f09621018202ec46288b72c8e37423fcc2f5194a2122175c22f05d51aee37f87f90d75220628f8c1290ff5144272487b8c2620fa224ccd70206574c36a8449119921de8268e85179642f2438c959129d21ae73a91210f964472433c593106520ee33a804119aa26243b08567104a34b2385c511156d05864348c5102c2082c3854811868a0aac164480f846627b23f8c3151a7a34fc3368dd08fdf0d8cacd47539bb209a23a4cfc723be477436e91d68e8706cc16543c382ca0f0a390c4130812426a371c0372945133e267826a8c9338ec75e80ed1cf503ae3a480ea8bbf289c0788e86899f4dd430185df0c8510d60628434855f013408f84cf2765099610c895f04d202f4157826485d30b8417482468b67478c8e58e9b0f963f3a2bbc45710d2232a016c02d0b65151e01688668a8b00b441d4543805a1d0a2a0c02d28d11456016881089cb00b43a941cf805a073a22fc02d0e41116e016880e845b08b468f903c845b01140208faa83c308b48b781e122ed08b61169149081a452a116c4091ba906de37f886a827708b436a86d30a290296291817d040606da016c8770276121c0528977110604ec016887708de57b443d413b805a25dc44188770276224422d887b1b261fac3b2845f092e029466a888488bf364c3f287c10fd61d9494385a5110a222c641887107922614446445b805a25dc441813b1122013c2a385430a8a15040808491211e15dc22f8b5517022de422d88b888bf04ec448802d12ee220c027908f0b4a222c24888770a8e151422f8b51176a2d6222fc49125961bc404c936308be139409282070dc504ee0168877110225dc441813b110913363de8765044104ee09d887b07fa21fc2708bc90b023884b2e80a48277011409d8d92805b2204444802d08262242016c88912ce220443b802d014a192444586ad099919262a385450a820f341e3888d10e20594703402d92ee220c4448967110221dc35685990c92125443d802d1b25192635692870b4a222c266c6750a8a150426687f10fde206c415864892ef22044bb8419111125de43b888112ee105c448497792ee21ec080840510fd25de2378d930fd61d94968888492cf11fc43b43498b420d22384c709147d256656f8a8e88bf117c9b18523182924e6356847f18cd246e4ae9669078e24ac48d89359d363a542088e329257418c77b841120cd246e48d849b2395246e2ce92ed00b647242088f2a922b016c4e5490fa0ba105c83348f59e26002204cc09908bd0d0e0b7926882f705ec1a181b891b7169412648a7825a11c48ba489f99e609aa187c30f0e0921ce535949715b121be1a882ca9097212c22b8aa690cb048c163484b909656cc2c390b890ab02f4b24484b88ae)))) (q (q (ReplayFast.packedGroup 6 0x48c11dcdf10475048e03d806d0c5a078c0e983fb04520b1c165812313420d142db9531093e0f1cacb43fb8c5a01ec0e981db0b7a37c427543f582360fd209ec5ed27ae18b4221411b8486018a03dc62d00da046c03d813d07f60134b3443fb842a046c036802f00f604f42de823b02be1b6c9eb82591bca0f4209ec5a500a204f203dc62d0486246c12183fb2ba6085408d806d00a200bc03d8c7e87f7046c036862d042a0fec026802f083702844e943fb84860fd6316891a87e34bec1c486d712f10d1e17e89f0865b047480e4325808a3152021c04300823982190c08f07b104ee28f813a85e3018c73e42e9852a5a0a16fc0c908bd025e37d86f7176101f6020809700f90ade2088002854f10341fa916484cb13ec3858abc846f05bc93b4227946636242a54205902e26020ecc2cb0592048c16f82b682f72c8c56185171549041e38692ba81fb4b1469f40d1a6e612ac07e40cf8b4a4a1c02ac0cf08ae0f341e395d300aa0854593897d2cda02044504055819e02e412f83cd2ba6515c22b80e102f60f1c02785a5040a2c5408380d1250a050c24a87d9057e0aec46b84ef0ce60154b0a92e515d61aec1968a5303b23b1496e909a83b306042874107879a574c22b85a5264a59b49de8207265a0c544ec85f127121b5466b8b21190a0992068c0cf079a081458a845702f654f406783cd040a2c5405c825f28ae11a40bd85a5020e03442ec867f0d0212e430b87370a72294c0b0d2671d8a402484d81611069034622b81d927120342083c0cf079a081458a82a71a7e033c1e68205162a02e412f945708ae05ec2d285d90cfe1a0411b84b90c2e1cdc6208539020d081606780b904be0f34ae9945708ae05ec2d282050bde59b41138553120a22ac17482f1000a54f423d8e9485e34a1424a84ef05e10ba6a6d80b928ae186450886931e9e4a1424a82bd09de294c8ff4227819e536c10285ef08ae54dc1028227019e59b42f7825f079a515c22b817b0b4a0ba4942849509e21aec178ca532a7a4762174c0cf04be115c0bd800505960b1c1ae83452a62127429c953d09aa475c83184e323bd081606782a708ae54b415380cf01720f3402785a5048e081417886c5045e0ba43ec82c6840b0f3412380cf054e02e422b817b009e16944d38321059659fc163835d19ae08ac31d863f040a0fc2190c457250a1114aa042f1a8ae115c2c0899d0e46081caa042a7819e02e41e695d328ae115c1e3804f0b4a565c6738e190e4a22f49bc80810d4612542f882b7162a0b1a12fc0bf019d05862d08599214d033e2d2928700f7033c2f481fd00f621a4027816112be030cb2394270fe1058603d895f17ba0b2a067c0cf00f6013c2f288de819f033c0fe8869078e013c2d28161054e027c54d82f0820f3b1480490e324ca426c0b2810682c3033c0fe8869078e013c2d2825f01760584178c9d90e4a34fa0b0c25f079a07f40b0814900f60b2405d80cf10d20f1c02785a50bb20b2c1fd83070cfe54c4a66849d035206843778e1705e2595431e42a780f609a212fc07b042f013c46f40cf80f6013c067416180f605ec027816103fa01ec0bd83c70bd22f9451993252c8e394c440870d25b224a421c8a991362130c5bb8b3328fe098452184a916d1084e7a1819683fb01eca9281fd12be2f720fed52500f60f1c02785a5059217bc2f685dd10d255dc4af8269018622b4a5488828393404c92e846f24cd058626980cfa952237a03dc86902f60f341e3804f015e16941ae835b04ce0d4463c80cf0bda17742f7952508d2030c04e809b0e6e01ec942908f0a7215447298161039227bc15c82411e8632aa0e4c69b032f279c21c893282c317bc2f683cd078e16941d18b2d04e6235427382290c5e09040b0819716be261c07884c31265065e0cb80050b66418c8eb86dd23bd065e7a7884d180207245c980e7083610aa0b0d06f02c2100474a8e4f1d761404761416187ee25d4749407b8b4a013c1e3826706a2033ca92835b0186305462281610bde17b403d944f1ca62cb20b0c09b11aa139c6fc82292b2e058203dc5a5019e1774434952506b631e402780c3013a1cdc6228c1508d217bc2f6835102f60f341e3807b093a065c39f8e1909a608f47a041978bda065c6108467058e18bc1208f411d6607942d0821d0ec61d8439488250ca21ab485d8e831b223ed203dc35b188a31e41338869009e0afc15e8495048e01ec11e9541185257842ac4197965a1ae48238fb122f239fc0b281d6819f1694943835b18f20d441338869079a0f1c02785a5182a311409e8cfb019e4a1415f82bd092a065c0fe86d50fea155c0b041fd895e0584a6f8c1310925a24109419798520bb209ed6a927ae37bc517959f2b89033e1ad8c1518f20d141a8826706ba0ccc0bd83cd078e013c2d28cfb019e0ae409e89ef151a3d0209ed689029617a42eb93a306420a9cacb8849000a39bc09e81651cd504f613a8a5d14e5033e60a804f19f631e443485a5058e0bd409e81d3019e065cb4485e90ea5065e2d2886903a6033c1e683c71e82079468c8a3308d2154418a86712d16423c0fe819710ee04b40b28e8483fb21ac7d24197916a22cc01b8e46827b30540278cfb018602746228c7910d20f3405785a503fa13dc84781972d123d04269813d16be2a4450e8d591505065e2eb8185032d) (ReplayFast.packedGroup 6 0x270c54241f188662a4c37e870101b2287c0f88233115e24bc55d84990aaa156c5424433914a0d64256423388ae254c21d92bf1541036656284330bca2b2422b942712a62a4c228826101b208cc1d040d9914a0ccc4b98329267e0aa406c8c5111f5114621985e51592509c5498233163d10ce217843d12a510be22b8ac488571bd45a04263958a229412b93b703ba0d14b2c940b04c659ea201c2cb003259220acd2db0676510c42140ff811e034c9e5815902ba03fa1fdc35b0d1d0f9e1dc822487a716fc31143b587ce4f52112c8e31875063e1e6823a826716842ce926c8003000408ec08f19c900060318001011e04cc08e8841048a106a08ec0630002023c099818f06da0afc08e832d177248ca0c7c11d23d504ce42083c9079a027c04983d3047e04cc08e924524ae44542fc90ee826704cc8bd4001831e003c0c7808f1082027c000859700c6089411f8269057e0fec69383b5102a207c1f68765185a440a1fdd225177e40321dac8f91a4d089600089d2831f023c420800100c6106c04f823f04d20afc0c780450812100c2d88d32831f1f5c1fb90d10e823fc2000c08f031e08941fb83c91082027c2cb8063076a08fc10b800f257a0afc9ce8815103e1d9c3b2821f26ca00047d08d471f210ed61e485c904eb47242d789650fa508961e4808f031e165c11291cb0b5e4774129c40304a6107c1da42259082027c049859700c608fc10b82bf044a3ed48b790bb22b6312c9b24225844a43643a08ff8844b16bc11285f9148e3e8a112ca471f29063e031818f0792023c420809f2476474c886823f042e459486f82bf00be09d480180410bb5063e1e48047031e027c04780c2831f023c03188410126063c8e6910b247208fc2fb800f044a436a0c7c8410126165c03183fb047e09a415f818f26ca247c3ad90d522a60fb4884418f9f3e3fd47c7818f1f590fee60a8047238e247c2068005239e125c0a643d3826647aa1c0c1f903e6276a04bc0970701051652f82fd134500660248051009a006400a80130fb205141e983fb048e09342f7891b02060be6135827106a217141c68f591972387c11482f909761f321fdc04d07a6004c00c8015028a1f640248051025e040c138835d06a20d14135824f00560dc45538ac7150628741fac51b1b690fc6114824687a7013442e438d8c063d62181c47721450bfe2eb8d8a85e3217c7f88487246d0b9eb0c8869085d00ee70e8efb00763df20ced4e10dfe0d740ce42559cd20d8c75b416d8bda0e320a0c6d72c65041e0b68107011e09c4031895f27de05042844107820e0f340b68469011e189c173825509a50b9e0049071240a48047a280411312159ca8a4255a9520db2083c16d079a0f2408382e704aa023c1b68bc10a4e227ca168cc308590b9ea168432820f09540049653009605b41e483a704de527c04783cd05ce4c940838b2d2282450c81d8e0922750b9e1e686272ca6012c0b683c9074e5504137c1cd11ce11446e6425582da0f24b29804b05ce0e9c24a893f1c2237f412a808f02920aac672810504dd0b9e0a1816c84ab10b4217811f1c1905b61738255011e0f3434482710c4e085c0b694c485cf0b2c12acdf704aa018a16dc21704e109561e683c905b6189c138823f011e012c10b87bf187e4f540b686d50dae002442d842d04263d1412a42dba98a0f34313427fa57a1f4a12ac3032401063e2fb822482ff277c8ee410f82ce5472007d17107a63ebc8218487001e452416984650f79003e1e98faf208601040bf912f02ce168433c8b7d22d20b1c14e84871a2233542ba951d0eb61d8c3b0800f021e04343b6873d104a1e4409b85630c9e0bfc27f81ef25b615a431882cd0f521eb44068789039e43dc16d827f04a905fe1e98faf208633543b1873d02fe39f40c792e3227a0444173417f87a60bc41e6823f02fd0bc61f8911f057244f4178818f87a63ebc821848702ca0fbc8b680cf031e3c521f8d04307a63ebc08883f10e761d8466a43f187a63ebc97182f087df05942438866800f05ac33c82cf05fe1e343c981090e52001c3e343d387e20f4c1f7904322da165c8b8867507ea447ca88883110561d9438c898518ae39f41e4915487eb0f4c8b691710cea45bc1f79043057a44f43578be101290fc697583ef986a0fbc8b5847f22e10fbe1f79169020257b41fc43ef88de45c21e9c3ef22d20f4c236846b07e245221e9d043219a0f4c8979043078e0f348b791551cfa16741fa43f1999645aa1e9c3d3208645c41f791690c660bcc73e83f1258e45ba1f8d0430b4200dc60543efa0860fbc897916f0b3a0fc48b5841322920f1c1e691551cfa0fd602d8a0087df0fc4821917107ea0bcc73e803722d645bc23f83ef22910fd624a8a0687e3332c5d343ef899a0b4a1e9c2bf22790b9e15c911e84773d3c59741fd9c1a3d52042c3d3010a337a0adcc05093d04f61f7815b112603fe46680fe82472274748905d236e13d448a407b84ce0b2a036c2e71072574c0e9807b0c5a078c432806d05ce5aa40ed81d30dd2048c11d813d0c5a01ec0f18223042a0fd462883f103fa0b1c165829d06660d141ae89f1171a0fec3968b0087f72bdc5858a3506622cea0fec00503fa0b1c2db86411da10b9e173807b0c5a0b1a09ec06d027908ee03d806d0c5a16f42f7823a824701ec036862d0b7a)) (q (ReplayFast.packedGroup 6 0x7044a883eb157e07ec1328ac70a9610ac40187891562056c0a983e5031e1a22132c3eb157e0d6454886fd03822544132833306c20d342198a1c86b30d64132c43f04ca109221fc3eb157e10942988a1d0a4a2ae40b9843f11460d646f1443f943a07044a88a910dfa265c19986c724dd109621289b88867270c54144259b0a0fae0bd83eb295228721f5cda307d5108e0c592192bb50fae99283dd1572147c563932507ba2ae41f581c112a202d478c968916ea07044a88ac712c22a0a1eec1c112a22a44563833b031605cc1ee94fb0e8a1e543fb852f153e037430f93b527d6093ca5a43eb83824c94548833b12a204ec55883eb08462a0c5ba9689227d108e05a81ed12750fae0e0895115220cec1b281ed068a099c541817114620f7498693b5153e03242728153137107060e08a91084a31b20e0c1c1088a10fa0e0c433143a108c553837500c610fc1f58e510a56147c6f98a9f158e2ae4aa481c10a5d10ce2118aa7086614b421fc425157d10ce2118aa7017e0fea212c69309960fac06c44238d260fac203c4c901b10faeb368abf0d26181403188a30cb202e405e83392caa198446443e585ea0c1c53c82c90cba503a1eec0e12d122a4437b817b07c90efe32f8642875f204c51c439b955e30b4a7e8fee87332b3414a8962871f527c18e8c3a871b2fac1354303871a3492141d49f073509eea31838f28c107ae60b9460834b17b4a818082828309c40a0883e83470afc0d2827083371be430a8cf51832115c43485ed04e209a412d82ff034601bc0cd41a388ae09c410b845710d209a412d82ff12be09c446085d70df218541e881a3003200fc98d8cd9041610920d1c61519ea30642f6819b862a59045b1412388ae21a433f85d481fb42bc09180fd246e0d8c91b926d155a48ac20395ed24f5048e07e923705e20d8a07ec3c9079a491c93e85af17510346a5e868901b1025e2ce963a804f02e405f808f012e048c66280bf011e02e404b81230a720f8c22b80fd004e17fca6d8712804f115c01380d92afa1a4a013c2670b0215c4013808f01a2091a07ec08f162a03f46ec40d181a20f42091c51f07b9025e13385810ae2009c2c28333017213dc05e80bf015e023c22b853d0a76081c72884d509d2138466b88cd04f62c543918b272d3e088c15282c7025e048c63d8097028b051451c409788ae066c3a2930d0eea1e9c0d1809716620a0c1df41a383de07ac4df828313a9048e070808f111e042c10385810ae2009c58a8723059a5a7c1528e5119ae15e42c28ca1078a068c2f984570606048c4f88b8d05fa2cda0d1c1a3043a1d6c08483991d6258449094399808a0d8c1cc806108ee46621ccca23053e49820d1d08120a642640d18d0c8607081c66b808f162a1c8c65083c5054a0b34085888f0aa203841f59031060608442049089209e420c83e863519e20e643c287830fd21f7c2b6844b075e10fa1f5c207011e2c5439182a5059a223c10e875b02120fac030829f245a102493a43eb911e023c58a82070e4608743ad810919ae32841e282a5059a042c07083eb19e2102469b961108ee463a13dc08f08ae09ea1f5c10b040e2c5439182cd19420a9410e83c50eb604246788d79122a4612181d0af0606421a1eece5107d50efe22b89c115a20bf4573437d80063dc20c4ce3703124bba185c3dd0192108a175c30b0abd0996b2987fc82f70a8c2f282a304ca05ec27b8de084cb0df428883bf157e35ec15182eb10d20df428883bf04ca2afc31395b505fe1a846fd8d3e877f0df428282a3077e533c55c813b2a590efe3cc82a286fb0a8ca5482a309ee09940a48d5f089a1272175c2a305d605ec132843311522b0c4de84cb1abe03642268dfb077e1b4c1be869c88670bac288842f88ae2afa175c4f708890a8e219842f143613dc1518a210a0a0bac50c42a3886610bc28e850705462af2219c42f0a32285428e8aaa854710bc50d84f705460bae4cc968b09aa10cc17542a3885e147450d84d5054613dc4de968b0867130c06c442f86ba13dc36142eb942e04ec50c42a3957a04ec55a41839bd6356c0258065005d03e637a8a2d01f100a61a282a300521aac175804d0306293c46943f38a3a552419d94448777233c66141a580de013406182bf12bd067e33a857e80df052409f81ad2ca6067c0d28c7f00de137c19cc3d1019e0f5a174c0251c01057613481ad04d5020e2f6808280e7057403940c587e60312013cdbf09b50076013801c83e315bc0f8403f8cca20b201dc03f007507d602286e2804307d42e9401f803e0082131c5730a15098602787be830b00d45a7401d803a0612119cd55133d07c62bd83ba81b303645609325158a07c450f80d928b62b020f8c0d915821c3496c81f11592147422b818b19c62a4c19d86f712a603645608a7304c20ba445887ad15761d344408aa92b1626ea0f8ca9308ae254c0f8818b19c60364560870d287a29cc994872f261a155c06c8ac109ee14ac2908aa9157605cc11941f188ae254c06c8ac108722dac55040d9958a036450f8263150a05c40f88ac906721bd422b899712a5098e217826314e607c456480d9143e22944a980c7158a03e413083510e1e5094138854d03a2085c59a82ff0b4e240a0f8c1f1158908ce9a789ba83e3154407b843315261bf422b895301b2287c0f88333069a) (q (ReplayFast.packedGroup 6 0x53641798cf885c71254b0f42d987322c4216bc3532a810a062cb8bef1765099634489652c69097e1b99227090e3fa2121c1f5043d07de007823b2c59071e4878ef6838b36dc1dd41c397b652820e0c1650009064e47486c0831f155caa0415b8122352c4fc8b928087010c7be41599ade14741d74147a5223b22036c06d05dd038e07181928123008c0e381c1031e0bd41ba814714960b644c088fd13e2313c0e2866302b20e544c58b17066a05c40ad8b8f0dfe0d7404886bc838307045c6831103822be45c641c193e2372416c8981028e292c0f689f104be2e3412187a90f12070c0e081fa8387097c5c682430f521e243d68365171e27c416c8981028e292c0f681c106ba07dc58081510386073a12fc25f171e19842f78da684bf1984353825f2b6e2e1a12fcb8f028e292c17d818c84871bec1ba82d91302051c52581ed09e655241bf968704ca2e3a0a3c9f10046051c5c681f386222be20a3c14704862e1c1718b37278a2e3c2618b7b0de22d5c0f98281060507ce16c8b370dee26040f9802107060cdc12f968685031b54011835b11fa0a042e18b0085031e943ba87ad0f461ea43c486d305b226040648365278a2e3c0f9815105ae530c0e7829d044622ec58b83190bd60a045c188730a464f4c94a84308607090c9ea8b8684870c1c59b830305b2051c12196870bca37145c78685162d090e1818242860f15449c294c486070b644c0881705b227c46e38b8d1b921bc46b342fb85b210f44c042e3a70a0d5c5c6871118550b66522812982520bd416c94db166d0b664f882fd0046161c5c6412982522cdc96b8129166e2c6ca62412985b22dec50189f12cda04a216cc2fb05b22e1c4f888fd05c6132c5c642fb85b22e1c52588fd171e063407f8fea85b3023c47e8207088a4ef4a26844885a305c418f882310fd0ad606982070c9a1fb4024965a84cb48646a8425f9b8a2c5a121cb1f0bca2e3a0fdc0b507e507de2f28a4b154e0c140c584028387070c0e3cb37061a082454d94c48387070c0e38981018e21cc0648b5728ba2c5ca3c8223276a093c0fd8a4b059a0dd419a8c4f05b2211c5878b8f03ee2e320fdc1470bca1f445c78b370dee0cdc16c837e838b031c0648873181a2d5a0e0c17102e62c5c5c183451322071434f8b00831f0d1c5c6415b83f21a4416885410f49056647e82f505fa008c5c6957328c256c412d8906828f0bd46528b3711fa313c4f882fd00462e3433185c281bf0dcc1b140918d2e1a54483934a8117134c21a40818b3a059420e9486804b2cc45a184391391007604783cd004a4c94040808b00c609142f780911082106c00e85590aae074ca198974803b023c040802500c60914048836d06ba023c1e68081004a022c03182450bde179c2ee80911082339420d809f182a36ac1b6932510d2037c0a389752ab20bb415e8de71d9e33ac00e41478fea30a42dc40df90d2037c614897481bf1ce4b16963505f656ac30840919bc206bc3a1408b808e019412180908103018c01283cb011e0f342f78ca9264a376c1358f2106061bc45964025810200940458063008e0f34047824517d2028421a80b703664d5a05bc08f06a20db2045c11b011602dc0408025001e023c1e685ef2d1251ac2188841113e10d205bc08b0102009404780b710820d6c13440b7801e51aca27408b81160204047809f1082011c13388690796018c12280870a120b2c1748146811717bc031408180c617bc0128063001e090c04783cd1eb232a42188bab289d0096047854b011e134c1e58081293e21a41e6808d0bde179c2ee8ddb004a0c746e64025804a134ca4f8f3d08f2376c16a9541063a09ac1d8896a81030bcc04784d30796527c43483cd008e018c04385ef0bce17745308025182a2fa4040944f03c10206012949f0366227c082854d0569008e4dc8081154e101c4dc8023143a020455384c71b8e2afa011c08b13720204553802306762a442648a9b01b1008e04080b7004626e40408aa7026200240c5808b03822a440ad8a83031e05640b98ab91322037ca9b9126831f5a2400c93b30651056e04589b901022a9c54884c901b21bdc0c58bbb172a146c09883172a6e00644f64023811607044a889b903e60204553833306a20d6c1a28a91143a2a0c37b81310a3613240b8869107ea008c18b80d902b2093c3a282f52a6e5a249da8663153e03242a040b7a64a54aa045cac706ba0204a95815b13720204553808b0e1212f4558408b958e179450e8081154e056c05b8a91137204c40e0895105ea0c1c53c8151031e5a2404584230a862a0a0c7cac702b6179450e8081154e0e4c55c850305ea1b1c05b8a91137202045538ac70bca287409881c112a207cc541926f06f64e4a0adc9b90102101c55340b7958e0c3c06c93252ae1022e90c9688810310941328ac7038225441f58abf03f6152c0bd842b1002202c98687af010228745188a8315362a441ee92db15722dd4b444081a70a2a440e0895107d6152c55f81fb04ca2b1c21588050e6202dc9948a71114626e41ad8149031e2ae40ad808b124e309404083c118a1063e0a4878706b6149c5ba8db30946127412f89232a6102de05780b71572149c1fd40b7815e022e26a81c112a20fac55f81fb04ca2b1c2a5842b0ffe1f3c1ad8149011626e40ad80b701022a7c1d6830a82b7) (ReplayFast.packedGroup 6 0xafc0308965019e0f344b283c70b4a05fc33c8ecb214229b4936816b2bf5018615f8061035a06d406c88db13c506d60288b2b0d1106b60d681b501b20f1c34441b5835a0f1c030824c835b01841eb81490b7a169424a8497042a0af40d684ed051e1a740e881db0ab227d406781b50bda17bcaa041b581b209ac1df9374835b125424b821500a206d42f6800f035a06ec52981b714b506eeb4593250aae1114b1a86d7028613720d6d267035a426a0dac0d90bd2008a0d8c1b500b648f208bc24d01b1018603083cd24d642843e985af07924902030c065042a0f340d8909d0b420af410e919d00c21d8431a8909104a193c23f811724c506c613e83cd0d12164c3138561103e023c3b28a090d12003c06c8351043a09945a590632b022c1a08bc1b11731001e0058007057e045a0d6c1c90941045e344896504920362030c11724bd001e15f82bd019e0f3403083c7000e3a547368e891d76399471e82cf007a06ec18d8826800f06b43e481df20c6409c003905283bf168410f87630e52077c861833d21ad077e2d0821f0ec21e4441287630e521d6c38b81df02d60cf4647918c83bf16848c091c92a22555c5e541ad8cf2430c74a91c920c61f2441385a10eb62f2c38b948280c30f348ef8ecb21d201843e482cf078e4904107833c822f11bc25040f3819e09c202ccec91afa3a8a01fc2b91d122f4ca02400b835a03cc01f844301465a8c60c800b01ed00fe0058022801b0064502400b801a08d40d680f307963ac400591bb2642420499a87630e52090448584e721960c0c43489a7022e00fc0b280191fd1003607981ad001646ec12090cb26424204007823507963ac402c93350ec61ca4a3c85bb06060f14364801325da045c07481651e7e3fa4133806f11bd002e11a81ad01e60f2c758800f21020bb499a87610f22002c9da869901d205ac79f826723de0ddc1808679244d002e11a81ad01e60f2c758800f05ea077c84082ed266a1d6c3b693730bce1a640748a011e7e002c006830b04ae00fc00c8fe904be043a12bc235035a03cc1e58eb121020bb499a875b0eda09cc2dd830310d223542c682870be6094488141df846a06b41e5824681e708d40d68303001e077c17a825701e617b400e800f035a0c0c11a81df05ea095c07985ed2c5a077c0b58eb081e703cc162425786a2077c17a8ca508060b2c913838903a60e2c36a8a9b18e6082438282d70cf212cc3a88493169248820efd081001e46ec0d6932103be091475893350ec61ca412090cb00b217b49139225060617bc6cd867b1fd2095ca278d7f1b46263435782bf23dd095e8dd830d03bf46ec0d69321210208d400780f32a063ac486581df02ca3fa400c8d9b01d23cfc037802313c2028c2f48a9d0509077e11a95032196420400780f31d624c845e541ad8c4e077c91181ad1e7e1654011800f210209cc66096ab0ebe1d741ba877b0e320a6447c85cd0ac203a486585a90ce23ac41148ded12ea46ea0d6c1df04e6488c9128317004642040d6823f219616c49ce8815103e1d9c3b292a90ff506b60d6826723de42040ef82572446003c0118317244a16441398d751d62092c6138037266a088caa5875d06f21c642e682f50aca16b42d587710d520cdc28a89cf1ac22bca0d6c023062e0bd491282691ea606b218bc00f244646ec0ef802304e6420418b8fe911321d7c3ae877b0e320a5cac088c70ac10c5e8409223155e077c3ad876d06160c5a0efc2350046077c1348271063209341248bfd19be0a941614319a102488c11a83191fd2010451b8d0121950c660ef895f04e20c5e181806f27dd077e0ef82b19eae3d620efd081244a488c13391030562077a0d6c267220642049118591001e432c12583ed0eb64d9400081ad1fd10ac611a800f155e1d6c51b83ed2195077e0ef800f060609920efc023046a29ec18b8cdf03be0d4413441df846a0ac438d827112be2ff415281de862f488c18b90ca85630d041584317a44a42042c888f9103e1d94557430f84be12da11ac307292e484c840830f2446165411a430f803a0f42185c27304b20284881877d242d0c1e03183d086074204070808f1d620c1c18191ba860f023c58a824286070bb434c42f3a8ae4c1c39142ed8b3a4892121c4570045048e3838123257505fe488893505e64724797817f05da47644f1810104850bce181810105e64a1400242f3806a05941798f311e561f2c253805b086e10f463783b286070c0c208840f23cd0c0e79b840d1e650bce20891cb0022478a176d1c91e5e05fc8ec92850922090e002801123ad01b603682ec8433155c2ac86d52bc1061e234901504862fdc1798b392a620ae4095874b1ada256c0c385fd06561a8c10c424384be0bec1b983031c9a04b444782430ebe1dec48a80f11fca366c14c89f71f190c0e17d8373111e121c75c825f02ca1fe217dc3731efa121c84442f385920bcc133803a85e70b24199878706e60bd413582f300021e02179c4870002422210cc219008e2ff4a668b8b05e6169a01dc03b04d640540d389170cd500ee01d82f504e22eacb109625068a09ac5e68d2f20b609cc4258f53142a2a2c5558a7f129607bc03ec17103f500ee60f8b7f00763bbc3b187610f76209403e82fb17861d2c31b80b3073901f660f8eef0ec61cf45bf832720aa246403e42fb983e))))) (q (q (q (ReplayFast.packedGroup 6 0x41c402d807120ea01dca92928508d21244004907b20e600d40b287cb0c66044c25384470fd61f9439587c100f210ec1d94077a0e2104477c4071881a41c2033c071020e019a038d20f00e2092c08640719d5204340848269013e41dc2ce8037043e1d7c3bd80ab009e189c90080772ca64504126891501e20a6c8fc829906ea01c42e38273047a08e41728b2d11a235fa086c6270045042690084111e7502ae900840923e501de03b80090156019c9079201081a482c908816f0202481c422907680ef019c03b804f2402483c206920b2ca605dc24b81af289a2b3c6d380dd953a21f2055c06700ee041c0279201241e10349058ea92ca605940b58009236205dc24b81af162a51345678a9d054101de0339201056e483a033d1f324021024907406180c2046c313406195ae018a022c895033500464f093a30c4e004402288950336110a022c0610c4e003c008804500ce525c22b8271019e0c3a033c45710d21be441f860f05fe31ac164826912be0aac15687a080c300441658045802209c402281af08ae013400888de808b0184005804524ca0ff492580a1009a115c03780c280c3115c02280110c4e525c43483a3079a16940309285182617a41e38193213649947628ac301b248f42ce84cb12390116a4b817a8023525c0bd8045022200449328405249601140338f56808b004405580dd04ce01dc20991110bee01143b88627292e17a41b180d90c8e499a06ed49702f64992055c07700221c8484f40778022525c03b817b213501de313949700160f34003801102f649948048ec5078e16740b281b0802302ac02b801108ae01dc72780070f2e216203bc0ab00ae189c03b84692a4a002c01582bf06e501de03b80ab006e06cc13380110c4e525c22b83630016001c2d2804f18f24034472812d1f4217a41e3908f1ffa4cd42fb80d91fee401c3ad87710c8a016c253854e815701dc02b80110c4e044403381570016001c2d2900d1c9e04b42028ffd0202401c23786330c4a1d24135949708ae2f3405592b519864e8c4f085df099e184c5b58123032a20f203bc0111f02001c1d1807700ce0ac203bc0111f02001c22b87972c11015ea4b80628023525c0318010807b015c086871480230044764803d0222427c936813319aa1d8c39e8165090e04dc05a8076807b004406e909e8023004413381b3007a0376097805901be002a02cc0cf0c4d00f681782110bee04bc20086272142121c01e805900160ffc015859b09c2028c34640598922549201ed0a11cca115c09784010c4e4264089803d10a60f1c04989fb211900f684c90a10b3239940b2964b001500463138111082e002c01e8e650356040484c8011078e423201ec111082e002c202803d1d963af408086dd1d8500f62ce81112502087c3af877b0c4e019c097949708ae003c074829b06ea00f408c403f82ca23da01ec5e9034a08840ab800b0bda0f1c2d2811125a21d6c084803d01ba121c02c8ea3007e1c3c992862901ee34fcacb857684430694088803d090e02020d2c1570b3a002c06e8ecb078e490402d8a6d25d9055e31385a30746037408892ef082e055c25880eb1b35055e03381a50719037631380dd079a002c1b184831559037631383cd02ad019e30a8c190c4e17b403383c701ba5a8c22189e119ea12d41f440dd8c4e019c1e3949f0bda0f3460c845710d204441d496a304d6003c4f08259256a533441e80e90c9210147644067a87a189c30a93a313c2171444a82710886028c67a838d01ba019a08cc23b0295016611080590ec215a408c411182223bfc1b184831ec9090e26482d282233cfc1218ee91eca3bfc2d08cd50eba1c6408881651c7a0f341e48f6118be3d2a088ceff04863ba47b284871e7e044433a8f61079a075c71e41119ec6090c7748f651dfe33543b1873d090e35140888f23026e062c3b088250fe60d247ae8f3f0ac61a9c3568f5f0922118c2528cef09a1090e7b282431e5e19e40308f3f1ec616640288eff2cc615fc23485670fa62cac7b0424380c23cfc7b185991dfe08743b0882505763c8c31a89390c963d7c6658f60812f168404b423182e20fca0e7c2930dce3e6a0cfc171039d063e1b98eb9090e39320a3c37319910386460801c80b31abc3b84039811e00e473280590da200e405f80bd011e3b2c070800b028e5974af68e4e81c3023c07082e31c9d03860478ecb1076033c7634059811e00e4764859d1d863b2c02c8cdb1c9d016604780391d860384005800704ae01640bd8ccb1d89038654b8eca80b301640cf403988ae008c121800b0da202e405f80bd011e115c00795d300722c74aec83210bde179ca6583d1048e1adc03881430242047c070897507e208c44698ca109120c7436a818f09b2394458640e1a3ae31648314039963a090c0058039011e038411d807f0e561ef499083730749090e12182578da2023c06787b080a7006402942359dae38fc2028ebe841f120423f812c83bf303c85741dba09645fc8bd883b1f69072625f94d5120106ee0b7954c836f513471241b58b224ab43b84061836a001c0db80610eae48120dbc061240506d600580072ca61a9c1388177892e014494281af0ae214f429d8e25277a0ad4af68b950da64c0c0bb419f9d963b1c7618633033d01864898884800f002c0308006835b1d6c2fb880680c3) (ReplayFast.packedGroup 6 0x9cc9da92950d7e139c372860b044608fc114868306b20d4c01e80c90b2e4d943ad876d01ce1df476083ef24b5039e73983ef222d03267349033212a05943be87730e52196c84f403d85ea00f43f380e707ee0324128902e81930fdc2c887730ede1db438f87190ef2208414b82990c12580c42387ad0faa072c0649361084d072eb018a4107c205cc0fd40e79cc640b40b282510ee61ca432d9090807b164417a804126ca377c3ad875f2c061db43bd8299007a389c73883ef221d00f62c893650eb601041cb83f70bea1dc442386f70f521eb43c487d5007a4a4c3998b7315fa072ca60403d80820834490803d01ce109c5b994c115f90d66105832d06b216441af8f7f07ee3e021afc35f1f3e0fdc7d0435f8bee2f4412843599cae3e1c8018fa32aa626121a9c16f06de49f48429114869b28a451c89a30e5a297a183c03f06220a8c18b803f066602bc17a830709ee0d741718345060a0b640d2832703860da40b8815107e621fc56880c701fd0c1e151819b041602bc1ae82e302b208dc379831706660d1416c83270cea0eda151d497007f0434067803e815742bc8439033212a5194373403f860e043401f826703620f1c01181350bd2028c29e870d01561d4a0f2ce79216a35a45e541a79d0a20ec740416183ca003a03ec00f081a429201fc063057e099c0c982a300fa082c1a0809b007e54942348160807f08dc5de8023197e4edc06c8675025a3b548548041007e248487695032485058602783c705ce05841498c13004501f615f84a3034e285408381ed05ea0d141a8967314fe2a2c03e8aaa803f007c71242db803e0b6a013c02711a10d2600f88de85b3007c16c4347803e35fa0fbc01f03ed0d0600f885282b3007c0ac406b803e01aa174c02705d1068e00f81a28053009c014427b804e09ea0c1c01f004e060a17cc01f05f10bfe01382fe84df009c1374217803e085a109c01f042507f601381fc844f007c1134205803e081219ec02718a10cd600f8bdc865f007c438432b803e0e1a0cbc01f032d0ca600f836c837b009c0de4327803e0dc2190c01f0cdd0c7601389a68637009c3104319803e144a18bc01f075d0c3e01388b88617009c5d74175804e05d2181c01f289d0c0600f897080d3007c03442f3803e122a176c01f16590b9600f8b5e85c7007c6b742d7803e12ea169c0271b990b3e00f8ddc858b007c65b42b5804e2e2a158c0270fb10ab600f878e8297007c0a542a1803e26d214dc01f294d0a4e00f8a32851f007c5434285803e134a132c0271179097e0138d9e84b3007c2a54257803e130211dc01f0d1508e60138c28844b009c69e4221803e1e5a10ac01f27dd084601385288417007c63c4207804e1a720bcc02702f107c600f96888387007c30841b7803e5a1a0d8c01f188906ae00f9638834b007cb16419f803e2d1a0cec0272999066e00f9634832b009c46e4193803e30520c0c01f2925030e00f80c282f7007c1054177803e24ca017c027005d055e00f894c827b007c4a04133803e250a094c01f126d048e00f89468237007c4b14119803e2512089c0270b19042600f8948820f007c4a54103803e260a07fc01f12d9034e00f894e817f007c49240bd803e255205cc01f1279023e00f89928117007c4ca4089803e255a03cc01f12d101de00f896e8073007c045402790d2007e22b8023011e2c54a6d808f0206007c01392b5011200e44e94027803e022403b86d1004e00e6067807908ae00e42c1953c804f02fc03c803908ae2e6c4e9853926061a940c0832f004e161ca9e401f811e040c00f83b9011e0ce200fc0770112007c05c80cf00f2160c69f40b988ae02e42c18022817301e422b80770112007c6048b9b13a614f429c83e3017225f407f801f181201e45cd853d13a614e41f180d3017302e405e808f2bb2269c63d838f077a1f64b3f40d380f210ba00fc6890da2033c00f808f26e1007e604807908ae2e6c4e9853d147a2734404801f028659344664089811e02242c381070212034c210813d022630f4214950325d2380c05e880e81a7161c0694113a97630ea084c58700f2186401c41078b0e01e401c861901a610842c381070bc61764047813d187a4dd41f38de50449041e33395a103a62db2069c4572a6d022604780d30112040c05c808f01a6576403c80d308ae25d4650954081a7115c6f9409f92fa27649c48ad280ef027c0ce807908ae01dc6f9963f09b2007c069835d2ca607c42c1827104d2179c466866926e903fe03c803908ae550407f8b670996528204fc35d013e2b3cb29819d00f2023c22b8103017a02e44689540813f0d742f2809f06ba179442a966880f31b4403c8107042a081c04793bd0daa022405c86c505e501e60838207011e515c5b695030dda01e2083c45718ea008a056c35f141a02b45c840cd86ce067a033ce5f019a3aac0338ea3081a0fdc7538ea1199604040048ea50dba3ab2066ceab1d3e102475140679d563a8c2088e351d5a3a8c0338eab08123a7c20683f71d4e3a8408080a110763f24004806f13fa125c22b812881570ae431492d90199027e57a82ca80f3023c1eb40778072115c0e18b6680e341e413880712ca641c403b8079092e05dc0db88c31bc6531203ccbe300ce041c72f800902ca174481d4077a0e2103483a4071820e397c2d283c720da)) (q (ReplayFast.packedGroup 6 0xfdc49a8e991d26040410582211d3a3a5c0c581b3000a019c3578d2b1cb9042674d84091d29014e26e83a900a5029e1a280a680530c140144017802e0ba207ec0fd1db5039e48d824c81af0d9c18f40d3891e207205fc261041502f6231871d059102ae59f8c1a80d7528417e8b66801b257c006402d805a189c03540a7966a1a8c089402d805a01ae0f8808301564d047a4402d805a02ac4af8271042a02f4055895f04d202fc164806b03a2049c191942505c2582c03980a701461c34069823a80d702ac138826900d6039a039c08301b101ae055895f04d200b4307854d107e183c314870d0b0205ec03581d903d100b605e80bf0156020c06b94272c4209a44af806f01820b241128073021207540d48063062a59041708b5b054a2f3419e8b9f00590426a1396210182089403781e900d6039e67b881105fd01ae307860300aa18a403580110e1a089a039c1dd02fa06840bc812717ee0b74016c073184200b206bc1f10106080405589d904d209c422e806f037202ac13880c100de257c0f883570daa4d04041954111e206741e093490af902fe05f80ab04e2035ca13821681af020c56280ab017e4d04ab840bf815609c402c81f0817b02fc06b82950156008c5a98055017a2a2206bc0ab0106036406b934116a655c206bc1f1026a035c15080e701060364055814b051e132410b8a5481af07c404180d901ae052a073c0ab04e1035e265945b065d034e262832e810b09a46358141107e22b404240bf817e29bc04180d9099626a205fc13d01564d040f88b6b14d202f621c80108157020c06980d702e202ac09e81ed06a20d7453380bd163207ea055c35101a6035c05580bf052a0d7454a40d786a20d6c07340d386a20d1406b40ab86a205c434880bf03da020c06c86f30046031c14a89af09960cbc5b58a890c1a151c53b80ab01971d1451840ab81060364379879502324c4c32b829d14c602aa05fc08301b2032c06984cb017d032e1a881f116d60424065860d06420d6c073834501ae05c41ae80bd0d22048c0f7808301b21bec19980bf051e0b142a387ad0f4a04cc61981190986053c32a80ab190a540c2de865282331a441b5879508b609e4a0140e7941e284c14a8128817b2a5453a82950179035e53e8a65052a0462055c45902ad02a61a48270813b005410b409b8b120d22041cd7b004501563138b6b00aa17b41d5887b062a020c0518eb4810717b41d5805510f60c5487f83c726b607541c8887d0bda0eac1e3887b00aa0c549ad808301ae184c1d482d3054a278418540558c2620fc04d8055182617842f683ab0c2621f487f80a907720ec442485331b120bfc1f1874f1735026e02a85e10bf60f1c1d4826f182617b41d58d3e80ab17842f683ab002217ec1e683c726b6362443d81d502020e440e6809b10fa01540bf409b9ba610f41474043808606242088eb6810b183c30a8577032a0aac15c967704e1011e699840907ee4322021c18908164bba01fc985284206d201ec28711a900c619281f5008500b62f680a3073e08ea00ac35b002a00fc15f802d048a0904018888f00723ddc81e904d1cb6408c49886e6807348741b181e48063033c016c015007e0afc13382b9005a48746de8f0f1dc900b65a6819304160d040188093005a20640ed8039007a412472d9037181e413201ec21d034e01043b1872902ca00f43bb9158807b01043ae87190ec61ca43ad871707de25fc8ae4039841600e47d6403184160bd40008160805b09cc012802d00623ddc7238f991f6606b44c240318062410401cc3f7001d00c60f38041043e1d6c3b68e2721ea0fdc87b402da1f23ed4825916503ce0104aae401586ba0052012c23f1b5500561a88039004a00b40238031002a00f401f82bf04ce06c415c83d9062205b417693b504e609046578431010a0bc412a809b06c602ac3f7409ba10e3fc41e19188810b223c042809b1a521d6c10e908b205641ac812409ba0fe3abc7f38187010102161fe80851f76063c1b14085830e0d8c3f790970dc2414201cc025005a011c01e803f04ce06c418880390bda0c0c9da8df480730c44125949706064ed46d84025805a011c01e803f057e099c19980af05ea0c9c1a28311060a00e40b680250496088c1a6809b010a273c4ed82311415026e5d88b4b04622c92042c08516122bec1f984c902e22bc409d8aee810b530c396878b0e9a13245888171033213dc28e84a3167500960b682410de20c9c17a8085034a0c5c171819b05b213240b881b707e604ec568802501fd0216145828d03aa53c201cc31107b217b41208303276a222479a8038805b0d1406180a1007a00fc188802d01360c143b4854902f605b417684e7047e0904042409b870a0c243b48548805b030c07382f5000200f415f81f5041a223c10f875b0ec61d743dd871906a200f4447803f0622028404e809b057e099c0d88333015e0bd415c8305064e0da40e581cf09ee08dc18b82e305b206940e1819b0de61a440b893e917460edc198815107e6181c016863511c21d6211bc6bf046e1b9436f864304c6113c29d423789ce235412085a6839f028443c84a3188e27c40b281ce83974edc2f6967b02da0acc9f9823d0a72294c2d485cd046d039e06180a1007a032639a83fe807b0d4406782a30682024c105803f057e099c19980af060e) (q (ReplayFast.packedGroup 6 0x4b20a6c1930299048e091843901fd03261d180c904421c820dbc15d0996055a071c67922a101ae0358256819b00746ed40998e9a05c407180cc80fb52a403e85e5013101f66e385e500f906d62c4824680f70c441ad8269048e58842c4807a814b029400a87dc818323e4196406586b6080c29683fb037e50c40608064813302642648054808f34cc0238d26802300441a6406b802201aa04fc011013d0516008814482b700440ad41b380222dc20d6c01105b106ae0088346834f00440fb415980220562011c011004506960088212834300444f841978022065a0cfc011062d067600883028337004445f419980220bb20cac01105c9062600882e2830f00446f9418580222a9a0c1c01112e9060600889b882ff0044a62417d802217020bdc011038505de00881b682eb0044a97416d802255020b0c0110355057600881a482af00440cf414b8022066a0a0c011271104f600881768237004408d41358022273a099c01115a104a600889c082470044598412180222b5208fc01115b903fe00880fe8173004405c411780222c4208ac01115cd023e008808e81170044045408980220222083c0111599036e0088ae2817b004451240a180222b2a04cc011141502460088ae880fb00445d8405b80222b8200ec0510022016c00e802b00fa164404c8f1f1c360fe40808f1708de04540488f11092e0f2476f81851c5d01f600e82b7001d0076008805b003a332c0078411019e38bc76f83f902ca040478b84711de616744198f1e80b7004405e801d00fa003c208840d1e3239fc82383c70142167405f915701d60b3c02d8a01020e44ca05ec02b01323c64206800e81331044007402b8022040c007802b002a0a1410b8dc72952065c00882e509920242015c11f022e047c0078103009e014408c8015042e00ac1648099074e149c7f18011255e14341e48d7704b1026600882c9001e013c96582050132300c05e812b061d026647a86af114d00ae00a82170342046402780bf2682371ca5486f10fba4f5406d92af01321b5cb5c92ab085a00bc0ba83c915fe00aa08fc011001e040c00a82170bca0b3c6e394a90de202b208bc103020f005423941038022045c00783c9020637fc3448051020e06041fb80bf22c626cc8a94103822e003c1e4805108220fe42068f1f1e32040408141178d1237fc08b4107801e4124028810d009640e48268677206a1a241e4903f0b5e172c40d8825020e10348234107802240fc826800f020e125c048846f208a0404090904105ce107c5b94107802241347bb84d7090e4114248809082073c5c78d81151e2103ae2f2834081a3080ca3b40a3999a0a6202ac011012101460288e8300aa453c05183c922b5028e0288e8300aa453c1e6917b0b5e45fc33a87d3209501666fb868880ab45fc24187b680a3014403a805900aa046412680d080ab3c7402a9177081e003a02ac05500b245fc028917b0cea125c1fc80eb020245cc23781070d9e040a028c05500b201442d28b2b250a0f1c007849522ee103c1538f1d041607140ae40599f6a0164042d17f209602147418fb501460fbc8bd40a39f6a021474181650022047c8bb8fb5014645fc68c85a5010a3a0c01a8bcb2176121c5b8867116fa45cc24889f0823f3ed48bf80851d0612340eb40a3810a3a0c02a80a322b602141e3810c81473ed40428e83226e016c8258d1907bd02167da81db079a01668258bb9229d015602a917e80af08840f04055a29e412c71187bd0eca23ba015ca570629004602a80570056525c00883f9005a5a8c149405780aa00ac2b5404593ca0172015c057005601642f085d7008a1be400a8084808b01540089497008a516c14940458056005402c811f014617a42eb85e100aa0044a4b819303620c54ad686012c860b244c792c50cda256c1038269008a180c0168726823f033c02c409da09640ec357904c80b30f646bd80590056027419e805528b600441eb83c105e50276a138cbf00de525c18a82a50f0d016604e802b80b200aa08cc06f009a0afc1a440f58142030a055c1bb02de27ac1be405d8212038402e40658dae1372030c11f0a12018a02ec0170212274c8e1862700460924032800b08223ca4108800b238641742088f29083600045cd889f04420b54661891708aa218c04840178212005c08c805d0ce2018c07a80ab014201841e480bf0a12550467394c481570f3405540f5879a0fdc59e40ab882202aa02ec10900c6042400b83f7079a04a402e84111e5a189c1e686890792000417283b50301017600b813302120f341e4805702464c94344808f05ca2d2c21c8381293e2b9c0cd82b70ac2104440a8f2b0e2e365c41b83db00ba03d2091c3cd024504ce0848061079a1a2405f818082530fdc1e69061125602fca4b81238d12060208cc3cd23b6418c1e48274802f04241e6801701a1044e0c080550535005e08483cd23d6044c8e990670792021c8e585af0232189c684891f1e6e001408e8211017e3bf400b8a02823304241e491cb0226474c83390c502120f348f58597009603f434494bd1076315c00288150e2e4b8464984a523c61254080961f1bc221f2089c109079a47ac8ee811320ce165ca4d91cb0b5e094a089c10923ba0f248e5841f030643143e28273005a44da084c1091d290436126810c821304247488e9b081a) (ReplayFast.packedGroup 6 0x6c0258087008e0bd4000801501760f241348bf70f0e2934132816d2952056a023c01b07920014011830d047e37dc070962104e209acb128345049e0414697801d0156011c6d58061032a065c0d284c919ce0152030c7550cea09fa023c14b033e06240ac81ad0cea36e200dc023010e0014070839b0eba1c645e2830d047e37dc17a801b00c2000400a818b014a52a419e82691986042c39c804701822924b4081ab28f21214264819500150186002823f04e209ac1a2806a8037008c043800501c20e6c3ae87190ec61eec11f82f500c2000400a818b067a02ec085801b28f210c41958343008e58040058c8d0486173a00dc023061a37dc1348087011a05e40ce873903c20b5400d4061ac4258942e28cbb1eb10016070800480b709ac5e683f880530bd4b1296210115008601180290042020c19f86ca80430084099402981b6016c03b40218042024400f80db06ba02e2010c021017a0d6c0948021017a00a403094cf022a0524065807a80c304a402d88730992045202dc1f3004500a609480db013e008405e86a700c20d2c03b80d70045008609480890042028417b802901b610f40c64029805204a401080a105ee55243d28151011207e41b2802306220454264887300b601ee261811e80b7022409d86f100b604840b982de805304a401080a105ee55243d68151067602240fc802900f621ca014c0c7011211a40b281170132041c1a28a55092e28ea010c08f019e0cec09480890046036403a80e92d42093408a802d0042132417e8ba50f5a00a43a68a31020d036606c80db0252008c1828023018e0bf42af811481b31a9c0118061072a01da067c33b0112033c07c80da819f008c06782eb0229033e09484c910e60bf4261811f0276057c33684b30882016a03dc517067602d4540954880c302440838061019e0222030c08900ee020c0838133066e008c21e83a105ea0d6c03d88570586257c03040d786222ca2041c0d701b2020c9928ae481b32a6c03b40d7820e4c94011808901b601dc1898ca5019f02f421e93f081730f4c03b409f898e21ca041c355004501de08a84cb025101a60348271068a00b4035cd2f1eb101a600c806904ce0d22034c12302920d6cb1081af194a061c51d807d01ed017e4ee89a5141a13fc4e8402d81e60d44016405383d609ea016c05f079a00b407985ef078e1694067891b00a609ac1238345020a05f41ad83a300d6044400381a704f60b5a029c26b048e0d14082817d00d20d741ad80770106014c46a814329fd020e0c18083012e069a041c2bd092e086203bc24f003a0c9c0c18055045205740c4819f035a04c41fa402d8b4a01dc041819b005a007203bc0830b4a0f3402f80f301b2099c48d814100ee027c0f181b9003901de1a889aa80bf0f1c1e680b900be0ccc011800f024603b417a83c701fe052c00a811104d6093cb109625068a0c140cf8189035a0c9c0ae817b0f3a500c34884c902a2055c3ca817701ae1e9472980e52a9201da07fc0230b4a048c0d9890b063a017c1e380ff03a6078c67a828b0dae099c15c92b704e65884b12810f094a565c13184f90a6e1daa087d2b702d903fe01185a5024606cc485831d078e043c07f82910dca1b5c36f811d0c8605b40ad84910aad03fe2d283c7024606cc485810f0046169409181b312160c7408e80fe821f0ad425a40ff83aa05b495b855902b612440aa40ed86a203ca05cc33904e1017e2d2812303660f1c1e6810f019e4a0c138826b068a02e400e80f101da38e47218e2d1c5639042cc85b500be0fdc3f08e3b04e62f3205cc2f5019e2eacb10962504e20d14135824f011702e408d808b17ea03fa091c5ef01050476067874a822f05ac0e0411381d204f2087c0cf10b901e60c280730992060203bc07700f2130c09e40cb91e2080c29681bd078253d2017c25d005d031e0228108817f3dd4781930f1e8d025e0cb819505fa048a00fc35d278a025c16d801e812f0d7438186bd0d2e18ac661826c803f0d7438186bd0fb614ac9e28f590326007c16482cb2732023e182802280bb4c9402294a9064e368c43a808d03060514114815d0296062417e80ff02660dac063805d06660d1408b8691011e0f24729815902c2054c168408f811a21d4114805d068a0ccc6d19325031255a4a548327011e09ac08e869102e208e42a080ca811f099c36c405da95202a2020c875008a021c020818300ba257c46c82b1112d01760c18229036e0532020c469008a007400783cf1b7a19f40b683b90535001602280051712040c90e804106c645448a6883b1f5501061168f772092413481e95510ace1ed2002cc81000a21443448045011e2e4c0b38f811f0e0fdc07681131efe02fc76e4005800a0114344802302ea0114a5e80410cfa051a020cab307ee19e433e8461041e49640809278800b025c022821d0eba1c643b088250ec61cf41b1805d037652f40028041037e48d408789ff02ce042c939813715660fdc02a802324b212440438211032106fe33c80448377011434480d902eb0b2c0a6cb9306a205d4ac0814a80bb017433b92b317a9017603a890d01f9011603a805d008a0d8c0a641b981061874016414d80ea326402e40c9874603240e3404580ea01741d18045090611f48f6886d23d201d402e95ed082e3ce209fc14d027e0cf2002c0050cf2)))) (q (q (ReplayFast.packedGroup 6 0x74020c07500a2017c033804d091e157433a8ee700b500d602b81a300ea11a402f803500c6021c046827d17ee01042d8804d0cea04e43198635004e017415c8a4d04d100d602880750b22016401a846902ca007403383a50a7e1d1a010c0450219006e00d802080a7014c010400180020322032c06500410276000809c81370004515403d807a0082012c025004101c600080708133000417d4097800211d204ac2730355024e5f8802081230004428408f84e60672045c273033102261398188810b162c0104083800218e2040d573004101fe6e2802080f709cc0ae407784e6052a03ac001209101be000905c80db096c010406b800242aa033c00120790186000906680bf00047bb405d800240da02dc001207501660008e5a80af000481c404d80024132025c0011ccd011e00090288087000478240418002408a01fc0011cd100e60008f84806f000482b40338002429a017c001215d00ae1148020804f0004822401f8002428200bc87d003e02b2009c00128e9003e00086af0d6500361868022800f0ad401340038002000c71540058002415c0ef8f868007000476e8f051dea303c78040018046000c0008247001a00140098351000600041268123005a091c0038109000a060c96682290332003c73c401380660b02006c001002600b40038016801714ec00f8534800f0034005802b006e000c00282c3111e087c3b187bb11e600bc026806f01ea01440038363018a57b4ac34007800e05ac3fc402f8016003401b8003111e02fc10f87630e521eec479805102d63172005c0030056002c0178001048e00ce026809a805f09c4005c00d006e521c3af877b0ec61eec3ad876d00560d6c017804d04ce00cc13980c301ea024c713800b07fa388c887400ba1e6002c07882988067000c000802f048e09342de826700560134057835d068a0d6c1a88333001a00dca438761104a1d8c3dd859d025e0014010836b01ea06c42f3823d047204fc193806d05de11a40a783a5006606240cf81ad02b205c443f82771b6900ce8a8911b01c65442017c351000600041268247005e08a4091818301cd00be135824f06ba0d141ad8351001a00dca4387630e5200ac0978bcd00b610540778189033e36d40d6402b80060014163401380060004126400d80060004016824c8007000c08c885d0007004c01d800302322174001c02d0002000c0068ed7155e1d84412802e801b000c0168001000a00ac72a800d012a1d844128001005a00147458ed912721b747698ecd020208d2015c005001a02543b08825000600b4000824b04460c14188830d05ea09c4199802b2c42589413583450022093c05a808a8007000c009c005001b00541644003806e086c3b1873d005a0014001800d234a4074aa2927c801b165c0018085006e086c3ae8719001a04b433a8560801b0fbc0b280331ee9000e138802d000600340028fb32246004c8be400d805a0df405880e90935000e00184f70666167401b821b0eba1c643b08825005a00041258223060a0c44186800d273a05a401f85612c420d142d585ad0c8e132400885450269000e01b821b0ec61cf401680050072000c8d092792a8a405a001c039005a10640014039806e086c3af877b0ec22094188830d000200e40068469041e1ae40d5804104e630dc35a829880833bac2028ffe807300dc10d875f0ef61d84412800104d60d145e68273001a083c35c803905320fbc35a400d806e0204006812c8073028c7d8402f800a000407e8ed71cae02cc746402b800a00047218e29016638c2009c487078500160118013000a00b400095548027008c002802d0002093401782bb0026092c16e895f001200ac016804f00720aa41a74039aa621eac02a402b800a00b4000824b049a0b74009802f001209a4015804f05760c4424e812b2a62085c14480d103390026134895f009e0b6c18c81a90012162c5cb402f84e2004e002802d0002301a006c67505010026154802e800b008c006801300720904a3c830d060a0c4415d80051b8a3704a98849f202a0c7400483630c76010400f858f11fe056a020c2bb202a127c180800a801b0014165800500260004123822b001900e6011800104963d4c126401b96ba382ca9840138046004c44782bb000a0004182830d0036090401c895f04d217742f38041115a07fc80a8176803700045ef40099ad6000401880670012020436640138046004c00d80010369006e00282ca8027008c000824d048e16f400d823d002600140544041824e029c3d0401b800a0b2c0008247045e0032002c2bd000a005406f8001000a006c0118af900460a74133834506a20d741ad804128c205746ca80e300bd0106a98849f202a068200dd32b0212059c726400f80a2102400740058572037c44780d50ec61ca439e80010046093448d8005265601fc119800a800b38dc726818f0009005e02192ee800b059c5f9813c80030004011800501c2068c124801b01c201641e483a300ea092400b81030b120ca41a28007012e041414182ad04d5001600080e10046068c12480050037162405b40058002038401182490b120ca42d38689057a01d4063808700920f3c00d81830912086400286890092050c249805d03fa015c066401b81c209242c4868900ea031c04380490082001609f8bbb05f100060028df70046) (ReplayFast.packedGroup 4 0x7446c8067057a013402e84fd059a060a005c0030012002c03d807702ce19f401c400b80ea017c33e81671725002600180230102060a001c0030041001e12480228007068c003800300460c14004809900a90026164826904e2005c02780090496021c526809700a90026138804f00e20b2413480092ce60254005807f010a080c07d400b8592023c02a801b012d000e0018005802a00ea001c015000e005c1ad8079012a0ae4001827d004a015404b812502fe024c0ad859f0015000e15c80170006004c0088005007d001e00780072ad20054134895f059221840ff80230a120f54125879b0079003e01d8007803e00544af80eb0752007c00a834900e2257c1349569002e003c017806b006a001c33a86b100ee00cc036806509220c6c0b6400faad2005c1d48007001e1244296816d011e01b418d4007811201f40e4806d000d007e234874b002200bc0358005006e19d401f8635027209f42d88046802300440218411003d00461388345066609ac1278035002209f41e48d2f020a026c0b7867503290046182874b2c42092c0018223005202d400840138096004c089403580c601cc0c086750025005e02b801d006a011435385e506ba257c02080192c3e2b3c12f8016808b00740338075006a011415f804d013a19d42418b90808b)) (q (ReplayFast.packedGroup 3 0xd140038003000a00b40048247058e020c04c81a100f6127c01595308013020c0c04007800600b4018800500ae0164033804d00be058c069889b0dcd00160d18003005a008c04c800504d2179c2ee8305059222b424f8054800b000c01680048007000c00380091949001e003800d001e0124001835100220824011892d11b21b540a180dc80230c34031400f80120432006c00910de000a004c00d0007000c003c6cf0045000e00182f50012001c048807680174b340454007800601d4005867d05ea001c00c8589001e587c9d9802700ba060c166829f0efe1c642b0400f80060bd4005802300ea19f412684690286) (q (ReplayFast.packedGroup 2 0x144374001800603840018001000a09a41658007048e01a2003c001000a0b0c4af82cb04e20cd415740018002000c09181830012000c01185e7000e0af400281230016014a000c005000e000c0168061000201ba004c00700060014016888f00ae0164033804d0cf2388c24187b9104a544415e805c800f) (ReplayFast.packedGroup 0 0x500020d440018019194a0d245d540038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33525 : (runProg 6 (evenMask 217) (s33525,get4 s33525 0) p33525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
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
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h56 h76 h82 h86 h88 h90 h100 h102 h104 h108 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,Z7149,(R u1 Z3 1)⟩,⟨(R u79 Z787 79),(R Z5049 u76 76),(R Z7715 u104 104),(R u79 Z787 79)⟩,⟨(R u38 Z1932 38),Z6030,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2744 113),(R Z6667 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z4124 u20 20),(R (R Z7250 u82 82) u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨Z1153,(R Z5254 u20 20),Z1153,Z1153⟩,⟨(R u44 Z2149 44),(R Z6168 u122 122),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3115,(R Z6803 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R Z401 u104 104),Z4674,Z7444,(R Z401 u104 104)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5635 u56 56),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2354,(R Z6346 u122 122),Z2354,Z2354⟩,⟨(R u127 Z3292 127),(R Z6914 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4886 u56 56),(R Z7571 u104 104),(R u79 Z657 79)⟩,⟨Z1630,Z5843,Z1630,Z1630⟩,⟨(R u113 Z2534 113),Z6548,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3557,(R (R Z7046 u82 82) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3810,(R (R Z7172 u118 118) u122 122),(R u65 Z26 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5072 u20 20),(R Z7750 u104 104),(R (R Z889 u22 22) u26 26)⟩,⟨Z1989,Z6068,Z1989,Z1989⟩,⟨Z2855,(R Z6707 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),(R Z4238 u20 20),(R (R (R Z7277 u82 82) u104 104) u122 122),(R u65 Z227 65)⟩,⟨(R Z1260 u26 26),(R Z5290 u20 20),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2187 u122 122),(R Z6200 u82 82),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3164 127),Z6831,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4726 u56 56),(R Z7495 u88 88),(R u65 Z441 65)⟩,⟨Z1478,(R Z5702 u56 56),Z1478,Z1478⟩,⟨Z2377,(R (R Z6398 u88 88) u122 122),Z2377,Z2377⟩,⟨Z3327,Z6961,Z3327,Z3327⟩⟩,⟨⟨Z706,(R Z4917 u76 76),Z7627,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5862,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),Z6578,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3604,(R Z7075 u104 104),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R (R Z7207 u82 82) u88 88),(R u1 Z43 1)⟩,⟨Z1005,(R Z5169 u56 56),(R (R Z7781 u104 104) u122 122),Z1005⟩,⟨Z2083,(R Z6102 u82 82),Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6729 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4426,Z7333,(R u86 Z290 86)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5308 u20 20),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 Z2249 44),(R (R Z6228 u82 82) u118 118),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3227 u118 118),(R Z6861 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z492,(R Z4769 u20 20),(R Z7519 u88 88),Z492⟩,⟨(R u86 Z1528 86),Z5741,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6456,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3432,Z6995,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4963 u56 56) u76 76),Z7649,(R u15 Z726 15)⟩,⟨(R u100 Z1800 100),Z5960,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2633 113),Z6607,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3644,Z7108,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4050 u76 76),(R Z7230 u82 82),(R u65 Z115 65)⟩,⟨(R u86 Z1059 86),(R Z5191 u56 56),(R (R Z7822 u104 104) u122 122),(R u86 Z1059 86)⟩,⟨Z2131,Z6139,Z2131,Z2131⟩,⟨(R u127 Z3050 127),(R Z6754 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,(R Z4543 u56 56),(R Z7377 u104 104),Z353⟩,⟨Z1371,(R Z5500 u56 56),Z1371,Z1371⟩,⟨Z2326,(R Z6268 u104 104),Z2326,Z2326⟩,⟨(R u127 Z3255 127),Z6889,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4838,(R Z7542 u88 88),(R Z562 u76 76)⟩,⟨(R u86 Z1546 86),Z5826,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2509 49),Z6494,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3493,(R Z7019 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z750 79),(R Z5030 u76 76),Z7674,(R u79 Z750 79)⟩,⟨Z1897,Z5998,Z1897,Z1897⟩,⟨(R u100 Z2685 100),(R Z6632 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3696,(R Z7126 u118 118),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R Z7154 u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z794 79),(R (R Z5054 u56 56) u76 76),(R Z7722 u122 122),(R u79 Z794 79)⟩,⟨(R u38 Z1936 38),(R Z6035 u82 82),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2775 u22 22) u56 56),(R Z6672 u122 122),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨Z179,Z4148,(R (R Z7256 u82 82) u122 122),Z179⟩,⟨Z1168,(R Z5260 u20 20),Z1168,Z1168⟩,⟨Z2153,(R (R Z6178 u82 82) u88 88),Z2153,Z2153⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6811 u104 104),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4682 u56 56),Z7453,(R (R Z405 u88 88) u104 104)⟩,⟨Z1425,(R Z5651 u56 56),Z1425,Z1425⟩,⟨Z2358,(R Z6362 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3296 127),(R Z6930 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z669,Z4892,(R Z7595 u118 118),Z669⟩,⟨(R Z1653 u88 88),Z5848,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2538 113),Z6559,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3575,(R (R Z7052 u82 82) u122 122),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,(R (R Z7186 u82 82) u118 118),(R u65 Z30 65)⟩,⟨Z948,(R Z5124 u56 56),Z7755,Z948⟩,⟨Z2015,(R Z6075 u104 104),Z2015,Z2015⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6713,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4250 u20 20),(R (R Z7289 u82 82) u122 122),(R u65 Z238 65)⟩,⟨(R u90 Z1267 90),(R Z5296 u20 20),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2193 44),(R (R Z6206 u82 82) u104 104),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3186,Z6836,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z450 65),(R Z4738 u76 76),(R Z7502 u88 88),(R u65 Z450 65)⟩,⟨Z1494,Z5707,Z1494,Z1494⟩,⟨Z2384,Z6414,Z2384,Z2384⟩,⟨Z3357,Z6972,Z3357,Z3357⟩⟩,⟨⟨Z712,(R (R Z4922 u20 20) u76 76),(R (R Z7632 u118 118) u122 122),Z712⟩,⟨(R u100 Z1753 100),Z5868,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2594,Z6587,Z2594,Z2594⟩,⟨Z3616,(R Z7084 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R (R Z7212 u82 82) u88 88),(R u65 Z63 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5174,(R Z7797 u104 104),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2108,Z6110,Z2108,Z2108⟩,⟨Z2986,Z6736,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z309 15),Z4470,Z7354,(R u15 Z309 15)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z5312 u20 20),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨(R u44 Z2258 44),(R Z6238 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3234 63),(R (R Z6867 u104 104) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4776 u20 20),(R (R Z7524 u88 88) u104 104),(R u90 Z504 90)⟩,⟨(R u90 Z1533 90),Z5749,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6464,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3454,(R Z7000 u122 122),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z734 15),(R Z4986 u76 76),(R Z7653 u104 104),(R u15 Z734 15)⟩,⟨(R u100 Z1848 100),Z5966,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2647,Z6616,Z2647,Z2647⟩,⟨Z3668,Z7112,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4072 u76 76),(R (R Z7237 u82 82) u122 122),(R u65 Z126 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5214 u20 20),(R (R Z7830 u104 104) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2136,(R Z6144 u104 104),Z2136,Z2136⟩,⟨(R u127 Z3061 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z365,Z4552,(R (R Z7382 u104 104) u122 122),Z365⟩,⟨Z1382,(R Z5507 u56 56),Z1382,Z1382⟩,⟨Z2330,Z6280,Z2330,Z2330⟩,⟨(R u127 Z3259 127),(R Z6894 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4853,(R (R Z7546 u88 88) u104 104),(R u44 Z583 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5830,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6534,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3500,(R Z7026 u122 122),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z757 79),(R Z5034 u76 76),(R Z7684 u122 122),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),Z6007,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u100 Z2690 100),(R Z6642 u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3704,(R Z7130 u104 104),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,Z7159,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5061 u20 20),(R Z7731 u122 122),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1940 38),(R Z6046 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2837 127),(R Z6695 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z188 u76 76),Z4184,(R (R Z7265 u82 82) u104 104),(R Z188 u76 76)⟩,⟨(R Z1180 u88 88),(R (R Z5265 u20 20) u56 56),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2167,(R Z6188 u82 82),Z2167,Z2167⟩,⟨(R u63 Z3128 63),Z6819,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4692,(R Z7470 u104 104),(R u1 Z414 1)⟩,⟨(R u90 Z1435 90),(R Z5660 u56 56),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u38 Z2362 38),(R (R Z6373 u88 88) u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3300 127),(R Z6950 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z689,Z4899,(R Z7604 u122 122),Z689⟩,⟨(R Z1657 u88 88),Z5852,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2542 49),(R Z6566 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3585,(R Z7061 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3849,(R Z7196 u82 82),Z35⟩,⟨Z952,(R Z5135 u56 56),(R Z7765 u122 122),Z952⟩,⟨(R Z2027 u104 104),Z6088,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2914 49),Z6718,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z249,Z4328,Z7297,Z249⟩,⟨Z1274,(R (R Z5300 u20 20) u56 56),Z1274,Z1274⟩,⟨(R Z2237 u108 108),(R Z6211 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3196,(R Z6841 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z472,(R Z4747 u76 76),(R Z7506 u88 88),Z472⟩,⟨Z1499,(R Z5729 u56 56),Z1499,Z1499⟩,⟨Z2393,Z6426,Z2393,Z2393⟩,⟨Z3395,Z6976,Z3395,Z3395⟩⟩,⟨⟨Z716,(R (R Z4929 u20 20) u76 76),Z7640,Z716⟩,⟨(R Z1786 u36 36),(R Z5872 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2598 49),(R Z6594 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3620,(R Z7091 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4008,(R Z7219 u82 82),(R u65 Z70 65)⟩,⟨(R Z1046 u22 22),(R Z5180 u56 56),Z7805,(R Z1046 u22 22)⟩,⟨Z2113,Z6120,Z2113,Z2113⟩,⟨(R Z2990 u26 26),Z6742,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4502 u56 56),(R Z7360 u118 118),(R u79 Z334 79)⟩,⟨Z1345,(R Z5461 u56 56),Z1345,Z1345⟩,⟨(R u44 Z2265 44),Z6248,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u63 Z3247 63),(R Z6873 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4781 u20 20) u56 56),(R (R Z7530 u88 88) u122 122),(R u15 Z518 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5817,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2454,Z6472,Z2454,Z2454⟩,⟨Z3460,(R Z7009 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z742 79),(R Z5000 u76 76),Z7664,(R u79 Z742 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5978,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u56 56),(R Z6622 u118 118),(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩,⟨Z3682,(R Z7117 u122 122),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4098 u76 76),(R (R Z7241 u82 82) u104 104),(R u65 Z130 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R Z5219 u20 20) u56 56),(R Z7840 u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u44 Z2140 44),Z6154,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3071,Z6785,Z3071,Z3071⟩⟩,⟨⟨Z372,(R Z4638 u56 56),(R (R Z7397 u118 118) u122 122),Z372⟩,⟨Z1392,Z5593,Z1392,Z1392⟩,⟨Z2344,(R Z6288 u118 118),Z2344,Z2344⟩,⟨Z3264,(R Z6900 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),Z4876,(R (R (R Z7551 u88 88) u104 104) u122 122),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5834,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6539,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3521,(R Z7034 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5039 u56 56) u76 76),Z7693,(R u15 Z762 15)⟩,⟨Z1923,Z6018,Z1923,Z1923⟩,⟨Z2695,(R (R Z6648 u104 104) u118 118),Z2695,Z2695⟩,⟨Z3729,(R Z7135 u118 118),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R Z7168 u118 118),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5068 u20 20),Z7744,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1944 38),Z6063,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2847 127),(R Z6702 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4212 u20 20),(R (R Z7272 u82 82) u104 104),(R u1 Z213 1)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),(R Z5286 u20 20),(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6195 u82 82),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3153 127),Z6825,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4712 u56 56),(R Z7489 u88 88),(R u1 Z426 1)⟩,⟨Z1464,Z5692,Z1464,Z1464⟩,⟨(R u38 Z2366 38),(R Z6387 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3320,(R Z6955 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z695,(R (R Z4904 u20 20) u76 76),(R Z7612 u104 104),Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5858,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z6571,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3593,(R Z7068 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R (R Z7203 u82 82) u88 88),(R u1 Z39 1)⟩,⟨Z966,(R Z5145 u56 56),(R Z7769 u104 104),Z966⟩,⟨(R u38 Z2034 38),(R Z6094 u118 118),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2952 113),Z6722,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4358 u56 56),(R (R Z7313 u88 88) u104 104),(R u86 Z276 86)⟩,⟨(R u90 Z1315 90),(R (R Z5304 u20 20) u56 56),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2243 44),(R Z6222 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3201,(R Z6847 u122 122),Z3201,Z3201⟩⟩,⟨⟨(R Z483 u26 26),Z4756,(R (R Z7511 u88 88) u122 122),(R Z483 u26 26)⟩,⟨Z1510,Z5736,Z1510,Z1510⟩,⟨(R Z2398 u102 102),(R Z6442 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3413,(R Z6981 u122 122),Z3413,Z3413⟩⟩,⟨⟨Z720,(R (R (R Z4934 u20 20) u56 56) u76 76),Z7644,Z720⟩,⟨(R u100 Z1796 100),Z5954,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2622 113),(R Z6600 u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3637,Z7095,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4038 u56 56),(R (R Z7226 u82 82) u122 122),(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),(R Z5187 u56 56),(R Z7816 u122 122),(R u86 Z1052 86)⟩,⟨Z2121,Z6131,Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R Z6747 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4534,(R Z7368 u118 118),(R u79 Z343 79)⟩,⟨Z1366,(R Z5491 u56 56),Z1366,Z1366⟩,⟨Z2303,Z6260,Z2303,Z2303⟩,⟨(R u127 Z3251 127),(R Z6882 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4811,(R Z7536 u88 88),(R u79 Z551 79)⟩,⟨(R u86 Z1541 86),Z5821,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6486 u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3465,(R Z7014 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z746 79),(R Z5007 u76 76),(R Z7669 u104 104),(R u79 Z746 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5990,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u100 Z2681 100),(R Z6627 u122 122),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3689,(R Z7121 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4110 u56 56) u76 76),(R (R Z7246 u82 82) u118 118),(R Z163 u36 36)⟩,⟨Z1133,(R (R Z5244 u20 20) u56 56),(R Z7850 u122 122),Z1133⟩,⟨Z2145,(R Z6163 u118 118),Z2145,Z2145⟩,⟨(R u44 Z3087 44),(R Z6796 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z377,Z4658,(R (R Z7409 u88 88) u118 118),Z377⟩,⟨Z1401,Z5603,Z1401,Z1401⟩,⟨Z2349,Z6310,Z2349,Z2349⟩,⟨(R u63 Z3270 63),(R Z6906 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4881,(R (R Z7563 u88 88) u122 122),(R u79 Z646 79)⟩,⟨Z1621,Z5839,Z1621,Z1621⟩,⟨(R u113 Z2530 113),(R Z6543 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3546,(R Z7041 u82 82),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5044 u56 56) u76 76),Z7702,(R u15 Z766 15)⟩,⟨(R u38 Z1928 38),(R Z6024 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2719 49),Z6659,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3735,(R Z7143 u118 118),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R Z7150 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),(R (R Z5051 u56 56) u76 76),(R (R Z7716 u104 104) u118 118),(R u79 Z788 79)⟩,⟨(R u38 Z1933 38),Z6031,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2745 113),(R Z6668 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z173,Z4130,(R Z7251 u82 82),Z173⟩,⟨Z1154,(R (R Z5255 u20 20) u56 56),Z1154,Z1154⟩,⟨(R u44 Z2150 44),(R Z6170 u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z6804 u88 88) u118 118),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4676,(R Z7446 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1421 90),Z5636,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2355,(R Z6350 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3293 127),(R (R Z6915 u82 82) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4887,(R Z7577 u122 122),(R u79 Z658 79)⟩,⟨Z1631,(R Z5844 u56 56),Z1631,Z1631⟩,⟨(R u113 Z2535 113),Z6554,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3559,(R Z7047 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3813,(R (R Z7174 u82 82) u88 88),(R u65 Z27 65)⟩,⟨Z917,Z5095,(R Z7751 u104 104),Z917⟩,⟨Z1999,Z6070,Z1999,Z1999⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6710 u118 118) u122 122),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4242 u20 20) u56 56),(R (R Z7281 u82 82) u118 118),(R u65 Z232 65)⟩,⟨(R u90 Z1262 90),(R Z5292 u20 20),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6202 u82 82),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3165 127),(R Z6832 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4733 u76 76),(R Z7498 u88 88),(R u65 Z446 65)⟩,⟨Z1490,Z5704,Z1490,Z1490⟩,⟨Z2378,Z6404,Z2378,Z2378⟩,⟨Z3351,(R Z6964 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z707,(R (R Z4918 u56 56) u76 76),(R Z7629 u122 122),Z707⟩,⟨Z1712,(R Z5863 u56 56),Z1712,Z1712⟩,⟨(R u49 Z2551 49),Z6579,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3613,(R Z7080 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u1 Z44 1)⟩,⟨Z1006,Z5170,(R Z7793 u122 122),Z1006⟩,⟨Z2104,(R Z6104 u82 82),Z2104,Z2104⟩,⟨(R Z2961 u122 122),(R Z6730 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z295 u102 102),Z4428,(R Z7336 u104 104),(R Z295 u102 102)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R Z5309 u20 20),(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨(R u44 Z2252 44),(R (R Z6230 u82 82) u122 122),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z6863 u104 104),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4771 u20 20),(R (R Z7520 u88 88) u118 118),(R u90 Z495 90)⟩,⟨Z1529,(R Z5744 u56 56),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6458,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3434,Z6997,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z728 15),(R Z4964 u76 76),(R Z7650 u118 118),(R u15 Z728 15)⟩,⟨Z1808,(R Z5962 u82 82),Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6608,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3647,Z7109,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4052 u76 76),(R (R Z7231 u82 82) u104 104),(R u65 Z116 65)⟩,⟨Z1064,Z5192,(R Z7827 u104 104),Z1064⟩,⟨Z2133,Z6140,Z2133,Z2133⟩,⟨(R u127 Z3051 127),(R Z6756 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z354,(R Z4544 u56 56),(R Z7379 u104 104),Z354⟩,⟨Z1375,(R Z5503 u56 56),Z1375,Z1375⟩,⟨Z2327,Z6270,Z2327,Z2327⟩,⟨(R u127 Z3256 127),Z6890,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z579,(R Z4846 u56 56),(R Z7543 u88 88),Z579⟩,⟨Z1553,Z5827,Z1553,Z1553⟩,⟨(R u49 Z2511 49),Z6495,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3495,(R (R Z7020 u104 104) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z751 79),(R Z5031 u76 76),(R Z7676 u118 118),(R u79 Z751 79)⟩,⟨Z1911,(R Z6002 u104 104),Z1911,Z1911⟩,⟨(R u100 Z2687 100),(R Z6638 u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3697,(R Z7127 u122 122),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R Z7155 u104 104),(R u1 Z8 1)⟩,⟨(R Z810 u76 76),(R (R Z5055 u56 56) u76 76),Z7727,(R Z810 u76 76)⟩,⟨(R u38 Z1937 38),Z6038,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2806,Z6690,Z2806,Z2806⟩⟩,⟨⟨(R u100 Z180 100),Z4168,(R Z7257 u82 82),(R u100 Z180 100)⟩,⟨(R Z1176 u88 88),(R Z5261 u20 20),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2154,(R Z6182 u82 82),Z2154,Z2154⟩,⟨(R Z3122 u108 108),Z6815,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z406,(R Z4684 u56 56),(R Z7461 u104 104),Z406⟩,⟨Z1429,Z5656,Z1429,Z1429⟩,⟨(R u38 Z2359 38),(R Z6367 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3297 127),Z6943,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z671,(R Z4895 u56 56),(R Z7596 u122 122),Z671⟩,⟨(R Z1654 u88 88),Z5849,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2539 113),(R Z6562 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3578,Z7057,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3843,(R Z7192 u82 82),(R u65 Z31 65)⟩,⟨Z949,Z5125,(R Z7757 u118 118),Z949⟩,⟨Z2016,(R Z6076 u104 104),Z2016,Z2016⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6714 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z239 65),Z4318,(R (R Z7290 u82 82) u118 118),(R u65 Z239 65)⟩,⟨(R u90 Z1268 90),(R Z5297 u20 20),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2229,(R (R Z6207 u82 82) u104 104),Z2229,Z2229⟩,⟨Z3188,(R Z6837 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z452 65),(R Z4740 u76 76),(R Z7503 u88 88),(R u65 Z452 65)⟩,⟨Z1495,Z5726,Z1495,Z1495⟩,⟨Z2386,Z6416,Z2386,Z2386⟩,⟨Z3359,Z6973,Z3359,Z3359⟩⟩,⟨⟨Z713,(R (R Z4924 u20 20) u76 76),Z7633,Z713⟩,⟨(R Z1763 u102 102),(R Z5869 u56 56),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2595 49),Z6588,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3617,(R Z7085 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u65 Z65 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5175 u56 56),(R Z7799 u104 104),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2109,Z6112,Z2109,Z2109⟩,⟨(R Z2987 u26 26),Z6737,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4472,(R Z7355 u104 104),(R u15 Z320 15)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R Z5440 u56 56),(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨(R u44 Z2261 44),Z6242,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3235 63),(R (R Z6868 u104 104) u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4777 u20 20),(R Z7527 u88 88),(R u90 Z505 90)⟩,⟨(R u86 Z1534 86),(R Z5750 u56 56),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6466 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3455,(R Z7002 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4988 u56 56) u76 76),(R Z7658 u118 118),(R u15 Z735 15)⟩,⟨(R u100 Z1854 100),Z5968,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6618,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3671,Z7114,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4078 u76 76),(R Z7238 u82 82),(R u65 Z127 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5215 u20 20),(R (R Z7831 u104 104) u122 122),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u44 Z2137 44),Z6146,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3062 127),Z6767,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z366,Z4630,(R Z7387 u122 122),Z366⟩,⟨Z1388,Z5508,Z1388,Z1388⟩,⟨Z2339,Z6282,Z2339,Z2339⟩,⟨(R u127 Z3260 127),Z6897,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4855,(R (R Z7548 u88 88) u104 104),(R u44 Z585 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5831,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2522 49),Z6535,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3505,Z7031,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z759 15),(R Z5035 u76 76),(R Z7685 u118 118),(R u15 Z759 15)⟩,⟨(R Z1919 u102 102),Z6008,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2691,(R Z6643 u104 104),Z2691,Z2691⟩,⟨Z3706,Z7131,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,Z7160,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5062 u20 20),(R Z7734 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1941 38),Z6050,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2840 127),(R Z6696 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z194,(R Z4194 u20 20),(R Z7269 u82 82),Z194⟩,⟨Z1181,(R Z5266 u20 20),Z1181,Z1181⟩,⟨Z2169,(R Z6190 u82 82),Z2169,Z2169⟩,⟨(R u63 Z3140 63),Z6821,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4694,(R Z7471 u104 104),(R u1 Z415 1)⟩,⟨Z1438,Z5661,Z1438,Z1438⟩,⟨(R u38 Z2363 38),(R (R Z6374 u88 88) u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3316,(R Z6951 u88 88),Z3316,Z3316⟩⟩,⟨⟨Z692,(R Z4901 u56 56),(R Z7605 u104 104),Z692⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5853,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6567 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3586,Z7062,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R (R Z7200 u82 82) u118 118),(R u1 Z36 1)⟩,⟨Z960,Z5136,(R Z7766 u118 118),Z960⟩,⟨(R Z2028 u104 104),Z6090,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),Z6719,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z256 38),Z4338,(R Z7308 u88 88),(R u38 Z256 38)⟩,⟨Z1277,(R Z5301 u20 20),Z1277,Z1277⟩,⟨(R Z2238 u108 108),(R Z6212 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3197,Z6842,Z3197,Z3197⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4748 u56 56) u76 76),(R Z7508 u88 88),(R Z480 u26 26)⟩,⟨Z1500,Z5730,Z1500,Z1500⟩,⟨(R Z2395 u102 102),Z6428,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3397,Z6978,Z3397,Z3397⟩⟩,⟨⟨Z717,(R (R Z4930 u20 20) u76 76),(R Z7641 u118 118),Z717⟩,⟨(R Z1787 u36 36),(R Z5886 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2607 49),(R Z6595 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3632,(R Z7092 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4022,(R (R Z7220 u82 82) u104 104),(R Z87 u82 82)⟩,⟨(R Z1048 u22 22),Z5183,Z7812,(R Z1048 u22 22)⟩,⟨Z2115,Z6122,Z2115,Z2115⟩,⟨(R Z2991 u26 26),Z6744,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),Z4524,(R Z7361 u122 122),(R u79 Z335 79)⟩,⟨Z1355,Z5483,Z1355,Z1355⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6250,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3248 127),Z6878,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4782 u20 20),(R Z7531 u88 88),(R u15 Z519 15)⟩,⟨(R u90 Z1538 90),Z5818,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u44 Z2465 44),Z6478,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3462,Z7010,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z743 79),(R Z5001 u76 76),(R Z7665 u118 118),(R u79 Z743 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5980,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u56 56),(R Z6623 u118 118),(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R (R Z2673 u20 20) u36 36) u56 56)⟩,⟨Z3684,Z7118,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,(R Z4100 u76 76),(R Z7242 u82 82),Z139⟩,⟨Z1129,(R Z5220 u20 20),(R Z7841 u122 122),Z1129⟩,⟨Z2141,Z6155,Z2141,Z2141⟩,⟨(R u44 Z3083 44),(R Z6791 u118 118),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z373,Z4642,(R Z7401 u88 88),Z373⟩,⟨Z1393,(R Z5595 u56 56),Z1393,Z1393⟩,⟨Z2345,(R Z6290 u122 122),Z2345,Z2345⟩,⟨(R u63 Z3265 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4877,(R (R Z7555 u88 88) u118 118),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5835 u56 56),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6540,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3524,(R Z7035 u122 122),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z763 15),(R Z5040 u76 76),Z7694,(R u15 Z763 15)⟩,⟨(R u38 Z1925 38),Z6019,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2700,(R (R Z6651 u104 104) u122 122),Z2700,Z2700⟩,⟨Z3730,(R Z7136 u122 122),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,(R Z7169 u122 122),(R u65 Z23 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5069 u20 20),Z7745,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u38 Z1946 38),Z6064,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u127 Z2849 127),(R Z6703 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4226 u20 20),(R (R Z7274 u82 82) u104 104),(R u65 Z221 65)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),(R Z5287 u20 20),(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨(R Z2184 u108 108),(R Z6196 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3154 127),(R Z6827 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4714,(R Z7491 u88 88),(R u65 Z434 65)⟩,⟨Z1465,Z5694,Z1465,Z1465⟩,⟨Z2367,(R Z6390 u88 88),Z2367,Z2367⟩,⟨Z3324,(R Z6956 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z696,(R Z4908 u76 76),(R Z7614 u104 104),Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5859,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),Z6572,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3595,Z7070,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R (R Z7204 u82 82) u88 88),(R u1 Z40 1)⟩,⟨Z967,Z5146,(R Z7774 u118 118),Z967⟩,⟨Z2039,(R Z6095 u118 118),Z2039,Z2039⟩,⟨(R u113 Z2953 113),Z6723,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4360 u56 56),(R (R Z7318 u88 88) u118 118),(R u86 Z281 86)⟩,⟨(R u90 Z1317 90),(R Z5305 u20 20),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2245 44),(R Z6223 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6849 u104 104),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R Z484 u26 26),Z4757,(R Z7513 u88 88),(R Z484 u26 26)⟩,⟨Z1516,Z5737,Z1516,Z1516⟩,⟨(R Z2399 u102 102),(R Z6446 u122 122),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3417,Z6989,Z3417,Z3417⟩⟩,⟨⟨Z721,(R (R Z4935 u20 20) u76 76),(R Z7645 u104 104),Z721⟩,⟨(R u100 Z1797 100),Z5955,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2623 113),(R Z6602 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3639,(R Z7100 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4040 u56 56),(R Z7227 u82 82),(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),Z5188,(R (R Z7817 u118 118) u122 122),(R u86 Z1053 86)⟩,⟨Z2122,Z6132,Z2122,Z2122⟩,⟨(R u63 Z3036 63),(R (R Z6750 u82 82) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4536,(R Z7370 u104 104),(R u79 Z344 79)⟩,⟨Z1367,Z5493,Z1367,Z1367⟩,⟨Z2304,Z6262,Z2304,Z2304⟩,⟨(R u127 Z3252 127),(R (R Z6883 u118 118) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4827,(R (R Z7537 u88 88) u118 118),(R u79 Z555 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5823,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R Z2503 u108 108),(R Z6488 u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3488,(R Z7015 u122 122),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5009 u56 56) u76 76),(R Z7670 u104 104),(R u79 Z747 79)⟩,⟨Z1871,Z5992,Z1871,Z1871⟩,⟨Z2682,(R Z6628 u122 122),Z2682,Z2682⟩,⟨Z3690,Z7122,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4112 u56 56) u76 76),(R (R Z7247 u82 82) u122 122),(R (R Z164 u20 20) u36 36)⟩,⟨Z1135,(R Z5245 u20 20),(R (R Z7851 u118 118) u122 122),Z1135⟩,⟨Z2146,(R Z6164 u118 118),Z2146,Z2146⟩,⟨(R u44 Z3088 44),(R Z6798 u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z380,Z4660,Z7424,Z380⟩,⟨Z1404,(R Z5605 u56 56),Z1404,Z1404⟩,⟨(R u38 Z2350 38),Z6314,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3271 63),(R Z6907 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4882,(R (R Z7564 u88 88) u118 118),(R u79 Z647 79)⟩,⟨Z1627,(R Z5840 u56 56),Z1627,Z1627⟩,⟨(R u113 Z2531 113),(R Z6544 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3547,(R Z7042 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z767 15),(R Z5045 u76 76),Z7708,(R u15 Z767 15)⟩,⟨(R u38 Z1929 38),(R Z6026 u122 122),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2738 113),Z6662,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3739,(R Z7144 u122 122),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R Z7151 u122 122),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),(R Z5052 u76 76),(R (R Z7717 u104 104) u122 122),(R u79 Z792 79)⟩,⟨(R u38 Z1934 38),Z6032,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2750 u118 118),(R Z6670 u122 122),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u100 Z174 100),Z4140,(R Z7254 u82 82),(R u100 Z174 100)⟩,⟨Z1155,(R Z5256 u20 20),Z1155,Z1155⟩,⟨(R u44 Z2151 44),(R Z6172 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3119 u122 122),(R (R Z6805 u88 88) u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4678,Z7450,(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1422 90),(R Z5647 u56 56),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u38 Z2356 38),(R Z6354 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3294 127),(R (R Z6916 u82 82) u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4890,Z7588,(R u79 Z659 79)⟩,⟨Z1644,Z5846,Z1644,Z1644⟩,⟨(R u113 Z2536 113),Z6555,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3560,(R Z7050 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R Z7178 u82 82),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z5099 u56 56),(R (R Z7752 u104 104) u118 118),(R Z940 u20 20)⟩,⟨Z2001,Z6071,Z2001,Z2001⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z6711 u118 118) u122 122),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4246 u20 20),(R (R Z7282 u82 82) u122 122),(R u65 Z233 65)⟩,⟨(R u90 Z1264 90),(R Z5294 u20 20),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2189,(R Z6203 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3166 127),Z6833,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4734 u20 20) u76 76),(R (R Z7500 u88 88) u122 122),(R u65 Z447 65)⟩,⟨Z1491,(R Z5705 u56 56),Z1491,Z1491⟩,⟨Z2380,Z6410,Z2380,Z2380⟩,⟨Z3352,Z6968,Z3352,Z3352⟩⟩,⟨⟨Z708,(R Z4919 u76 76),(R Z7630 u118 118),Z708⟩,⟨(R Z1736 u36 36),Z5864,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2570 113),Z6580,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3614,(R Z7082 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R (R Z7209 u82 82) u88 88),(R u1 Z45 1)⟩,⟨Z1016,Z5172,(R Z7794 u118 118),Z1016⟩,⟨Z2105,Z6106,Z2105,Z2105⟩,⟨Z2966,(R Z6731 u82 82),Z2966,Z2966⟩⟩,⟨⟨Z300,(R Z4458 u56 56),(R Z7341 u118 118),Z300⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5310 u20 20) u56 56),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u44 Z2254 44),(R (R Z6231 u82 82) u122 122),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z6865 u104 104),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4772 u20 20),(R (R Z7521 u88 88) u122 122),(R u90 Z502 90)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5745,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6460,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3451,Z6998,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z730 15),(R Z4983 u76 76),(R Z7651 u122 122),(R u15 Z730 15)⟩,⟨Z1817,(R Z5963 u82 82),Z1817,Z1817⟩,⟨(R u113 Z2635 113),Z6614,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3649,Z7110,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4054 u20 20) u76 76),(R Z7235 u82 82),(R u65 Z117 65)⟩,⟨Z1075,(R Z5210 u20 20),(R (R Z7828 u104 104) u118 118),Z1075⟩,⟨Z2134,(R Z6142 u104 104),Z2134,Z2134⟩,⟨(R u127 Z3056 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z356,Z4546,(R Z7380 u104 104),Z356⟩,⟨Z1376,Z5505,Z1376,Z1376⟩,⟨Z2328,Z6272,Z2328,Z2328⟩,⟨(R u127 Z3257 127),Z6891,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4847,(R (R Z7544 u88 88) u118 118),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5828,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6518,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3496,(R (R Z7021 u104 104) u122 122),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z752 79),(R Z5032 u76 76),(R Z7677 u122 122),(R u79 Z752 79)⟩,⟨Z1912,(R Z6003 u104 104),Z1912,Z1912⟩,⟨Z2688,(R Z6639 u104 104),Z2688,Z2688⟩,⟨Z3699,Z7128,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R (R Z7156 u104 104) u118 118),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5056 u76 76),(R Z7728 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1938 38),Z6040,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2826 63),Z6691,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 Z183 100),Z4176,(R (R Z7258 u82 82) u104 104),(R u100 Z183 100)⟩,⟨(R Z1177 u88 88),(R Z5262 u20 20),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,(R Z6184 u82 82),Z2155,Z2155⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6816 u118 118),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z408 1),Z4686,(R Z7466 u118 118),(R u1 Z408 1)⟩,⟨(R u90 Z1431 90),Z5657,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2360,(R Z6370 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3298 127),(R Z6947 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z682,Z4896,(R Z7598 u104 104),Z682⟩,⟨Z1655,(R Z5850 u56 56),Z1655,Z1655⟩,⟨(R u113 Z2540 113),(R Z6563 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3581,Z7058,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R Z7194 u82 82),(R u65 Z32 65)⟩,⟨Z950,Z5131,(R Z7758 u122 122),Z950⟩,⟨(R Z2024 u104 104),Z6078,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6715,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z244,Z4322,(R (R Z7291 u82 82) u122 122),Z244⟩,⟨(R u90 Z1271 90),(R Z5298 u20 20),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2230,(R (R Z6208 u82 82) u104 104),Z2230,Z2230⟩,⟨Z3194,(R Z6838 u122 122),Z3194,Z3194⟩⟩,⟨⟨Z455,(R Z4743 u76 76),(R Z7504 u88 88),Z455⟩,⟨Z1496,Z5727,Z1496,Z1496⟩,⟨Z2387,Z6418,Z2387,Z2387⟩,⟨Z3392,Z6974,Z3392,Z3392⟩⟩,⟨⟨Z714,(R (R Z4925 u20 20) u76 76),(R Z7636 u104 104),Z714⟩,⟨Z1765,(R Z5870 u56 56),Z1765,Z1765⟩,⟨(R u49 Z2596 49),Z6590,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3618,(R Z7087 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R (R (R Z7214 u82 82) u88 88) u122 122),(R u65 Z66 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5177,(R Z7800 u104 104),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2110,(R Z6114 u88 88),Z2110,Z2110⟩,⟨(R Z2988 u26 26),Z6738,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),Z4482,Z7356,(R u79 Z328 79)⟩,⟨Z1341,(R Z5451 u56 56),Z1341,Z1341⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6244,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3237 63),Z6871,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4778 u20 20),(R Z7528 u88 88),(R Z507 u76 76)⟩,⟨(R u86 Z1535 86),(R Z5751 u56 56),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6468 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3456,Z7006,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z739 15),(R Z4991 u76 76),(R Z7660 u104 104),(R u15 Z739 15)⟩,⟨(R u100 Z1860 100),Z5970,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),Z6619,(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,⟨Z3675,Z7115,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4080 u76 76),(R Z7239 u82 82),(R u65 Z128 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5216 u20 20),(R (R (R Z7832 u104 104) u118 118) u122 122),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u44 Z2138 44),Z6147,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3063 127),(R Z6772 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z369,Z4634,(R Z7394 u122 122),Z369⟩,⟨Z1389,Z5587,Z1389,Z1389⟩,⟨Z2342,Z6283,Z2342,Z2342⟩,⟨(R u127 Z3261 127),Z6898,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z586,(R Z4856 u56 56),(R (R Z7549 u88 88) u104 104),Z586⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5832 u56 56),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R Z7032 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z760 15),(R Z5036 u76 76),(R (R Z7687 u118 118) u122 122),(R u15 Z760 15)⟩,⟨(R Z1920 u102 102),Z6014,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u100 Z2692 100),(R Z6644 u104 104),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3725,Z7133,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R Z7162 u122 122),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5066 u20 20),(R Z7740 u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1942 38),Z6054,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2841 127),(R Z6698 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4204 u20 20),(R (R Z7270 u82 82) u118 118),(R u1 Z200 1)⟩,⟨Z1190,(R Z5267 u20 20),Z1190,Z1190⟩,⟨Z2171,(R Z6192 u82 82),Z2171,Z2171⟩,⟨(R u127 Z3151 127),(R Z6822 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4698 u56 56),(R Z7486 u118 118),(R u1 Z421 1)⟩,⟨(R Z1445 u76 76),Z5683,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2364,(R Z6378 u88 88),Z2364,Z2364⟩,⟨Z3317,(R (R Z6952 u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z693,(R Z4902 u56 56),Z7609,Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5854 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6568 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3589,(R Z7066 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R (R Z7201 u82 82) u122 122),(R u1 Z37 1)⟩,⟨Z964,Z5141,(R Z7767 u122 122),Z964⟩,⟨Z2029,Z6091,Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z6720,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4350,(R Z7310 u88 88),(R u38 Z262 38)⟩,⟨Z1280,(R Z5302 u20 20),Z1280,Z1280⟩,⟨(R Z2240 u108 108),(R Z6218 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3198,Z6844,Z3198,Z3198⟩⟩,⟨⟨Z481,(R Z4749 u76 76),(R Z7509 u88 88),Z481⟩,⟨Z1503,Z5732,Z1503,Z1503⟩,⟨(R Z2396 u102 102),Z6434,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3399,Z6979,Z3399,Z3399⟩⟩,⟨⟨Z718,(R (R Z4931 u20 20) u76 76),(R Z7642 u122 122),Z718⟩,⟨(R Z1788 u36 36),(R Z5899 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),(R Z6598 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3633,(R (R Z7093 u88 88) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z4024,(R Z7223 u82 82),Z88⟩,⟨Z1049,Z5185,(R Z7813 u118 118),Z1049⟩,⟨Z2116,Z6124,Z2116,Z2116⟩,⟨Z3018,Z6745,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),Z4528,Z7362,(R u79 Z340 79)⟩,⟨Z1356,(R Z5485 u56 56),Z1356,Z1356⟩,⟨Z2295,Z6254,Z2295,Z2295⟩,⟨(R u127 Z3249 127),(R Z6880 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4783 u20 20),(R (R Z7532 u88 88) u104 104),(R u15 Z531 15)⟩,⟨(R u90 Z1539 90),Z5819,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2478,Z6482,Z2478,Z2478⟩,⟨Z3463,Z7012,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z744 79),(R Z5004 u76 76),(R Z7666 u122 122),(R u79 Z744 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5982,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2678,(R Z6624 u118 118),Z2678,Z2678⟩,⟨Z3686,Z7119,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,(R Z4106 u76 76),(R Z7244 u82 82),Z141⟩,⟨Z1130,(R Z5221 u20 20),(R (R Z7842 u118 118) u122 122),Z1130⟩,⟨Z2143,Z6158,Z2143,Z2143⟩,⟨(R u44 Z3085 44),(R Z6793 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z374,Z4646,(R Z7403 u88 88),Z374⟩,⟨Z1394,Z5600,Z1394,Z1394⟩,⟨Z2347,(R Z6292 u122 122),Z2347,Z2347⟩,⟨(R u63 Z3267 63),(R Z6904 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4878,(R (R Z7556 u88 88) u122 122),(R u15 Z634 15)⟩,⟨Z1606,(R Z5836 u56 56),Z1606,Z1606⟩,⟨(R u113 Z2528 113),(R Z6541 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3536,(R (R Z7036 u118 118) u122 122),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z764 15),(R Z5041 u76 76),(R Z7695 u118 118),(R u15 Z764 15)⟩,⟨(R u38 Z1926 38),(R Z6022 u118 118),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2706 49),(R (R Z6652 u104 104) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3732,Z7137,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R Z7170 u118 118),(R u65 Z24 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5070 u20 20) u56 56),(R Z7746 u118 118),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1977,Z6066,Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R Z6704 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4230 u20 20),(R (R Z7275 u82 82) u104 104),(R u65 Z225 65)⟩,⟨Z1235,(R Z5288 u20 20),Z1235,Z1235⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6198 u82 82),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3162 127),(R Z6828 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4716,(R Z7492 u88 88),(R u65 Z437 65)⟩,⟨Z1470,(R Z5695 u56 56),Z1470,Z1470⟩,⟨(R u38 Z2368 38),(R (R Z6394 u88 88) u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3325,(R (R Z6957 u88 88) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z697,(R Z4909 u76 76),(R Z7615 u104 104),Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5860 u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6574 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3596,Z7071,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R (R Z7205 u82 82) u88 88),(R u1 Z41 1)⟩,⟨Z969,Z5167,(R Z7778 u104 104),Z969⟩,⟨(R u38 Z2045 38),(R Z6096 u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2955 113),(R Z6724 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4362,(R (R Z7319 u88 88) u122 122),(R u86 Z285 86)⟩,⟨(R u90 Z1320 90),(R Z5306 u20 20),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2246 44),(R (R Z6226 u82 82) u118 118),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z6856 u104 104),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4765 u56 56),(R (R Z7515 u88 88) u104 104),(R Z485 u26 26)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5738,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2400 u102 102),(R Z6448 u122 122),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3418,Z6993,Z3418,Z3418⟩⟩,⟨⟨Z722,(R (R Z4936 u20 20) u76 76),Z7646,Z722⟩,⟨(R u100 Z1798 100),Z5956,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2624 113),(R Z6603 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3641,(R Z7106 u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4042,(R Z7228 u82 82),(R u1 Z101 1)⟩,⟨(R u86 Z1057 86),Z5189,(R Z7819 u104 104),(R u86 Z1057 86)⟩,⟨Z2125,Z6136,Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R Z6752 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4540,Z7374,(R u79 Z346 79)⟩,⟨Z1369,(R Z5496 u56 56),Z1369,Z1369⟩,⟨Z2318,Z6264,Z2318,Z2318⟩,⟨(R u127 Z3253 127),(R Z6884 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4835 u56 56),(R (R Z7538 u88 88) u122 122),(R u79 Z556 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5824,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R Z2504 u104 104),(R Z6490 u122 122),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3489,(R Z7016 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z748 79),(R Z5010 u76 76),(R (R Z7671 u104 104) u118 118),(R u79 Z748 79)⟩,⟨(R u38 Z1873 38),Z5994,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2683 100),(R Z6630 u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3691,Z7124,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4114 u76 76),(R Z7248 u82 82),(R (R Z165 u20 20) u36 36)⟩,⟨Z1136,(R Z5247 u20 20),(R (R Z7852 u118 118) u122 122),Z1136⟩,⟨(R u44 Z2147 44),(R Z6166 u122 122),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3091 44),(R (R Z6799 u88 88) u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z390,(R Z4662 u56 56),Z7426,Z390⟩,⟨Z1413,(R Z5629 u56 56),Z1413,Z1413⟩,⟨Z2351,Z6318,Z2351,Z2351⟩,⟨(R u63 Z3274 63),(R Z6909 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4883,(R (R Z7565 u88 88) u122 122),(R u79 Z648 79)⟩,⟨Z1628,Z5841,Z1628,Z1628⟩,⟨(R u113 Z2532 113),Z6546,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3553,(R Z7043 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z768 15),(R Z5046 u76 76),Z7709,(R u15 Z768 15)⟩,⟨(R u38 Z1930 38),(R Z6027 u122 122),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2739 113),Z6663,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3756,(R Z7145 u104 104),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R Z7152 u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z793 79),(R Z5053 u76 76),Z7720,(R u79 Z793 79)⟩,⟨(R u38 Z1935 38),(R Z6034 u82 82),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u38 Z2761 38),(R Z6671 u122 122),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u100 Z177 100),Z4146,(R (R Z7255 u82 82) u118 118),(R u100 Z177 100)⟩,⟨Z1167,(R Z5257 u20 20),Z1167,Z1167⟩,⟨(R u44 Z2152 44),(R Z6174 u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6808,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4680,(R Z7451 u118 118),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1424 90),(R Z5650 u56 56),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u38 Z2357 38),(R Z6358 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3295 127),(R Z6925 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4891 u56 56),(R Z7590 u104 104),(R u79 Z660 79)⟩,⟨Z1645,(R Z5847 u56 56),Z1645,Z1645⟩,⟨(R u113 Z2537 113),Z6558,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3572,(R (R Z7051 u82 82) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R (R Z7181 u82 82) u104 104),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),Z5116,(R (R Z7753 u104 104) u122 122),(R Z941 u20 20)⟩,⟨Z2002,(R Z6074 u104 104),Z2002,Z2002⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R Z6712 u118 118) u122 122),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4248 u20 20),(R (R Z7288 u82 82) u118 118),(R u65 Z237 65)⟩,⟨(R u90 Z1265 90),(R (R Z5295 u20 20) u56 56),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2191 44),(R Z6204 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3177,Z6835,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),(R Z4736 u76 76),(R Z7501 u88 88),(R u65 Z449 65)⟩,⟨Z1493,(R Z5706 u56 56),Z1493,Z1493⟩,⟨Z2381,Z6412,Z2381,Z2381⟩,⟨Z3355,(R Z6970 u122 122),Z3355,Z3355⟩⟩,⟨⟨Z711,(R Z4920 u76 76),(R Z7631 u122 122),Z711⟩,⟨(R u100 Z1752 100),Z5865,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2593 u82 82) u118 118) u122 122),Z6586,(R (R (R Z2593 u82 82) u118 118) u122 122),(R (R (R Z2593 u82 82) u118 118) u122 122)⟩,⟨Z3615,(R Z7083 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R (R Z7211 u82 82) u88 88),(R u65 Z62 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5173,(R (R Z7796 u118 118) u122 122),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2107,Z6108,Z2107,Z2107⟩,⟨Z2977,(R Z6734 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),Z4464,(R Z7346 u104 104),(R u15 Z308 15)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R Z5311 u20 20) u56 56),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R u44 Z2255 44),(R (R Z6232 u82 82) u122 122),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3232 63),(R Z6866 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z503,(R Z4773 u20 20),(R Z7523 u88 88),Z503⟩,⟨(R u90 Z1532 90),(R Z5747 u56 56),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6462,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3452,(R Z6999 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z732 15),(R Z4984 u76 76),Z7652,(R u15 Z732 15)⟩,⟨(R u100 Z1847 100),(R Z5964 u82 82),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2636 113),Z6615,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3651,(R Z7111 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4056 u20 20) u76 76),(R (R Z7236 u82 82) u118 118),(R u65 Z118 65)⟩,⟨(R u86 Z1110 86),(R Z5211 u20 20),(R (R Z7829 u104 104) u122 122),(R u86 Z1110 86)⟩,⟨Z2135,(R Z6143 u104 104),Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z6761 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z359,Z4548,(R (R Z7381 u104 104) u118 118),Z359⟩,⟨Z1381,(R Z5506 u56 56),Z1381,Z1381⟩,⟨Z2329,Z6278,Z2329,Z2329⟩,⟨(R u127 Z3258 127),Z6893,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4851,(R (R Z7545 u88 88) u122 122),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5829 u56 56),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6523,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3498,Z7024,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5033 u56 56) u76 76),(R Z7683 u118 118),(R u79 Z754 79)⟩,⟨Z1917,Z6006,Z1917,Z1917⟩,⟨(R u100 Z2689 100),(R Z6640 u104 104),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3703,Z7129,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R (R Z7157 u104 104) u122 122),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5058 u20 20),(R Z7730 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1939 38),Z6042,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2834 127),(R Z6694 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4178 u56 56),(R (R Z7263 u82 82) u118 118),(R u100 Z186 100)⟩,⟨(R Z1179 u88 88),(R Z5264 u20 20),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2156,(R Z6186 u82 82),Z2156,Z2156⟩,⟨(R u63 Z3127 63),(R Z6817 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4688,(R Z7467 u122 122),(R u1 Z411 1)⟩,⟨(R u90 Z1433 90),Z5659,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2361,(R Z6371 u88 88),Z2361,Z2361⟩,⟨(R u127 Z3299 127),(R Z6949 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z688,(R Z4898 u56 56),Z7599,Z688⟩,⟨(R Z1656 u88 88),(R Z5851 u56 56),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2541,(R Z6564 u118 118),Z2541,Z2541⟩,⟨Z3582,Z7060,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R (R Z7195 u82 82) u104 104),(R u65 Z34 65)⟩,⟨Z951,Z5134,(R Z7764 u118 118),Z951⟩,⟨(R Z2025 u104 104),Z6086,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,(R Z6717 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z247,Z4326,(R (R (R Z7292 u82 82) u118 118) u122 122),Z247⟩,⟨Z1273,(R Z5299 u20 20),Z1273,Z1273⟩,⟨(R Z2236 u108 108),(R Z6210 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3195,Z6840,Z3195,Z3195⟩⟩,⟨⟨Z459,(R Z4745 u76 76),(R (R Z7505 u88 88) u104 104),Z459⟩,⟨Z1497,Z5728,Z1497,Z1497⟩,⟨Z2390,(R Z6422 u104 104),Z2390,Z2390⟩,⟨Z3393,(R Z6975 u104 104),Z3393,Z3393⟩⟩,⟨⟨Z715,(R (R Z4926 u20 20) u76 76),Z7639,Z715⟩,⟨Z1782,Z5871,Z1782,Z1782⟩,⟨(R u49 Z2597 49),Z6591,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3619,(R (R Z7088 u88 88) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3974 u76 76),(R Z7217 u82 82),(R u65 Z68 65)⟩,⟨Z1023,Z5179,(R (R Z7801 u104 104) u118 118),Z1023⟩,⟨Z2112,Z6118,Z2112,Z2112⟩,⟨(R Z2989 u26 26),(R Z6741 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4498,Z7359,(R u79 Z331 79)⟩,⟨Z1343,Z5457,Z1343,Z1343⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6246,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3238 63),(R Z6872 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z512,(R Z4780 u20 20),(R (R Z7529 u88 88) u118 118),Z512⟩,⟨Z1536,Z5752,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6470,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3458,(R Z7007 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4999 u56 56) u76 76),Z7663,(R u15 Z741 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5974 u88 88),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6620,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3680,(R Z7116 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4096 u76 76),(R Z7240 u82 82),(R u65 Z129 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5218 u20 20),(R Z7839 u122 122),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u44 Z2139 44),Z6148,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3068,Z6781,Z3068,Z3068⟩⟩,⟨⟨Z370,Z4636,(R Z7395 u118 118),Z370⟩,⟨Z1390,Z5591,Z1390,Z1390⟩,⟨Z2343,(R Z6286 u118 118),Z2343,Z2343⟩,⟨(R u127 Z3263 127),(R Z6899 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z618,Z4857,(R (R (R Z7550 u88 88) u104 104) u118 118),Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5833,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6538,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3519,(R Z7033 u122 122),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z761 15),(R Z5038 u76 76),(R Z7690 u104 104),(R u15 Z761 15)⟩,⟨(R Z1922 u102 102),Z6015,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u100 Z2693 100),(R (R Z6647 u104 104) u118 118),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3726,Z7134,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,Z7167,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5067 u20 20),(R Z7741 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1943 38),Z6062,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2846 127),(R Z6699 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4210 u20 20),(R (R Z7271 u82 82) u122 122),(R u1 Z201 1)⟩,⟨(R (R (R Z1204 u20 20) u22 22) u56 56),(R Z5285 u20 20),(R (R (R Z1204 u20 20) u22 22) u56 56),(R (R (R Z1204 u20 20) u22 22) u56 56)⟩,⟨Z2180,(R Z6194 u82 82),Z2180,Z2180⟩,⟨(R u127 Z3152 127),Z6823,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4710 u56 56),(R (R Z7488 u118 118) u122 122),(R u1 Z424 1)⟩,⟨Z1452,(R Z5690 u56 56),Z1452,Z1452⟩,⟨(R u38 Z2365 38),(R Z6386 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3318,(R Z6953 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z694,Z4903,(R Z7611 u122 122),Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5857 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),Z6570,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3591,(R Z7067 u122 122),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R (R Z7202 u82 82) u88 88),(R u1 Z38 1)⟩,⟨Z965,Z5144,(R (R Z7768 u118 118) u122 122),Z965⟩,⟨(R u38 Z2032 38),Z6092,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2932 49),Z6721,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z275,Z4354,(R Z7311 u88 88),Z275⟩,⟨Z1287,(R Z5303 u20 20),Z1287,Z1287⟩,⟨Z2241,(R Z6219 u82 82),Z2241,Z2241⟩,⟨Z3200,(R Z6846 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R Z482 u26 26),(R Z4751 u20 20),(R (R Z7510 u88 88) u118 118),(R Z482 u26 26)⟩,⟨Z1504,(R Z5735 u56 56),Z1504,Z1504⟩,⟨Z2397,Z6438,Z2397,Z2397⟩,⟨Z3412,(R Z6980 u118 118),Z3412,Z3412⟩⟩,⟨⟨Z719,(R (R Z4933 u20 20) u76 76),Z7643,Z719⟩,⟨(R Z1789 u36 36),Z5915,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2621 113),(R Z6599 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3635,(R (R Z7094 u88 88) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R (R Z7225 u82 82) u118 118),(R u1 Z90 1)⟩,⟨(R u86 Z1051 86),Z5186,(R Z7815 u118 118),(R u86 Z1051 86)⟩,⟨Z2119,Z6130,Z2119,Z2119⟩,⟨(R u63 Z3024 63),(R Z6746 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4532,(R Z7363 u104 104),(R u79 Z341 79)⟩,⟨Z1364,Z5486,Z1364,Z1364⟩,⟨Z2300,Z6256,Z2300,Z2300⟩,⟨(R u127 Z3250 127),(R Z6881 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4810 u56 56),(R Z7535 u88 88),(R u79 Z550 79)⟩,⟨(R u86 Z1540 86),(R Z5820 u56 56),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6483,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3464,Z7013,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z745 79),(R Z5005 u76 76),(R Z7667 u104 104),(R u79 Z745 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5984,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u100 Z2679 100),(R Z6626 u122 122),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3688,Z7120,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4108 u76 76),(R Z7245 u82 82),(R Z162 u20 20)⟩,⟨Z1132,(R Z5236 u20 20),(R Z7849 u118 118),Z1132⟩,⟨Z2144,Z6159,Z2144,Z2144⟩,⟨Z3086,(R Z6794 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z375,Z4652,(R (R Z7404 u88 88) u104 104),Z375⟩,⟨Z1400,Z5601,Z1400,Z1400⟩,⟨Z2348,Z6298,Z2348,Z2348⟩,⟨(R u63 Z3268 63),(R Z6905 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4880 u56 56),(R (R Z7562 u88 88) u118 118),(R u79 Z645 79)⟩,⟨Z1617,Z5837,Z1617,Z1617⟩,⟨(R u113 Z2529 113),(R Z6542 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3542,(R (R Z7039 u82 82) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z765 15),(R Z5043 u76 76),(R Z7696 u122 122),(R u15 Z765 15)⟩,⟨(R u38 Z1927 38),(R Z6023 u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2707 49),Z6658,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3733,(R Z7138 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R Z7171 u122 122),(R u65 Z25 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5071 u20 20),(R Z7747 u122 122),(R (R Z887 u20 20) u22 22)⟩,⟨Z1978,Z6067,Z1978,Z1978⟩,⟨(R u127 Z2852 127),(R Z6706 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4232 u20 20),(R (R (R Z7276 u82 82) u104 104) u118 118),(R u65 Z226 65)⟩,⟨(R Z1259 u26 26),(R (R Z5289 u20 20) u56 56),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6199 u82 82),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3163 127),Z6829,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4722 u56 56),(R (R Z7494 u88 88) u104 104),(R u65 Z440 65)⟩,⟨Z1471,(R Z5699 u56 56),Z1471,Z1471⟩,⟨Z2375,(R (R Z6395 u88 88) u118 118),Z2375,Z2375⟩,⟨Z3326,(R (R Z6958 u88 88) u122 122),Z3326,Z3326⟩⟩,⟨⟨Z702,(R Z4910 u76 76),(R (R Z7617 u104 104) u122 122),Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5861 u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6575 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3602,Z7074,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R (R Z7206 u82 82) u88 88),(R u1 Z42 1)⟩,⟨Z1004,Z5168,(R Z7779 u104 104),Z1004⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z6099 u122 122),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u113 Z2956 113),Z6728,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4366,(R Z7331 u122 122),(R u86 Z287 86)⟩,⟨(R u90 Z1326 90),(R (R Z5307 u20 20) u56 56),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2248 44),(R (R Z6227 u82 82) u118 118),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3226 u122 122),Z6860,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u90 Z491 90),Z4766,(R Z7518 u88 88),(R u90 Z491 90)⟩,⟨(R u90 Z1527 90),(R Z5740 u56 56),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2401,Z6454,Z2401,Z2401⟩,⟨Z3420,(R Z6994 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z723,(R Z4955 u76 76),Z7648,Z723⟩,⟨(R u100 Z1799 100),Z5958,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2632 113),(R Z6604 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3642,Z7107,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R Z7229 u82 82),(R u1 Z104 1)⟩,⟨(R u86 Z1058 86),(R Z5190 u56 56),(R Z7820 u104 104),(R u86 Z1058 86)⟩,⟨Z2130,Z6138,Z2130,Z2130⟩,⟨(R u127 Z3045 127),(R Z6753 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,(R Z4542 u56 56),(R Z7375 u118 118),Z349⟩,⟨Z1370,Z5497,Z1370,Z1370⟩,⟨Z2319,(R Z6266 u104 104),Z2319,Z2319⟩,⟨(R u127 Z3254 127),(R Z6887 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4836,(R (R Z7539 u88 88) u104 104),(R u79 Z557 79)⟩,⟨(R u90 Z1545 90),(R Z5825 u56 56),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6492 u122 122),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3491,(R Z7018 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z749 79),(R Z5011 u76 76),(R (R Z7672 u104 104) u122 122),(R u79 Z749 79)⟩,⟨(R u38 Z1874 38),Z5996,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2684,(R Z6631 u104 104),Z2684,Z2684⟩,⟨Z3694,Z7125,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4116 u76 76),(R Z7249 u82 82),(R (R Z166 u20 20) u36 36)⟩,⟨Z1141,(R Z5251 u20 20),Z1141,Z1141⟩,⟨(R u44 Z2148 44),(R Z6167 u122 122),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3106,(R Z6802 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R Z400 u88 88),Z4668,(R Z7432 u118 118),(R Z400 u88 88)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5630,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2352,Z6334,Z2352,Z2352⟩,⟨(R u127 Z3291 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4885,(R (R (R Z7566 u88 88) u118 118) u122 122),(R u79 Z656 79)⟩,⟨Z1629,Z5842,Z1629,Z1629⟩,⟨(R u113 Z2533 113),Z6547,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3555,(R Z7045 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z786 79),(R Z5047 u76 76),(R Z7714 u104 104),(R u79 Z786 79)⟩,⟨(R u38 Z1931 38),(R Z6028 u122 122),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2743 113),(R Z6666 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3758,Z7148,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33525 ok33525)
