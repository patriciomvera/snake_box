import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s25601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 774711497971826728) (lf 10805813393) (lf 10805813393)) (node (lf 1564859) (lf 860285395295158292) (lf 1564859) (lf 1564859)) (node (lf 16577880243) (lf 765693304540315668) (lf 16577880243) (lf 16577880243))) (node (node (lf 9597722763) (lf 1597486) (lf 9597722763) (lf 9597722763)) (node (lf 7046766601) (lf 837764093791649836) (lf 7046766601) (lf 7046766601)) (node (lf 12470512451469747699730) (lf 1004403883382341674) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2072701) (lf 91264028999718) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 1008885487811018768) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 981883680853688372) (lf 102816619585683) (lf 102816619585683)) (node (lf 123160135155868) (lf 120959097602116) (lf 123160135155868) (lf 123160135155868)) (node (lf 3326217) (lf 111057654333508) (lf 3326217) (lf 3326217))) (node (node (lf 10537361547) (lf 981868287690899480) (lf 10537361547) (lf 10537361547)) (node (lf 1515577) (lf 9298276025712291807322) (lf 1515577) (lf 1515577)) (node (lf 16577781927) (lf 4563894280) (lf 16577781927) (lf 16577781927)) (lf 3162443))) (node (node (node (lf 1204363) (lf 981891930814890000) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 7896017203845363302440) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834057990151) (lf 122605479460884) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135043461982863588) (lf 81368424349716) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 42334217805837) (lf 119859854393420) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167038635) (lf 8855446056262632734764) (lf 129205167038635) (lf 129205167038635)) (node (lf 16577650899) (lf 105015306321970) (lf 16577650899) (lf 16577650899)) (node (lf 974959) (lf 990885382684377130) (lf 974959) (lf 974959))) (node (node (lf 10182836931263069331460) (lf 131951059927056) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64324987412517) (lf 8855446061760190873654) (lf 64324987412517) (lf 64324987412517)) (node (lf 12987084341976450695200) (lf 111063493050442) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3359007)) (node (node (lf 51131384569869) (lf 8264898035527627112476) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120639529) (lf 105015306240008) (lf 8120639529) (lf 8120639529)) (node (lf 1958123) (lf 666609714691473420) (lf 1958123) (lf 1958123)) (lf 3424599))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (node (lf 30239724199943) (lf 113260972589096) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982089117834) (lf 122606552924196) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781975) (lf 6789203550022498926628) (lf 16577781975) (lf 16577781975))) (node (node (lf 774704907479523466) (lf 1080987068958376032) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 95119232770189) (lf 1116992771199516718) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033349713947) (lf 122607895019576) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445859000902036996286) (lf 97863514685490) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838675991) (lf 6641584554839210524696) (lf 5838675991) (lf 5838675991)) (node (lf 99517816152213) (lf 14630469708) (lf 99517816152213) (lf 99517816152213)) (node (lf 1990885) (lf 76969840574472) (lf 1990885) (lf 1990885)) (lf 3244331)) (node (node (lf 990879889489035404) (lf 10469359644) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1116994424494424216) (lf 14966128648) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 131957100675244) (lf 765688906493804556) (lf 131957100675244) (lf 131957100675244)) (lf 3514795))) (node (node (node (lf 91269532598407) (lf 819749701120606252) (lf 91269532598407) (lf 91269532598407)) (node (lf 22542605918217) (lf 837764092583591980) (lf 22542605918217) (lf 22542605918217)) (node (lf 1843407) (lf 105014501015590) (lf 1843407) (lf 1843407)) (node (lf 2056315) (lf 990882084149559332) (lf 2056315) (lf 2056315))) (node (node (lf 9346855575561) (lf 756683905322778640) (lf 9346855575561) (lf 9346855575561)) (node (lf 368657) (lf 1135026961187029038) (lf 368657) (lf 368657)) (node (lf 68725987057755) (lf 12818366524) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018081) (lf 8117477220718175928376) (lf 17249018081) (lf 17249018081))) (node (node (lf 31337759285257) (lf 10200924184) (lf 31337759285257) (lf 31337759285257)) (node (lf 11437233557518980268054) (lf 131955757547606) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 7047258149) (lf 990882084149297160) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 1826967) (lf 8855274910680699322396) (lf 1826967) (lf 1826967)) (node (lf 9224227823600260169882) (lf 122604942295052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1974385) (lf 990868890009960460) (lf 1974385) (lf 1974385)) (lf 3195253)))) (node (node (node (node (lf 155655) (lf 878285499884830736) (lf 155655) (lf 155655)) (node (lf 303139) (lf 837761893560336424) (lf 303139) (lf 303139)) (node (lf 1441222253529727008) (lf 122605479100436) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 9224480056519836713138) (lf 9002776801278559600660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 131954482479150) (lf 11476787339) (lf 11476787339)) (node (lf 101166412513444) (lf 8855274919476792344620) (lf 101166412513444) (lf 101166412513444)) (node (lf 133605361344659) (lf 122606955561002) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329235005) (lf 91266444918822) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161207443) (lf 6862999522521609830416) (lf 14161207443) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 131953475846196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138553499295900) (lf 134153237332036) (lf 138553499295900) (lf 138553499295900)) (node (lf 3244301) (lf 990902974870536262) (lf 3244301) (lf 3244301))) (node (node (lf 14698111123) (lf 119856968712216) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136309) (lf 12818571332) (lf 66524279136309) (lf 66524279136309)) (node (lf 66528037642341) (lf 134148203708424) (lf 66528037642341) (lf 66528037642341)) (lf 3391821))) (node (node (node (lf 1597587) (lf 878294296514854936) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 100066832859176) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504384708614) (lf 1004393987374891044) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135041812513980596) (lf 990873288056537108) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 81000834017453136196747268) (lf 963883583041880142) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8633913990596238000266) (lf 98961147199534) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 2040023) (lf 105015306403890) (lf 2040023) (lf 2040023)) (node (lf 2105583) (lf 93465468239914) (lf 2105583) (lf 2105583))) (node (node (lf 86321931657349) (lf 9298140877041540218896) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325524332597) (lf 1135009369000869946) (lf 64325524332597) (lf 64325524332597)) (node (lf 2105569) (lf 1004423677276291154) (lf 2105569) (lf 2105569)) (lf 3522847)) (node (node (lf 86322065875085) (lf 774704900902060060) (lf 86322065875085) (lf 86322065875085)) (node (lf 136901614297269) (lf 12818284552) (lf 136901614297269) (lf 136901614297269)) (node (lf 16040943819) (lf 6272631652368769122316) (lf 16040943819) (lf 16040943819)) (lf 3391835))) (node (node (node (lf 90169886736517) (lf 92369915854888) (lf 90169886736517) (lf 90169886736517)) (node (lf 100616656707719) (lf 131952670539816) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132458688581) (lf 1004418176631062564) (lf 51132458688581) (lf 51132458688581)) (node (lf 2039929) (lf 828752495416639524) (lf 2039929) (lf 2039929))) (node (node (lf 1140973579) (lf 83572547584016) (lf 1140973579) (lf 1140973579)) (node (lf 95119165653132) (lf 1080966172666970158) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510733439179) (lf 122607895101496) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067553) (lf 1098976173398474802) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268893319) (lf 8264898033328603856920) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025317) (lf 16912449612) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990887) (lf 738671705165299720) (lf 1990887) (lf 1990887)) (lf 3309875)) (node (node (lf 10551960966120767406094) (lf 6715425576528734748700) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 67624059232299) (lf 1004384090159480844) (lf 67624059232299) (lf 67624059232299)) (node (lf 7584211051) (lf 765688909446594572) (lf 7584211051) (lf 7584211051)) (lf 3309923))) (node (node (node (lf 9740061028098481635332) (lf 13087637548) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7046766631) (lf 1080958476085477420) (lf 7046766631) (lf 7046766631)) (node (lf 15101190289) (lf 105014501097510) (lf 15101190289) (lf 15101190289)) (node (lf 8255266875) (lf 8117477209723059650596) (lf 8255266875) (lf 8255266875))) (node (node (lf 9731956877) (lf 8264898028930557345808) (lf 9731956877) (lf 9731956877)) (node (lf 925737) (lf 1117024657037197358) (lf 925737) (lf 925737)) (node (lf 68725718605853) (lf 122609640030268) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195139) (lf 6979878972) (lf 3195139) (lf 3195139))) (node (node (lf 10268893333) (lf 6715425574329711493144) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957927) (lf 136354072559706) (lf 101717107957927) (lf 101717107957927)) (node (lf 2007269) (lf 91263491948552) (lf 2007269) (lf 2007269)) (lf 3506497)) (node (node (lf 1318945) (lf 1080949679992700956) (lf 1318945) (lf 1318945)) (node (lf 8389107771) (lf 1004418175020449804) (lf 8389107771) (lf 8389107771)) (node (lf 2105585) (lf 76972793823244) (lf 2105585) (lf 2105585)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 878294295977984016) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 1008898681950552104) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 122605479182356) (lf 680003) (lf 680003)) (node (lf 112434676557187077582389300) (lf 9002812830075578630164) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13624500363) (lf 13087719478) (lf 13624500363) (lf 13624500363)) (node (lf 12349415588) (lf 1008900880974053420) (lf 12349415588) (lf 12349415588)) (node (lf 1089990970752647314) (lf 990896932791222314) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599005) (lf 9002812842170206535722) (lf 16980599005) (lf 16980599005))) (node (node (lf 7748434236364146507923) (lf 8043591143241168617488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286643) (lf 9150666023434607001652) (lf 33538930286643) (lf 33538930286643)) (node (lf 778327) (lf 122610311200838) (lf 778327) (lf 778327)) (lf 3277077)) (node (node (lf 1286173) (lf 9150566928849641881624) (lf 1286173) (lf 1286173)) (node (lf 31339772715033) (lf 122604941836296) (lf 31339772715033) (lf 31339772715033)) (node (lf 13282196222757368004648) (lf 990902974870536200) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490127))) (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 102265856147496) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 1004400584444756004) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 6789149506826970382372) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293049483) (lf 15033172003) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094009387) (lf 1008905279020367918) (lf 4094009387) (lf 4094009387)) (node (lf 1843353) (lf 945860937054306354) (lf 1843353) (lf 1843353)) (node (lf 2056431) (lf 9002920928561263624234) (lf 2056431) (lf 2056431))) (node (node (lf 6641530511650192507012) (lf 6198808653873847435288) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538661720085) (lf 138550948364346) (lf 33538661720085) (lf 33538661720085)) (node (lf 876647) (lf 120959097700444) (lf 876647) (lf 876647)) (lf 3309861)) (node (node (lf 121506840682645) (lf 94568469331996) (lf 121506840682645) (lf 121506840682645)) (node (lf 101716973658265) (lf 12818366472) (lf 101716973658265) (lf 101716973658265)) (node (lf 16175161517) (lf 738667309400621068) (lf 16175161517) (lf 16175161517)) (lf 3539291))) (node (node (node (lf 2617319431) (lf 13087604776) (lf 2617319431) (lf 2617319431)) (node (lf 819747502366670982) (lf 8855446054063609479208) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1495245658989821964) (lf 122606553202724) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 13872528070710259515448) (lf 90164517371940) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5301723147) (lf 6346382602065745772560) (lf 5301723147) (lf 5301723147)) (node (lf 385069) (lf 14362001454) (lf 385069) (lf 385069)) (node (lf 138003407855819) (lf 1004418177973239864) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056889) (lf 101159633649720) (lf 1056889) (lf 1056889))) (node (node (lf 12282159239) (lf 774702701878804504) (lf 12282159239) (lf 12282159239)) (node (lf 1098979476296319140) (lf 1135043453861691468) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1925315) (lf 1098959680723648520) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 1564833) (lf 7896017197248293535772) (lf 1564833) (lf 1564833)) (node (lf 11585104750433446215706) (lf 860280996711710732) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7449960527) (lf 9002812825677532119052) (lf 7449960527) (lf 7449960527)) (lf 3309929))) (node (node (node (lf 1812045835) (lf 1080958479508570156) (lf 1812045835) (lf 1812045835)) (node (lf 3825541157) (lf 7600869300864496861228) (lf 3825541157) (lf 3825541157)) (node (lf 1974417) (lf 990896932522786854) (lf 1974417) (lf 1974417)) (node (lf 16980599003) (lf 6567806593440074252326) (lf 16980599003) (lf 16980599003))) (node (node (lf 1543675923) (lf 6862963493724590800912) (lf 1543675923) (lf 1543675923)) (node (lf 63225878437907) (lf 8855256909476329340980) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725718491165) (lf 134153237332028) (lf 68725718491165) (lf 68725718491165)) (node (lf 3318163) (lf 6979895356) (lf 3318163) (lf 3318163))) (node (node (lf 12416458905) (lf 8855247886883911794712) (lf 12416458905) (lf 12416458905)) (node (lf 100617327796375) (lf 138553498501216) (lf 100617327796375) (lf 100617327796375)) (node (lf 7449944167) (lf 909820588183601160) (lf 7449944167) (lf 7449944167)) (lf 3195205)) (node (node (lf 6509830173) (lf 117658213859356) (lf 6509830173) (lf 6509830173)) (node (lf 4094074925) (lf 122604942589964) (lf 4094074925) (lf 4094074925)) (node (lf 8255332435) (lf 9003001976861882023948) (lf 8255332435) (lf 8255332435)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 878301992559493136) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 6715425583125804515368) (lf 1351717) (lf 1351717)) (node (lf 11953940561512599404548) (lf 1004418175557320724) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 139104933028083) (lf 7453313349478921994260) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 42334217674763) (lf 1080971125435793466) (lf 42334217674763) (lf 42334217674763)) (node (lf 90068884532267570048622626) (lf 8043708252224643252268) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 47834326425623) (lf 1098983323848310826) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549853) (lf 8117396148228301717546) (lf 16980549853) (lf 16980549853))) (node (node (lf 83417800140907063963435012) (lf 102264245534736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661834789) (lf 123157516910646) (lf 33538661834789) (lf 33538661834789)) (node (lf 1827031) (lf 134155384815686) (lf 1827031) (lf 1827031)) (lf 3424537)) (node (node (lf 51129505521677) (lf 6641584557038233780252) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639541) (lf 122606552645640) (lf 8120639541) (lf 8120639541)) (node (lf 7449960523) (lf 1098999263142838280) (lf 7449960523) (lf 7449960523)) (lf 3277139))) (node (node (node (lf 2483134469) (lf 756694358065217564) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 11274911784) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 58829979607051) (lf 122606552842276) (lf 58829979607051) (lf 58829979607051)) (node (lf 16712130775) (lf 765702100633337892) (lf 16712130775) (lf 16712130775))) (node (node (lf 95118293049477) (lf 16913031292) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094009381) (lf 837769590141796398) (lf 4094009381) (lf 4094009381)) (node (lf 1794139) (lf 122607492726834) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 9002839868166017318962) (lf 2023647) (lf 2023647))) (node (node (lf 810733704834072708) (lf 8264843990133075312664) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93089501971846011145191444) (lf 9298276008120105762874) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 942187) (lf 134155384815720) (lf 942187) (lf 942187)) (lf 3309863)) (node (node (lf 8117288054694580748428) (lf 9297933718055750565916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1116994424628740264) (lf 122609640030216) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16980517037) (lf 6272640659568023879692) (lf 16980517037) (lf 16980517037)) (lf 3408225))) (node (node (node (lf 4764917767) (lf 1116999921246863400) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981061849222) (lf 9298239969427482083368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920488879339945998) (lf 860285396503117862) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17249018101) (lf 990882084149493796) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956871) (lf 702640711807500304) (lf 9731956871) (lf 9731956871)) (node (lf 385041) (lf 16643981358) (lf 385041) (lf 385041)) (node (lf 9224371956933029609626) (lf 1098983324787834936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050873) (lf 1098979471933276216) (lf 17249050873) (lf 17249050873))) (node (node (lf 1253401) (lf 9150359763266782461976) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 8265105228598277226574) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 90163980304392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391803)) (node (node (lf 1564827) (lf 9150404801462079504412) (lf 1564827) (lf 1564827)) (node (lf 855786745484361882) (lf 1004403881369075724) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16175194319) (lf 8117396131735627300876) (lf 16175194319) (lf 16175194319)) (lf 3285391))) (node (node (node (lf 5033287691) (lf 107214597963822) (lf 5033287691) (lf 5033287691)) (node (lf 57728185999397) (lf 8855247897879028072492) (lf 57728185999397) (lf 57728185999397)) (node (lf 63228026216531) (lf 1098983323579875366) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846250203) (lf 9002776811174164250662) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570224147) (lf 819734300642885648) (lf 5570224147) (lf 5570224147)) (node (lf 100617462112403) (lf 8264979113515059462196) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709890977949) (lf 111063492804676) (lf 123709890977949) (lf 123709890977949)) (node (lf 3211529) (lf 120953259130940) (lf 3211529) (lf 3211529))) (node (node (lf 6107144219) (lf 9150404799263056248856) (lf 6107144219) (lf 6107144219)) (node (lf 9076653869361651925158) (lf 8265123247394833252438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7449927751) (lf 1098976173398310920) (lf 7449927751) (lf 7449927751)) (lf 3162439)) (node (node (lf 270353) (lf 136349911810076) (lf 270353) (lf 270353)) (node (lf 8389107757) (lf 1004392886789505044) (lf 8389107757) (lf 8389107757)) (node (lf 16846332147) (lf 738671709728833556) (lf 16846332147) (lf 16846332147)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 8855211866882985787432) (lf 15100813469) (lf 15100813469)) (node (lf 1564855) (lf 1004400583371014164) (lf 1564855) (lf 1564855)) (node (lf 16846315731) (lf 765693305077186580) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403029131) (lf 117660831105070) (lf 10403029131) (lf 10403029131)) (node (lf 57728185999369) (lf 102266124582956) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470512453668770955282) (lf 105014769451050) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727732084829) (lf 91264163217446) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12013707411) (lf 1080943082922688528) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 1135006070465986612) (lf 133603213631667) (lf 133603213631667)) (node (lf 1135030266232520860) (lf 122610311200836) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522827) (lf 990907372917112900) (lf 3522827) (lf 3522827))) (node (node (lf 12550643867) (lf 1116976278525280280) (lf 12550643867) (lf 12550643867)) (node (lf 3825655861) (lf 9150666047623862812768) (lf 3825655861) (lf 3825655861)) (node (lf 135255904018598) (lf 4698112008) (lf 135255904018598) (lf 135255904018598)) (lf 3244363))) (node (node (node (lf 1335435) (lf 1008913528579162128) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 8264952085320225423400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687883271) (lf 1098983322371915796) (lf 56630687883271) (lf 56630687883271)) (node (lf 9298276040563618513076) (lf 990873288056471572) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 80999653353768227677749252) (lf 131952334995532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 9298167914032467279916) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16577650839) (lf 122607492366386) (lf 16577650839) (lf 16577650839)) (node (lf 14093889000144529899614) (lf 93465468174378) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 86321931657363) (lf 136349106503696) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412501) (lf 9150666024534118629430) (lf 64324987412501) (lf 64324987412501)) (node (lf 12987084341976450695200) (lf 122609103339594) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3408159)) (node (node (lf 85837127537679366701088780) (lf 8855193845887406506012) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8120639513) (lf 122607492284424) (lf 8120639513) (lf 8120639513)) (node (lf 2056427) (lf 666609715228344332) (lf 2056427) (lf 2056427)) (lf 3490135))) (node (node (node (lf 10000375941) (lf 1080953531236483100) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553314) (lf 117659019165736) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1053955576127045770) (lf 909832139095752740) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781943) (lf 801730897652367396) (lf 16577781943) (lf 16577781943))) (node (node (lf 774704907278172292) (lf 1117015865977405536) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11611234469) (lf 102259682132014) (lf 11611234469) (lf 11611234469)) (node (lf 67626072694811) (lf 105015709040696) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105473) (lf 1098976173398392882) (lf 2105473) (lf 2105473))) (node (node (lf 5838659603) (lf 6715371531134182948888) (lf 5838659603) (lf 5838659603)) (node (lf 134702322573477) (lf 15033172044) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876163) (lf 76970377445384) (lf 1876163) (lf 1876163)) (lf 3326251)) (node (node (lf 270351) (lf 1008892084880785436) (lf 270351) (lf 270351)) (node (lf 33539064487979) (lf 134153237331976) (lf 33539064487979) (lf 33539064487979)) (node (lf 138554573144236) (lf 765688907030675468) (lf 138554573144236) (lf 138554573144236)) (lf 3539297))) (node (node (node (lf 22541666230281) (lf 837764099630121004) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 94563100639276) (lf 57727112241189) (lf 57727112241189)) (node (lf 1974479) (lf 122606687060006) (lf 1974479) (lf 1974479)) (node (lf 8389615707) (lf 90166933356580) (lf 8389615707) (lf 8389615707))) (node (node (lf 1140973577) (lf 6862945479326081286160) (lf 1140973577) (lf 1140973577)) (node (lf 925741) (lf 1080987063388209198) (lf 925741) (lf 925741)) (node (lf 53332555816989) (lf 14965850172) (lf 53332555816989) (lf 53332555816989)) (node (lf 1157563659344281824) (lf 990893080071340088) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10330320810210796666888) (lf 1008889885857529880) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11437512781245968695334) (lf 136353804124246) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 7852564549) (lf 90166933094408) (lf 7852564549) (lf 7852564549)) (lf 3375425)) (node (node (lf 1564815) (lf 9150422815860589019164) (lf 1564815) (lf 1564815)) (node (lf 4094124085) (lf 105012756267020) (lf 4094124085) (lf 4094124085)) (node (lf 7584211049) (lf 76972793757708) (lf 7584211049) (lf 7584211049)) (lf 3277173)))) (node (node (node (node (lf 155659) (lf 734172510832263184) (lf 155659) (lf 155659)) (node (lf 319523) (lf 92364077383720) (lf 319523) (lf 319523)) (node (lf 565315) (lf 105013293121556) (lf 565315) (lf 565315)) (node (lf 2007157) (lf 6789203541226405904404) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 13087703092) (lf 13624270987) (lf 13624270987)) (node (lf 11342758052) (lf 9150422824656682041388) (lf 11342758052) (lf 11342758052)) (node (lf 1089990970954113218) (lf 122606955577386) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 14020102025499227619420) (lf 1098969576328626214) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12013756563) (lf 810727102864588816) (lf 12013756563) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 138550545711156) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1826911) (lf 134155384815684) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 990902975675990090) (lf 3293453) (lf 3293453))) (node (node (lf 12550627467) (lf 123155503644696) (lf 12550627467) (lf 12550627467)) (node (lf 3825655849) (lf 120959097626716) (lf 3825655849) (lf 3825655849)) (node (lf 13282196226605860044900) (lf 111055641018376) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359055))) (node (node (node (lf 7158066364012550996100) (lf 774708756306296856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 8855256902879259574312) (lf 99517145063557) (lf 99517145063557)) (node (lf 50033081294923) (lf 860280998322323492) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135043461982748852) (lf 1098959680724058132) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 81000834017453136398098436) (lf 14362894422) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1053944578863022218) (lf 927840484519739438) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761433) (lf 122607492448306) (lf 1761433) (lf 1761433)) (node (lf 2105567) (lf 1098971775351947306) (lf 2105567) (lf 2105567))) (node (node (lf 99516339658901) (lf 8855446040869469945872) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638464533) (lf 119859250413626) (lf 31339638464533) (lf 31339638464533)) (node (lf 843877) (lf 122609640210514) (lf 843877) (lf 843877)) (lf 3178789)) (node (node (lf 121506572230805) (lf 6641602571436743295004) (lf 121506572230805) (lf 121506572230805)) (node (lf 101717107875993) (lf 14965768200) (lf 101717107875993) (lf 101717107875993)) (node (lf 16040943787) (lf 6789140486433576091660) (lf 16040943787) (lf 16040943787)) (lf 3440987))) (node (node (node (lf 1105927) (lf 107213658374184) (lf 1105927) (lf 1105927)) (node (lf 127005875314855) (lf 136350717116456) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336231399437) (lf 990896932388569124) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528440393833) (lf 8117396144929766834212) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3154255887) (lf 8264825971336519286800) (lf 3154255887) (lf 3154255887)) (node (lf 3154468903) (lf 1135009369000722478) (lf 3154468903) (lf 3154468903)) (node (lf 138003542139091) (lf 909832140437930040) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056893) (lf 9002920932959310135346) (lf 1056893) (lf 1056893))) (node (node (lf 12282175639) (lf 8855193843688383250456) (lf 12282175639) (lf 12282175639)) (node (lf 134702591025301) (lf 1008926169741606988) (lf 134702591025301) (lf 134702591025301)) (node (lf 1892547) (lf 828743699054886920) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 1319067) (lf 6862999529118679597084) (lf 1319067) (lf 1319067)) (node (lf 32439015923739) (lf 860277698176778252) (lf 32439015923739) (lf 32439015923739)) (node (lf 7584211047) (lf 9002776796880513089548) (lf 7584211047) (lf 7584211047)) (lf 3342691))) (node (node (node (lf 9740061028098951421958) (lf 981879287706239020) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 31338833174537) (lf 1116987273641312300) (lf 31338833174537) (lf 31338833174537)) (node (lf 16174932113) (lf 122606687141926) (lf 16174932113) (lf 16174932113)) (node (lf 8255135803) (lf 990882084955062308) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715085) (lf 8855193839290336739344) (lf 10805715085) (lf 10805715085)) (node (lf 925713) (lf 1135039055815114798) (lf 925713) (lf 925713)) (node (lf 68725987057741) (lf 122610311200828) (lf 68725987057741) (lf 68725987057741)) (node (lf 3219847) (lf 134148203774012) (lf 3219847) (lf 3219847))) (node (node (lf 12416393367) (lf 810731500911099928) (lf 12416393367) (lf 12416393367)) (node (lf 101717107859607) (lf 138553095848026) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876133) (lf 91266444738568) (lf 1876133) (lf 1876133)) (lf 3522881)) (node (node (lf 2214830105) (lf 1116978477548535836) (lf 2214830105) (lf 2214830105)) (node (lf 68723570860085) (lf 990896930777956364) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990771) (lf 8117477196528920117260) (lf 1990771) (lf 1990771)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 774708755769425936) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 1080956277062221864) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 909832138022010900) (lf 1663171) (lf 1663171)) (node (lf 13724918087124272316468) (lf 828743699323617300) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 7453250302387237781643) (lf 963877534855512118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 1080958476085723180) (lf 1400875) (lf 1400875)) (node (lf 8929206034056095482002) (lf 1004423674591936554) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249050869) (lf 828755793951522858) (lf 17249050869) (lf 17249050869))) (node (node (lf 1220629) (lf 9150395787665754980368) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 9298239976024551850036) (lf 31339638579237) (lf 31339638579237)) (node (lf 778319) (lf 12818645062) (lf 778319) (lf 778319)) (lf 3293461)) (node (node (lf 33537051025429) (lf 8855446045267516456984) (lf 33537051025429) (lf 33537051025429)) (node (lf 66524279136281) (lf 105013292728328) (lf 66524279136281) (lf 66524279136281)) (node (lf 13282196226605860044840) (lf 111057654333448) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3539279))) (node (node (node (lf 2483101701) (lf 1080971123154092056) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 8855274917277769089064) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 58829979639883) (lf 860288694903832612) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986667575) (lf 747687702123823140) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720901) (lf 15033983072) (lf 86321394720901) (lf 86321394720901)) (node (lf 3020251149) (lf 1080962874132037678) (lf 3020251149) (lf 3020251149)) (node (lf 16711950489) (lf 990896933328093234) (lf 16711950489) (lf 16711950489)) (node (lf 2056415) (lf 990885383489945642) (lf 2056415) (lf 2056415))) (node (node (lf 702645114753925252) (lf 702645107840745496) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 64325524299813) (lf 9298140900131284402234) (lf 64325524299813) (lf 64325524299813)) (node (lf 942183) (lf 122610311299164) (lf 942183) (lf 942183)) (lf 3326245)) (node (node (lf 121506840682637) (lf 8264916049926136627228) (lf 121506840682637) (lf 121506840682637)) (node (lf 136901614280873) (lf 14965850120) (lf 136901614280873) (lf 136901614280873)) (node (lf 16980467885) (lf 7453223273088327909388) (lf 16980467885) (lf 16980467885)) (lf 3277149))) (node (node (node (lf 4764803079) (lf 981877088682983464) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981128999074) (lf 9150593959243499175976) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1695823) (lf 1098983323445657636) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259417144) (lf 90164651589668) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5301723143) (lf 702640709794234384) (lf 5301723143) (lf 5301723143)) (node (lf 3154485265) (lf 14630469678) (lf 3154485265) (lf 3154485265)) (node (lf 9224371956933029675210) (lf 1004423675531460664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969249) (lf 909828284765143096) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642887) (lf 6715389545532692463640) (lf 14429642887) (lf 14429642887)) (node (lf 1098979476296319124) (lf 117661569302606) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1925283) (lf 747687700647411720) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 1826977) (lf 8855247889082935050268) (lf 1826977) (lf 1826977)) (node (lf 102816351084699) (lf 860285394758287372) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449731119) (lf 828739301277106188) (lf 7449731119) (lf 7449731119)) (lf 3342697))) (node (node (node (lf 2885787659) (lf 1116987276527599660) (lf 2885787659) (lf 2885787659)) (node (lf 2751766537) (lf 98967589650476) (lf 2751766537) (lf 2751766537)) (node (lf 16175079569) (lf 1004423674323501094) (lf 16175079569) (lf 16175079569)) (node (lf 16980598971) (lf 765703200144965670) (lf 16980598971) (lf 16980598971))) (node (node (lf 1812111379) (lf 774698305845559312) (lf 1812111379) (lf 1812111379)) (node (lf 92487031301390908245950482) (lf 9150404814656219037748) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12839492374438441861196) (lf 134155384815676) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3326211) (lf 990902974870536252) (lf 3326211) (lf 3326211))) (node (node (lf 828750302635278484) (lf 9150395792063801491480) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 135801968418983) (lf 136355548954736) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986815079) (lf 990885382684229640) (lf 7986815079) (lf 7986815079)) (lf 3260741)) (node (node (lf 2214797329) (lf 119857237147676) (lf 2214797329) (lf 2214797329)) (node (lf 4094074909) (lf 1098983321835044876) (lf 4094074909) (lf 4094074909)) (node (lf 8255332403) (lf 6567779561946705330196) (lf 8255332403) (lf 8255332403)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 837759150552727568) (lf 1138823) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 6862999535715749363752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1459221259480481796) (lf 990896931314827284) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905641320629) (lf 8117396136133673811988) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 24740957921293) (lf 622627) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 123156845821996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248672326) (lf 1099000916034355242) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153060609606975708) (lf 93463052255274) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10182728842672787832836) (lf 9297996761853464100880) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538661834773) (lf 131953610063926) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827023) (lf 1004418179181199434) (lf 1827023) (lf 1827023)) (lf 3490073)) (node (node (lf 33537050976269) (lf 6862945485923151052828) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339638497305) (lf 105014500835336) (lf 31339638497305) (lf 31339638497305)) (node (lf 8255266891) (lf 6051198665889813790732) (lf 8255266891) (lf 8255266891)) (lf 3293523))) (node (node (node (lf 4630618117) (lf 774708756574732316) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1008898681950797864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 105014366863396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130743) (lf 765702101170208804) (lf 16712130743) (lf 16712130743))) (node (node (lf 6346382602072256233604) (lf 981902379597906006) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3020201997) (lf 12214255662) (lf 3020201997) (lf 3020201997)) (node (lf 51133398278219) (lf 1098983324385181746) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 97861098766386) (lf 2023615) (lf 2023615))) (node (node (lf 810733705035423876) (lf 8855139800492854706200) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101716973740197) (lf 13825065036) (lf 101716973740197) (lf 101716973740197)) (node (lf 106994141370981130044981282) (lf 666609712007053320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326247)) (node (node (lf 990879889489084564) (lf 810733698323693596) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1116994424628740248) (lf 120959097602056) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16980418733) (lf 747674507984289804) (lf 16980418733) (lf 16980418733)) (lf 3440993))) (node (node (node (lf 4765048839) (lf 1134999476013858856) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 9298275998224501112872) (lf 1384489) (lf 1384489)) (node (lf 16040714443) (lf 1004400584578973734) (lf 16040714443) (lf 16040714443)) (node (lf 16712114361) (lf 90166933291044) (lf 16712114361) (lf 16712114361))) (node (node (lf 13892722831) (lf 85771570872336) (lf 13892722831) (lf 13892722831)) (node (lf 925743) (lf 16912449582) (lf 925743) (lf 925743)) (node (lf 9224371956382669815962) (lf 1099000916973879352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050865) (lf 909828284765208632) (lf 17249050865) (lf 17249050865))) (node (node (lf 13745439023113) (lf 810731499300438040) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772796967) (lf 8265123242996786741326) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876069) (lf 90164517175304) (lf 1876069) (lf 1876069)) (lf 3440955)) (node (node (lf 1826971) (lf 837755297698627612) (lf 1826971) (lf 1826971)) (node (lf 1126004372998078634) (lf 105012756185100) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040943823) (lf 76970377838604) (lf 16040943823) (lf 16040943823)) (lf 3457393))) (node (node (node (lf 5033385995) (lf 376867) (lf 5033385995) (lf 5033385995)) (node (lf 57727112224777) (lf 9297969755648862617644) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618214931) (lf 1099000915765919782) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846250171) (lf 801731997163995174) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570256915) (lf 79169937850384) (lf 5570256915) (lf 5570256915)) (node (lf 133602945179827) (lf 8855274923874838855732) (lf 133602945179827) (lf 133602945179827)) (node (lf 139103053766813) (lf 122609103093828) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227913) (lf 1098999263142838332) (lf 3227913) (lf 3227913))) (node (node (lf 6107127819) (lf 102264782405656) (lf 6107127819) (lf 6107127819)) (node (lf 9076653869361651925142) (lf 8855446079352376918102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986798663) (lf 101159096745992) (lf 7986798663) (lf 7986798663)) (lf 3260743)) (node (node (lf 6509830161) (lf 138548935098396) (lf 6509830161) (lf 6509830161)) (node (lf 8389107741) (lf 860278798225293332) (lf 8389107741) (lf 8389107741)) (node (lf 16443662547) (lf 9002749779680795328532) (lf 16443662547) (lf 16443662547)) (lf 3506557))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 10805780625) (lf 810740295393460264) (lf 10805780625) (lf 10805780625)) (node (lf 499769) (lf 1004403881905946644) (lf 499769) (lf 499769)) (node (lf 16846315699) (lf 7453250299084138692628) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476770955) (lf 119859854393390) (lf 11476770955) (lf 11476770955)) (node (lf 101716168335525) (lf 8043618180232095678508) (lf 101716168335525) (lf 101716168335525)) (node (lf 133605361377491) (lf 122606955495466) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727732084797) (lf 909818389160493094) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14161191059) (lf 1116971880478523408) (lf 14161191059) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 119858847760436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1135030266232520860) (lf 12818645060) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3178765) (lf 120953259130948) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 113259898847256) (lf 14698127515) (lf 14698127515)) (node (lf 31339772813353) (lf 9298240000213807661152) (lf 31339772813353) (lf 31339772813353)) (node (lf 62129454243881) (lf 120952453562376) (lf 62129454243881) (lf 62129454243881)) (lf 3260747))) (node (node (node (lf 1597579) (lf 1080953530431176720) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 8855247895680004816936) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664488512300269574) (lf 1099000914557960212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135043461982863540) (lf 81370840268820) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 81000833945388945089052676) (lf 13825064995) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944578930204834) (lf 819754091852234798) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1108007568553951382) (lf 105015306387506) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105595) (lf 1098971775351881770) (lf 2105595) (lf 2105595))) (node (node (lf 99516071190675) (lf 138548129792016) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538930286629) (lf 1080966172667117626) (lf 33538930286629) (lf 33538930286629)) (node (lf 1585337444088922144) (lf 1098989372571549770) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3440927)) (node (node (lf 85837127663781805736280084) (lf 9150341751067296202780) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107974313) (lf 105015708942344) (lf 101717107974313) (lf 101717107974313)) (node (lf 1925323) (lf 666609717644263436) (lf 1925323) (lf 1925323)) (lf 3539287))) (node (node (node (lf 11074117765) (lf 1080971123422527516) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 119858042454056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 1004413778584485924) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577650871) (lf 8117369123332002562084) (lf 16577650871) (lf 16577650871))) (node (node (lf 774704907479523460) (lf 1117024662070427760) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11611234445) (lf 12482723886) (lf 11611234445) (lf 11611234445)) (node (lf 104576584825608357357961242) (lf 122607895085112) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067577) (lf 990889780730953778) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838921751) (lf 6862945483724127797272) (lf 5838921751) (lf 5838921751)) (node (lf 134702322573461) (lf 16107044940) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876131) (lf 909804095508938760) (lf 1876131) (lf 1876131)) (lf 3162419)) (node (node (lf 221207) (lf 1080949679992455196) (lf 221207) (lf 221207)) (node (lf 33539064487963) (lf 134155384815624) (lf 33539064487963) (lf 33539064487963)) (node (lf 138554170441900) (lf 765688907164893196) (lf 138554170441900) (lf 138554170441900)) (lf 3162467))) (node (node (node (lf 79790579942186610048679940) (lf 94568939356204) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3825541159) (lf 11543101484) (lf 3825541159) (lf 3825541159)) (node (lf 1695889) (lf 105014501081126) (lf 1695889) (lf 1695889)) (node (lf 8389615675) (lf 1098968476817063972) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143082815497) (lf 756683907336044560) (lf 18143082815497) (lf 18143082815497)) (node (lf 7583670289) (lf 1117015860944044078) (lf 7583670289) (lf 7583670289)) (node (lf 68725718605901) (lf 122609103093820) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 9003002001051137835064) (lf 3162371) (lf 3162371))) (node (node (lf 10330428900450345598996) (lf 1080947480969199640) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11437512781245968695318) (lf 138552827412566) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7852564517) (lf 765703198936973320) (lf 7852564517) (lf 7852564517)) (lf 3408193)) (node (node (lf 1826959) (lf 9297996768450533867548) (lf 1826959) (lf 1826959)) (node (lf 4094124077) (lf 122604942311436) (lf 4094124077) (lf 4094124077)) (node (lf 1657395039200723048) (lf 1098955282677465100) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3309941)))) (node (node (node (node (lf 286739) (lf 878287698908119056) (lf 286739) (lf 286739)) (node (lf 352291) (lf 11274666024) (lf 352291) (lf 352291)) (node (lf 581699) (lf 122605479165972) (lf 581699) (lf 581699)) (node (lf 68727597867061) (lf 801722101559345172) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476885643) (lf 1080971125033140276) (lf 11476885643) (lf 11476885643)) (node (lf 101166412513444) (lf 11543347244) (lf 101166412513444) (lf 101166412513444)) (node (lf 981902380672499858) (lf 1004413778987139114) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 14020102025499227422780) (lf 801734196187250730) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14161240211) (lf 7600869285471334072336) (lf 14161240211) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 8855446060660679245876) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 794719) (lf 122609103093830) (lf 794719) (lf 794719)) (lf 3326221)) (node (node (lf 14698111115) (lf 131951596797976) (lf 14698111115) (lf 14698111115)) (node (lf 3825655833) (lf 12818645087) (lf 3825655833) (lf 3825655833)) (node (lf 108807751488355205487820840) (lf 120952453627912) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408207))) (node (node (node (lf 1089541) (lf 107212584632344) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 9150404808059149271080) (lf 125906229469349) (lf 125906229469349)) (node (lf 58829174317131) (lf 1004396186398179364) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023543) (lf 990873288862040084) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720907) (lf 14630469667) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 12080021550) (lf 1417261) (lf 1417261)) (node (lf 16711868569) (lf 909832140035276850) (lf 16711868569) (lf 16711868569)) (node (lf 2105535) (lf 8117477213021594533930) (lf 2105535) (lf 2105535))) (node (node (lf 99516071190661) (lf 9150666003643397701648) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864357) (lf 123157785346106) (lf 64325255864357) (lf 64325255864357)) (node (lf 876645) (lf 1098993770618060882) (lf 876645) (lf 876645)) (lf 3195173)) (node (node (lf 121506572230797) (lf 6862963500321660567580) (lf 121506572230797) (lf 121506572230797)) (node (lf 136901614297257) (lf 12818350088) (lf 136901614297257) (lf 136901614297257)) (node (lf 15772246187) (lf 738667308729532428) (lf 15772246187) (lf 15772246187)) (lf 3473755))) (node (node (node (lf 1006706695) (lf 837761900606865448) (lf 1006706695) (lf 1006706695)) (node (lf 127004935774343) (lf 138549740404776) (lf 127004935774343) (lf 127004935774343)) (node (lf 51132458688525) (lf 1004423674189283364) (lf 51132458688525) (lf 51132458688525)) (node (lf 70926621122665) (lf 828752498369429540) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5301739535) (lf 8855121781696298680336) (lf 5301739535) (lf 5301739535)) (node (lf 7449468971) (lf 622638) (lf 7449468971) (lf 7449468971)) (node (lf 138003542139083) (lf 1004413779926663224) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034801) (lf 9003001997752602951730) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159251) (lf 9150341748868272947224) (lf 12282159251) (lf 12282159251)) (node (lf 134702322458773) (lf 1135026961187029068) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892515) (lf 81367887151112) (lf 1892515) (lf 1892515)) (lf 3506485)) (node (node (lf 1319063) (lf 810733699934355484) (lf 1319063) (lf 1319063)) (node (lf 67623924949035) (lf 1004392886252634124) (lf 67623924949035) (lf 67623924949035)) (node (lf 7584211023) (lf 801717703512834060) (lf 7584211023) (lf 7584211023)) (lf 3178857))) (node (node (node (lf 9740061028098951421956) (lf 981891932693938220) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 57728185999399) (lf 6862999537914772619308) (lf 57728185999399) (lf 57728185999399)) (node (lf 1974497) (lf 1004413778718703654) (lf 1974497) (lf 1974497)) (node (lf 16980599027) (lf 9003001990056021557284) (lf 16980599027) (lf 16980599027))) (node (node (lf 87970662170764) (lf 9297915697060171284496) (lf 87970662170764) (lf 87970662170764)) (node (lf 1466419) (lf 6863008549512073887796) (lf 1466419) (lf 1466419)) (node (lf 53332555702301) (lf 12818645052) (lf 53332555702301) (lf 53332555702301)) (node (lf 3285391) (lf 111055641034812) (lf 3285391) (lf 3285391))) (node (node (lf 10805780629) (lf 98966247473176) (lf 10805780629) (lf 10805780629)) (node (lf 135802102669479) (lf 131956428636256) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443547813) (lf 93462515236872) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 2214830097) (lf 1134992876326453276) (lf 2214830097) (lf 2214830097)) (node (lf 68723570860077) (lf 1004423672578670604) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852679251) (lf 909804097522712588) (lf 7852679251) (lf 7852679251)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 878296495001272336) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 1116985074618056744) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 1004413777510744084) (lf 1728707) (lf 1728707)) (node (lf 13724936101522781798452) (lf 828743699860488212) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1155085) (lf 13087752250) (lf 1155085) (lf 1155085)) (node (lf 58827831861259) (lf 1116987273641558060) (lf 58827831861259) (lf 58827831861259)) (node (lf 1761367) (lf 105014769811498) (lf 1761367) (lf 1761367)) (node (lf 141304224719069) (lf 828755794488393770) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 29138736029715) (lf 100065222246416) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339638579221) (lf 102266795671606) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843423) (lf 14966128710) (lf 1843423) (lf 1843423)) (lf 3326229)) (node (node (lf 51129237069845) (lf 9150666008041444212760) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825639465) (lf 122605478772744) (lf 3825639465) (lf 3825639465)) (node (lf 13282196226605860028456) (lf 990907372917112840) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3162451))) (node (node (node (lf 4630585349) (lf 1116999920173121560) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 9150422822457658785832) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 50033081278475) (lf 1004403882979688484) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712130803) (lf 747687702660694052) (lf 16712130803) (lf 16712130803))) (node (node (lf 95117487743109) (lf 16107724912) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538124898341) (lf 1116991671687872558) (lf 33538124898341) (lf 33538124898341)) (node (lf 2039961) (lf 1004423675128807474) (lf 2039961) (lf 2039961)) (node (lf 2056383) (lf 9003001993354556440618) (lf 2056383) (lf 2056383))) (node (node (lf 810733705035423890) (lf 6715317487938654404632) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 64325524299797) (lf 8855446063959214129210) (lf 64325524299797) (lf 64325524299797)) (node (lf 843843) (lf 1099000919389798492) (lf 843843) (lf 843843)) (lf 3162407)) (node (node (lf 121506572181645) (lf 8855211860285916020764) (lf 121506572181645) (lf 121506572181645)) (node (lf 136901614182553) (lf 111063492804616) (lf 136901614182553) (lf 136901614182553)) (node (lf 16980517093) (lf 8117306059743079727116) (lf 16980517093) (lf 16980517093)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 1008898686447255592) (lf 2617368583) (lf 2617368583)) (node (lf 1035920284480454790) (lf 9298167911833444024360) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 61028197556295) (lf 1099000915631702052) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130805) (lf 909817289648865316) (lf 16712130805) (lf 16712130805))) (node (node (lf 5301985295) (lf 6641530507245635469328) (lf 5301985295) (lf 5301985295)) (node (lf 7583686701) (lf 15033172014) (lf 7583686701) (lf 7583686701)) (node (lf 8191345281055680184474) (lf 105015709335608) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056881) (lf 990893079265771576) (lf 1056881) (lf 1056881))) (node (node (lf 14429905047) (lf 6862963498122637312024) (lf 14429905047) (lf 14429905047)) (node (lf 1098977826827436180) (lf 119860592590926) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990851) (lf 765702099425329160) (lf 1990851) (lf 1990851)) (lf 3522871)) (node (node (lf 1269911) (lf 9297969746852769595420) (lf 1269911) (lf 1269911)) (node (lf 138001260109995) (lf 1004400582834143244) (lf 138001260109995) (lf 138001260109995)) (node (lf 16175194347) (lf 828739301813977100) (lf 16175194347) (lf 16175194347)) (lf 3441003))) (node (node (node (lf 5033271307) (lf 1116999921515298860) (lf 5033271307) (lf 5033271307)) (node (lf 7046766629) (lf 8043591158634331406380) (lf 7046766629) (lf 7046766629)) (node (lf 131956429406352) (lf 105014501376038) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846315739) (lf 765703200681836582) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 94567664025616) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 837768491838160948) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12839492372788972978204) (lf 12818366532) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3350935) (lf 1098989367538040892) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 100065759117336) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 138554572243056) (lf 135801968320663) (lf 135801968320663)) (node (lf 7047274567) (lf 97860561813512) (lf 7047274567) (lf 7047274567)) (lf 3293509)) (node (node (lf 270361) (lf 123155772080156) (lf 270361) (lf 270361)) (node (lf 8389107765) (lf 1099000914021089292) (lf 8389107765) (lf 8389107765)) (node (lf 7718199347) (lf 6789140490831622602772) (lf 7718199347) (lf 7718199347)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608610) (lf 810740297004122152) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940561512599404548) (lf 1004423673115541524) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 139104664576181) (lf 828743702276407316) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 42333143965709) (lf 1597516) (lf 42333143965709) (lf 42333143965709)) (node (lf 90068884532266470469812234) (lf 131952938975276) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12618104422856248672278) (lf 860288695843356722) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1056879) (lf 93463186473002) (lf 1056879) (lf 1056879))) (node (node (lf 10182836929063844724740) (lf 119856431841296) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325524299827) (lf 136351656640566) (lf 64325524299827) (lf 64325524299827)) (node (lf 1843297) (lf 990902981514461258) (lf 1843297) (lf 1843297)) (lf 3391773)) (node (node (lf 51129237020685) (lf 756690504405811228) (lf 51129237020685) (lf 51129237020685)) (node (lf 66524279119897) (lf 122606686879752) (lf 66524279119897) (lf 66524279119897)) (node (lf 7181262891) (lf 6272559594774731063308) (lf 7181262891) (lf 7181262891)) (lf 3342675))) (node (node (node (lf 2483200005) (lf 878296495806578716) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1080956277062467624) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 122606552907812) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880279) (lf 765702101304426532) (lf 16577880279) (lf 16577880279))) (node (node (lf 702640716170477700) (lf 1080983770423492698) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094009357) (lf 1008906378532012078) (lf 4094009357) (lf 4094009357)) (node (lf 67626206978123) (lf 1099000916571226162) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958111) (lf 909824986230259762) (lf 1958111) (lf 1958111))) (node (node (lf 1237015) (lf 9150287705672744402968) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 981897974504865868) (lf 101716973740181) (lf 101716973740181)) (node (lf 1892581) (lf 738667307118723080) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 990879889489084556) (lf 837755296490569756) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9150418326558640242840) (lf 122610311200776) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 138554573144292) (lf 6567806579146423091212) (lf 138554573144292) (lf 138554573144292)) (lf 3473761))) (node (node (node (lf 11208351879) (lf 107213926809644) (lf 11208351879) (lf 11208351879)) (node (lf 2751782949) (lf 810742494416715820) (lf 2751782949) (lf 2751782949)) (node (lf 16040714383) (lf 860288695038050342) (lf 16040714383) (lf 16040714383)) (node (lf 17249018041) (lf 1098968476816998436) (lf 17249018041) (lf 17249018041))) (node (node (lf 927820697673220230) (lf 9297861653864642740240) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7583686673) (lf 1080981565829988398) (lf 7583686673) (lf 7583686673)) (node (lf 1810525) (lf 12818350140) (lf 1810525) (lf 1810525)) (node (lf 17249050849) (lf 990893079265837112) (lf 17249050849) (lf 17249050849))) (node (node (lf 31337759301641) (lf 819738698689396760) (lf 31337759301641) (lf 31337759301641)) (node (lf 30239992635415) (lf 119861129461846) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852597349) (lf 909817289648668680) (lf 7852597349) (lf 7852597349)) (lf 3522875)) (node (node (lf 1237135) (lf 102265050841116) (lf 1237135) (lf 1237135)) (node (lf 1126004372998078618) (lf 122604942229516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911055) (lf 76970512056332) (lf 16040911055) (lf 16040911055)) (lf 3482023))) (node (node (node (lf 5033517067) (lf 1335342) (lf 5033517067) (lf 5033517067)) (node (lf 3825541129) (lf 6863008545114027376684) (lf 3825541129) (lf 3825541129)) (node (lf 63227757748243) (lf 860285396771553322) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846119099) (lf 8117396146029278461990) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 9664053264) (lf 5570453523) (lf 5570453523)) (node (lf 102816485367955) (lf 9297996781644673400884) (lf 102816485367955) (lf 102816485367955)) (node (lf 139103322218653) (lf 115461539381316) (lf 139103322218653) (lf 139103322218653)) (node (lf 3260681) (lf 120952453644356) (lf 3260681) (lf 3260681))) (node (node (lf 6107389979) (lf 8855274908481676066840) (lf 6107389979) (lf 6107389979)) (node (lf 9076653869361651826838) (lf 9150593986731289870426) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6912794663) (lf 990893079265738760) (lf 6912794663) (lf 6912794663)) (lf 3293511)) (node (node (lf 794657) (lf 9298140883638609985564) (lf 794657) (lf 794657)) (node (lf 68723570810909) (lf 860280997248581652) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443662515) (lf 6272640663966070390804) (lf 16443662515) (lf 16443662515)) (lf 3539325))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 90119) (lf 90119)) (node (lf 15100813457) (lf 819747494782418984) (lf 15100813457) (lf 15100813457)) (node (lf 1056829) (lf 105013293056020) (lf 1056829) (lf 1056829)) (node (lf 16309182643) (lf 8117333085738890510356) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 123158389325870) (lf 13624254603) (lf 13624254603)) (node (lf 101166412513444) (lf 8264979109117012951084) (lf 101166412513444) (lf 101166412513444)) (node (lf 133605092909203) (lf 105014769516586) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926889558109) (lf 990883183661121574) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12013723795) (lf 1134986279256440848) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273753084066) (lf 123157382692916) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138553297944732) (lf 14966128708) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195149) (lf 134148204068932) (lf 3195149) (lf 3195149))) (node (node (lf 12550627475) (lf 117657945423896) (lf 12550627475) (lf 12550627475)) (node (lf 31339772813337) (lf 9298276029010826690656) (lf 31339772813337) (lf 31339772813337)) (node (lf 66527500754985) (lf 6979813384) (lf 66527500754985) (lf 66527500754985)) (lf 3293515))) (node (node (node (lf 1335443) (lf 1135014318145765392) (lf 1335443) (lf 1335443)) (node (lf 95119098552453) (lf 9297969753449839362088) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736546106338197510) (lf 860278799299035172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117027414004498612) (lf 1098959680723976212) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 81000834017446539126980612) (lf 13826023502) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053936882281627786) (lf 837768490630152238) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1843415) (lf 122607492431922) (lf 1843415) (lf 1843415)) (node (lf 2105591) (lf 990885382684442666) (lf 2105591) (lf 2105591))) (node (node (lf 99516339626131) (lf 8855401004873196158992) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538930286613) (lf 1116994970222952506) (lf 33538930286613) (lf 33538930286613)) (node (lf 1843421) (lf 1099000918181838922) (lf 1843421) (lf 1843421)) (lf 3490079)) (node (node (lf 85837127663781805736280076) (lf 9297915703657241051164) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 101717107974297) (lf 122607894986760) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925291) (lf 9002677717688710758412) (lf 1925291) (lf 1925291)) (lf 3359067))) (node (node (node (lf 11074183301) (lf 774711505823563816) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 123156577386536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 945860936114782244) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150697582724241866934) (lf 9002812838871671652388) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171471) (lf 684626311284719632) (lf 1171471) (lf 1171471)) (node (lf 11611185293) (lf 963872580610506798) (lf 11611185293) (lf 11611185293)) (node (lf 104576584825608357357895706) (lf 105015709057080) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067569) (lf 1098976173398458418) (lf 8658067569) (lf 8658067569))) (node (node (lf 10268893331) (lf 92369177608216) (lf 10268893331) (lf 10268893331)) (node (lf 101716973625493) (lf 16643981388) (lf 101716973625493) (lf 101716973625493)) (node (lf 1925351) (lf 990868890009567240) (lf 1925351) (lf 1925351)) (lf 3227955)) (node (node (lf 188431) (lf 1134992876326207516) (lf 188431) (lf 188431)) (node (lf 33539064422427) (lf 860268902083624972) (lf 33539064422427) (lf 33539064422427)) (node (lf 138554573095084) (lf 8117333081340843999244) (lf 138554573095084) (lf 138554573095084)) (lf 3195235))) (node (node (node (lf 9740061023700435124228) (lf 927836092177694764) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751782921) (lf 1008900880973807660) (lf 2751782921) (lf 2751782921)) (node (lf 16175079631) (lf 122606687125542) (lf 16175079631) (lf 16175079631)) (node (lf 8255266907) (lf 990882084149575716) (lf 8255266907) (lf 8255266907))) (node (node (lf 1140957193) (lf 92368640737296) (lf 1140957193) (lf 1140957193)) (node (lf 335889) (lf 1135030259721961518) (lf 335889) (lf 335889)) (node (lf 51133398229021) (lf 115461539381308) (lf 51133398229021) (lf 51133398229021)) (node (lf 3187075) (lf 120952453627964) (lf 3187075) (lf 3187075))) (node (node (lf 10330428900450345598984) (lf 1116976278525034520) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11437512781245968597014) (lf 123159932829786) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6778560549) (lf 828753594659684360) (lf 6778560549) (lf 6778560549)) (lf 3440961)) (node (node (lf 8191210140627507527822) (lf 10469605404) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4094124061) (lf 1004413776973873164) (lf 4094124061) (lf 4094124061)) (node (lf 1974511) (lf 990868890010025996) (lf 1974511) (lf 1974511)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 756694357259911184) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 963862685005758504) (lf 417827) (lf 417827)) (node (lf 614467) (lf 105013293137940) (lf 614467) (lf 614467)) (node (lf 13724936103172250681444) (lf 8117369114535909539860) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624369291) (lf 107214598144054) (lf 13624369291) (lf 13624369291)) (node (lf 12349415590) (lf 981879282807177260) (lf 12349415590) (lf 12349415590)) (node (lf 1089988771729391762) (lf 945860936517435434) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599029) (lf 801734199140040746) (lf 16980599029) (lf 16980599029))) (node (node (lf 14161436819) (lf 98965710602256) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 9298167918430513791028) (lf 1482805) (lf 1482805)) (node (lf 778331) (lf 122609640030278) (lf 778331) (lf 778331)) (lf 3178773)) (node (node (lf 14698373275) (lf 138548666662936) (lf 14698373275) (lf 14698373275)) (node (lf 8120639543) (lf 105012755791880) (lf 8120639543) (lf 8120639543)) (node (lf 13282160193960349040680) (lf 6979878920) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457359))) (node (node (node (lf 872488965) (lf 927848735823216664) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 837761894768394280) (lf 99517413499013) (lf 99517413499013)) (node (lf 43435877294091) (lf 860285396368900132) (lf 43435877294091) (lf 43435877294091)) (node (lf 8121147479) (lf 1098959680724336660) (lf 8121147479) (lf 8121147479))) (node (node (lf 95117487743115) (lf 14631329882) (lf 95117487743115) (lf 95117487743115)) (node (lf 3020251173) (lf 981883680853491758) (lf 3020251173) (lf 3020251173)) (node (lf 2040033) (lf 1004413779524010034) (lf 2040033) (lf 2040033)) (node (lf 2056439) (lf 909820590197129258) (lf 2056439) (lf 2056439))) (node (node (lf 99516339626117) (lf 9298239956233342550032) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864341) (lf 136351925076026) (lf 64325255864341) (lf 64325255864341)) (node (lf 827459) (lf 1099000918718709842) (lf 827459) (lf 827459)) (lf 3260709)) (node (node (lf 88521223348365) (lf 774704902915325980) (lf 88521223348365) (lf 88521223348365)) (node (lf 136901614297241) (lf 14965833736) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980517099) (lf 738667309266403340) (lf 16980517099) (lf 16980517099)) (lf 3490139))) (node (node (node (lf 1543577607) (lf 11274616867) (lf 1543577607) (lf 1543577607)) (node (lf 127005875298439) (lf 8265123222106065813544) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132458639373) (lf 105014367158308) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528306077753) (lf 9002839860469435924516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154239499) (lf 6198808649475800924176) (lf 3154239499) (lf 3154239499)) (node (lf 3154436111) (lf 131948912148526) (lf 3154436111) (lf 3154436111)) (node (lf 121510733373595) (lf 945860937456959544) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034785) (lf 1098976173398753330) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642899) (lf 9297915701458217795608) (lf 14429642899) (lf 14429642899)) (node (lf 828761849185206420) (lf 1135030259721961548) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1990891) (lf 990873288056143880) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 1319055) (lf 98966515908636) (lf 1319055) (lf 1319055)) (node (lf 11585104750433446281242) (lf 860278797688422412) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7584210991) (lf 8117369110137863028748) (lf 7584210991) (lf 7584210991)) (lf 3211625))) (node (node (node (lf 1138699) (lf 1008900885470511148) (lf 1138699) (lf 1138699)) (node (lf 57727112241161) (lf 810742496027377708) (lf 57727112241161) (lf 57727112241161)) (node (lf 1843345) (lf 1004418176765280294) (lf 1843345) (lf 1843345)) (node (lf 16980599019) (lf 1098968476817358884) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 774698303832293392) (lf 1204243) (lf 1204243)) (node (lf 32439284441139) (lf 100067638165556) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057693) (lf 14966128700) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293443) (lf 120952453644348) (lf 3293443) (lf 3293443))) (node (node (lf 12416393365) (lf 8264952076524132401176) (lf 12416393365) (lf 12416393365)) (node (lf 135802102669463) (lf 136354475212896) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892455) (lf 93463052107784) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 270365) (lf 7896134290838605381660) (lf 270365) (lf 270365)) (node (lf 68723570860061) (lf 105012756545548) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852679219) (lf 990868890815528972) (lf 7852679219) (lf 7852679219)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 107212047761424) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 1134999473395974184) (lf 1466531) (lf 1466531)) (node (lf 1459221259950268482) (lf 945860935041040404) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 13724936103172250566708) (lf 828743699994705940) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 42332338626571) (lf 1080966176089964602) (lf 42332338626571) (lf 42332338626571)) (node (lf 90067113590792198824411146) (lf 1135001672419475500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 65426781003847) (lf 122606955855914) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249050845) (lf 7453313361573549899818) (lf 17249050845) (lf 17249050845))) (node (node (lf 29139004497941) (lf 8855256889685120040976) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864371) (lf 8855274924974350483510) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827035) (lf 134153237332038) (lf 1827035) (lf 1827035)) (lf 3375385)) (node (node (lf 33537319477269) (lf 756690502392545308) (lf 33537319477269) (lf 33537319477269)) (node (lf 3825639449) (lf 105014366601224) (lf 3825639449) (lf 3825639449)) (node (lf 1925227) (lf 120953259130888) (lf 1925227) (lf 1925227)) (lf 3227987))) (node (node (node (lf 1409392645) (lf 756690501989851164) (lf 1409392645) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 9297996775047603634216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 58829174300683) (lf 105014366797860) (lf 58829174300683) (lf 58829174300683)) (node (lf 16712130791) (lf 747687705076613156) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293082253) (lf 16644595832) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538124898317) (lf 1135006070465789998) (lf 33538124898317) (lf 33538124898317)) (node (lf 136354475983000) (lf 105015306682418) (lf 136354475983000) (lf 136354475983000)) (node (lf 2023663) (lf 828760191998033970) (lf 2023663) (lf 2023663))) (node (node (lf 810731505810817156) (lf 6862891440528599253016) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987297813) (lf 9298167921729048674362) (lf 64324987297813) (lf 64324987297813)) (node (lf 843811) (lf 134153237332072) (lf 843811) (lf 843811)) (lf 3211559)) (node (node (lf 720662262378037388) (lf 9150359765465805717532) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 833265998702641304) (lf 122609103093768) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16175112365) (lf 738667311682322444) (lf 16175112365) (lf 16175112365)) (lf 3375457))) (node (node (node (lf 4764852231) (lf 1080971124227833896) (lf 4764852231) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 9150666016837537234984) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 43435743043599) (lf 860280998456541222) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130745) (lf 945846087204700196) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731956875) (lf 6862891436130552741904) (lf 9731956875) (lf 9731956875)) (node (lf 385065) (lf 16107044910) (lf 385065) (lf 385065)) (node (lf 9224371956933029675162) (lf 122607895380024) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056865) (lf 101162049568824) (lf 1056865) (lf 1056865))) (node (node (lf 7896026202252887867526) (lf 94568200896536) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098979476296204436) (lf 123159127523406) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1990819) (lf 828752495148040200) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 1269903) (lf 100066027552796) (lf 1269903) (lf 1269903)) (node (lf 138001260109979) (lf 860288693293219852) (lf 138001260109979) (lf 138001260109979)) (node (lf 16175194343) (lf 7453313345080875483148) (lf 16175194343) (lf 16175194343)) (lf 3539307))) (node (node (node (lf 2885804043) (lf 107214463729710) (lf 2885804043) (lf 2885804043)) (node (lf 31338833158153) (lf 8264952087519248678956) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 122606687420454) (lf 1728595) (lf 1728595)) (node (lf 16846315707) (lf 8117333095634495160358) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 8855211853688846254096) (lf 5570207763) (lf 5570207763)) (node (lf 102816619602099) (lf 102266661453876) (lf 102816619602099) (lf 102816619602099)) (node (lf 139103322218715) (lf 14965850180) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178761) (lf 1098993765584617532) (lf 3178761) (lf 3178761))) (node (node (lf 3959660571) (lf 8855256894083166552088) (lf 3959660571) (lf 3959660571)) (node (lf 7010591510958326464662) (lf 138555109113976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047274535) (lf 990889780730806280) (lf 7047274535) (lf 7047274535)) (lf 3342661)) (node (node (lf 6509830169) (lf 131951865233436) (lf 6509830169) (lf 6509830169)) (node (lf 4094009373) (lf 860277698713649172) (lf 4094009373) (lf 4094009373)) (node (lf 16577896691) (lf 738671706776043540) (lf 16577896691) (lf 16577896691)) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 963877532305375248) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 98967321215016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 105013293416468) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104933028021) (lf 9002839851673342902292) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 42334217707533) (lf 117660831105100) (lf 42334217707533) (lf 42334217707533)) (node (lf 102815948431499) (lf 9298140892434703007788) (lf 102815948431499) (lf 102815948431499)) (node (lf 12618104422856248573974) (lf 1004403883919212594) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007735) (lf 909820588183748650) (lf 1007735) (lf 1007735))) (node (node (lf 10182836931262867980292) (lf 123154966773776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 29140480991253) (lf 138550679928886) (lf 29140480991253) (lf 29140480991253)) (node (lf 1585337444088922204) (lf 1004423676739420234) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3522845)) (node (node (lf 51131384569877) (lf 92369446043676) (lf 51131384569877) (lf 51131384569877)) (node (lf 3825541145) (lf 105014769303560) (lf 3825541145) (lf 3825541145)) (node (lf 13355992209000575352874) (lf 6789068428839538032652) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3359063))) (node (node (node (lf 4630683653) (lf 837759151358033948) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 1134999473396219944) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173398212802) (lf 105014366879780) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880247) (lf 765702103586127908) (lf 16577880247) (lf 16577880247))) (node (node (lf 774698310208405636) (lf 1080987066810892384) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538124849165) (lf 1080963973643681838) (lf 33538124849165) (lf 33538124849165)) (node (lf 67626072694859) (lf 105015708975160) (lf 67626072694859) (lf 67626072694859)) (node (lf 1958079) (lf 990889780730888242) (lf 1958079) (lf 1958079))) (node (node (lf 3691192343) (lf 756688303369289752) (lf 3691192343) (lf 3691192343)) (node (lf 134702591025331) (lf 14362001484) (lf 134702591025331) (lf 134702591025331)) (node (lf 1925349) (lf 765688905285599240) (lf 1925349) (lf 1925349)) (lf 3195179)) (node (node (lf 990878240020267148) (lf 85767007617052) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1116994424628641944) (lf 12818645000) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1135039063198040236) (lf 6789167508031340363788) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3490145))) (node (node (node (lf 11208417415) (lf 810742501865848876) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 819749693805674540) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998050958) (lf 1004403883113906214) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153058410315284664) (lf 909817289648930852) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187857) (lf 6346436645261274316816) (lf 1187857) (lf 1187857)) (node (lf 368681) (lf 1008926169741606958) (lf 368681) (lf 368681)) (node (lf 53332555817037) (lf 14965833788) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249018097) (lf 990893079265853496) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143619751945) (lf 837753097467314200) (lf 18143619751945) (lf 18143619751945)) (node (lf 65424633258023) (lf 123159664394326) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047258181) (lf 945846087204503560) (lf 7047258181) (lf 7047258181)) (lf 3277117)) (node (node (lf 1564823) (lf 8264979100320919928860) (lf 1564823) (lf 1564823)) (node (lf 1126004372998013082) (lf 105012756250636) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1080995317913796814) (lf 909804095509331980) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3178869))) (node (node (node (lf 80396297311661228071944203) (lf 548910) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7046897705) (lf 9150404810258172526636) (lf 7046897705) (lf 7046897705)) (node (lf 12470512453668972421186) (lf 860288695306485802) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9298289549712696230074) (lf 828753597881057318) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659219) (lf 963849490866225168) (lf 10134659219) (lf 10134659219)) (node (lf 133603213615283) (lf 12080218164) (lf 133603213615283) (lf 133603213615283)) (node (lf 138553499295962) (lf 122609640030276) (lf 138553499295962) (lf 138553499295962)) (node (lf 3293449) (lf 990902974870536260) (lf 3293449) (lf 3293449))) (node (node (lf 10537361555) (lf 10201169944) (lf 10537361555) (lf 10537361555)) (node (lf 9076653868811560468630) (lf 9298167939321234718810) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040911015) (lf 101162049536008) (lf 16040911015) (lf 16040911015)) (lf 3342663)) (node (node (lf 10805813401) (lf 8855446047466539712540) (lf 10805813401) (lf 10805813401)) (node (lf 95509714816837451367415836) (lf 1004396185324437524) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16577880275) (lf 747678906030800916) (lf 16577880275) (lf 16577880275)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p25601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x167a3e2c7d50b3d14ee3e3853a8e531f1429d47278f9614ea392c7c90a75072639381c88e431ca40e447038e4a0722379c721039101fe381807e801f1bcc00746ef8dde003a374c6e9001d1b96372800e898b143c262449b8a22126a24ec5110939127e288849e887b103c21e44838822120a7e3c50d0a41147e286851e9f57145c7d54fa983fa3e9a2ebc4010bad04ee28b813a9f1710047c54f97882a3e5a7bac2111ee93dde2ce8f769ec3104c7b04f658c0e3d927adc4131eb53ce62058f389ebb104c7ae4f2389f63c8a119c047046508e61088238846b084411a445f8a36117a151c21505450a9e10a82a6854b085415244d38a2e134a223c413088d11062098440887f104c21f462b842e18aa1bcc40306f10df6201837c86ff100c1bf448b882a122a1f0c40107c10f6e20083da87b310041ec42578426095a129c21304a509661098258855308541544305842e0c12184c2170611124e20a8492891b1054246425184260942252c51909490dde201837686f7100c1bd430d842e0c32183c217060d0c2e10b830a8557085415544438826110a222c4130889124620a849089b7145c26d44d78a2e135a26ac51709a9136628b84d8875f0ebc7d44f9f8ad63e7a7c9c4151f253da62b68f688383085c0e04f3b88063cea7e2c1651f871eec38cc7ed0e313f0601f841a9f7f047c7decf7108353eee3a987a38f821e8a3a8c7ed0ea13ee60c181b69f6f094412980110a7a08e27dac6131f67106c3ba87e49f6303d44f14faf8e261f927d6c5af0b6a15627d5c18d027519b610b86730cda0c3220dc40b0835007e2a5801f04a93ea6201863b02960dea7d3c50d0dae148278dc18b1e35123e20a848e9f4b14f406241a583de0f9c0bb81a49f47035c0f3471f8eda1c7a7d0c20502e5175e33983da8a4b143429245d58bae17542ac4d4f8f761fae3f687ea9a770e841d1838f128520a61d083a3105128b65168d4f033e068469d4d4f9a9e066c6a34a2d9a9a35040ce8d8493c7102c01f811d1ee2106a247c607091d25e65168978936f3e844f183e5136d21660c080b1036d123e087848e906b21641cf88349f430fdc1f38a8a9f3f011416380c487bb10041ee4f9d839607540b94f9b8956122a3a1c7610e8528b61cf838d14593e660e981e102e525e64bc838b12993e5e08284909f2b146428a84b69f27145c28c848a9f2316042bf86c085e7083c1794f8f83fe05ca7c6c415020a123a7c5c67307b927ae4f583e7164d3e2620a848e9f0f08442b580c50b6615627c2c57500a616440348f838fa21bfe3da86fe87bf10041ef4f81880219cc1ef4f7f830606f211dc2110ada0d0c11d4f7d8abe16427bdc20d00e60a5a790c20d00e60a72579c55f083525ce7908973071a0e8c57949739e4225cc1c789689ef3011c0984f77841a01f414e47758f6a1dd2389c7b50e253dd6022823a9ee7102c227819d1e723d447b8c7770e2b1d8438a45238a1a1b4c2914781816e02c43c0805d00553da6108834d1ed13dbe11b86d90d813db603e829a8e8b1fcc3a24f6b84220d1c7b4c04704713d9e2ac86190b793d9608784929ec71be43b84419806a10627b0c0870881068e286852303463d7e3dc871d8ff21c7211bc66f0cda1562062c211046d030606080130189095610982549ebb021c2214f5b810e11127acc7690f7f1f043df4f578cd605f41e74f55880219ec2ea86c09ea7145c200867d0d810706303810f061106fe0df81cb03813d4619180f5023d3d3e2b082209e9b09847a5c21f1e93019c3fac72d0df31fd437c4f4780a605640344f458ce61b027a1c79f10021c5a7a0c27b043d3cfe13a82af043d3cf61048333056a088a376c6ed0fc6185279dc64502aa0dea79cc563007e107279bc0f7023d3cd60f881c90a421c8440087b69e67047c798c72f0e231f643884723898e07243d487f90e453cbe0a0862f02ce194c796c71b0f821fba795c13f0c620d9c329874f10021fa209dc67109ad04d609d801502693c5e20985ad0122110a788ce270692384a3e7c5590bbe17e43604799820203fc0f3423384220d1c14282328e6b1e6439a4781835206bc05881e701fe084c05e802b035206bc788473b842e0d1478b46f58dea1cea3bec7b50ef91de63f987808dcf1b9c3bc47998fe61f3239ec7f30e791e5e37687988f0f15d421346eb8dd61f3a3c1c7830fce1e5a39bc7f50e6d1bc637887868e8f1fcc39a47418e8e1f9c3a04f29842208ea793c1050271171e0a781530055170e2e3853f0b853c960a8814d0055051e0a4814700553c8e338818509ad18ae19e81030611189631585410c493c861cc8383072e25e278fcdd901ce35f278bc1030bfa0c22770c1cd03aa06f276dcedb1dba112c7704edb889a113c76d4ee5839e075c0de4e4b9dca0ccc7254ef786d20eea10fc209043d39067208ef71e2d3c766e68dad0642379277bcef71cba0c4c7614f1b8d5a1a9414f83de9c8339041948311064a391a77bc317065a390a450c41508263bac77a8ef71df6112425d88a09e2f390478b4f19820600ac2aa830a9c833c6418e83331c813c6672783191d713c5e7248eb706423b6278ac2db05d6205a789c05d1e23017c0f34f0f85b60bac4824d9b808604e26a4cf0f1a9200bc0198d9a9a933c3c6a480391a753c3e0188037007a34f2786c1fd0811) (q (ReplayFast.packedGroup 6 0x4747988220a0df15d47be506b820a04da833c219051228827ddca2104b610042018307060a40a42fe80ef17f631e419b803d0aca0884398872f0e261f5408e906f02b219241dd897318b928867dd8c2720e2100c51090769f772884201906b2106316463290751442100c63c907317f63eec01f90670bde0bcc3a487450e261f7c08e861302b20e8c1db8c5ca10710042018307060a150400a8238a0cf419c1918c58a0e731e42008403205241cc62c831718ba41fe83683b8a0d741ac83bca1905ae2a9283acc750abe3192837c40108060c1c2f585fd0c2631e27ddc401080603bc07a830518b12886201907f076e05641c09077184e41d4324906f02de12b45fd8c75173600f42b0827b1f0a2884319814506ce3eec24f50818716287a83fd06f18ba41ec25a9074a0f70e2c1c68940a0ef41d483781df03a241ec7b48bfb1736196c83b8c5ca0f741d4201907b20fb12d41db507ba0ea41e635686bb0cbd41de0b981610716250283ad06f0806244c1dc838f18b941ce63c840318ea41b448983b90c9e3172836c6ad08061aec836865ea0e3419c62c840320e141be8338c59080641bc613907186260c8462e906918f141be8338c59080641ac63c8323062e2fec62e906d82de0eda835d06718b2100c7b48bfb062a3174834c65b0771419e2008403060e0c1481485410bfa00545fd823918f20cdc61350658082105c7f4821e890f121c25250058c0a4012831c6650d19418601e821aa0bf18bc0a0849ea0bb00cc13b8565065a416e03487f5044141660a086cf20af07dc82ac1650e321eec2925053831e19f426b505181ae036401543678c6605141b3504f828218bc24e475b8ea21d6a7eac2ed0c160d523dec4ef0f791f662b3841a8f7b0fbc7ea46a18d420a041398e4c8d4335fc13a8d568bcb1eec3de87eb0fb2194c35085e482130424015504d8a4a41243aa87c2a0973c9401582f906f504361c9810ca0930e4c09f863106cd411e0aa84a4a08318bc328410d827e4102084c10d0212079a4fec4eb09da137c4fe504588ca3c5a821c4eb09da27ea820c6cf1f8707dc7e1503f8022006c061503d8802060c0f3503b83060f7a811c145204540e61a090008ecb0c3c8148e408eb31d643b25037810a40d62d382a6a067060c7c55031828a18cc0e4875306c93c6628681411e3214920e0c1c103120c12816c051048d07060e0902d060d40be331868ca05b181426b502b85de3d5a814c10306093f463648fd0a04f105420984d4a04b060c0dd50238c660d9238fc7210f25069e38f81a69fab05dc3328fd5034d40860b781348a771bac29d501f814e40763868776a03716443758770a00f10048034f3f9e7e3f1a80cc18f07b9405e2b58f28a02b1e843dd47a98f521ee2809cfe908352ad602382389227244c2388ab496231e7c3db8524956b2c4416d8ab487a305dc1e8501182fe0604015500f847a0a3a1e8c3ef07a11e363d4878ca01b060c7c0491392260b6455a500b8c7a1b02804c42b0ba61162803c67707ba401630086c0a00708847fe8f7ca003011c7944fff8b223ff6375872c8cf719ec1ef4f4d83da3fec1f78f4c9ff713bc3648fc6827704ec0e08f8a9ff305dc1e8c66507a13fde2d382a49feb07f436b85249fe71a343eb87649fe304a4091802a9fdf1f243d0849e9fdb02a438687269f8714947e181669fd708847f4c7330eed3f9e1028fdb1fcb07740b94fe38cd610ac2634fe18cfa136a7efc5b70ab13f7605a80af00553d3633284ef0d923d327edc20501d93f660a5837a9faf010c05e4fd58d1a1c7e38f87fc9fa705f42634fd19e9a3f1a7e7c56b04693f360c284d89f97173422c4fc98ec21fea7cdc18f0cfa13627b9c7690f7e14927b6cf591f8d3d9e04380c29ebf069c7af8fc69ea319c426c4f4f8dca1dba7a6c68d1e7f1f5c3dc4f3d8f7e3ea279ac7750e493cae3a187269e331bcc3db4af38dde1c924bcc1c90f9520d62b18fb490531d743e14807821e181c18548058022007409c478180861e02401c4151f3520062b48f668fff143479a41a383e2068a3fcc0331e99148636785208fef0e4c79547f3842e3c623f6c03515e51f9e41488348fc734ec4bc4419881610623eec03f1ee51f6e2ce8f6c8f0f10343c347c18aca3cf23dac2091e9d1ebe01f8f508edb158479f421b8412086a14cc20d05310a76106829c8537083414d4429881a10a2123c20b048d090e1058242848b082c122443b881e10ea110c20904410876104821c852f083414b42238412088a17ac20f05e9105e2058416883b102c20e448188221202212c40d0849109e206842688ff104423f44c78a1e131a22cc51308b11c863b6872080ff1db403f476b8eda1daa3aec76d0eb91d563b6875483931f040e447918f821e423b0c7c10f5d1c6e3e0871a801f1d8400747338ec21cca386c7610e191c063b087008ddf1ed4377470b8f6a1c2a3cdc7b50f351f663ee87da8f1f1f743c7474b8fda1d2a3d0c7ed0f411f5e3fc87f68f531fe43d447898ff21e223acc7f90eb11f1e40087c68de7200437947a790021e9a3cfc8010f3d1e2e400878a8eaf20043ab474f90021d3a3eac7d90fc51ece3ec87b28ebf1f643af47098fce1c22394c7f30e511b963f986e48f2b1fcc3ca46a3900e1a8a3e5c8050d451f2640186a28f8f1ffc351459f8fae) (ReplayFast.packedGroup 6 0x314c5d889130c9e30cc1dd815902de3ec45fb4bb1a16630bc62985ef041e313c35684030d76192432f8bb120da0edc83e8bf6976330fc5cb8053006a15d4205825b20de1f343e886e70e521bfc3ba84270b2e019c20e8453085a039c6218f5d1795135e85084d720b6344c67a840b00822ec282ecfb1181d416e20190c720b634dc85f90cb02b2434412d82510772012c5df905d19a9434602082210e621bfc0ac909f177d432e20189730776335285fd05b216632dc02086ad0d76197c85f840320fe0edc60f907d82b23ec282dc40320b6432c32490b904b641f285cc04121720882865c04108060ee485fc25b216d427e0298068a0b7010420686ad0d76197c489905b20d32f0c3278ba489af428426b90ca976b330c2028cdc89af2ed401e90a10816135c6898bb19762416e13d82210e621dd43f644d7a17e100c82d8bbf09ae096c13c90691749416e07a8053213e416c66a90d113c5422632d9088a1a3100c0ac9066a0b700f40b0827720b52ed685090cb176a434484f8c1f2116433a869c0e700cd427e205827b213e1fb2868cc0f211643425dacbbf176a2ec2868ccc719c3101467050cf99aa43362028cec976b432c26b8279174a422c5c944d7a14a0104205856904121ad40ec840304421cac398872d0dce1dd4375841d20de192431286270d3215242f5854f0bf6096439484d70096006c2138445085a2ed2865ccf5218f34148638baca193101466150c78aea100c13d803300a60884398872d0dfe1bac034859102b219244b983bb1985430e2a48628a177153c31150a1861e42cc85d8c3b2142329285dc30f216642ec61790c318a60c7461b507582b241d2861d0bb061e42cc61790c31866422c5fb831b186d1c1607386e50e0a028a861c311186d42ee18790bb217e0c6418f8313218633c2862c011003a04da861ccbf2116301a85fd0b3196e42fc13d8ba0a17f42fc860c0412026087a85fc2ad173631f415a8ca0a177010418790b30c160c8419b832d193a32dc600907f04b6404c85d50bd8eea106a85dc21f0eda0ab45cd8c7ca0ff100c83f50b98e5a1bac83750ab8efa42ac22150b7a0260882848c40108060944129801d212142d6029816100d142ce200840321630c1c1828549215f007412c4afd8802100c6848afd194942b604282aaa157114c21350a980e6029a853c40304a2094c025801b0a8e2ec45da844308a61e1a852c5751761428e27f84c90949428618c8cdca13f00cc2ba80530eee1dc438087330dd64276033821f05ca163a84dc5ad01220aaa84cc7a30f95425e01983210f6942567fe858ea1270a147b550918a920c32847c5611ffe1ed283bc7f500d13eee627828519a93cc607a831f1e613dd62fa87289e433e246584c75807a0cac0b08f3098cb151c00d8258984f16947ad470f803602f2002c00518e914b6398870b01510016002870f184e14b4187856118ca010411187310eea1c3c61380410ac2106a63cd0130445318603e859d0879317629384b698b31a642b4862098af17ac17a47538ea61c6e38d8164800b1c3c6138005055a2e6a5fdc5fb0c412f3e20084031517043c303830c94ff16942de4005855e315a001c003000a0a743a082f494fb100483b470f98c21c3c62e4955880624261c68a7e8e1f2424296834906760d1c6308c7918b22fec4aa8bcf18ca066c2f780f50a5a0c3c3d7870f0e8a0bd41e18b9b18ad2556296833b18b23184484840108063e7c1d883b31736315c15883c314fa29844aa8a8b05b20b6c0fa904911e22a243aa86d108e61f0c2928a86973710047fb49098a5a08947cf8b9b121131a61c7838d023a3ebc3094b9b97362fec5e7852d03a2076419d8c61036e31640cd8c610a5a089420082c318ae0f0c4cd82d713792e6e2968c61068e3172296c52d18d22f3c0178b9a98d331a45108c2692133174630452d8a5a2422638c2d9156524264848c69184e28845e78bfb080207440ec8c61036e066c8428401080631c2484cbfb0802100c630890918e30cd418d8c7918b22bf62fe8306921331a46138a2117f610040e881d918c224240db89bb13960f944d585b905b6274a510c56b058e3dd2484cc69184e10040cd83e707ee2f3c1638a6c8e0f0f9c57e452d98d2309c02390170a5a31e42018401205231646348c2703c607443838c57058e318418e83c3154e0b6407689088e0f31a41618c268a5b14b46348c27008e15b479482ad05860b1c62b8bcf00e628847dd8c710d322bd40c88707014531762028c5c95eb149c2844a2198d2309c023856d1e520b1c5e782c318ae01cc29682ad014e1c1e0738b9a8a5b31a461380470ada3ca41568403080240a462c81d103b21c14383873d0dd6318416182c718ae2f3c1e18f210a5a14c42cb8a2115ea31c40de81a113b52bd6200869916520fd457a4a2198d2309c023856d1e520b1c5e78a2104b63eec63886990c4a16f432485e10b1a31d2846c3c305e93eee2278c6498d33eec62c8c69063e2fec1898c5d064231e4845c40302de419e32d83ba98d3419c510825b18ea319402087b50e621cb437f86eb18d1421e0da8d9a98d33194510825b0806421c1dd8159173601a40298c68a1131a64312508798ea288412d864920de31a2842c9cb07d2275283bc08505453cc608e8f310f6941d632483baa0e715d40298428a0e3))) (q (ReplayFast.packedGroup 6 0xa8e1e383c50b3e07cc2cf828504b60a8c20084030af624dc01a8b8d12aa331c63f8a5f0aea014c03380df017e01bc00d8021010e0964665853d0a8e15242ce830d193a17042f08cbf0b1e0ac41e187cd0e7a0a724aac57b0b3e0a1449b8b8d006a096c67086ad0d76014c84f806702c2255432f8579080a301a4aac2e1074625525c6c0350b3e0a1412d8047008a297c5c680e7178e42d45f14b8d80ce01b40298161181d297e6638bd700a6434a2cfc40304a200442cf4937974a1fde2028ba88b3f100c7d282528af71c043e98425005a00d401f90a5172608cc5d2857920d209fc7be45798ada0d3479444258e021ddc20d43c7878e15ac21244d78a8e1712212c425043243347dd44258806094400880c4878f34142038c951a262efc029803503c60744156856b058e33b45f780ed00e6039c1e380670df61c24051819b183e424c2028cd4878f2fbc5df80e719da10040e881d904b609f48488cd5196e424c1e18c1f036e066c46b42a38802100c1528c6505450f161e28d050ac634dc1e483c6880f0b0c5cd43c98426100c14283491f6d0f1e86783c58426077c20081d103b2100c2af855d1a122eb40f9825104a63edc7b490911f3e006c2a38349181605cc6528bdf036e0aac6618cdd02c2066c64383c3126d0a661638bde83e70a145da407f80fe038e07185610abe30ea071cd050ace313a03fc0052142135c03f8209078a34146898041219e2efc029859f04421cac39886ff00d2019c3fb82ad0dce1cf46898bbf00a6038c0738bef058a325467681f3171a0b6420387db1a4216947ae8453084e109429885790af6050414c83c9078e25e23fbcb9b192a0abc61f83b308060b645358a5f0da21fda61fc2d91401167e1398bbe878b001403f84d721421ab435d83c50c9230fc32f85690c3e3ffc7968fff0806400c2b7859ea14f151c2de4fff84f209ec5d24c3f800a30fc32484030766094c2b78fff200609ec32d8bc2a00701048014fff800a100c1d982530a7a34245d6861f04f63cb261fc6490d5a100c35d860b0cbe0ecc12990910ade30fc5d68ca504f63ffc84b4c3f808230fc80144378dd63df21e2c00500fe42841e28437214201fc5d88c3f8082102c10484010806096c13d825104a64244852801b0a8e2e8415585ef173e30fc39586e70e5216748534c3f88020aac5cf87c1175110de8688c3f19ea15d439686eb0b1e1cc437f8cf5175a00cc21b50d184f62eb2796c00519ea15d41048403187e1cac398872d0e7a1bfc375858f0bc216f42e185470b4a169c156825919f2321c02587db175a00cc16e8066987f3cb411043c5800a01fc26b90a1187e0f143e987330442087402082ad1736432e64382b519b930fe201825b04f209ec8488ba517862eb45d0834b077e41f45c943c5800a01fc61f8cf50aea16442c78bad0066001403f90a11a1215a42f084d7218e187434c8cdd21961704156821d0e621bfc67a805300ce0b7486881130789434668485e1218e1a646808cdd03a2076460581bb033e2702865ccf5081a082435a840103b2100c2a385a50b4e096467c84d9190e012c00e807d056a12441868bad043a33f465280330e5603f437250c78ad218842a785bc878b001403f90a1078a3cb60198bac878b33d42ba82210e561cc437386ff078a2eb261fc00500fe42845d8c041216d19a620084030c37040c18643c58d9a014c84f8067085207cc1d1829582824104796816480ff135c8508c3b189e01fc33483c50efe1b9c380876f1f822fdc61f861b052a2e5c0ac8035213e0a0c0b78c328c3730fc2ba825b0b1e2e5c01a843780a60bac03343c589ae30ec850807f189e19a461f85750c362fdc01f8fc10eee1c543808bb1086e096c2c78c4b17ee100420190c704b2152461b819f078a047a863c25b18962fdc0e881d900962e5c0338c370376067c16e89c09763135c61d90a100fe313c3348c3f0aea100c5d88c530ad21a6431085490a9e094c2de825b20db17842c74bb18c362fdc26b8c3b214201fc6278669187e15d48638c33172e014c2148495086e0ec462e44378806094c14a854902b210da30dc4d71876428403f8c4f0cd230fc5d88c4b20da30cc30d8c530c9e41bc1418b96a0db30fc6278575172e014c214849502de31725d8cc3f20da2ec4629841b0ee61f548638c33067a30bc61b85ef0d121852863c4030c9e41bc85fc38b163941b601a8b969eeb16947ae4bb18696416a334cc4f0fa21dd4334461b8ad2186a334c40b0fda2e5a30dc40306961a6431085490b3f0a4412944378802100c4f183c581de03d41868c2e852b100c3f183bf186501fe61f8c4f080601fc1d98b9704a2094c848801b003a151c2a48c2f08020aac615820f00a615d420580970ede1b9c213842908a612542218f891886311c2ce8f74812f102c3f6407f8c9230fc62786ad0d7630cc32f861b172e15d4205803500a60a0c7c2906f02c21f343e88bf70dce1d1437f8775068a109c2148067083a30bc61b80cd092a083c7c68c470bea03f439482f50dca174414a84370cd20f1404b807f0b3d135e85084d718762ec483684b509ae428461d8bb120da196c26b90a1189e30cc2018b9705060a4483dd07b143141b6201906d12e60eec619506da14230ec8598c2f02b23ec45fb908b20b730cc2028c369763313c8598c2f0806) (q (ReplayFast.packedGroup 6 0x76426d87f70ee6106a3fbc681007e1c443cb811f09060644274850718950a6e01f8fb285332f3c62385ed061e153c3fb8c2b053229f430a87df0f2a120c25c8f5b188601f42ce829b056230da53ec54f0fee30ac0028401059630dc1f48ac485330a645fb833d20b50a6e39e87f718560014165829a94bf1004201830520520c1c01085fd0802153c1558c2b18a62fdc0028c37066a0b2c5564407926e13242038a5e926f100420185fd06860c1a203c407126d1f961608a7c880f102c3be8005080e1f945e88bbf17ae0cec841825b171e2fbc02887ed0aee0b2c3b7874704892f8e2008403068240a25dfc40517b5257632f864f136d1f96203856b179e0b1c5109039061e0cec4ae8bfd191e31fc01f80f70fca04740b08b9e8fcb17b438987e50c26193c64a495d858e00144ae8cbf05620b2c532495d94420c3c2028c0719ce00fc2f680f7180e00140ef81d108060b2c0b98ba902c231a44ae4bb582c2278a3bec4c90efa158c61d893797be288419d8bb48efb13243be893714bf314c5f98a21067633c42028cd8926f157c20084030bfa0c1c1a18c4e8efb0bb461d8afd06863422264c21901c6297c3be84c9000a307c49b825d066e2ec249bc041000a34dc5c48cd5177e24da5e1c015004202f25dfc40108060c3c19583070bfa33625c9c3c917f92e3612e80049713100420185fd067e0c1a52fc77d09922f3c1768005171233f4605803d171a297c5c989550bda03dc208800504161cac398872f0f2a1c4c3ea848109063cdc08e86130c2a18bc0a0866309d205e40f586c50ca63cbc3f780510ec207243728079098d2e4e2f6803d01ee001412f82210e621cbc38987d5023a0e8c3094b8d861e0cdc57e4a5f85da2bf4684833f17691df6200840320520cf43be8bb492ab0974110493784be42da3fbc40121591df6201840120520cf41878041216e1d26002825f04c22e92264c0050802100c1318577099201043a4873b0cd240a42f5830f067a1ed439587310e5e1cb43a386ff0faa1bac3be80510f0f019c1e382448efb2f0c83486128ef7193c309474989921d24020840108061dec1878305060e00842a782ab17fa106c3bb87330ed91d2626487490ef70104002826320261ed23a4c4c9008200142bb8bcf0802100c1878337060a0c1c07780210bd6153c2fe82ab17e63264696876d08160014105872b0f2a1ca4241859d0972309c69244c985da100420184c9061e40a457e8337181513265ef800504c6132410e82ad14fa432a264cbad0e561d1c5ef80050aee098c02882450792114e1658c86879310042d390ac878f0b742c743c5897610f2178c5750b1d0a8e200807e853303d407b8c2f179e311a0f9c03508363d8c033407f8592169c1554005800a100c03f83c5078e0a8c15681f30532096c142822519862e9466390b3081615d40298c9d041e0f243738429092a0bc42cb85470a9e1ca412c85f5003a1322178ccc7174a014c3738429092a083c66180350816100c3a48cc70dce109c229873d041e10041558937088631fc3948ccb00fa3ddc17886e48e9301bc00d802104b2152437280fd09933e2466743c9806a1bdc1638a5e853307cc15183c7078a084c201825104a63edc848804b003614f42a3856f061e0a645d68ba517423dac1e48b93178600fc07a878702b2278a14cc4010806094c2a3825100360aac1098fb7061e15bc29e804b212207cc15182ad078a0a6467a8cc3194a321c2068f6b0792083c6058d0919ba03d42f783c30fee0bd467c90ab0e910a6620182530a8e094400d856f0a920074025909104263edc0f982a3055a0f1c1e28035053213243be878712aa17d45c68cc70ef6333a5c6c40304a609442b78549003a012c1e48d171a5a1dee3bd8429092a3e224aac20f0816100420182530a8e094400d82ab04263edc187856f0096106c3b786e70e8a1ca449b83c91846326467880f5211924de20082ab198e31fc213859d08a6110c6654787855a1df418784030bde1e1c1df86491f691e1e30583528efb083c205840105560d1c7b48cc718fe336465f85ef07861fdc665844308a61e1c3bdc6e70ede106a264c20f006a102c200840304a6151c128801b055615bc02582ad03be07440ac84c9198e31fc0b98f6919b232fc2f783c30fee332c22184530f0e1dfc38086ed850201a2264c1590426100c7db830f04a614f4128801b00963dac1e4905d041e00d420584010a8e0aac2b7907d17fa301c61183c30bde1df407e8c170fee304c22184450992114c60d87870d121bb43bd47f78b3a3cac7bb477d88020aac5fe820f05ea1d243be86ef084e01f4229844318250a6601a840b0802100c129854704a2006c155856f0a9200740259091078a32a463e820d08361dbc37384270852114c24a8443195a167403e87290dca11f479041f3878e100c0f9829904a2094c025856f0fee0a0c49b8403145124de1418035071a01a438087d3071e3df22cfc283006a1ddc3b887010dd601a41c98f7c85331fdc67081f3078a0f1c12d82a3044a00d420d8575006a100c3bb87710e021bac84f8f7d02b219244b941f383e60f1c5d6828319ea0a8c1e2821308063edc2cf89371f0a00bc14c49378702077c0e884030c9e34ec684834d02e5167e1c086ad08061aec0ac81610fc6302c7b4865e8af7100c008822704a1) (ReplayFast.packedGroup 6 0x1f543bb87150ede1d1420581210a32145c2798d2b082a3d9465c820f0bde31646998c0f18420c8c3d780f50c2607ac0ca82f3028a13bc30a41458a2a146428585170a362de45ad8145209e03443d0c7a10e05316669c87730faa1ddc38a856318b21a0428c8517082a3d9465c8515181e140c61081910f5d316669c85190a2e10547b28cb90bde04840ac85151886183a279cd390ac610743b987d50ede1e5409081590bda11fc24180f709e630ac62c860f19ab19247ca4c2b8242056435586b9070230aa62cc1210a2a145c5b3814103ee1b247e28fc689e734e42b1841d0bda1dcc3ea84f318b21852279c563083a1dbc3ca85ed090603dc090847f0ee633842798c598d1233ba279c7b30faa158c27990590c1d314e12d82771ed2314226bc53d09ad1236187833718b1048628c8517024234ac20a8f65181e123460b8cb9184203bc69c83231a0e158c4f144778646145428b84ff0a02341c34081910ac618547d787ae824311dc5f885150a2e335469c85ed18a634cc27f85011a0e1a040c881b519de158c6108335007e31e40904cd592fe34cc629cbef1a4612ec5f78d230a2e2d042248d0688ef2fbc691851708ee25fc699844d182e2efc695497f8d32331a23bc97f1a7211dc6998c1318a6338466a4c539a0e2fbc6918c5318a2159401c8cfd1a03112c20e4cfd807215943bb87330576088a629cc0f1a5617b45f78d2300ea25fc28a85170ad6341c225803b0ac610743bb87730e1a1f5430a86810a06064462982ad015133861948cee982702543eec51503a6076c28b8c1288ef11dc3ee4cd582de335a23bc03708ee30823eecd390fba11de5f78c0f1a56348c35984768fbb3084683819d17de348c22687dd1e7232e43bb8cad0e2a34ac07b811a999710747f487da95b72dd416d8ada998f145428b84fe997f145c28d80910b5a111a4bcc5fd0615126624c849708ae11544bc40d381ee3ef408d40d181a2034c372497f97de348c28b851b131225fc215898499673d846914cad8a32145c6004ca9889e107264ec103026d31e67d7861498d3092c2ac4c65864a33ba62cca2118a1315e0e981db037515e6023857898a704ac8004c4b887e348a623c7090df530be5f78d22980f04142494bf78ad62ad254bcbf1180e157c28a8519185e106c3bb87710e021bac5fb8a971887192425b4c0f8a32145c6074c2f806a2e42615c65f1f29307e07a89e3183705647ca4c178bf63e4a609c1b70a01303e082848c980f0a045c84c01882a3d925fec7710dd61ddc380857500a6163c172806697ef05645c8909f17c92fce2b5900097df145c28d8beb8b4a10fa54bd06f17c92a3e54b8a9109c22a3a5ebc9fb09c227ca5e9c67d031e0f7a2f9c5f30cca0bd25e8c21304220a225e7c6db1e892f1e02d824497270da412c43c580ea11341e242bf857e2e4a23bc47709ba2f1a296c56506660afc2968222979719c42694bc789a612ec2268b40977f12ec5a04b978b4e17025c9c33103363ccc1114b8f8b4a110a5c5c5ad08892e260ac84b6966f13fc0c28508966713fc2848b2f830a136a595c3330c292c562ba8053084d2bb62bb902c92ab15d42c846e98e6e1ba23fbc36906111fbe32290468fb70104111477d807200cc6a14761853e062c1ec424181fa0c6417a824104451d7e12e821e8e270d2c84544b9804202fa1ffc5650bde088417982418e8a1caa0c9c0fd0bea120a067c4c90532033c0c98cdc847f0b2c3ed4193980e01042b38ca1063e404c0c940cf89920a640e881d9019e2f7c5e98bc7036e01042b3831901ea08fc111872b0e621cbc3a287130ebe09041a7835509720bd42f5865b0ad231643108beb0d02067c1ff44b981ea0f9c08f424181ea0014203835b17ae12e43b083e7081600141058401154e0904372806f05451d8607a840302321ebc0ac906717e512e6200835f94da0f9c4d5423f855a0ad45cd8bd0819f132414c80cf047e0a646528319000a10041e487f7190d08fe6058ca5069e0d5411f8319079215a464382b5078603d4002840104ba0b2c8308a090e560ecc3a28c570c4108fe6058005080207440ec83c90d32321c68081bb0786067c3be40cf8082159c576830f069e0d540c987310e26033c11f8c01000a100432d856906be1a6431085fb196203dc165811f158a0fbc56d435f980200140e881d9196606ec0cf82cb138108fe1e48c7c819f182c067419780160bd20c9c9550009033e18785670082001425c895501ea0c3c205872b0e621c4c08f81970326067c1f3874507020c3c002820b0802100c58a8ac505ea0d741af8241047e0fec2fa85f30dca28c459880cf07662cbc36886510ffe1fbc5968761039213145c584f7165512e60028401079212e45fe4aed88022bb4600831915ee0f0c5c94aed8ace0104200833115ee0f9463c4a7d8cb6189a52fc65b0c491fde1e187f693932ccc59b84e313c9132614c84c917951fde1658aa689931324617477d859626f2334c267172d132661b800508020f2461584b987860b2c5624055841601dc02a800e880f10042018aed07ce272214dc4bb09050a6626484070532314c5c4905a853313245e78407188e17b43be8bcb14be0c3c61d82990cd22fdc2008403061a03bc14d8615007e1fdc61384b909061e7438a811f07f630da3fbcc470bda0a6c30a803f0d6a)))) (q (q (ReplayFast.packedGroup 6 0xa56227850b052a1744333844f0076157c20e87730faa14e4270860f0c9619343e387cb0f6e0ef40e18524877b1e4422c42958a2a2d0a0a1c42109e60034227803b00aa157c20e876f0f2a14e429880750b3a12ec246847f090600240a18c9b197a1eac62a8bc50ee21bac3bb87330e02113c01d855f04f6166c3da858f00ae01a4366839d0529050e29c84f308420034227803b00aa157c20e876f0f2a12ec241847f00121dc437587730faa14c40a183bd0c1e1a245d5859b8abe09ec2c843bd8abe10743bb87010c9e0ef40ac816f174e09ec03443bd8c9e145428b8b4b20b226020a1c4f30842003429c844f007601542af841d0ede1e5425d847f0906050c03a848d0ee21bac3b987b30faa1ddc38685310d56145435c8517077a3ed430785910d121a1c2cd86830cbe0e044c48b67067207dc38d874c8d07145428b8b7d132213bc1cd8fc300c7018c052459b896a2da21dec48d0b3a015432783bd02de30d464f87ab19010ef602a864d0c9e192c32485390976120c077848d0d0630c461a8b99067a166c12d826f077a0da461446838a2e1a0c7bc819109ea1834580468386820d1c64f400d981e015467d8d0b19fe15742f686830c9e3314452800d0b3a1e746448c3d0ad60b0c378c3472001003625d840f078a1e1437887970e4a003424148a58aea33da3cec0550c96193401c85ed0aba2ebc13d859b0f3a1ccc15d821e8b371664285859b0f961e8c3df84bb089a01d428a85170a3611fc2418009028603ec24f80570a4a12645ad40578332039402b80a48d07342c6078cff0bda01542ae850b115a30f410486830a6222943f086eb04ea1642341c4bb0bda157420783c50f0a1bc43ea87970e4a183c23f84830ae215cc2ba86830d0e050c7f748ad8aba22c465384bb0bda103c28588ad08fe120c006814313e20f143c286f10faa1c9430785710ae615d434186871fdd27c62ce87ab191122c62f6848d115b1e543ef88a58c1e1a2466f489b8a32145c60347db82060c2a210c4f3084111ee28a851b03e6163c06f85e108e91086210803b1a05108669a8c0f1a5201542ae8d1f00ea1ec4681844b0a32145c28d8b3f16822cec20e847b086610843b747b1841208341078c4d192632d43d5c56b058640e22adc5751a2113ce2ad84f30f56340a210c779081e108421d47ab889600ec02a855f182e34a403a840f0a32145c28d8b3f16822cec44d841d08f61dbc210c6e5084234423c9c7790ede1072391c1e50a2a074c28d871781da11d2279c55b089a0254279469d8b4e16fa2adc0951a3e33ec22784f38a2a074c0ed851716822d0c27181bd13cd123625d819288ef0f0c7bb44578bfa040c1a2830a886b0b0c2bc442f99ca0c646368ccd195e0da439d44238ace1f6a20fc5170a363d820bdc1bb0181058e28b851b167905763f587c88243145428b807b8d32141202bcc4700cd0156683805500f6015c01d803f00822fc46108c5101930b1c2bc407b80aa156c2b38c5100f60d2406485fd14f90326677805500f60d245108bf103c2074c0ed86b9197203241bf9093184206dc18d819b139d032665c805500f60d245108bf10d6607940e981db07ba2f0407680e7121e2454177891880f7335c2028cee80e30e34577405780aa305c695812102b2145428c841b0eee1ccc25b865b19ae015c07780f701fa308465c8345026e011c5e08c5118a63194110405788361dbc21a8d1500aa146460b8d2b0822145c28d805716aa22b45ae80d108421b9403885170a322d7409081410a362d540fb850b0e421e4c78c869d08b210bc5a040718a2e146c038807b19662fc202bc41b0ede345402a8c171a56015c06484c1185d0326090843503ee015428a851902b212dc32d8cd7182e34ac28580c90976115c7d387b71782057437940c9824207dc3ca86e700aa305c69584110a16348c65f8c97041a034406484810a6617ac2fa84291972058c2f880590e45058e02a851909ba13842718b6513e2187c806830b0206315a064c41108f2107a02bc12100aa145428c8159096e196c66b8057184205845e0405780aa305c695851b0a322d4c23c81210282229420d876f086a34540fb84110a16145c08980c900ae014c21181630e521c5c2cb86f30982312a064c1130242146c28c8b530282229420d876f086a07dc02a851502b212dc32d8c171a56104428586e502f603240b187170de601e403b84f31a45032628d851916a604840fb8cd700aa314c0f980c90dae3c6221ac0550a2a146460b8d2b0822145c28d8b6716be2d5c458847b08f2345420fc5170a36108420f86e50e5201bc21a8597088e348a02ac5150a32145c69c80551a0e2fbc2b18d230892112c6998bf10a0213fc0c881b50d02308401f848d0f5634ac20a8f651f2632e42f584768f5717b463c8f3680ab341c02a803b007e01045f88c2118a230ac66b8347144113ce65f8c96898b056466a41959a9e194a02ac12102b2335402a41458206011c09b40559a7201542f681450ac610743b987d50c1e06543408cc71a65065625d8c2e80ab051469c8563083a1dcc3ea876f0e8a1ddc09085190a16145c69584151eca32e402a8c0f184101562f787150ac6102c19187af01ea185430981eb02f217cc17a82f309d213141f7813f0f561ec43a8875d0e42412402a8ff8828b34e42b1841d0ee6) (q (ReplayFast.packedGroup 6 0x9d421082911489108632d800a878b0f14189832519450f166608319193d08ee380877e84670154119823b0c92158445282750b221f4c399821d077b0ae466f423b8466192400480550a2e2a5c613827504750a562248bbe847701042b082210e621cb43ba86eb083a164402b897f0892156a119c233034a33dc02a8baf0066158411087310dfe3e547a38bae8467069402a85611761069613a8054832702ac004805517922fe40c98561181a010411987710dd61ddc3998569034a1db45ff42338a2e309c60a841d089225fc60e4193984a01540558bf90ac230340208193083506962b080a50b4e0b1413a906d0b81064e3bb873304ea08841998c088157058c02a80ab01ca064c606855f182e3064208856d014a28847cf82c70d320d0c12d85c30b8a300c2f08597041e17d429d858e832703940c98a211f3e0ec41d98f94832701540b180e501563094602864f0a2a145c5108f9f061e096c1a98cad183217b427f855d014a1a0430887e1086e30320b1c0ab01ca050e0da85150a2e1402072c009033102ae00486b303a6076c28b80ab179230740228c27058e3054072823b18060f740dd8c090186305c0428c1917fe12ec1e182b11509039600480ab184a2f241638a21008a307435981d303b606ec60480c3010a2ffc1ef81630286300a055c6b30d5602ac0c981a50d36039402a86ab0d722fbc5f38ce51a4e288434483470cbe33343278b50834b0d345108199952e2f82072c6b30d561a6c0c980ab0a2e03945108bdd17ea303c3448be909762d32072c0ab00aa1acc35581d303b61ae41a0834707ba197c0728bdd037a2fd45ec864f13d5039635586b9068e197c359869b032602ac2b580550a2a145c16385c5151e153c2d3889b01ca33cc1588c9a81cb145c5a3864f01ca330425d86891699064e05580550d661aac0ed86b917da33ac51082c7069a0d041a3869b1a6a0f7432f8cd30c9e2c9c54a83ed16a102ae2b580550d661aac0c9840f01562fb42ad87b114423e7c163834d06820d1c12d869b1a6a32d466985c30b8a15742f7864f0bc2165c29d858c8157064c2248199086a02aa0ccc193089206645108be083331acc355869b0326112402a86b90a2e0d1c32f819917ba2fd45ec8c0f0d12193c5f484bb170106662b582c70b8a169c055419397de015435986ab0a2a1ae428b8be71a3e3394510834d068e1a6c693865f199a1a243278b8709be2e020b1cc2500aa1acc35581d303b61ae419d81bb18120f7c4ae8c0482871acc355851503a6076c28b8689078606ec34d89c88157076c35983df00aa1aac35c8c891a062f8466f8a21069a0d041a38d0b0cbe1a6c6538cc50d120f0c3278b3880770084098400d80a21fe2004cbef0012003401d809503ca14540e9851b0e2e015402c872f0faa1cc43ba80390ac2303c28a851712fe140427f81910d0216e40558d011a36349c67285ed165502ae02c872b057600e42b082090a2e146c67d8cff114a342c66f840f00ea17b4394852d086210b454c40598072158415d8275043d00ee02c803b005e2eba02cc00d00b202ac15e8c3881570ab435981db0ad640e41ee8ff7057a0acc642405980b2025439140598012003402c80ab0896050a055c5150a2e30f405585b909fd02ae0c98cde80b30024006805501561574607805919f633fc61e88a50bda337c0b1819397e610141a38cc482c701d420785150a2e0b0c2dc8c890a0a08342ce81911fd90166004800d00b2050e62281430b72331a0a1cce517e610141a38ccc80b3002402a80ab0aba137428a8cc70b7216d454881fd0dae3f1c3dc871d00b2002403a8cc7001a13740ed90391f162a0468081a5028502ae0068009015625fc62a8cf3198e16e45f98347080a336a0a1d01d015102ae004800d028602ac4bf8d2682870ab415e8cf30af230e2055c143089602aa0a1c97f1a1502ae02a855f1a021ddc38680aa81f715dc028826f048902ae28a85170a36140423a819101be02aa07cc5611e810396697864f19a103862ce8728814f15d46204059987a31142258a8c801b304c004c05509e6002460a8c25183a303404a81d303b606e40068c1d089a145c5a0400d814a157401d8ca90ee61f543b786e7081e14642858517097612f460c84151eca300c10785ef001a192c32687290b3210cc3e587a3014e126c24e8059084d029e28a85190a362d6427189ee814b15d4608400d8bde183c3448c08801705bc7ca4009884213cc02a8c0f001a102c2af803b089e00240058d1b1a4e17b420e876f00ae1ca4104820d041e311464687ab195d015e2ba8d0c8017113c01d80550abe102c607850b00ea0294697800b0fda1dbc3bb87710dce1de438086eb087a10ec25e82811a1e15d4029845500ae10a2052c44f00761e4c1e2400b981e2ee2004c42109e6003402a8c0f0012346c03a8bb9181e039c00540578b2201a4325864d2132413a005c44f0076157c20e87770e1a02940d08ce8801314e4298842109e60034227803b00aa157c285841d0ede1ddc3ca870d0286349c5db8295032611fc241800b001203e407d81630ba2015c63680e5033203840f980a704f60a0c1568c45046633320ccc71f08b10396227803b0332039405240578ede1d1c227803b04de2bb412280570b3e03548184295889e00ec2af841d0ede1b9c14a8b151a19) (ReplayFast.packedGroup 6 0x157c67b400399ee102c5d987ed0ee21bac02685150a32000c25b864905023df2001c40b17661fb43bb871518d6000c62080ab009e00c408981591f32278c08d8285061e01dc68c833519c501de0018c41015615b411c804517ca066c671400397661aac35c82190ac209ec0528d0f00ee3464053800917ca000c664865f0522193c52540a78bda00cc0278337044241c439781590faa3354309407780ee064c2108cc9080a338a03bcbb304f6013c63a8cc900ee2ecc13d804f00661584838833119c502960528c171a31029628c8517082a3d9465580a5176609ec84b872f0faa0c84019804f07fe1cb4375872b0e8a17bc2b0804d0a16184c30a8f310c9a192c82485f30ea21f242f1858e814b303c0c94079820604e2027c0f701ea013c6878607195501de0ac82a880af0da41dc404f8a32145c07780f70926343a026c575176603842ba80a51a32013405580a70666338a026c575014a3464452803501c215cc29585330a2a142c28b832308361dbc3bb87730f2a1c5438087d5195632b4687804d01ee120408d8483032205e402785870c1e1a0427485050ab501362ba80a51a3203841918cab195a343c45280350a56106c3b787950a660454241815f0aea22940528d1901c20cd408a804d02b6142c2b98533006a14ac20d876f0f2a0c8c6558cad1a1e120424f87a50e4213045f78056809b00d4295841b0ede14d429b804d0dca01dc03c8057197e3212052c575053a1084052865b114a00d4070830f0ae614ac29985150a32142c60b8625096e343c0ac80f708361dbc3bb87950e2a1c042408483023605e4027825b04f616142c380a716e615b42dc8234809f01b403481ed009e01343d0849e853b15d4664829d05690bce39d8c5a853b15d466481131f3205842ba829d1a320a0c45280350a5614d429b85150a2e146c60b8f951a1e192407b841b131626144c4876f0eee1dc406887150e021bac08d80690b2a05e4271804f0da61ffa15ac0e10aea02ac053832519c50a76070832d065e0a72154c5150a32196c25b40e181c2229212bc27b0441038615a803f0a5603842ba85770552346432d841b0eee1ccc3b787450a6615bc63582f3183e32ac2fe833f0612244c00e858704ae088414280a685e70d641b48cab01ea0bca154c2b5007e0aa405385750aee03842b985710a5614cc7da864d0b0e31ac01f841b0ee61f5430a8fb50702142c14283ed0f921d442188cab06c60cec1b48a18886300fc20d876f0e8a03d4179904913c50fb63428ce2855314ac29982a8856b15d4070852b0a6602ac0c980a70842010468c82a99f6a106c2c38fea853b02ac0534233836a1402070c575199214ac0708cad176608cc68788a501ee2ed2119c4170aea33245d982830a56346414e80ab014e00cc110872f0faa08ca14ec6ab0d72197c11fc5150a32044c7cc84b6846714ac299877a81c315d407080a5046600c45d942338aea332407080a5176605841418233014e3e6435986ab03b61ae47ca865f12da251c30f822507ba338c4c7895707da25ea119c575199209e429582210e5a1bac39886ff01c23e640528bb302c23e54324859505d601b2070c1e10d720dec2bb8575199214ac2b7811302c6029c13c80e102b22ecc01982210e621bfc635806900960a4412b40e18226058c05382330d56145428c86b9010b197c25b40038a2e309c00180e1082e1acc0ed808500aa3464055855d188234346558c8b0412103c2f7859d0e4e1ccc5d9827b212d000e07084170156002402a8575014e34645f280550d66076c00180858b4e0b1404283dd0551000e2ba8cab0642145c61380570a6614c4645807d19c60f0c15a829d00061cf439587c081cb29d453b84e313550386004805501c215d45f2805501c215dc2ba8193085e0cf435981db07be40a41b48c6a81c3015411f8193067a040c20b800901ca2fd4021843118f604dc1318517184e349c6568d2f082215841048159178a00cc02880690dee1be43a3872d15da087c1ac82ad0c5640dc2f580e1193510c619e86b303b60da421783df205103960728193067a0da481480090d66076c1ef842f033103960c9816f01c9091e3a386f68487098c13d8b9c81cb015411f856103260cf408184170d661aac0ed80e5008604c40da869b04860ab416280b104ea0f7c3f990290616012c1ac854f0a8216f42f0858f0f9a1f4c3a38733048e0874216c33318c5090e0c980e5082e090c08186b30d56076c0218131036a0f7c34d830b0a9e15042e24243801240dc0cc423f832632b420b80ab001201545e68c55189215742f68243014e40dc28b8c27188a30b42ce820d0aba32b462485ed08221c9c3a18c2d0a2e309c622833d0d66076c61c83df20520da4614820d056208fa121c517184e31146568c4908220cf435981db058a0f7c6169029041a16741ac8369185215dc13482cb0e4e1bd41214417832602ac00480550a2e303c2168c49179a309c4bf8c45187a31342af8449082e1dbc3ca848d1862064c22b800901562f3435981db07be10be2d382c5086d10b60c98233085a25fc2108cd3064a33aa216c23300aa15840c980090a2e06646138431085a33ec020841b0eee1ccc21a842f19ca098c10f82ad056a40dc6464437810a0a9a21ac32519c910c6607842119a20c94674442d832602ac02a85170976))) (q (q (ReplayFast.packedGroup 6 0x90223fc511206111ee0fb8f1888f315743bd4457807e34020aec1f102b9095e2b0825688ab157c7e0443d88022f3a06ac0d5201110ee0be8fe2886b143429042b582a20ad2121c347048503e601980f8886309bc576442d80821df2212c63d090d0ffe0f88ffa87db1b5c78641638226058a1cdc5171e4502960528c7687230b4416b8846823b159c08e43858d4209c413f8d6286271e6409c42f38bfa0cfc31342bf8c620d9215ac24906f909f613e86a08553080406c81e6853b0ea41d98252853715dc12242439ed241fa11fc51b01b6079a104c1f502c905762718fc682b70f8c1f389d08243176c2ac411f811e133c222411d8082332a08ac1ff1fce02cc056814702e503863679040819b349c65f8c9a814f1b3c0fb8b11209d015e07b829a807b105c02b80cd187a158460b8cff01ee00f40538be1057e337a053c057019a30f460b8cff014e00f407b85610412000c0268baf00a6038437b872b0f9a4272070c00300a6145c6138cfb081a1b9403e842f1911033605580a700ae305c052800319fe03dc5d78031019a33140b090b50dfa1c4408e832719bd0336055829d050a01145f0811303a6076c66f81b70336267a053c05705022eba02ccbd713e9015e2af81150486015c02c8279014e30e45e68009006e066c07b83271f7d029e141855f015600fc07b80a680b3015c12181150abe0334055803f01ee0164053c41b0eee1c545d580a71721033602b8243022a105c2af803f01ee106c3bb87150e66048461c8bcd014f0c9c08f4059806a000c2af84252169015e12180a70842064c07b865b00b2096c08a80a5019a0cfc02b40cd807e157c20d87770e2a096c13a80cd06920f040ac89e3023603841408baa81c3066c18d8bd4819b2f3461c80e1023d029e0538059819a010408a855f08361ddc399815b00b22e420adc0cd0082157c001841b0eee1ccc02687710dd6163c10f805305ca07ca066c1150006157c0668bcd015600fc5c8841b0eee1dc438086eb05510336066815a823f066c08f415b809a157c004803708361dc437585910c9208fa066c003009a157c004803708361dc437585910b1e1b343bb87010ede1e54373824301ee182c285815d1732014c58a909f085207cc2e6815b02be125c82080cd0fd21fc439087c7098617c4241415d800601342af8009006e106c3b886eb0b22163c3b7824301ee182c052840d050a0ad436685190a16146c5208a430b9a125c0ae9040856b1e542f884830cce213c39442a9809a16443248c1b213d090e08a80030abe305c305804d17d2002401b841b0ede1ddc3b886e70e021bac12182a90b22163c3668bb900a6427c214904f20821e7c3f442a9982e0a045dc4243801200dc001855f08361ddc380824305062ee2121c037216a2ee2090c32b044104560018115082e00fc60b8bb90abe106c3b886eb009a014c140847a822b105c1548115024225fc62641218a2e309c14a8c44822b0aa41218275007e000c2af841b0ee21bac3b987b30eee1ccc38a804d0a2e16443248c270ad2048407085fd0c461a0434c8115043e0cc45fe8baa822b311462681150976112427a412181ee047c110819102420452121c417061e0aa42af803f01ee106c3bb87150e66047c0c881210486088408a42a98abe02ac01f80f708361ddc38a8a21061e04740ac8f9f015600fc2af841b0ee21bac02685150a32096c6218590853b15b41a482850471090e13a8115989a067c61c40e181c230c41988ca281c30c7c18d8c38814f0a045d340a5814e064c0558c2901c2303c6378561048631ec08a85ed02b2319c0528cd51f69090e0538193015630a407085610842317c13c8c67014a42da08ac0a7032602ac61480e10ac20824001840d009a31ec08a8c5f04f2193c85c8c66822b303c6378c7b0bda1acc28c81db0a2e146c1c0816f130e3e544c4898512da192419e83a90c26318c62d83dd12ea1f7c4bd83670e5219ac1e18751086617443e240e181c210b463d40e183c21ae42108c5f06fa0c4c17940a78006029c633855f014a106c3bb8701022a31ec14e85eb0552278c18780e10c92189c2b68c29173a090c84f40e1814e319c2af80030552278c14e811518f6029420d87710dd6038463785190a2e41bc15a8b6308f22da215ac1e10d72196c62f837d070a12d44ba42a981c231bc14e85f518b6045463d800318ce02942af841b0ee21bac0f086b902b20ad47ca86490cb641bc62f837d04f20e44614834315dd0a7608a8c7b0006319c052855f08361dc437587770e2a1dbc3ca80e118de029c0f085150d72145c24182a913c6047c0ac8191053a3e5463986490cb6140c8378c5f06fa187c12d908115dd0aa663380a50abe106c3b78795014e038463784830eee1c5428a8517056a046c0c8829d0552140c63942b5822a31ec0018c67014a157c20d87710dd605647ca86490cb641bc1cd8c5e8553319c052855f08361dbc3ca80a701c231bc241811518f60a7434c8c72853b145427184e71685045663380a50abe106c3b987d501c231bc05385ed022a07b64f184c50c25045619a8c6281c3319c28c8517082a3d9462d80a70a2a157c0528c171f2631ec2f583231f6a278c3248b88814f146428b80f701ea31bc6008c5a814b00fc02080ab185101de1a49088809f1aac28a85190d723e6404240038006) (ReplayFast.packedGroup 6 0x184e0468a648ae715342a985de8a4b1b44204415b8bce056a23fc3e913b50ce635886a90a021a6c30e848a84330414099415b8b4211fc4ab86b10d6e119423789810a961a0c2ef85bd0afe2644145838113d6086411282c309ea161c1ef89c305da201c3ed830b094a00842d484db097a056c501861282b723dc0ad833913dd056e36686b10d5207f4292815b0f6e182c3d3869b09ba264a19cc2db14260ce20adc6cd03fa14943dd87eb208215cc16d815b14262a9a4c9c57305b6284c5578aa7155610ec554493386d20a2a3a5c2db15cd0ce636a8933081215cc3b389ef13261fcc3a58117067124ce16d81f503de24ca533c0d900c127ae11280e901d6299a4bbc05300663d2a3c9c79313d60e3c4bb4a7d81ea1b92534c2b52095299e10880af016a1afc35e86b707760a140a88f2506fe1be47ee4a658b560aaa531c201016e03b20a8c0d902a201824f5c9eb1329290e16d8ad894730c6c75c49ff9db2384c1918eb693d70b6c4b3499393260b6c4b149e587c60fcc1fa89e493870eec142837e900708941d8829088ff255c23f85e708ca168416385df0afe0a2a3f9c9ff05b6270a29dc4f109d22d2a084c6bf0d7a1adc03084a5082a042223fc20512ae1adc7ed81dd01b2035c06d847113d6084411382250a9600ac23f83ab1fb20c043f9817288ff3f6c06c895708e2081429d89eb044e035c10880db0a9600ac112898103ba031c27a86b1135a0a3c1c0816f036e12c425586270b5211fc28484d9100604441838a0185860f7a23fc9570d621aa434d850105862f4c23f48f7922623dc16d8ae51426166a47bc8f7140111fe23f859b1433280c16d8a1313760f9c5534a1387e60f8c4de4a0391ee274c1f38afa91ef0fcc1f189e08a97152c47b49eb8d7e1ac435e86a913d526b635f86b10d7a1aa44d64a018b362e0a2d4c5a9088511fe4f7847f13e30b6c56a447f96422dec4ff8b3503de0bbc0bb847e93df2c3416d8ab093d70a4414583ab13592746041808103cd1fb604187ec939313b451c49ad9f220962092c147024a00aa4c8c57f051d263e0d480c2920b008409948f3874613b42c247b385c21eca3d2c2d105c22412261c4ed1ebd04360fb87a50f761fac367813f209a130c08641a389da068a0cac7a50c5e06523d5c7ab11e504960928172931704ac0ff814b074e05ca242c4850c1126260fd8524930f2f4c280498587ce166a4c0c5490a9e177a481c90311a125ee16c885c91eb299416c88f492bb0e5c4894587839a161a4abc5e71161254e35886a90d35254617f901886bf0d7c1f983e31359251e1bd837902a20952484cf3b096d1a2e3dc87d70d151c0e0c582a68be317c4381490385b226a23a6c6cf0e9923de2a885de91df010c09845bf8b4216fa475c213042e0de2470c6bf0d7a06ac097905103cd237e16d89a891631c8c44d48ad85b62992452c2db14b9226e2d085c08243177409048758d7e1af43cc8132909f0e0c39a4847808604ca3ffc035047514de1d189088987130c29b47f9842e105430385588e9b403c3a647f190e621d42ac47ed835a030a1c2c2fb06f5059e0fb87a502ce1eea1b3c13f03ee0d9a181c30307b90d9e2928fc30f76099c1b3427d84fa0e123efc0dd03cd1dee0fe83f30ef51f2604482a68f8f3e2426d478d88761e3406a47a183ee04fc3d047c59e7e418a3e0c27504ba35aa3dac28104ce09cc71b47238bce1c8a3d9c2d1118d1ec627d8fcc8f570b64531409b813e026c4df47a58d9e14923d1c01d01b91e867e28fa685bf1e843d182df05ae23ba3d1c7a111be0b4447047a185ce0b8461f479f85ee3cea3cec15506fd1e5e4fb81171611059e09f87190fd6059c14085368987130c82a423b80a641cc11d80668f270e8c1c68b228f233d0c0b3478789de0fec2c24785874a0d5a3c0c2f71f151dfe17b8f8b03aa0dfa3bec13f057d134e26c84d303123e223bdc4ed1eda0fb23bcc6cf0e9b07dc82647438da6149239ac3f30b351c8e288853f0a7a140a38fc2e305a2259238ec0530ae20bc238dc79902ad1c5e09f8ac08df3042c0f345358a6a1caa37ac2db14cd1a861d189508d0f063c0c384908d0b00cc07c80531e911a0e29f853d0bbd156e0aa837c8a2317cc2ad8510834f15f45e3417982f2069c81745218c9a14822f8c751057d14ce2f8853314060b9c47b45f385c617ca333c94b071a28aa329c2d1159d021e04380be8be30b8c2f8464d85c60b7c1688a128c97354c1348d628c573d8c03646238aee03ec39a858e8c27166c5b645f385c20b4448145f185c20b7c47544c38062130a2f1c6f700cd176e362860d0ca1174636781f70a490d9e3a883668b3f0e3c4a9459b83fa15ca2ccc103061116363cc81308a7714ec2c3c1dd01d916167d48f5907d915ce36b8f7307d915c67c180668ab70b6c17588ee8a7714fc29e86bf09ea08fc2ef453985b6298a29bc6310ca514d607b86e48a6300d4298453385d60ba446f453180ce3d8c20c452d9a9e1492290c52114060b5c534452185d20b6c500451191ee0b64534450b86d214168578308893718c43a7849a8a0711942ef44f58396075c07644f387be40ec0c580c2899f00d4261c05101f6091c03344bd840206da22dc45b1eb9127610080ec89371fa4328449780a21dbc3bb87710e8e1c043758786890f084c3c042418bea)) (q (ReplayFast.packedGroup 6 0xf9c56441678afe094a0adc16700c227641d483810c9613d435885bb0b4204340ad84a904620b0c7b583df097a0d34174859b0dae0cfc5b0836716350cfe49d83e712f9059e0ad864b021a0cfc1618061069e08bc2c3859f09ea1ac41ef834302ce0d3616b82e915c5059e16b82e90dae2ba455f816712c90d0e0ad859f0d6e0dec1a18341097a0ba41a688c0869f0cfc03084650b0e16840ad86b706760d3a1a6c2e90b3622641f38844867f1684086823188ca0474070410d821a192c19f823100c2056c35882c309ea1dfc1ef83811ed62abc25e84dd14110d0e35b8384821b056c325833f045e1fa4030858713b2167c35882c309ea0f7c06f86b70a961a641a1834d06f606fc3e087b514a2166c5198a4305b604322cfc6b70fc61f9c1c2c38506fa15fc7c3454b8d621aa4325869b09ba0cfc161806109ea0f7c2c3821102b6152c2cf8a088fd3192c19f823100c2056c19d8f6b155e0b0c2eb84f5097a13741c08a088f832524498898512890d3e1df811d06fd0cfe325833f00c21ac435b846513b213d42c382c90efe3c5c3e0861d0d3213645328f97122e0d3a3e0c33f13b2056c32580610efe1adc2c385a108ca04741be87e30d621aa41ab869b022613743da87c10f4229423e0c94b05b624fa3daca0705b628aa3bfc2050b0e2aa40768fa101ae0364096854b0249184e3f784b6867f192c03086b10d5213d42c38aa90592119478b833f0c3e1a6c254854b13022b742cfc2010b3d0cfe2d080610c960b24232811d1552161c27a86b10d521ed419f833d0d3612f426e854b0c2604741c0815b0d6e08141df877f1411184e076861305fa012482847b580c2161c27a815b0d6e3e2c1bf83bf040a184a341c56100a6277a325c15b0a411776341889a8ae726c41f38a8288b739442258e5486733eac5c7429580b62bca030c47100c1043e16584ce8213051c7d040e18f6a1f043254061916202d405780e100c2187c087854b08ca03a4075846f021215cc25b814715cd04762bf85de81c322c405b80af016a0ab42d0815b1f3e0c3c358838108ca03a4075846f08b6043c2a589810bbe15bc08480610c161a6426983390bba04740708d611ab6357c14a8d5c81c309d42b0821d0e5a1bac2c8858f05b6284450781fd01c117763da85a9941a0b6c52445038fea086a030c8b1021e01821ffc4230ace010480942838ac639ba135c0f713c5043e2bf826a80c3018416380b7016a12d4087827986ae2a1c1a8410f858e02d405b84b50d621aa416284af0d3614045e980af075209ac2a485dd0b52043c07480eb10e9043e186810b021d09ae2d0850280c3152c16380b7015e02d4135835706a2040c10b8fdd20a204cc0a3806084d71ac435482c50d360b1c05b826b040a12c41d3846502de14044c0835501d22f4c1ff426b858e02dc05780b502b61adc3f483bf1e4a2ac417c81511fb9098e1ab836906a9097e135825f1ac6354c1368d5684bf098c13c825f1ad5098e1318d7e84d72bac141826b04ee38da575caeb1c6209bc7264aeb84f6098473f426384c6359a41ac0351069133e13784ce95cf299c0924a8184c22a02572c04304312b7608787c70a0118562f68614941329442c28a3305b6265c1f38a08946728cc1f389a294a3294416d8a1090af215c17482d71111215e42b82db10952b0604180c295630d441bf83be8fd3009c10b87e8821f1a6428084db020a043c1aa41098ae6042208ecd631b2e363c6c98449023904262e38108950301444efc0331e920882315c419006a18aa4acc03f1069181e303891682b7277c0ad4935a07e13d22a5c4650a9523862718b408b3f06dc09388e08a6f14dc2cf89588d7b24d435e49e187ce0fdc5404939927226d41f289e0926b0e8c49a4aaf8d621aa41a4869a951f089411685c09513159c83243638c620d8a543c1030265277e35486b7076624f2475c8eb13be0f944d949d98d521adc49ec61f0cbd24e61fb83e7151123ae1fb83e7150d20a61d288eb02aa156c1c28c688e07175c3818f8a8ebb07f40fa81ef12711af64ec838d12790ffe35e830c87a30ffc41483d08eab1a0c542452d844e0a42070c6cf0a5a0382351c63107120bbc35187550eba0afe15f83cf838a0f3a261c2eb151d07ee0fd84c295571b2c1f4843b1f92418a261c09d09852aa610a821105912a6640387ee952b179c54a4a978a822a1254ac9ef152a056c4904a9585b6056c47e492b8c3a0d5247cc92b11f1235e1f483fb11ad2a464c086830c4d1fa609983548bb71fa42ed4a8f85b22baa546c92105b623f2542c5a10b79299625284b6942716ec2ac4a03844a0a42495c2eb12551dee36b877a832b1b3c0ca49ef85d60b6456b492f978623ba48bc10f092123e647c8916925b0b64416482585b62092495c2d9157d23e616d88f8924f0bac6384907920e0b6c49748ff9256249c47f4901925a2402495c2d9125524b6175892c92570bac56e4901920224aa493c2db124d259e16c8966925b0b6457148cd919a3c3c16c8ae8919b3c3c49648c7919a0bac16d88c6919b233416c896492030b6c48049eb802e008c05e470f80221c3a4e1c127036d264e1fd8178926b0e3c49a49918892113c6f6487590ea0d523e2c4ef0f891be617b87608d7f15a42de46bd8d7e1af408386f88c271afc35e8a650c263e8a47bc6d50811) (ReplayFast.packedGroup 6 0x1e1c51f496b87d2418a4aac4df09da27ca33fc4cb0cfd24de227844b1a39248651282db1409245e2d085a30d81212616c8a0a901f203c16c88488fbf27443ef48fd8a7a429a465c567218121661fb88dc8f5b27dc5b6878716e91ea629f90ba8f3b24841738a488f230b5c17388fc8f1f0b9c16b88fa8ee7036c06b84428eb717bc17a4757858210da032c2bd00c91d3e2b38bb08e7f1a6435f473782821e4482f47218c8a1e7238dc3eb05de40ac3ad902288fb014c20886e70dca11f4839406d859601b2385c32106660cdc70644e989d20c7c1988ec289d3389c18c8e1082f313a40bc46ed95323cea374c53f0a9e18a2342c27b0d0919a64f290848c2f0b2c07d460f8a0617e22f8c5192015176e25086468b17401418644c78a8216f2260c69b078f15a42e041c3885619ac0be843b078e1eb40e1878f08b112fe10081ba848f014c133857d00ce091c8164499827e1c82229c6690009109e26f842b078d107631f837d06fe0bec1e043c79f8e1ea426343678abe07ca15fc53d21850a5e1f582be8507181c3f7425d84ba25744c1425d87320e8c4b542458e36079a10ec61706ce28f210dc55f0505069e1cf8994832f154c2a285bc815315442a185bc814718ec1bd406d8dd20912032c037033602a201cc40103a2076466e80391736321c1e382b1080a298466183e307860f9c52e8ca513520cf40368298807333740e881d900720b0c1638c87078e2f7c0328ca5126e2f8c6848c0b036e0cd40cd89bb080a0cec661406597be00142f8873f0e6e00145d680fb1a0900e666e84011876065c1e385a7058a0aac5ef8039061e0ccc18c8afc807330ec01c800504ba0ab410d87310e16069c0518191120a05645d6805100c9028e61d803908020f1c84d8cf900ea028c0738bac834f10041e3909b19f201d41568c0b03360b64051419798760ab466e8401032e321c84d85a7058a33e41558bdf00ea08740d390c8843b00e4002825d055a10040e88c0b10b20cc40cd821b137a0fa410e89c705d616e44e241a780420a5c0d38ca4852f1004201833d0609069e5ef800504ba00e418c821b0e561d1c0d38cf4843b1cc438583e70145065e0028c3b04ba0ab4200840305260b2404a8299019e32941e1831915722a9c1ad8cc3069634242b285ef043a1cac39e8745032e0a5a1e3c453000907e60fa81f9119507b63678916834b279c5a484ef1685046e68181a5189a02ac01f80550abe106c08d876f0ee61f540f68c730a0634d43a7898919a60a144f481a5189a112c7cf8bec83db340c28b851b03da01bc2208d1f089601f45f6842f1925046e08d8bbc83db340c0d28c4d015600fc2ed840b04161b9402d8d108237340c02a855f034a3134055803f083a1dbc2ed840b12aa046c68f8cbf083e324c5f6815f841a01cc372411b92aa340c02a855f034a3134055803f083a1dc4375876f0e8e013408d850304de09141e38530823725543b886eb0ee61f543bb87150ede1e543738d03034a3134055803f0bb60154026855f0a2a146469a874f03da1ebc08d8cb502b2057c6568d290906120425f84c1096e1924688858b0c1e109c363849883db01540d28c4d015625543bb87011a0600fc0f681170dd907b669a874f0ee61f540d28c4d0156176c02a8d030abe07b214ac20b0529069668189ef0bc22ef42b3875700aa0694026909501f127be5de89550ace01043ab85150a3611d406f82731e9527a65f78d1e8833407c20c495580a634423abc2b919d5176e07b80f50bb51d3e2f785ed0bb732d46568d288713158413d80f91ffa255215fc38905de18c433285db0e9e1d5c15f49e1840202dc0de49c383e23d7a0c6c18d1385266e33c899b09b1277e0c7867d07b927660e681b69337104c2b4899a9387062401549b19fe610224d7c67109b5268e0c78fe08cf319d433c8558888b169422245138a26143c5aa4905802624124cdc5a50ab1265e2a385c093130cbc23c4985803a04ca3afc2c3206917c615e83c305963dea24fc5670ebd03ce3a19015093d03c607980f101ea17c24b2c4030c761b024a8c5b11fbd25260488b8a8c7318e432f44b9802a12e24a2cf1304b124ee80283068c1b22e445b860d111517fe30185ff0d8118f631e86c10c061292498cb4915fe18345a345f98bf217dc36049178ed21efc4c448f98c6e18d42ac48998b66284a43ac3b31405122636f8fad0c6a186432f406d812a06da035c48909b50006036800100d51fd64f78a8c8fd30e2447c47e7825606fa3b3c14b02e51d8e3b18a7307c62a0a3b1c3f107ca2bda1e7c1cf03ae02dc25e89c3025e41421b2c7670ec61d443ab83cf06c9140e01e805480cb039c15d850300c91f0658482eb121d1ed64cb82db13451ec61f4899a8b572cdc25e8508869b0d34528411d8b5604723bfc1b515c91df61c9877c8c9719f44a842578066095a2adc6710f611096322855a829f053c21244998a26126230bc2e905b6282a2a5c54b1339167e59283e713d1152e1f38a2e870b27844d7436785ae2b3a1a7c4e709da2d9a1a1c45b1b590cfe2b1803f1f66185a118c56b0189056e16b82e915ad01862388060821b0e3c514406188de0184325815b0efe1684086833f069208c219fc6b10d521a6c26e80610c96056c0b785a10702043435884f5046212f416183df069a0b5c1748585138a))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc459802505de12d4434839d08ca20c400c8029061e04dc0e186d30152104c20a81f70e861edc3c5801f20ae045c453889d1082080405b8fb91102225406a88af0736080c59788b909ba19841f58fd0803f070c0fb87430f6e1e2c3e186d3061e00942aa8029082610540e3813d038a04fc0a0870b05ba224c7e5863b085622ec4d1830b06fe028c1d6801e838722d4238839c815302a41b281c308e21dac4194365804a12d405486d4838712d401240a98152070c1cb887705b611c444643458dbe197a054c0a9071a2242054c1c308e200941c0863b03da02a2177c4a9004907b636c893c838707b41cb8025111621d41a2415d8c760df2012c0251139032e318838f0ca1031e76d8dd8817b1abc34d409d9e0a37a42268f00804b0e1c01288b90b72109a012c15d004a149c063402582ba032c44a8681082a104c4d188af09ca009400c81910a0e027423380bd08e617d445a415d8196225445b86c50d02105420989a3115e139445984ff018e05743dc87d707f640ba065c89d08c2070c24c80cb10820d9417788ae8933118445b86c5113a22cc27588b308f725ac79e87fa88cf104c0548deb08ce154204ec09d015211cc40e4461819622e20e1c1c3019611b4054443b9bc2376c2248dde8387032c40881c283f711c42de41c387ce032c45b889d116605dc36781f103f61f1441340cb8876032c25984dd0bb205d427b88b70386025436883e7138622ca0e1c1c3019613d42ec443b819610541cd88408387070c20a80cb0736203421d82eb108910ee17085b910790b76286841508f612620e1c0cb0bb205d427b88b71166227440e86cf07ce07ea065c89d0196070c23088a68387070c16e84e7019610ac2378191004a006420980bd0a4e37ac04e881c85bb032c42084fd018d070e40a846d0197070c06582dd0b7221b216ec2d11109032e0e188b301963ea43db87a7113a10ec23188a68387070c44e88b50b9a1d04335850f09f222dc26f851f0f7e0b743e585cf11010b7631786310e0e0b742a145cd910a0b7441041c388ca229c44e81c30b9a174c44441c389f2070c40ac8bd05b622120e1c8b309be070a408c471015120262ae86228ffb157c22a85751e690576367815c8ed70b6c4164209828208223acc4f509791d0644382dd10451c2e41781411151150e20a85428e0f105443c87ef11051b5649688088beb07bc36a899281fb17d407e46f388963bd2346c9a30a010de67658dd108963b1a17ac63b06f103f607e83c305ea1d047bb466983060f62331c6690e0d087e2b3821e8c6712ec630460d89be1e322ecc413082a26ba27bc4f7096513a638584e88933227c24c87ef111d154621588a68a8720643f7881e89f313e446186d3118913e636686cf118112ce2098415179512b66f880e71b31126e17b835086cb13e41014345932a204416c884a8407061481341ed83da2054168881683db0b844bd40c79082031c0c18185112a22bc0f688b3040611cc40e82e1068a16e4434420383da22cc101846f103907b60f680c7030a22bc0c1889507da21a41b288b90b720e1e45a82db11010d961f4838683db031c0c288af030622540eb817503da22cc1b2881d016e109e43483ed85a222021b2c6d703fa19ac1b288a7084e22721b2c41308be176410141ed873a11cc05b88b505c621a2063c0c7116607b4259881d08da080a1a2c8b9113a0bbe05484e51556119c45341ed818e22cc1f685430aa207b445a85c1016e3c520f6c025003211cc2dc80be82fb3e2c33983450d35031e0f6888b0a4a20c41f6860d018e22543c08f8b112212b417786d702f90bbe80686730a8615441b2417d8c16187c45b849b0c65031e81388af018e032e26f889c818f1b5c81388af0cd605f40f6888b0a4a20c430681f705de143c7e387b70f4e1bcc7e980c700c22074065888085df105409f814105dd031e20980c708be229c215889c8c670bb417b877d11211836259839c8a4b07fc09581ba8967150c2a889e10b8912b61f681ed11160e3444882f7085e0f621f6c1bd04020e761ce881c875f0bdc051439d85b222021c3c41309c237847738ef308962272177c8910fde22aa101c8b505ba22020f6c02900320c3c0f681bf10a206f20f6c1ed11720fd42aa830f0a8607b431490270052006417788b3040606ec09b84b30c1a2282177c555061e150c0f686291172409c45784e11df61b242708663061e28843468e590ffa0cb43b583ec83db0c3c2aa85430aa20bbc31381ed0ce640ec4d483658d360b1436d85c083db0c3c2a1855505de189c014830b03da07fc0dd81bd144205bc72041ed861e150c2aa82ef0c4e22dc0148019106204dc1ce81bf037628840f482010406134440e88b303da1492177c30f204e22bc2aa802900320ebc44883092066225433582ef06ca20c409b83870376080c45983e307da1d647ab436585de12b425988ab07060f8c459863306ca0fb21d7c30f0aaa00a41d7830b0ce640ec21789a9805200647bf81bf10a307fc09b43af805200641d78137037607344d480a3075a21424d4c201132b0b9c40e417f82fe049c0dd4983930628ea4c4c1ff207919a61fd86688e0f19a44f2870689a3134419984e889a313446fd831d1be5134618d83351c8d124636084d10921239634b86910d8112462ff8490909321244724983933a) (q (ReplayFast.packedGroup 6 0x43c001805303e5015e07c851b0a2e015c21f8cfb01f2146c28b8057087e113c0bd8be6877b0144029800282f701542af851b0a2e10fc02685e109ba11c40bd8c4504ea01042c790bd0fa106e601982af0eda1a143958535000503e6238844d033213740bd8055009a11242f08baf187a09cc2b0858f0fa61ccc1de80f882f7074c0ed8163058e05ea02bc5a70b4a151c2a7855307da0e4c28a8057191a150c0dc811302c6105c6228ce51a4e0abc3448aa28a87145c27584df15c22a7c1698471125106e626e81d303b606ec2a385530a9e0e4c1f685a500ae169c64681b908e203020dcc4dd0a2a074c0ed851717ce00241598113033a06e44fe89b280af113402b81988a6b1d1c30b40578892103c02a85a70a8e153c2a983ed0a32145c644820d00fa11c402b84b9005a010c022849303262ebc61e8cff19ee014c29a876c897717b42f78cff195a329a02bc4490b4e322410685470a9e154c1f683930bc2145428c851708e212e405f8493003633fc25d80571a16140c1658adf09d62b8202bc40f00aa01342a385970aba17b439487250f9a1e6c2c7805704b609d413480ab04aa38d2295c51513ea145428b834f1685148e31b863507d9143e26f852283f31d240fc450d87d21612283c4eb0b09120607b848089fb2f4c18644f98e420eea27bc59120ea01a2259c18f0cfa414c24783dc893f13ac291413b831e04ea048c0910b5a0a9a24cc1ff1f3a06da244c6d90c76197a16ec2dd1cb9121e05680b3028d120e05c80b1043d11ee07b848288e7020c4c7446b8d6e1aa432f44678b2a14ac2c940198032266a230c0191131114e00c8678831b00640c64415803240421e7c019079d104e00c84888813006447c43ed803225421f5c01910510f8600c8a68824b006409241218032048208ac01902290f3600c90508797006482543af80323fc21d4c0191fb90e4e00c8fac872300642ea435d8032121a18fc0191edd0bbe00c8800846f006411b42cd80321f3a143c0191e49051e00c8146843f00642e3402b803200aa10dc0190ab107f600280a503cd07e60028c4f04da30ca0f8c6cb08f5009e0f880268393001430741898082127a0bcc041043d05de1d483ae82cb2e3422941178ace086a06ac1fd03f101ae0c4806a804f1b243e2402384f61a0a00bc87d05a2009c43e801708d6141c08b85b9004d005e01381170b72045c00b85530046110c2ad80d510fa084c10a886510ce21ac2158e9f05963a12013c027002e0bbc0bb40d581aa0b6c43e40d581aa059410b8215022e175c23883ea82cb03541778016826313ec4f040d58262035408b802707ca16e440940d5842e085408b85d70262206a05dc5d1072605943dd402790fa0b644124017802e03542378026802f04c410b8215022e175c011801702f2204c20980ba82f3009c23981778a8a154c2e0402790fa05e40bb8217042a045c2eb802702f221f41f384f682f30a1c0bc402782f221f401382870391009e1668179004e13e41e583e0859b05e408b85b9059a05e418f86d7155202544e1431f82ee21f2166c179022e16e443e817710fa13b416d88a2850f16e408b4179804e05e415882af093105e643e8027059a085c10a81170bae08441098863107621bc286839107da1b5c1f083cd02f20a1c1d583b1076a218442f86a310e505e62ab85450aa6153441581790fe21184430838d0b3505e6479886482630b6443e4027804e21f41c881170b722aa404a802709fa0c7c09883e702f10c7e1a680278966045c43e802710de16e40e4c2db117d009e27e8117004e2aa42dc809510fa04c41f3817785b6210a098c6d710fa0b6c42188a302ee13b44e14027896613f42868217042a045c2eb887d0422084c41d83ed03fa1b5c0bb8e731d1a38e4167802703921da42048381050d009e10b80270426005c09e841506ba217c430831f06ee119c1d581308a0f0b6440944fd8966085c10a81170bae218c27cc217042a045c2eb887d0b7213de16d889689670b4443e4117884e045a24cc87d0422084c10a8e39059638ca233c87d0426085470082cb1bfd118610b8213075a0bd21f0c87d042e084c10a8e8d059639ea08bc87d0722045c0bcc87d05ae203c55480b71071045e08b817908c20f8443e86cb03de0b5c554884d10aa02543de4461832e21f416b8473101d05e60bc887c822f21f408b817985ae216a08bc217042a0f640c1887d022e0b5c1fd8838822f0f842308217042a0f640c1811710a620e436581ef02f1118616b887c87c30e4443e40bb81760f82213c21104260a2a20ac217042604f41ae8861074a0dda209c81b07ce202a1f6c3ed10760f9c43143ed87ca0fdc41f43eb90e20f9444b43e1842208541c3839d9b5a0acc71c4387855e0aec6e0417984220854164809502f10d9677d8e5906423afa177c0b715510b761918e42822f063c08b4109803204220b2c631027e1c643a887eb02ca1df432881131fa90a5632a86590d81080e2f385e90bf1071e31b858281a700fc06941c587ea27b20e1c57d0529045e10b82150cfa0f8206ac9eb155102a626d84d50ce21422051c0a307ea0fcc4fd40a396160fec4e74029948e267c3c38a4c804b1e7417582e911cd006600c81c3004a0b6c43b402583860fb401282db10b900960e180250bc221d442b401f8ac6106a00cc3ed004a) (ReplayFast.packedGroup 6 0x150c0c9806304f612dc324908e80c730f400780030236145428c8517096e13fc324865b0d020cfc62a405b80aa0ef401f8037001e05640b785430326013c13d907704ad013e0078c3d0abe09ac6248c17195a31540668c30807f00dc61a8ba7198a003c3a7827b00a900f63248033001e0154026827b211d00de0b1803700b6013a01bc05500b602ac0b18037198a016c0b180ab006e00fc60b8cff007a09bc0558161077a00c403486fd0e22003c001811b0a2a145c07b8119032201ea01fc05b0156058c5d7803783a607840b9803d009a145428c803f0abe018c5d3826d006e12da031c1d303c205cc02685150a3209bc25b86491efa1f443ba809680b7016c00180770235016e0af80ab050a029403680550abe00fc026806504b60e045e2805b178a157c00780630bde1514262895880b717b407b855f007e0134032800f0836016c4f189590ede1ddc3ca871509023cdc0f5873680db057c02a804d050a0294055825b02c61acc0ed85170a36150c5d783bd02f60cec1128ca707ba03d45f58cfb00da3fdc644406d881e082c03e806c82f728845d781e5001e074c28b851b01da2f840738beb1222243467d842b1215057e0b18f9f00061f7408d40d380a6057a066c5630a8901d62a4862680cb09a403a40638a32145c5d18c011771016e02d820b01ee013420685170a3611543fe876f092e165c3ca86e508f601bc21c8447176d00de324901b0835003e007831b061e000c08d803717562e645d18331172a040c843800980122e4201bc0370a0601541e280cd00c610840c94063806e0f1428a85190662196c25b815900ca018c66f40cd80aa00dc281826f077a003c1e285150a3208cc018865b096e05640348c3d00c71c043bb8096806f003c01b8c5519e60cc418d8cbd184a040c18780030236421c0048bf4806f00dc031406580660144130806880c7003c61c833718120f141878003023600245ee81b5204100de007800302360ccc19a8bf900122f340da817a801f0c6c0078037182e32b465e4037801e0c6c01b8cbd174601542818ca704de01340b1831b180600c406940378d66076c03183df001e0334055803700aa01946978c9b178a342c20880f7041a01cc1de8f4f012d033635981db00c60f7c007830f00ca28845fa4065878a0c3c2fe856d05e5018e20b800f02c60c3c0e981db058206dc02a80ab009a018c2b68503019a096c0328b9100622f84069c55f00eb125c04b406583ca074c16080ed0156015465f80d3176e01d411a80650e1a1ddc5d7855f08ad08d62258bae81a702ac0cd82bd01ce0b0c46840cd858608d2031c2c1052603345fa8bc5033600dc03a8d2f01ee10441e283bd00c60a1463d820b057a1c12031c3bd006e01d469780f70822342c2af844b012e1dbc3bb80d30dca1c340318836882f058c6748c09082203dc20b82c117ba32fc672807502c630240078cf3175600c42fe830f00aa140c02683bd04de082c3778739205a0d6418480210ebd105e0078cf30ada17f41e2830f0d66076c1ef82f392f20c1c00a8239075a0bca007c0ab066a13dc5ee82c1190a083400742c1808a0c3c1608f290a7e1d5a007c5170a32058c2958c0101560cd427b8bdd19d203dc2f6841100aa157402684170e4e2eac01883bd001e01f420f8ce489ef145c28c81630a563004055833519d203dc2f6841100aa1574026803709ee32141068073082e1c9437783bd1755105e28b851b0b3a105a27bc0ab066a337c0558335197e339403a803700aa157422b8bab00aa0ef43b886eb0eee1c043b785170a320f140b1852b180202ac19a8ce901ee104402a855d009a0c3c372820b014a0da414084f68a570c6c651833518050f161e2852b19b6330419983350aa114ae1e2831b193e078435c8503047a0df439d8535078a0c6c64f85fd061e1ae40f08503047a0df41848015060e15b479486b303b6280218dc52b06360c641194551815630d2119c0030236145428b80ab032600241198bcc8a570f14187852b0646330467980032112046a295c2ed0a5505ee1e2830f02f604d2295c5510a5602ac61c455198120f142108cc08287000c0a1811a8a9b0e0c4a143c5878a02ac19783270a9a140c679454d878a02ac197854d064e33ca2a6c3c501560c54193830f047a0e04651856d0d7207841be85fd061200541478238878b153428183c5070214d21e2c3810d72078411e837d078a15362a68c55065230e22a6c32d064a33ca1e2c3810e760f146188311187115161918fb08a87150c01f80351729150e6068031175d14d629a8543180a0c94604454386560cc46604535986a2fe41938c388a5714ac6798319197914ae19083331945138e2f685ef189232b461844c1874242fa20bcbeb19c905ee2608bf8800705ec00184dd0d661aac0e981db0d36105c0dd44c182de30d2001c0030a2a145c249c43f1685105e0898416887f2d242708b408373050482b419989c613bc5a6417b8006145c29580f991c2279a02bc54f0a821702001cbef00ae137435986ab0a2a146c001844d0892066423a80df175e33dc02980f91912169c16284c10b8503e602a8281081e146428b820d00fa06e461e80ab058e15ac01885c100ce153c37b86e501de03dc2498cfe8007015c28a851b19f6113c5f3847501be2edc001842f1919000e02a82810abe))) (q (q (ReplayFast.packedGroup 6 0x6451080c10a22118c2368045017e020c00d808703d6021415685110bd2179c0a5823d000a005c12c85470b02135c1c3865f02f61e94292842b07270e8c3d941eb80660a142b582ad00322884288846308da011405f801b085e021c0f58085849602121b9cd711ae611246b743719c06381c2248e04810b005c2f385e9057202fc041801b018208f4002808500060e1c1c981e78b46079c3104085802e02141a942b9847a0014034837303b6086a042c23d000a06bc09581e107960dd404241eb85620ab428885e7029600cc142823d000a09642c084d702f6106a0a5c2e10571006616e8033050a052c237847106e20ab42b585c10b4e169421c801903d62fcc7f3871f08520acc6a081611b4107ae12484f5050a005c115843d01da035c09281ea887b005c0e78205012607ae0f5863b0c8a12da00cc371029600cc14282ad08e215ac2e085a709ea170c33783df0a8e015c11a846f047a0014055825904020814008801d0e3e0c3401982ad0ad63ca421c801702660d4c21486990032187c1598de1069e1af221ccdd305663a4a0a5c14b05b910a66b681611c01052e2388033050a03ac074804508de08f40028017055a15ac51085c31162170421482490796052c04184150185052e2a3823d000a00dc0a5837500aa12da1e5c64502aa046c1e5442b9da23b4c2248ed488530ab40198045085e15ac23885c10b8619bc279854700ae22c4510828504b603ac1b880df047a001412c80ab0096007481f81a91f3a0c341a981e708520b8c3c944299af63b5c1b38ed0884302a4280441f806a007a1b8c37108e20af41588033055a15ac2e085a70c9a0a142028dbe86e30b742388033050a08d407580e9008a11bc2328017055a15ac2e0842f1eea151c1b880ad082e06b4158841b880a3a6474a84491d2d105e11e8005006e0a1c0554371855a10bc01980450ad617042d184f30a8e288444d85c3046a0ac411e8005002e40fc06188eb04b2020c08d814b027a0dc41ba871f03b605ec02a86c30d2626dc1a9811320ae105c3278ea91d5e112475944179d563ac42248eb488271abc352865e882306cc0d6803687c301b47a984fe87bb0fe442c439d85fa00aa172c2af05ca133a1c3c5690626171219bced9066e384a1aec10305810c4e2da86db00061a3c18942bb8d26033211ac2e30ca501f671c8e591caa390c72b82350f061232019c35d085e00cc1c382b11aaa01f416e8e3d00a638fc12d80df06ce0aea1c3c2dd04b601f406f80331cb635647298e5100a60d9a1aec033070e0ab403e84710b8619341ae828a870f0e7415882bd1b510d761ae82ad206a169c1ee801b054a14f45c98702857739441588e3a855f01442bb8281006a157c157407d80fa0ac40198387085e38fc6aa8e3d1c76014c15685110bc20b7c12d82ba870f0ab416f803300fa0af428885e104b636dc69e8db11b5e014c15dc0350abe0e1a03ec033057610bc71c820d1cb60ab416f851104b6178423184b91eea3954207859d00fa35647298e510aea014c01a855f05e21f343738729085217ac23e84951f12395a15dc2ad006636b41598e3901223564073845b05730b4447d42af8c46163c169857080670aec21783e101be0b7412d82af05723a8c6b6856100663a7402980670e021f4c17182f087c310bc15685110bc20b7412d82af05723a8c6b6856100663a74029838785e21f4437f82e100cd0aee16e82b906ba0ab41c390350b4e006c04682a505160aec2388b970b8614f45c98f8a85770ae415d8de305ba158412d82ad0a2217846ee82f10fa21dd415c82bb1a8200cc6f185610836376a1eec2ad172d0f161978e5c877b193c6f2435d85220b7616e82f2867f018c12c431f823602fa18dc06307250c4e031821a8607005c358872307220c0c4d642f3855a0b7a16ec4710c990b364528a78858301a418442a988a613620c5c18b052b061c01542778c9e11e413f87e10dd6119a138c22d044a1712136c1cf1fc9052e201814b006d09ae5e9860684d313a416e8df684c3017c02e8036803f1ebc7b8801e84af008409b424580f606a401b4235889218ca119ccf106423282110c08d006d080e19b83fe83d70e941f040038006080a0f3c00305290796001893a83c3000c3ef41db8006245a0e9c0030921064e001898882f7000c4724163800609120afc0030b15050e001863c8237000c4e84119800617fa066c0030bf102ae0018944814b000c4b2407b80060c4a03bc003055101b6001843c80d3000c80240658006401a031c0031f21016e001835c80ab000c18f404f80063d52026c003059900fe0018798807b000c36040378006079a007cd911b16113c6a2400b83da18dc2094009800606a42c64003801600241388003175e002c007874e8007000c0078009001609dc3a740038a2e1454001811b09fe1a0401b8009001609dc019800f1a1612ec2b282210e5e1f54308864f00a900de001897f0235002e01b8b99001208cc0b0804f00a9002601b8009187a00dc0048b99007e003c00586490cb631542718834801700dc004803f00aa002c5fc804f02b2018a004c04d007e000c08d8009007a002c3ee4009809a000c08d800902261f72004c009009b01345d780371732003c5d5805b0e620ae4211405b80821dd43ec404d806e00fc02a804d001e145428c805b0286) (ReplayFast.packedGroup 6 0x249207acb0b160e141c57f40f1924a243c4918915052e246205fc91d09c2249204fc9f916de1e1c5bb409b88a6121204cc6430c7e086a043c5a704350216010815680df195c32e803c80db01842df406783fe06da019c64f1dd500be5d48c83021e33b2016c4090cbd007e0b4816d006d002e00582dc8033049c1e6400b80160a3c0058033055a006400f856b1e52004c3af8066803f00cc5108019806600640c8834706920cec036801f00160264016809a803f0ab4019822b0032027c00f8181017d007e00582ad12ae027c2f983b100660cec1a48347074a08ac11680190322007c04d80bf0972006c01781bb0bd2021408d80f502ad00be00c8033068e0d2419d806d055a08ac04f80bf00de021c2f9822d04b606cc2f482ad12ae002c00b80f100160ab42e2859705c200ba04dcd691d0239ec6ff841f1d15007e00582ad12ae01b4019809f0be60ec41a383a5045608b400c82b1017e12e400d8081003e06ec04d81df02ae17a407ac4a30143076c0bd85c4803f002c15683b312ae01b404f825b00660d1c1a4833b0be6052c11580bf0562021c3d2822d0702006400b81e90366007c1b880a10db603c634d86af0b0608da050c2b106e601bc2f082ad0b8a168c7e684630a260b84078409f88e2002c15683b300da0064019833b068e0e9411580170b862a3c02b8547013e07545338414813f080405682ad12ae002c00b84bf013e028404d803703fa0ac4042c0391752021467640a183c60f340bd85db0221027e0ef821f0c8e05ea04dc03703fa00e464a8085173d01b61568033067608b404f40678132082c016c0f501420acc75180851d35006600c806d04b60ab4019800b0ad628847948013005a1d7c04c80f50416052c03382d3013602866f180851bb5019e02880670dee1d1c16888d301f602846f1409985620af46dc8dc91a7e370c042c2e505aa0aba00cc00b051e037c156803300da096c2b58a2117e63ca427a8013002a00b42388465171e015c2e085970b4e168c11a83df0616006407a820b00a2019c37b8747038605841da8627005e02640428de282c300cc156856b1e5200b402880670e021f4c2d38a210776192432d82e308ce05841598de283870d6421882471de101b6005828f055a00cc005822d00da0cec04f8349068e178412d81e703d6030410580f5055a030402881c300620b8403386f70e021d1c3e9820d02c30584751420d85660b2c14d8de2841739cc1598dba83d7178415682b1057a03046e48db91a7e0abc6e141e788e201b20e1ce251c02389c165880881e3082c028803100ce1bdc38087d301e23abc747840f14f903c63a3803100a2082c2bb829b0862163c167852f01e21b920b0c577055e163c2ae8eaa803f39d46b28dfd1cf239c473b8035003d027e2d3875f1fee02347c585c480db002c14785f300da00cc19d8349068e096c06f84f5151e08d42cb85a70b4a006404f40f59ada0acc6a0409f801600bc04c8de31b763504042cdc1021e376a036c5f3055a00cc1158f6706760d241a3822d04b6002c06f842f158200642e080c30b2e01bc017c08501ea082c0178d811b1235346ba8d87013e360a017c06d005e38940878e2081eb39cc7408e891bfe3a2c73d8e83041a027e2f787fc80db0144018806d0bc50216206840f1dd901b63a3803100a2082c01786e5059603d407d8ec0805f38047468e9d1d4a3a8c01880f50bde15740e14019855a0f6417189388017006415682df013e00cc1428085003208f40028017055a15ac2888161005e16bc36d800b00da255c18981eb03ce06fc1a9869100d20c6a0f3c7a502560e4a0b0c0330ad6027c142808500320ab41818bf31e520acc15e80130ebe07ac21483dc805f00cc2b5823d000a083c017816104e2153c2d081e682c302141568033050a006428882f303d605841598ea51d4610a41e54161810a00646a08da1077a05841c3402f841e0ab401980190a22178412d857905e609dc1598ea51ada3a8c2ae80e7005e1c7474e4277810a00cc14282ad003214441a082f303d615e4107830f0bc2378c6f28dcd0bde09da107c2ad013e00cc14280190a22021415882bd041e15e417981eb1b3a34fc0b083dd89321eca107c2bd05620ab4019828500321444042820f05e607ac6ce8d3f1b92372c0b083cb8c9e0e1e3d984b50f49083e15e82b1055a027c0198285003214442b5825b010a005c09583410f660bcc0f58dbd1b96083c2f782b1057a37246e5855d055a14442f08dc5074610342ba82f10f4a1f3436f865f0e52165c20442f38ad601b204fc019013e0bca152c56b0d39007e0cf801e813f0a9400c814b013e0c0e00c8085055a00cc5f9856b1e52004c3af828503d6101411e80051a8236840b087b3096a255c3d283bd0c4e0aec31242a58032052c152809f813e028416888d2854b0ab400c8511029602141e5846d00660a1400b82a5001609c428485a508750a96042823d00660ab400c8511050a08b403681eb000a005c3d283bd00060e1c2d7862080db1d7c2d382a5003602342e2830300d90f2e156851100660a1411e8005002e0ac415e83cb0b5e002c4ab87a5062601b40f583dd1b9101b62d7875f054a006c046806d0f02160412c43dd8c9e372a1e5c2e107b90ef61de8de283d710e415882bd1b7d021600c82ad05be00cc142856b055a)) (q (ReplayFast.packedGroup 6 0x3b147538f0301fa3bfa1a7cb0509be2bfa179c3f507c62cc207cc0f9069e0bca24cc6a70931165e4fa83fb16e116565e9860707b60f6430186868a9b3c146f7844b1e1512460c284d4883712441df407d80fa39420d2c41b0349136e0088984898327c45b644998d5e1adc08843998c0e2f4c403436587320d920e0cbd30381125e6fc83351cdd0e6624b8e6d06323b321c7c6af0d6e1aec08842d585aa0c2215dc2bb0c4d07860f08b7084d709ac54541e196322d7c596871b16cd06b611e8005036606b413081e086b30a0c79d41e1836606b40f0432f88e2267c4738a47149a3d3451842fd88a6136a058c0b109310a86150839907062c72086c4c10219063e5e9864b1e2e063c4ef82fd06b10c5e5d480e717b50c566bd80e71ba50a86489838f15dd0886110832f062e3832110ce27062a3b0a032c0650542153205cc0b9025602c205cc12b093102c605c80b1028e3e3a044c08904411536032854c8b27002c3d5458d88e20a3c25c458b93be13fa013c8e9119e23b401388e28b0b166c47443ef89d60fba047cf8117a6023a2bec31d066a382a17ac2f507150a86150821a8af30d4430d8356872b049c02d438b87160e5483d456d808e08c22b1c0630819156e08383088ab311b42e14487802e121a2abc09906f9153633d821a8a8309841fc439f807e211a1cac3970a990e2e1ca839f071625a2085c10b07bd0cde19b8e488a371504773851b033a376a2aac15f152e0c3214ac6f9052a0f622a9c3f516e115460cf8da48a5f2ca41f389ec888b11142978a7e8a9f0fa41fd83e716610d3e1a789f48a8b2d241fa8afe838b07144e683fb160513be19983191d8d07be57b8b0b160e273c331866509de07ba134c4d104d107161f981c48a871b4c3638b708a8315046f3819f1b4515060d0819b1c510646349868f032114fe35f86e303b514d60ea89d88a5f150427e411f8b4a047a141c283096d11f62388520820f041c23e452b88e2170a292c2970b85147623883a10b850bbe347806305dd145650d851514450b5e16b89208a1b3c5c063cedb018e14342248dd68a3737dc4658e208a33002c13a88ca85d33e6c40342d58216041c16a830685af0ba416b40cd9302033228bc7a90d7d1456513802713310b5e16b8ab28a27255c0bd42bd8dd21afa159c2b3057a0e8c4ae4055802e0152286cedb1ba900b62dd802c8a0f1b6401645038db21a6a0c8c40303210e361c68666898b27dc16d89c0897f12fc17487b4874301840bd41a7834e13144a541a78742069a0adc15b0b5113de0c1841e89d325244ef909a871b0b6c503838d127d138e16d8a1689c3282c16d8a3c89af195432c81db0d7d0fa64ee83e913f5131e56682db16890f464d28a5314b60f4451a44c58746295a25fc7b505ae271214bc5690d260a5a248c721096d113629e899687e3153c263437186e20fc4730844d1b5d0fc6224844b1b690dc66d98e5f089e39a21afc37106bd0f2e1f883ca86e30fc41b8406d88e201b20ccc4ed0331032e36880ca87d719141f54267808e1242132c26504cd11e633b8478854b0b0c1524189801606221b9c60506e501ae33a806a80c708f40314419806a1062215c6cd0bc90e462db80170721106e20d842a89771e3c424433186620ccc70f44b98f22239c16c8a0c892f0ccc18e8e44875f005c1d7806685370a6c109837689230d043ed85410471123637684b6890b36141408ef887230fb41c8858289033e3426d442b885627d2086c10d149511f6085803684cf00141338ba488f30bfc1ed426584ca0012239ca31148a2904506860d148d116e0a183ec88af35f41408ee288ab005c1e6444781b20492220ced7050235ea21dc0d705550f3e1e78a62887310ec21c443d9e2e0b2221dc3fb07ce28da21cc7b1134d10ae2788b7083df07bc215443192de2c3c57c81f507d210ae36589b08853241403f42b1819e0ac207ac0a301e90e261c48d84883f0234155441b8a3a410c0d243899df239641c48eee84e70a041398e6a881f00e449b80ce87df1b243458fc68223044401e43dd87ba29ea013c3ef004d023e0478440881b098412a43f9815a02cc01543e5899613fa00cc01700320d5a1eec3fb13550f2e1fa83f313710ef611e825300c700140314019825e00621c9ce591b0a09ec77c438787e20fe44ea4163882a058a1bdc3e507ee276a170c4eb05c10dce1eb810b06190dc61f283f71395061e1ef818705820f6a1acc67d0f8d0c6e0108b8e862728c4523850d14990c0e01f813285e72d0c07cc95501f10b9617982e514750bce4e4899e85cb293c27389a085c7033431042e189e22682159c39505650b76320858285ab100401b42d3808601ea168c287028e0efa167c53d0a92188211ac40107a608d215ec94107322532159c3a11225049610281251f410ac6066806906a90abe1e6849c853702641bd413f81323f62096c13f0ea64122092c12d02490a5e0ed85c084ef079c0a5c04308e5013e200803d009e052a123c057061108d601b81070581083e2b480030c51046e08d80c2810b006c04241e383a2078c076420d8f2e263206ec02101b9082e130825083fb018c05541eb808e3c9c21041e781d603a401b41c389a6122a0c8c099007905864d3894f14b629544798a3e82af168c0a5c677043504462f88641043503ee46d891f0f0e) (ReplayFast.packedGroup 6 0x27c1f289e0813f04d403bc26901e9016e145858709ea078c06f82ad061e0e9412c801b00ee01fc2848f9b00b6131a04dc5bb00960b0c14582c50fea13d40f185a7042a0ab4232811d01360ecc36c8409007a05ec339867113c203e450c83928137012c3fa82c305160b14232811d1e2e16ec12d84f503c6037c2d38215055a059c066809b02b205bc0b883ab0b9e02ac2c0817b098a146c516811711960dc4315409b8b760a2c12d84f503c6037c15683bb1dee12dc125836d1f161254230817b00fe026c4f0825701f23524134809e82cf16ec145858709ea078c1d881d7096e04844f080bd094a3d4430383551f1610a2090c3a10d2e0e3a04fc05b013e2a242fa8f04813f08ec6b0405b81f20dc42a683ff0be9012e10482c70242059c05b804b051603841dc404b824208240b380b7016a02bc02d82c7055a06bc11e800511fa037c00b80950702119407480eb1eea0a743aa84170dc6061c0ba90c704a609641aa825b0762012c27783d70eba142401e862d034a1eb426284c1013e131c21a854303461eec3dc842b0fd61e242c4865108a2080c0c841af8412059c05b80b502de08f400280e901d60c0a0c8c1f31ac211246ae416784120644090805b04120b1c0b3823d000a23f414e86e3030e431c12c83550036007402e870f088a155422f86b12075061e11e800506da14fc13141678412016c0d781868243016c10482c702420a2c0708167038e0b1c04a80cf00c202dc2d985bb002e0ab423280e901d63dd415d83550bae24ac34c868f0d26044426982e5072611cc2a542bb816a02bc08383a914ce0544168866d00dd071e02d816704120b1c090828b016e02d40b78219067a0d2c03085bb002e106c32b81c70bb50646163819082cf082416381910243016c1048017058e08f400281d70242018407480eb02ce0d5413181070cda0ea4037805f04d6056c1d8824d096e118430084a482cf02dc11e800502de0e7a090c20900b60484806801703ae059c23a41d78d1e1a4c30e857e82cf06bc11e80050b6616ec00b82c706aa098c545839b184e059c1d883b3096e120c24c84a4835f08f400283948243016c104870f1786061c11e8005002e06bc0eb865b0d26048425b41d7858e0d541318259135a152418684fd1f02309c0eb845e835f200c1d38250830f2f0c0b7884680b708240c3805b058e0a2c05b802483230a2c012405b8412061c05b82c7032223f402d88fd07e20af428584d080b708f4002805b035e05bc0808105003a08f400280ab04aa0eb430941918412061c05b82c70b76108c15d900d002e0da422e865b03220eea22ec0b7058e13421b4c36921610aee10482c7030e02dc2dd8423047a0014089805b036a06bc08280ff007e16ec11e8005070211d422e851f0cb60aea28fc0bd094a240436b85ae884712d40b7900d047a108c349862703922a540124423804a1f041d590b104d10ee61c08028830f061c0518209055a0b1c0c3850908450d8e477892f01fe04040f3418784120b1c2da81870bfa17e477b83690cb642c45e986730a02140a0c3c5fd04120b1c0c3828b01c2267c1f98a1e830f08f410482c7012a05bc06781710bfa16ec1c084b507720eac2f2846501d217e417681070ab60c14336898117a6061c36184c101f2147c3dd8751098a0fcc489836315dd17e62eb8a188bcb1c3c5e182590a921fdc31384d184d21f021dcc095019e0ee41b4802508ca0b5c26880cd8d26033431345b58516056a104c209059208940ad43e39de637842258ee68477399c11d8e6a84131fd427a82c90412179410885b50eb215ac1c085bd0cf60f8a2f2c20905921fd427a83810b9e15ac10884b511fa2a14371806507c7198c2fc42098fea0b2427a8f810ad60e042ff875913c2173c0898f6b212617bc26e83990bca12a42fc84c104120b6c30283e3162e1e844be460592e21e8457842099fea1eec38c860507c62b1c104895e8c0b256c3d08aa489f32ab41f18ac4873312dc27c83990775180e16d8aac8bff1fd427a8f81143217f61c085f98b3613022facefd0d0a36322f9c74b170917c61d580aa8bdf05bc0a245eb82de32722f2c3ab075a13e22edc461046e182227cc4f9096d0dfe3b0837e88bf117c23a45b58ad6011c1a38135026e278408285b509fd16be48088c7037223fa18bc5af000a00e418b802e839f075c0e781b68bb30a2c1d680aa8bab3a1c6c28ee71d42043c77c43cd879a3f6a045c08b171d16be200866287fb0ccc4658f06868726741fe8a3e82cf09440b3805d08bd06c61a18f1d0b5e112c0d883211d79171e2e3803c8917232c24585ae89df041c0af448b919613ba05ec6a701790ce619c8bea8323064425b431b89163e2418d84d2824315a42d9868f0c3a11d409081108aff018c23041918ad21c843f785fb17f611842d9857f0321174e2848b370b9f05bc03345cd9d96112c6e841b18de637920d5c1b1035600da12bc01304ad0e661cc87ee8b8f018c2ef45c58d22180c33f45bf924a0fec46d421f8126087a2dac8fd14fe0bf22d7ce511d760c8477545ad8c0a40ea1bfc28706fd153e498854e8b4338b40cd8dee8acb045c2b285611e0d153e72e8a891dd510b62a78423834a0e4a111c371085a108c11185610139046608c8f8c87270e4c72c88cb1dcd03f66ca8d771b0a35cc07e8d908b3b)))) (q (q (ReplayFast.packedGroup 6 0xa444828381067a01fc4ef80f902ce03ea03dc07b0971025e06384ba80fb1784156801709760dc42a682230bce09d439681430dd60fb42b7858e80f71fd4034804f025612dc2db85b10226082c14883eb047a0e0404b86d1016201f403d82d901762aea058c1af1191025e4918b6f12ce1b5c16c871720ad01f606a82d912c604b455e407b85b2258203bc07d1b0901ae768844f1ba501a625c87f508c6179c2f480970962013c03d8381075605bc0b8806b00d202541638bc3019e0b0403b4069870202c41618285062e03c403483910d5e042a078c0f107b61abc33b839081e314240f781a5027203c2058c5090702096c156828b0592071478b840f00ee0da4160829f0f4608d2035c16b02e205bc1d580a3012a0b1c067828b035a06ec0c181e504d201aa051c16f0ba606fa03dc0970fea118c2f385e9096216c42db804f002e0a3c14882c301ea01ec0588f9d0a12028c08c81c101f20a8476a411981460f64110806a80f7005c14780f5047a001414882c7058614b40b6807b060a19a403582a101e20bcc18a40f5827e092c10b4097812e013c1e087f5012e03d402782c3050a11b41cc40f58fea025c02780170bd2179c23684b705160eec11e800504960dac22d40978fea013c08e85b10b6e03d47cf8239156a16342bd82b3002e17a42f3846d096e0e3c08881190146025a07ac7f5009e04742d885b7002e17a42f3846d08c609f42c684b7047a0e3c002803d026e060407a81858656287a0c0c0110026110c0eb8250826f13fc1f086750dda077450f411d8522089c16182c70239024e0df85352146024a08ec7f50b6216dc027858d047a001400b85e90bce11b425b838f022203d408c8af5014604745e9835901f225cc76a411d8dda25cc0f2819d062a088446a4119837e14d41f08245094903d609b906b0709025e18a84410b0901f60738de0809f013c19185b9009501be1738180809f013c25c406b80de0c92027c06b0646012c00b86df095e148c1d983b5075a192402782c7012a033c02582c50bc2096c1c082ad0bce00f403e80f504d20b040e08373178606ec0f4809702322d9c5a184e516e10466183843e812f0e2417485450aa6119c7d387d10f721dd43c484511196025c6b040f5921e0b64556406f960e2bfc2758b0a809f0464161832300960a141d985b700d6005c36f84af0a4612a41da83ad0702179c2c18391009e01bc0df8317007a01a422980f903c203d408e80fa80df13fc59b85090cea06dc0e8806e823301ac191804b002e1b7c257852307660ed41d6838105920a2c11e80050bce00f403e81bf01ea09a41ea81e480fb00f433084dd07c2079413482b9086101ae191804b0b62005c36f84af0a46118c25483b3076a0eb412d8381055a044c09a8257088601ac02181b5058e0b140d482fd20d612441ec833509160bcc03e406b8096118c2d88257088604d408983810bce046411382c3050a061409b83910cd201ac0f0c33505e6166c0f0411984ae04d408982a302320cb4248835d068a0cd65778335160e1e844b6434586ca06c4249432d87c201fa191c01706461fd2192c2b9160d0c8e2db85b108120d12180c379065a0ca41928e6c839f0c041914093839e024a184c4d7218d0c1e26f84eb16d500b62d9869700590ae658581f115ed06860d084a48013076400442038eca0caa0ccc1990405061619e85ee811f3c5c0474131830a04c2122c5a30b89021e10a8086843f114c2404217842e0ae20e5c043048900260e5800883e717242e5872883bb0cac2cc8e4080930d54024839c83ab28b414081f30aa2378a0d0c1d503ba087a0cfc19d0342067c6cf40238046361201dc0130075075e25b81d71e75042e184810b060d06767098ed5033a374a0ebc1d7096d0e1607f84a4860b040c2cc85ad06090dee1bd8384869f002c29b403380663ba219bc5a70e063fda19ac34f160d0b460058a72836306c416883708663152431f8946851308f4144432d9cb20cb477d432b86620cac19a83c51bed0cd619483271bf50cc619b83311c9e0cd46fa438f8d4e0e3a1cac93f074628521bcce4b1da9055e0ab83de86570cac192832d1c4d07160e2854e844308844ff4107820e0c12101c53b0405060646b891b07ce2372049c18101250a5681d8986843711e414a824f04350c8e78d802a863308f4002833e85fb0cf42f540bf817e247a08bc565022e39942ae8e6285d30ff424b42e588020c120c6c18d05f90b46199831906f1094e12989d28577167c1f382db15850a7616d89be84a70b6c4dd423b8986241a105c2250515082602181330762366a101cb4f09ce2dfa0f9c19d034238920ebc7ef05d20a0a0e3c485145a0a042d041af922a1de448f40bb83ee02ea0c8c4f50155059e1b2818701ce059a0c3cd8d07fe35820b3cdb51bde14646f34163825e058a09cc11d095a388c18e8e0e823b12b419a83231d7d0376367865080f7201403d80dd027103361e9820a813f100c1db404b8096026e23787f480b706f47bf841e8097056c02d83ad0766026c02582c305160b143fa84f503c6169c1c088fd07e21afc2ec825904020074402830900ed016e04d804b05860a2c16287f509ea078c47e805b02e217c202dc04b058a1fd4161809b0b4e1afc2328f1711fa1b8c14584f503c60e0425b805b07763bdc1b687ef0b8e) (q (ReplayFast.packedGroup 6 0x40918129010209dc057c0e10199020600080b701a901e6255807902d605bc1d583b108e2109c040800107560ec4102808b016603a40f384150326299c08382d1050a09a2045c759000101e60b78001016e1d62013c00b0599003e05e81da800300040ef8005047a299c20184b1004e0464147800f015e099400b81250219003e0f18001801e03a41028119004e02d400b80af021212c40a3803708e212d400082c704fa01e43688a570da6294a03cc17502260254072400f8232003c13e800108e216a2007c2050232005c00080ed001e2fdc136400f840a03b42c380d7088d00060138205084e200c08c852d000202bc07482d30211000601381190a5a0a44401846504b612c4156815901be3f9c7ed84f51e4e01e4007808b058607ac05480f901a600046bb80fd1b0a0c446be4001806a000431586fb0abe1c246f790a91d65034e08e8edc801f009c08c852d084e0f3407788031fce01e479384f50522096c25882ad02b2037c08d81eb0152031c07c82c3023a034c0078d4681a7000437b873d01a6371c6e78deb08ee3782069c0350816112c78480d31d5904767738ec50622167208dcfdb08ca022a08cc027022f11c4025410d948e267c514884f143d027613f854d13220272016c699005902ae3018b08804f12d4013847c80eb237c4da4027821a009c1488045040a0a3c11e8005023605a4238844d0155009e08683b1144212c41458205021a0ec41d5816f070203a481f82590a8e152403a843705aa002c013410d896a11f410280ed021a035c81a410d89620432088c8ad15390436255820501da036406b8587084e04340b9812517e60a42086c427040a03b406d80d709ea078c23880df07560ec408682850b86015c226856b171e3e043238237113605ec18d84d501f21d8c2ea410d8756081407680d908e2020e145844d04b1009e0418269004d020e086808280473bbc77c80231cb104362eb835e81f7005c0ab40558bbe0152055c23d000a1d9c7ce80aa80eb14f403a40f58ce2134a078c017046e140a072c21d069a068c25f40838796020c1ee40e184220f3206ac0170799033614582130799020628b8057010102fe25f821d09da0d3205dcab705b62c4a05cc3a90b0d02c61d480ec814707540e34097818206cc18f409386360ce2041c3f7070d02062268647052d01f617282c080f7039403bca7114de297453a878d14d901be0018069801623d202cc56b0de1009e2cd8a76803f076c2e3400f8896003a001c02700b2007c00182bc80b3000c00f90c710ea0094001c01f00b2000c25c828f047a001410740598972000c5014049877a1632001c01f0cb6007c00185690c4218942f485e7039208f41054003803e000c1a58a5e8007000c52f801e800711b4001801f0ad217a42f383490cb6188417182b10806076404a85cf077d000e00f80490802005c00183ed0cb60b3a027c19900b1012600f83490092038419740498bce17a400f8569047a001432d82e280533d7421e401f803e009e2dc87f4803f01a400f87f50b6209c47cf82c30b6e013c00b802908da009c5e9859509fe0124473806f0fce03e41dc810d1e3d01be25b87e3077e0e3c2528f1f1dc203e2024c04f0fea007c2d8806904e200a423682c3004e2f4c7cf82e709fe02fc24280490fce16fa024c7e3077e115a013c7f50b6201a400f82711f3e01242848027034a01bc24240278a120694013404980d21fd4014801f045e16c41388f9f058616dc027801700ee12dc3f183bf071e163411e85e90bce012400281bf1dc2049c25281d3012d012602484fe80ef028c05c4049802e12dc1df838f0b1a08f42f485e7000a044426684cb034100a6034801f045e0b0c3fa85b10b6e005c04c802905ee086c1bf402980d21fd400f85b104e23e7c2db804f00520122013c027087201da024c46d002e012428481a5065e071c1f4848480930d1c1a08f3b027e12da014c0690fea005c00f804f131616dc2d88099045e09c47cf82c300520cec13382fb05f216341f6824f08da00ac04984b6805311b44c585b70b62026420182711f3e12dc4848155068e06fc27f84a50bd2179c2658110803f1fd42368069003e0d5c1c0830f0fea013c1568017009201ec25580810a1201f425980f9005209cc0c3408180d2007c00b804f0fea012403d84ab03fe118c040818f09fe4092040c01f0fea01a41ab8017009e012403d80a3012a033c0ff8355074e0e042f485e702be05fc26e831305ce246448f81f1124901ee1aa83570b6216dc25b83bf071e098c17d8390809301a400f835505da0d5c1c087f50b6216dc02782ad002e082c3c28803047a12dc1c7807b0a121d7404082ff07da09340d28049058a09ac2528393027a165c7d387bb0ea20d844eb83fb163d012600b82c9053e0122040c07b017501f6284842c80f7013c0348803096e082c00f878506aa1fd42d885b7002e01ec54587f904d60a7c12682c5009101ee2db85b1002e0e3c03d85b70b62005c1c78483094901ee29a84a4803f1fd4236806900f601f404a8bc31fae020c0408847003e05bc14c835080fb1fd403d8509022e01a402782c9016202ec200807d02de05b41a8858d05ee033203ec2c908020c3c25b84db01aa0cf41df89df09d2055407c85e900f903562c6879f04a102ee28482ad085902c628482ad1006) (ReplayFast.packedGroup 6 0x1442007c02b1aa2308c6d380e70082003c037404180f600ac02583810ad6002c0628fcf0b86004c19d8f110ebe01cc2eb8e09078611f447840078abe001a01cce2f005f1a1471540078a62001c20c402b9c3e10147134027847a0014387805d00be1042012cf3b042e1092006c09b004e00340da8043004a000448282c701850096006807b0091003601381b5012a0a6403d800d005604143bf908700020d4410480248057001401c80950992062439787d50ace01040058027036a0a64006802f005601cc678824107860f2464c402b8ace00ac1998232805700ac30a402f800a00e404a84c903121cac3a28027036a0a640068d2d19620c840178ce7012a0a64658800d1a5a009c0da804302de04cc077875b07860f24647402f99ce32c40028351199e0d6c203402b8d021422013c02f012a0a6403d800d004e0d9401580df124e0164288402b801a009c01780950532132401c856700550166025835080570d940028a811775009e356800d0d6a1a6c04a802f099200ac01c807b013e02a402c80270be602dc27887f280b300e403d802b012a00bc26486ad001a1ad434d800b00b22b6a054c0390056025401784c900162a2204fc00b120208ec02cc4eb151100be03d802f00930b1c288402f8fca025414c807b001a001411e80df00020124017838120f20a3c054402f807200140178cb718fa043c5d0402f80721ad4356869b005e027c344805919b100be0178004813f027c64c8c7f063a0d1c05d409f800a100416583c31595012601c80050fca324416580df1a62133c5dd402b84b605941218264801b032408d800d004a046c35a86ad0091003608d80ed0056046c000800d0152027c35d81ed061e07e406f8005080202dc21c8c371752038c540400d8236000404f80df01da0ab4006402b8236000401580ec813f0d2c04f411b8e260a2400241198a8e14f40fd8002810f1d6427a8587010d00360028c33174a038c0064117803a0a42019c0331da104560b183028227062c7c0411185f60cc2042c085011100fe01f81110a5e0dec2dc82ba807f00fc238829d0b3d04461fd847e821b36ac5448dd4820f16ec03e80170aae04d416485b9020e252484d813b0e7e0612083c2b30b721384063873f06560b5a07ec8cd0fd21f02039c07305d603f2039cecf00e6391c2b082751d8e002c0bc872d0dd60bc476440fd80e6391c767800b1af21a14764407380e63ae42028ec280e73b3c07e8ec3068e38440838f9f1ba2066c763855f01ee08c4009875f1d220adc0398075021a037c037410d837e3b1c6e88d7900de106425e811f0b9904262388002820f32ec07f40fd997603f407fc01d00dd03f67e780f780f6012a076c47d05bd03a61fd83f5133103961a18a1c81c315f451c8e1e81b30a0c3f140d78db20bbc283407d800602dc3ac8003016e01f434c80d480ff0e2c063407d800602dc03e869701a901f600b8003079e431400180b7040216e402585b30b7603b42c381e31dca1a4403e8047156a3274147829b067d01f605b820101da3b9434884f503c6161c12b80170b7616cc2dc804b0a0e04c404d807f052240cc2b186070206155c53286b700f903567728a628093100c3898048813711b404d40d188de000a066c0ff03cd02d607b80310aea1b9c3ca81f30e522c5423d843301a21162059c4ed153501d6481847100e902b62d283c68153100c3f1408b85ea0aca03dc47100dd00fe4df82d911b1007600e8471007e01660258058807f007400483b308e2005c01f807b04020eb408b844d015100fe00080e901d628841b181a9007e15041454083840213d40de407b80120ecc00e80010269002600e811701062fcc23885c3001200041dd807b040211c427a8587051606f411f836d0d2e1a4400f407b8002020c00e811717e60eec23784710b86002427a828b00163bdc1b6851300aa000401d903508e2170c7c08bf308ca2e3c7a881b100f5020e00e80170012020c093812f055d020e00e8347074a000423884db0096020a043c201037a049c097808a805702dc09a40098056005c00e8043000203a40758363001200dc0568287077500ae00e80e901d600fc1a380170086000414580870296098401583f91209021e07480eb007e010c00080b70265009e00586f5154100760438027126600740138117010e11c41458057089a1412013c01d010e09a408b8471004d0076043828b01660d541d2811708e2015c22682590022006c00e90350cda0c3427984f507bd02ce08b852a815306441454087801e0b1c0364075801601d2036c47100f10156238800b0a722a4a007c4f5097a0a14108847100aa0ecc112822d0676170c03684f51f1611c404385290a4e003c2e04087866e13d4000847101be12dc16e85c10b4a0204154800b01f215cc2ea408182f6140425080a880f3002c088405588e211bc232811700f2195c32e85c3089a15ac0ed805480f30a14000847100ae11342b580870731019e2b88590800301e40ef8005047a00040338123002e020453383f880cf01e400081d900ce02dc23e800100f2076403381df1f420ec404a8a21019d02be819858a811711540d54079896a000410280790256020424380e903950206000849d09ea035c06c83ae80f3022c00080b708fa01e40008bd1052204540238123010202bc0a483f88103))) (q (q (ReplayFast.packedGroup 6 0x149c029805f0b6616ec00b802d0006000403e84b700b604d4013820d05b60042001c00300bf01e4029c5b900d1003e1948327001d013605b80d480971a84535404982a2053405c4045884224d40c640318432123c01440279c2a38746a580271b3e039c140836700a6385a013c0271bea352c70e827b0ace0a4400584b901be25dc70b402780ca01142b582c71f3e255c0338049051e1abc3f6802701d601341ba804a804f1abc013805f0a2200c418c406580ca367c70d803b089e3852032ce151c360194038846300d50196032806b9eea01ac70c40719c2a386c2e180050076030422484651eea3862034c47100d100fe23880db007d00160378005016e01b2004c4130a050016000809b0eb2020c27d849d000a01f406d84dd000211c400380570d2e1a4434c8bf30bba0a543ed803d001601dc720801d001218ec1e0406b889200ea033c5e90d2e170a032c465000500c61ba836f0b190046008847102b5006600c8975070625b200cc39700e1004600c8031002211c403c800112c207d456b8067155a0e5c47b87690f7e2b343bd849f0a1e27040328ada80cf11c403c8875003100462388079003221d4238807900022ab427c83f307ea270456d8201016e3ee48198145002101960988ad2806312bc56a4019959a00642378ad4803300044b08ad9074607d4238859b0ba201e454a87bb0fd6006400e860b01ba032c316869f15760fbc1d28adb155a13e43398735007a270434a8201016e3dfa00cc00112c22b641d18a9508e201e406f887b10fe2b5c12d803115a2166c43e8a030e9a0a4414784f9157608a411382490316092c79d81cf003100c60fb81410c5e1b343a180f31f861eec3db80530fd61e2c0a0862f03ee03cc05386cd208206540dc8fc30bda162401880b50bc500160028086803b001400e405f800a025a02ec0050611016e00281208037001400d4059800a0e82028c0050a49013600281e6809700140fe4049800a0282020c00502bd00fe002804c807b001401e4021800a0082004c005001100ee26384710212164a014c02906a900e61878a21065500a60148352806b001434c8308801b00440014005806a025400680cf000a00a45104005806a025400680cf058e001411e828f01d900d60f1806e806703f40008972805f014401a855f0aee019a014c347005200bc163875900dd00be036806e805300cc0148349005e01ba019c2c700da0302017c1e3003900a60378471009611f2011c663044a10e2010c847020203345e1401f802e044a003c471000d006e2ec82908033005c032401381a21562008c471000e0b22004c001003a0eda003c0090b8600640048af5000e002421780110b0e012c15682a5003200a413e801b0c92104c235801302ee029400f86e1034a0e22009c019085e0024152804b0022004c13e80010719004e13e82ad002600841fd84be8043138c52c401f81d2289c1f989a68037000413e82ad003e126c159801301ca006c06384691e2d007e000827d0fc6006c234850d09c1006e00d9045018d006e13e898280273b547688e4900d62a22003c0090b4e10bc00880010b0e078c02582ad054a006401480df0526426c155801300360224103827d0872007c1e8803300421f8c063810d1dae001c6bd40218002002400885a70556006c217858703c60224103802900320a94025801304fa10e400f802f0042037c1bb841d06160c3c0b0821d05c2008a00fc27d003e0574017c11904a9007e10182790a2900460258009054a0a42004c0090096002400f80290586006400085a7002200bc33982ab00760cac14882d6805f1a6c36e829105ae02fc1804011801210bc27a8029003e254c1618019000208541a88357007219cc17b82ff02fa140c23086dd04fa00fc008821920a6280c4a4802f09c100fe25b829104a20b7201cc00900520b0c1ab80190002169c48282aa805f1f8c06340099fee19cc00f80290a0600bc01485a7054e006c5cd8b97089a15ac12c852100120a3201bc19f033a37640cd8e1a805f00a47fb85a7054e02343c085210026405c5cd8116803f00bc00f840300522e5c2b581170a41007e01784030b4e08542dd8099003d00be21781e3006e16ec00085a7042a00bc1c7840918b900be01b801f87420b0c34b8691085e00042d382150b0e1194025801f0522097c0178106806f006400085a717360a9c7fb8091066e00dc0428207091e1a3201bcb9b0b4e0a9c01083370122006401b83a1048d00de04686b7094602241038080803300042d382150402006403e8b9b085e13dc1538ff70f9212f401b8013003640cc7bf82570a3a0bdc251811480330a9410080290b4e10bc27b805b036e23f41f885c30096298c14880190ee6149c27f843b0802103405789a30b32040c2128f88805315a45cb80010586012c14882c509ea169c39f80d10d7e00ac3478465005213642c385690072031c3f180d9053500e62d386bf0e7e15a410a861f0812035c1be807e805f012c016402b8b72012c001802b17a2096c000807d01be16e42dd85b3055a280c148828f05860b1c06b84f504ba3e0401f8d7b1dae374c0038ed0805716e410e400f9c5e00ac0078dfb0016000c06f802f1aa100ae015800f1bf6002c03d8d51052200e406f8532805701ec2908c2301fd003e03d8c230056012c0078f9f003a) (ReplayFast.packedGroup 4 0x2c36c865f0c6e03c2005c009001600b400080270006254c00b800d14061f8c08884610b0601f4003800f06a2098c16481030051003e01680030002280c23881a70fc601f42d985bb058e161c14d8341001e028c25f400f85b60e52006c02d0002009c237800712e60acc14882b5044e007c246400b805a11c4004800100fa002c163802100720034055400b801200b40018471000201f42d9802b018e110c19c808f120a00dc0058a0302b5002e2388807001e094a004c02d08e2002c2e180030011002e07684710b86002c02a802d000611bc0028471153a096c00084b7092a00b406f8075016600bc16d804a805f3b8c6be8edf0ffe3b72016c0f700d900a60008846804f000c05e401d82a602c2007c00f0441006e137802e801f003c070401984b603b200ac381011500361ab8279002a011c021800c802b01bc00a80ed008e010c00084f5003a0d2c09a8201000a0afc00d8624802b03b40238290802301240ae40038002000c00280070d2e1a4434c8527052a0044013846b091218e400c8471089a015c2808001002e15e42b585c10b4a00541158031008900562b682310052005402040278002000c25b834f0c8a016437640118a4e000400b8011005a12da008c0070d22149c14a85bb0b66000400180170952016c37689728007)) (q (ReplayFast.packedGroup 3 0x39f4771801b1af9002e031847105ba12a40308a908013000c238805d002e16cc349846f0ad200042a485f70c3217ec01f84b714ca053c0e6801c800711c400183f1032e23f40048007001a29fc007801300160b1c27a80fb0042096c011801f0099008e28480230552013c1f1803a80430024005800d08e2000c47e82c709ea003c0098a7f07e2065c016801f13c216a40d2803b013a115a00fc4ff043e16aa007c02d0952129c004800308e2003454285bd0b4629fc47e80010dc6002c012803d058e1284599803b018e00cc50187e2801700b4005400d805a15ac005c29108e209f42d4400388ca00b400180090b76) (ReplayFast.packedGroup 2 0xde00b4000847101be000c2378035000e170c02880ad000a195425b84950c8a12841a78bcb01f200640174007855a000c238802d006a11bc23280070002037c02e8693000a1a3c00b800908c2018c147800b012603d40e184b701f2192430f800d0022042a006c01501a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25601 : (runProg 6 (evenMask 217) (s25601,get4 s25601 0) p25601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  intro h24 h32 h42 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s25601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R Z5193 u87 87),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6118,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2953 113),(R Z7071 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4344 u42 42) u87 87) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z989 24),(R Z5354 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2107 u42 42),Z6304,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3177,(R (R Z7343 u94 94) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),(R Z4809 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1273,(R Z5554 u102 102),Z1273,Z1273⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6554 u98 98),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3359,(R (R Z7745 u98 98) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z646 79),(R Z5024 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1394,Z5868,Z1394,Z1394⟩,⟨(R u113 Z2635 113),(R (R (R Z6829 u68 68) u94 94) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4032,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z888,Z5229,Z888,Z888⟩,⟨Z1783,(R Z6160 u116 116),Z1783,Z1783⟩,⟨(R Z3012 u106 106),(R (R Z7118 u94 94) u98 98),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z267,(R Z4604 u102 102),Z267,Z267⟩,⟨Z1058,Z5412,Z1058,Z1058⟩,⟨(R u108 Z2218 108),(R Z6406 u94 94),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3241 63),(R Z7440 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4886 u42 42) u106 106),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1297,Z5647,Z1297,Z1297⟩,⟨(R Z2477 u44 44),(R Z6618 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3460⟩,⟨⟨Z691,Z5069,Z691,Z691⟩,⟨(R u32 Z1412 32),(R Z5978 u68 68),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6890 u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4164 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,(R (R Z5285 u42 42) u106 106),Z934,Z934⟩,⟨(R Z1919 u102 102),(R Z6200 u99 99),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3061 127),Z7215,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z297 u102 102),Z4712,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1108,(R Z5441 u87 87),Z1108,Z1108⟩,⟨Z2313,(R Z6452 u94 94),Z2313,Z2313⟩,⟨(R u127 Z3263 127),(R (R Z7585 u94 94) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4923,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1322,(R (R (R Z5797 u42 42) u102 102) u106 106),Z1322,Z1322⟩,⟨(R u113 Z2527 113),(R (R Z6720 u68 68) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3521⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5095 u42 42) u87 87) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1446 u96 96),(R (R Z6020 u68 68) u116 116),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u118 (R Z2802 u102 102) 118),(R Z6935 u94 94),(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4262,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z973,(R Z5315 u87 87),Z973,Z973⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6250 u94 94),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z3124,(R Z7253 u98 98),Z3124,Z3124⟩⟩,⟨⟨Z354,(R Z4769 u87 87),Z354,Z354⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5502 u87 87),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2351,(R (R Z6498 u94 94) u99 99),Z2351,Z2351⟩,⟨(R u127 Z3296 127),Z7663,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z579,(R (R (R Z4959 u42 42) u87 87) u106 106),Z579,Z579⟩,⟨(R Z1362 u31 31),(R (R Z5840 u42 42) u106 106),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u49 Z2545 49),(R Z6760 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3613⟩,⟨⟨(R u79 Z753 79),Z5135,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1499,(R Z6064 u98 98),Z1499,Z1499⟩,⟨Z2859,(R Z6988 u94 94),Z2859,Z2859⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3976,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5210 u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6128 u94 94),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2961,Z7081,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z232 65),(R Z4360 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5360,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2128,(R Z6312 u98 98),Z2128,Z2128⟩,⟨Z3196,(R (R Z7350 u94 94) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z447 65),Z4814,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1285,(R (R Z5569 u42 42) u106 106),Z1285,Z1285⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6566 u98 98),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3375,(R Z7772 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5037 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1398,(R Z5915 u98 98),Z1398,Z1398⟩,⟨Z2658,(R (R Z6838 u68 68) u94 94),Z2658,Z2658⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,(R (R Z5240 u42 42) u106 106),Z903,Z903⟩,⟨(R Z1789 u36 36),Z6172,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z3016 u106 106),(R Z7133 u98 98),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z272,Z4628,Z272,Z272⟩,⟨Z1074,(R (R Z5422 u87 87) u102 102),Z1074,Z1074⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6414 u99 99),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3250 127),(R (R Z7450 u98 98) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z496,Z4897,Z496,Z496⟩,⟨Z1301,(R Z5679 u102 102),Z1301,Z1301⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6660,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3467⟩,⟨⟨Z702,(R Z5073 u87 87),Z702,Z702⟩,⟨Z1424,(R (R Z5986 u68 68) u94 94),Z1424,Z1424⟩,⟨(R u113 Z2738 113),Z6902,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4194 u87 87),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z951,(R (R Z5295 u42 42) u106 106),Z951,Z951⟩,⟨Z1929,Z6212,Z1929,Z1929⟩,⟨Z3071,(R Z7227 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4744 u42 42) u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5451 u87 87),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2326,(R Z6460 u99 99),Z2326,Z2326⟩,⟨(R u63 Z3267 63),(R Z7604 u99 99),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4933,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1329,(R (R (R Z5801 u42 42) u102 102) u106 106),Z1329,Z1329⟩,⟨(R u113 Z2531 113),(R Z6731 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3560⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5102,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1456,Z6032,Z1456,Z1456⟩,⟨(R u63 Z2808 63),(R Z6943 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3773⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4288 u42 42) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z977 24),(R Z5324 u87 87),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u104 Z2065 104),(R Z6258 u99 99),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3139 63),Z7268,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u104 Z383 104),Z4780,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5506 u87 87),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2358,(R Z6512 u94 94),Z2358,Z2358⟩,⟨Z3319,(R (R (R Z7694 u94 94) u98 98) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u108 Z595 108),Z4966,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1369,(R (R Z5845 u42 42) u106 106),Z1369,Z1369⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z6768 u68 68) u94 94),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3618⟩,⟨⟨Z758,(R Z5162 u102 102),Z758,Z758⟩,⟨(R u32 Z1504 32),Z6080,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u118 (R u104 Z2899 104) 118),(R (R Z6998 u98 98) u116 116),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5218 u87 87),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6136 u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2987,Z7106,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4444 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z5386 u102 102),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R Z2134 u106 106),Z6334,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u118 Z3211 118),Z7422,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z455,Z4821,Z455,Z455⟩,⟨Z1289,Z5584,Z1289,Z1289⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6588 u99 99),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3417⟩,⟨⟨Z671,Z5049,Z671,Z671⟩,⟨Z1402,(R Z5956 u68 68),Z1402,Z1402⟩,⟨(R Z2671 u36 36),(R Z6859 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4096 u42 42) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,(R (R Z5251 u42 42) u106 106),Z908,Z908⟩,⟨Z1879,Z6184,Z1879,Z1879⟩,⟨(R u63 Z3025 63),Z7176,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z281,(R (R Z4657 u42 42) u106 106),Z281,Z281⟩,⟨(R u24 Z1078 24),(R Z5427 u87 87),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6426,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3254 127),Z7467,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z506,Z4904,Z506,Z506⟩,⟨Z1305,(R (R Z5692 u42 42) u106 106),Z1305,Z1305⟩,⟨(R u49 Z2514 49),(R Z6690 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3495⟩,⟨⟨Z710,(R (R Z5081 u42 42) u106 106),Z710,Z710⟩,⟨Z1434,(R (R Z5994 u68 68) u99 99),Z1434,Z1434⟩,⟨(R u118 Z2783 118),(R Z6908 u99 99),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4228 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z964 u87 87),Z5307,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z6224 u116 116),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R Z3094 u44 44),(R (R Z7238 u94 94) u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z315 15),Z4752,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R (R (R Z5488 u42 42) u87 87) u106 106),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2338,Z6472,Z2338,Z2338⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7633 u94 94) u98 98),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4937 u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1336 u94 94),(R Z5816 u102 102),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2535 113),(R Z6747 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3575⟩,⟨⟨(R u79 Z745 79),Z5109,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1471 u31 31),Z6042,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 Z2820 63),Z6970,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4302,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z981 24),Z5332,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6278,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3153 127),Z7294,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4787,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,Z5518,Z1254,Z1254⟩,⟨Z2368,(R Z6530 u94 94),Z2368,Z2368⟩,⟨Z3326,(R (R (R Z7702 u94 94) u99 99) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u108 Z610 108),Z4976,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1381,(R (R Z5849 u42 42) u106 106),Z1381,Z1381⟩,⟨(R u49 Z2595 49),(R Z6785 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3633⟩,⟨⟨(R u15 Z762 15),(R (R Z5172 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u32 Z1511 32),(R Z6092 u116 116),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2929 49),Z7033,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z5222,Z864,Z864⟩,⟨(R Z1735 u36 36),Z6148,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2992,Z7110,Z2992,Z2992⟩⟩,⟨⟨Z257,Z4504,Z257,Z257⟩,⟨Z1045,Z5392,Z1045,Z1045⟩,⟨Z2204,Z6346,Z2204,Z2204⟩,⟨(R u118 Z3220 118),Z7430,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z480,(R (R Z4842 u42 42) u106 106),Z480,Z480⟩,⟨Z1293,(R (R Z5634 u42 42) u106 106),Z1293,Z1293⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6600 u99 99),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3434⟩,⟨⟨Z686,Z5059,Z686,Z686⟩,⟨(R u32 Z1407 32),(R Z5964 u68 68),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u49 Z2712 49),(R Z6880 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4122,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z914,(R (R (R Z5278 u42 42) u102 102) u106 106),Z914,Z914⟩,⟨Z1891,(R Z6192 u94 94),Z1891,Z1891⟩,⟨(R u127 Z3050 127),(R Z7191 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z290,(R (R Z4672 u42 42) u106 106),Z290,Z290⟩,⟨(R u24 Z1087 24),(R Z5431 u87 87),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2295,(R Z6440 u116 116),Z2295,Z2295⟩,⟨(R u127 Z3258 127),Z7577,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4917,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1309,Z5707,Z1309,Z1309⟩,⟨(R u49 Z2518 49),(R Z6708 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3505⟩,⟨⟨Z719,Z5087,Z719,Z719⟩,⟨(R Z1442 u96 96),(R Z6008 u68 68),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u118 Z2794 118),Z6917,(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4248,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z969 u87 87),Z5311,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2001 u40 40),Z6242,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u108 Z3109 108),(R Z7244 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4759 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R (R (R Z5492 u42 42) u87 87) u106 106),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2345,Z6490,Z2345,Z2345⟩,⟨(R u127 Z3291 127),(R Z7642 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z565,Z4950,Z565,Z565⟩,⟨Z1341,Z5824,Z1341,Z1341⟩,⟨(R u113 Z2540 113),(R (R Z6753 u68 68) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3591⟩,⟨⟨(R u79 Z749 79),Z5125,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1494 u94 94),Z6056,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 Z2840 127),Z6978,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4320 u87 87),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z985,Z5337,Z985,Z985⟩,⟨Z2095,Z6290,Z2095,Z2095⟩,⟨(R u127 Z3164 127),Z7306,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4800 u87 87),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1264,Z5528,Z1264,Z1264⟩,⟨Z2378,(R Z6538 u98 98),Z2378,Z2378⟩,⟨Z3352,(R (R Z7727 u94 94) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z622 15),Z4989,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1389,Z5853,Z1389,Z1389⟩,⟨(R u49 Z2606 49),(R Z6817 u68 68),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3642⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5176 u42 42) u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1515 32),Z6104,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2943 113),(R Z7050 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),Z5205,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6120,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2955 113),(R Z7072 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4348 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z990,(R (R Z5356 u42 42) u106 106),Z990,Z990⟩,⟨(R Z2108 u42 42),(R Z6306 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3183,(R (R Z7344 u94 94) u99 99),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z440 65),(R Z4810 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1274,(R Z5558 u102 102),Z1274,Z1274⟩,⟨(R Z2397 u106 106),(R Z6556 u98 98),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3370,(R Z7755 u98 98),Z3370,Z3370⟩⟩,⟨⟨(R u79 Z647 79),(R Z5027 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1395 32),Z5869,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R (R Z6830 u68 68) u94 94) u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z889,Z5231,Z889,Z889⟩,⟨Z1785,Z6166,Z1785,Z1785⟩,⟨Z3013,(R Z7124 u94 94),Z3013,Z3013⟩⟩,⟨⟨Z268,(R Z4610 u102 102),Z268,Z268⟩,⟨(R Z1070 u87 87),Z5414,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u108 Z2225 108),(R Z6408 u94 94),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7441 u94 94) u116 116),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z486,(R (R Z4887 u42 42) u106 106),Z486,Z486⟩,⟨Z1298,Z5650,Z1298,Z1298⟩,⟨(R Z2478 u40 40),(R Z6620 u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3462⟩,⟨⟨Z693,Z5070,Z693,Z693⟩,⟨(R u32 Z1413 32),(R Z5980 u68 68),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6891 u98 98),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4178,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z939,(R (R Z5292 u42 42) u106 106),Z939,Z939⟩,⟨(R Z1920 u102 102),Z6202,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3062 127),(R Z7216 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4716,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u118 Z1109 118),(R (R Z5445 u87 87) u102 102),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2314,(R Z6454 u98 98),Z2314,Z2314⟩,⟨Z3264,(R Z7587 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z525 15),Z4924,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1323,(R (R (R Z5798 u42 42) u102 102) u106 106),Z1323,Z1323⟩,⟨(R u113 Z2528 113),(R (R Z6721 u68 68) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3525⟩,⟨⟨(R u15 Z728 15),(R Z5098 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1452,(R Z6026 u68 68),Z1452,Z1452⟩,⟨(R u118 (R Z2803 u102 102) 118),(R Z6936 u98 98),(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩,Z3764⟩⟩,⟨⟨⟨Z158,Z4266,Z158,Z158⟩,⟨Z974,(R (R Z5318 u87 87) u102 102),Z974,Z974⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6252 u94 94),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z3127 63),(R (R Z7254 u98 98) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u24 Z359 24),Z4772,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5503 u87 87),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2352,(R (R Z6500 u94 94) u99 99),Z2352,Z2352⟩,⟨(R Z3316 u96 96),(R Z7682 u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4962 u87 87),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1363 u31 31),(R (R Z5841 u42 42) u106 106),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u49 Z2549 49),(R (R Z6761 u68 68) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3614⟩,⟨⟨(R u79 Z754 79),Z5136,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 Z1501 32),(R Z6066 u99 99),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u24 Z2866 24),(R (R Z6989 u94 94) u116 116),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3978,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5213 u87 87) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6130 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2965,Z7095,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4396 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z5361,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R Z2130 u106 106),(R Z6316 u99 99),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3198 u54 54),(R Z7352 u94 94),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4817 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1286,(R (R Z5571 u42 42) u106 106),Z1286,Z1286⟩,⟨Z2401,(R Z6568 u98 98),Z2401,Z2401⟩,⟨Z3378,(R Z7812 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5038 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1399 32),Z5939,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2668 u36 36),(R (R Z6840 u68 68) u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4058,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z904,Z5244,Z904,Z904⟩,⟨Z1873,Z6174,Z1873,Z1873⟩,⟨(R Z3017 u106 106),(R Z7144 u99 99),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z273,(R (R Z4652 u42 42) u106 106),Z273,Z273⟩,⟨(R Z1075 u87 87),(R Z5423 u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6416 u99 99),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3251 127),(R Z7452 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z497,Z4898,Z497,Z497⟩,⟨Z1302,(R (R Z5688 u42 42) u106 106),Z1302,Z1302⟩,⟨(R u49 Z2509 49),(R Z6664 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3488⟩,⟨⟨Z704,Z5074,Z704,Z704⟩,⟨Z1428,(R (R Z5988 u68 68) u94 94),Z1428,Z1428⟩,⟨(R u113 Z2739 113),Z6905,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3737⟩⟩,⟨⟨⟨Z88,(R Z4196 u87 87),Z88,Z88⟩,⟨Z952,(R (R Z5296 u42 42) u106 106),Z952,Z952⟩,⟨Z1931,Z6218,Z1931,Z1931⟩,⟨Z3073,Z7234,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z308 15),Z4747,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1130 24),(R Z5453 u87 87),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2327,Z6462,Z2327,Z2327⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7611,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4934,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1330,(R Z5807 u102 102),Z1330,Z1330⟩,⟨(R u113 Z2532 113),(R Z6736 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3566⟩,⟨⟨(R u79 Z742 79),Z5103,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1464,Z6034,Z1464,Z1464⟩,⟨(R u63 Z2811 63),Z6945,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3774⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4294,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z978,(R Z5325 u87 87),Z978,Z978⟩,⟨(R u104 Z2066 104),(R Z6260 u99 99),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3140 63),(R Z7287 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4781,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5507 u87 87),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2362,(R Z6520 u94 94),Z2362,Z2362⟩,⟨Z3320,(R (R Z7696 u94 94) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u108 Z601 108),(R Z4970 u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1375,(R (R Z5846 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u118 (R u113 Z2574 113) 118),(R (R Z6776 u68 68) u116 116),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3619⟩,⟨⟨(R u15 Z759 15),(R Z5163 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1507,Z6086,Z1507,Z1507⟩,⟨Z2912,Z7012,Z2912,Z2912⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3986,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5219 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6138,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2989 u42 42),(R Z7107 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z244,Z4448,Z244,Z244⟩,⟨Z1023,(R Z5387 u102 102),Z1023,Z1023⟩,⟨Z2135,Z6336,Z2135,Z2135⟩,⟨(R u118 Z3214 118),(R Z7423 u94 94),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z459,Z4824,Z459,Z459⟩,⟨Z1290,Z5585,Z1290,Z1290⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6590 u99 99) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3418⟩,⟨⟨Z677,Z5051,Z677,Z677⟩,⟨Z1404,(R Z5958 u68 68),Z1404,Z1404⟩,⟨(R Z2672 u36 36),(R (R Z6860 u68 68) u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4112,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z911,Z5255,Z911,Z911⟩,⟨Z1885,Z6186,Z1885,Z1885⟩,⟨(R u63 Z3037 63),(R Z7177 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z284,(R (R Z4660 u42 42) u106 106),Z284,Z284⟩,⟨(R u24 Z1079 24),(R Z5428 u87 87),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 Z2287 108),Z6434,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3255 127),(R Z7483 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4906 u87 87),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1306,Z5701,Z1306,Z1306⟩,⟨(R u49 Z2515 49),(R Z6692 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3496⟩,⟨⟨Z712,Z5084,Z712,Z712⟩,⟨Z1435,(R (R Z5996 u68 68) u99 99),Z1435,Z1435⟩,⟨(R u118 Z2788 118),Z6909,(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4234,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z965 u87 87),Z5308,(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1977,Z6230,Z1977,Z1977⟩,⟨(R Z3096 u44 44),(R (R Z7239 u94 94) u99 99),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4753 u87 87),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1185 24),(R (R (R Z5489 u42 42) u87 87) u106 106),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2342,Z6480,Z2342,Z2342⟩,⟨(R u63 Z3272 63),(R Z7635 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4939,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1337 u94 94),(R (R Z5817 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2536 113),(R Z6748 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3578⟩,⟨⟨(R u79 Z746 79),Z5112,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1490,Z6050,Z1490,Z1490⟩,⟨(R u63 Z2826 63),(R Z6971 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4306,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z982 24),(R (R Z5333 u42 42) u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u104 Z2076 104),Z6280,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3154 127),(R Z7296 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4790 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1259,Z5519,Z1259,Z1259⟩,⟨(R Z2369 u42 42),(R Z6532 u94 94),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3327,(R Z7708 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R Z612 u68 68),Z4977,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1382,(R (R Z5850 u42 42) u106 106),Z1382,Z1382⟩,⟨(R u49 Z2596 49),(R Z6789 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3637⟩,⟨⟨(R u15 Z763 15),(R (R Z5173 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u32 Z1512 32),Z6098,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2930 49),Z7040,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4002,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z885,Z5223,Z885,Z885⟩,⟨(R (R Z1736 u36 36) u42 42),Z6154,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2995,Z7114,Z2995,Z2995⟩⟩,⟨⟨Z261,(R (R (R Z4593 u42 42) u102 102) u106 106),Z261,Z261⟩,⟨Z1046,(R (R Z5399 u42 42) u106 106),Z1046,Z1046⟩,⟨(R Z2210 u44 44),Z6348,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3226 u94 94),(R (R Z7434 u94 94) u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z481 u42 42),Z4848,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1294,(R (R Z5635 u42 42) u106 106),Z1294,Z1294⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6608,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3437⟩,⟨⟨Z688,Z5061,Z688,Z688⟩,⟨Z1408,(R Z5966 u68 68),Z1408,Z1408⟩,⟨(R u49 Z2717 49),Z6884,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4126,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z915,(R Z5281 u102 102),Z915,Z915⟩,⟨Z1894,(R Z6194 u98 98),Z1894,Z1894⟩,⟨(R u127 Z3051 127),(R Z7192 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z294,Z4676,Z294,Z294⟩,⟨(R u24 Z1088 24),(R (R (R Z5436 u42 42) u87 87) u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2300,Z6446,Z2300,Z2300⟩,⟨(R u127 Z3259 127),(R (R Z7578 u94 94) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z511 u106 106),Z4918,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1316,(R (R (R Z5789 u42 42) u102 102) u106 106),Z1316,Z1316⟩,⟨(R u49 Z2524 49),(R Z6713 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3506⟩,⟨⟨(R Z720 u94 94),(R Z5088 u87 87),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1443 u96 96),(R Z6014 u68 68),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u118 Z2797 118),(R Z6921 u94 94),(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4250,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z970,Z5312,Z970,Z970⟩,⟨(R u104 Z2006 104),Z6244,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u108 Z3113 108),(R (R Z7245 u94 94) u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4761 u42 42) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R (R Z5493 u42 42) u87 87) u106 106),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2347,Z6492,Z2347,Z2347⟩,⟨(R u127 Z3292 127),(R Z7644 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z567,(R Z4952 u87 87),Z567,Z567⟩,⟨Z1343,Z5828,Z1343,Z1343⟩,⟨Z2541,(R (R Z6754 u68 68) u98 98),Z2541,Z2541⟩,Z3593⟩,⟨⟨(R u79 Z750 79),(R Z5129 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1495 u94 94),(R Z6058 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 Z2846 127),(R (R Z6982 u94 94) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z4341 u42 42) u87 87) u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z986,Z5339,Z986,Z986⟩,⟨Z2096,Z6292,Z2096,Z2096⟩,⟨(R u127 Z3165 127),(R Z7321 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4804 u87 87) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1265,Z5529,Z1265,Z1265⟩,⟨Z2384,(R Z6540 u98 98),Z2384,Z2384⟩,⟨Z3353,(R Z7729 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4995 u42 42) u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1390,Z5857,Z1390,Z1390⟩,⟨(R u49 Z2608 49),(R (R Z6818 u68 68) u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3647⟩,⟨⟨(R u15 Z767 15),(R (R Z5177 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u32 Z1516 32),Z6106,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2946 113),Z7052,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z789 79),(R Z5208 u87 87),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z6124,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2956 113),Z7074,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4352 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z998,Z5358,Z998,Z998⟩,⟨Z2121,(R Z6308 u94 94),Z2121,Z2121⟩,⟨Z3184,(R Z7345 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z441 65),(R Z4811 u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1282,(R (R Z5567 u42 42) u106 106),Z1282,Z1282⟩,⟨(R Z2398 u102 102),(R (R Z6558 u98 98) u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3372,(R (R Z7763 u98 98) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5029 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1396,Z5870,Z1396,Z1396⟩,⟨Z2654,(R (R Z6835 u68 68) u94 94),Z2654,Z2654⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4038,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z901,Z5232,Z901,Z901⟩,⟨(R Z1787 u36 36),Z6168,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z3014 u106 106),(R (R Z7125 u94 94) u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z269,(R (R Z4621 u42 42) u106 106),Z269,Z269⟩,⟨(R Z1071 u87 87),(R Z5418 u87 87),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R Z2241 u99 99),(R Z6410 u98 98),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3248 127),(R Z7443 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z488,(R (R Z4888 u42 42) u106 106),Z488,Z488⟩,⟨Z1299,(R Z5677 u102 102),Z1299,Z1299⟩,⟨(R (R Z2479 u40 40) u44 44),Z6626,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3463⟩,⟨⟨Z694,Z5071,Z694,Z694⟩,⟨Z1422,(R Z5982 u68 68),Z1422,Z1422⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6898 u116 116),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4180,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z940,(R (R Z5293 u42 42) u106 106),Z940,Z940⟩,⟨(R Z1922 u102 102),Z6204,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3063 127),Z7223,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z299 u102 102),Z4724,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u118 Z1112 118),(R (R (R Z5447 u42 42) u87 87) u106 106),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2318,(R Z6456 u98 98),Z2318,Z2318⟩,⟨(R u63 Z3265 63),(R Z7593 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4925,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1324,(R (R (R Z5799 u42 42) u102 102) u106 106),Z1324,Z1324⟩,⟨(R u113 Z2529 113),(R Z6723 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3553⟩,⟨⟨(R u15 Z731 15),(R Z5099 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1453,(R Z6028 u68 68),Z1453,Z1453⟩,⟨(R u118 (R Z2804 u102 102) 118),(R Z6937 u99 99),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,Z3765⟩⟩,⟨⟨⟨Z162,(R Z4278 u102 102),Z162,Z162⟩,⟨(R u24 Z975 24),(R (R (R Z5320 u42 42) u87 87) u106 106),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6254 u98 98),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z3128 63),(R Z7256 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z364,(R Z4775 u102 102),Z364,Z364⟩,⟨(R u24 Z1198 24),(R Z5504 u87 87),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2356,(R Z6504 u94 94),Z2356,Z2356⟩,⟨Z3317,Z7684,Z3317,Z3317⟩⟩,⟨⟨(R Z588 u44 44),(R Z4963 u87 87),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1364 u31 31),(R (R Z5842 u42 42) u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2550 49),(R Z6764 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3615⟩,⟨⟨(R u79 Z755 79),Z5137,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u32 Z1502 32),(R Z6068 u99 99),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6991 u94 94),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3980,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5215 u42 42) u87 87) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6132 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2978,(R Z7096 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z237 65),Z4412,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1020 u68 68) u116 116),(R (R (R Z5383 u42 42) u102 102) u106 106),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R Z2131 u106 106),Z6320,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3201 u54 54),(R Z7412 u94 94),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z450 65),Z4818,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1287,Z5581,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6572 u99 99),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3380⟩,⟨⟨(R u79 Z659 79),(R (R Z5039 u42 42) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1400 32),(R Z5943 u116 116),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2669,(R (R Z6844 u68 68) u98 98),Z2669,Z2669⟩,Z3682⟩⟩,⟨⟨⟨Z35,(R Z4064 u87 87),Z35,Z35⟩,⟨Z905,Z5245,Z905,Z905⟩,⟨Z1874,Z6176,Z1874,Z1874⟩,⟨Z3018,(R Z7167 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z275,(R (R Z4653 u42 42) u106 106),Z275,Z275⟩,⟨Z1076,(R (R (R Z5424 u42 42) u87 87) u106 106),Z1076,Z1076⟩,⟨(R u108 Z2278 108),Z6418,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3252 127),Z7464,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z499,Z4901,Z499,Z499⟩,⟨Z1303,(R (R Z5689 u42 42) u106 106),Z1303,Z1303⟩,⟨(R u49 Z2510 49),Z6670,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3489⟩,⟨⟨Z706,Z5076,Z706,Z706⟩,⟨Z1429,(R (R Z5990 u68 68) u98 98),Z1429,Z1429⟩,⟨(R u113 Z2745 113),(R Z6906 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4206,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z953,(R (R Z5297 u42 42) u106 106),Z953,Z953⟩,⟨Z1933,Z6220,Z1933,Z1933⟩,⟨Z3082,(R Z7235 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z309 15),Z4748,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1133 24),(R (R (R (R Z5474 u42 42) u87 87) u102 102) u106 106),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2329,Z6464,Z2329,Z2329⟩,⟨(R u63 Z3269 63),Z7629,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4935,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1334,(R Z5810 u102 102),Z1334,Z1334⟩,⟨(R u113 Z2533 113),(R (R Z6737 u68 68) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3569⟩,⟨⟨(R u79 Z743 79),(R Z5106 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1465,Z6036,Z1465,Z1465⟩,⟨(R u63 Z2814 63),(R Z6960 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3793⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4296,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z979,Z5328,Z979,Z979⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6264,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z3151 127),Z7289,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4783,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1235,Z5509,Z1235,Z1235⟩,⟨Z2363,(R (R Z6522 u94 94) u116 116),Z2363,Z2363⟩,⟨Z3324,(R (R Z7697 u94 94) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4972 u42 42) u106 106),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1376,(R (R Z5847 u42 42) u106 106),Z1376,Z1376⟩,⟨(R u113 Z2576 113),(R (R Z6782 u68 68) u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3620⟩,⟨⟨(R u15 Z760 15),(R Z5164 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1509,Z6088,Z1509,Z1509⟩,⟨(R u49 Z2920 49),(R Z7013 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5220 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6140,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2990 u42 42),(R Z7108 u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z247,(R (R Z4488 u42 42) u106 106),Z247,Z247⟩,⟨Z1043,(R Z5388 u102 102),Z1043,Z1043⟩,⟨Z2189,(R Z6338 u116 116),Z2189,Z2189⟩,⟨Z3215,(R Z7424 u98 98),Z3215,Z3215⟩⟩,⟨⟨Z462,(R (R Z4831 u42 42) u106 106),Z462,Z462⟩,⟨Z1291,(R (R Z5591 u42 42) u106 106),Z1291,Z1291⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6592 u99 99) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3420⟩,⟨⟨Z678,Z5054,Z678,Z678⟩,⟨(R u32 Z1405 32),(R Z5960 u68 68),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2673 u36 36),(R Z6870 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z912,Z5256,Z912,Z912⟩,⟨Z1886,Z6188,Z1886,Z1886⟩,⟨(R u127 Z3045 127),(R Z7178 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z285,(R (R Z4664 u42 42) u106 106),Z285,Z285⟩,⟨Z1081,(R Z5429 u87 87),Z1081,Z1081⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6436,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3256 127),Z7485,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z508 u106 106),Z4908,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1307,Z5702,Z1307,Z1307⟩,⟨(R u49 Z2516 49),Z6700,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3498⟩,⟨⟨Z715,Z5085,Z715,Z715⟩,⟨Z1440,(R Z5998 u68 68),Z1440,Z1440⟩,⟨(R u118 Z2790 118),Z6913,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4238,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z966 u87 87),Z5309,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1989,Z6232,Z1989,Z1989⟩,⟨(R u108 Z3100 108),(R Z7240 u94 94),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z320 15),Z4754,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1186 24),(R (R (R Z5490 u42 42) u87 87) u106 106),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2343,(R Z6482 u116 116),Z2343,Z2343⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7639 u94 94),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4940,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1339 u94 94),(R (R Z5818 u42 42) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2537 113),(R Z6749 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3579⟩,⟨⟨(R u79 Z747 79),Z5114,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1491,Z6052,Z1491,Z1491⟩,⟨(R u127 Z2834 127),(R Z6972 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4308,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z983 24),Z5335,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6282 u116 116),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3162 127),(R Z7297 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4792 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1260,(R Z5523 u102 102),Z1260,Z1260⟩,⟨(R Z2373 u42 42),(R (R Z6534 u98 98) u99 99),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3328,(R Z7711 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z618,(R (R Z4984 u42 42) u106 106),Z618,Z618⟩,⟨Z1387,(R (R Z5851 u42 42) u106 106),Z1387,Z1387⟩,⟨(R u49 Z2597 49),(R (R Z6807 u68 68) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3639⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5174 u42 42) u106 106),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1513 32),Z6100,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2932 49),Z7041,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4024 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z886,(R Z5226 u102 102),Z886,Z886⟩,⟨(R Z1737 u42 42),Z6156,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2998,(R Z7115 u116 116),Z2998,Z2998⟩⟩,⟨⟨Z262,(R (R (R Z4596 u42 42) u102 102) u106 106),Z262,Z262⟩,⟨Z1048,(R (R Z5400 u42 42) u106 106),Z1048,Z1048⟩,⟨(R Z2212 u44 44),Z6402,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3234 63),(R (R Z7435 u94 94) u99 99),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4884 u42 42) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1295,(R (R Z5636 u42 42) u106 106),Z1295,Z1295⟩,⟨Z2454,Z6614,Z2454,Z2454⟩,Z3452⟩,⟨⟨Z689,(R Z5064 u102 102),Z689,Z689⟩,⟨Z1410,(R Z5968 u68 68),Z1410,Z1410⟩,⟨(R u49 Z2719 49),Z6886,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4128,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R Z5282 u102 102),Z917,Z917⟩,⟨Z1896,(R Z6196 u98 98),Z1896,Z1896⟩,⟨(R u127 Z3056 127),(R Z7193 u99 99),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4700,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1090 24),(R Z5439 u87 87),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2303,Z6448,Z2303,Z2303⟩,⟨(R u127 Z3260 127),(R Z7580 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z512,Z4919,Z512,Z512⟩,⟨Z1317,(R Z5791 u102 102),Z1317,Z1317⟩,⟨(R u113 Z2525 113),(R Z6714 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3517⟩,⟨⟨(R Z721 u94 94),(R Z5090 u87 87),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1444,(R Z6016 u68 68),Z1444,Z1444⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6933,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4256 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z971 24),(R Z5313 u87 87),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u104 Z2013 104),Z6246,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u108 Z3116 108),(R Z7247 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z349 u87 87),Z4767,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u24 Z1192 24),(R Z5496 u87 87),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2348,(R (R Z6494 u94 94) u98 98),Z2348,Z2348⟩,⟨(R u127 Z3293 127),(R Z7648 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z573,(R Z4953 u87 87),Z573,Z573⟩,⟨Z1355,(R (R Z5838 u42 42) u106 106),Z1355,Z1355⟩,⟨(R u49 Z2543 49),(R Z6756 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3596⟩,⟨⟨(R u79 Z751 79),(R (R Z5131 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1496 u94 94),(R Z6060 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 Z2849 127),(R (R Z6983 u94 94) u99 99),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4342 u42 42) u87 87) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z987 24),Z5340,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2099,Z6298,Z2099,Z2099⟩,⟨(R u127 Z3166 127),Z7339,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4806 u42 42) u87 87) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1267,Z5531,Z1267,Z1267⟩,⟨Z2390,(R Z6546 u98 98),Z2390,Z2390⟩,⟨Z3355,(R (R Z7737 u98 98) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z634 15),Z4999,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1392,Z5864,Z1392,Z1392⟩,⟨(R u49 Z2610 49),(R Z6825 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3649⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5186,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1519,Z6110,Z1519,Z1519⟩,⟨(R u113 Z2947 113),Z7053,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R Z5209 u87 87),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u32 (R u24 Z1621 24) 32),(R Z6126 u94 94),(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨(R u113 Z2958 113),Z7078,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4356 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1017 u68 68) u88 88),Z5359,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2125,(R Z6310 u98 98),Z2125,Z2125⟩,⟨Z3189,(R Z7349 u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z446 65),(R Z4812 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1283,(R (R Z5568 u42 42) u106 106),Z1283,Z1283⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6560 u98 98) u116 116),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3373,(R (R Z7767 u98 98) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5036 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1397,Z5871,Z1397,Z1397⟩,⟨Z2656,(R (R (R Z6836 u68 68) u94 94) u116 116),Z2656,Z2656⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z5234,Z902,Z902⟩,⟨(R Z1788 u36 36),Z6170,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z3015 u106 106),(R Z7127 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z270,(R (R Z4624 u42 42) u106 106),Z270,Z270⟩,⟨(R Z1072 u87 87),(R Z5419 u87 87),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6412 u98 98),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3249 127),(R Z7449 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z491,Z4891,Z491,Z491⟩,⟨Z1300,(R Z5678 u102 102),Z1300,Z1300⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6628,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3465⟩,⟨⟨Z695,Z5072,Z695,Z695⟩,⟨Z1423,(R Z5984 u68 68),Z1423,Z1423⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6900,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4190,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,(R (R Z5294 u42 42) u106 106),Z941,Z941⟩,⟨Z1923,Z6210,Z1923,Z1923⟩,⟨Z3068,Z7226,Z3068,Z3068⟩⟩,⟨⟨Z300,(R Z4736 u87 87),Z300,Z300⟩,⟨(R u118 Z1121 118),(R Z5448 u87 87),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2319,(R Z6458 u99 99),Z2319,Z2319⟩,⟨(R u63 Z3266 63),(R Z7596 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4930 u42 42) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1328,(R (R (R Z5800 u42 42) u102 102) u106 106),Z1328,Z1328⟩,⟨(R u113 Z2530 113),(R Z6727 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3557⟩,⟨⟨(R u15 Z735 15),(R Z5101 u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1455,Z6030,Z1455,Z1455⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6942,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩,Z3767⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4282,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z976 24),(R Z5323 u87 87),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u104 Z2064 104),(R Z6256 u98 98),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3138 63),(R Z7261 u99 99),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4777 u42 42) u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5505 u87 87),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2357,(R Z6510 u94 94),Z2357,Z2357⟩,⟨Z3318,(R (R Z7693 u94 94) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R Z590 u44 44),(R Z4964 u87 87),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1366 u31 31),(R (R Z5843 u42 42) u106 106),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2551 49),(R Z6767 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3616⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5158 u42 42) u102 102) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 Z1503 32),Z6072,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u118 (R u104 Z2888 104) 118),(R Z6997 u98 98),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3982,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5216 u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6134 u99 99),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2986 u42 42),Z7103,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4436 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z5385 u102 102),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R Z2133 u106 106),Z6326,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u118 Z3208 118),(R Z7420 u116 116),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4819 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1288,Z5583,Z1288,Z1288⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6580 u99 99),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3412⟩,⟨⟨(R u79 Z660 79),(R (R Z5041 u42 42) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1401 32),(R Z5954 u68 68),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2670 u36 36),(R (R (R Z6845 u68 68) u98 98) u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4092,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,(R Z5249 u102 102),Z907,Z907⟩,⟨Z1875,Z6182,Z1875,Z1875⟩,⟨(R u63 Z3024 63),(R Z7171 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z276,(R (R Z4656 u42 42) u106 106),Z276,Z276⟩,⟨(R u24 Z1077 24),(R Z5426 u87 87),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6420,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3253 127),(R Z7465 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z502,Z4902,Z502,Z502⟩,⟨Z1304,(R (R Z5691 u42 42) u106 106),Z1304,Z1304⟩,⟨(R u49 Z2512 49),Z6672,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3493⟩,⟨⟨Z708,(R Z5079 u102 102),Z708,Z708⟩,⟨Z1430,(R (R Z5992 u68 68) u98 98),Z1430,Z1430⟩,⟨(R u118 Z2781 118),(R Z6907 u98 98),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4225 u42 42) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z963,Z5303,Z963,Z963⟩,⟨Z1942,(R Z6222 u116 116),Z1942,Z1942⟩,⟨Z3086,Z7237,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z314 15),Z4751,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 Z1135 24),(R (R Z5478 u87 87) u102 102),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2330,Z6470,Z2330,Z2330⟩,⟨(R u63 Z3270 63),(R Z7631 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4936,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1335 u94 94),(R Z5813 u102 102),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6744 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3572⟩,⟨⟨(R u79 Z744 79),(R (R Z5108 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1470 u31 31),Z6038,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 Z2815 63),Z6967,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3794⟩⟩,⟨⟨⟨Z194,Z4298,Z194,Z194⟩,⟨Z980,(R Z5331 u102 102),Z980,Z980⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6272,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z3152 127),(R Z7291 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,(R Z4784 u87 87),Z406,Z406⟩,⟨Z1236,(R (R Z5514 u42 42) u106 106),Z1236,Z1236⟩,⟨Z2364,(R (R Z6524 u94 94) u116 116),Z2364,Z2364⟩,⟨Z3325,(R (R Z7701 u94 94) u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u108 Z607 108),Z4975,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1377,(R (R Z5848 u42 42) u106 106),Z1377,Z1377⟩,⟨Z2594,(R (R Z6783 u68 68) u98 98),Z2594,Z2594⟩,Z3632⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5166,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1510,(R Z6090 u116 116),Z1510,Z1510⟩,⟨(R u49 Z2921 49),(R Z7031 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3992 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5221 u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1733 u36 36) u42 42),Z6146,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R Z2991 u42 42),(R Z7109 u99 99),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z251,Z4502,Z251,Z251⟩,⟨Z1044,(R Z5389 u102 102),Z1044,Z1044⟩,⟨Z2203,(R Z6340 u116 116),Z2203,Z2203⟩,⟨(R u118 Z3217 118),Z7426,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z471,Z4835,Z471,Z471⟩,⟨Z1292,Z5595,Z1292,Z1292⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6598 u99 99),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3432⟩,⟨⟨Z683,(R Z5058 u87 87),Z683,Z683⟩,⟨(R u32 Z1406 32),(R Z5962 u68 68),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2700,(R (R Z6878 u68 68) u116 116),Z2700,Z2700⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4121,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z913,Z5257,Z913,Z913⟩,⟨Z1887,(R Z6190 u94 94),Z1887,Z1887⟩,⟨(R u127 Z3049 127),(R Z7185 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z287,(R (R Z4668 u42 42) u106 106),Z287,Z287⟩,⟨Z1084,(R Z5430 u87 87),Z1084,Z1084⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6438 u116 116),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3257 127),(R Z7567 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z509 u106 106),Z4909,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1308,Z5704,Z1308,Z1308⟩,⟨(R u49 Z2517 49),(R Z6706 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3500⟩,⟨⟨(R Z718 u94 94),Z5086,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1441 u96 96),(R Z6000 u68 68),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u118 Z2792 118),(R Z6914 u116 116),(R u118 Z2792 118),(R u118 Z2792 118)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4244,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z967,Z5310,Z967,Z967⟩,⟨Z1990,Z6234,Z1990,Z1990⟩,⟨(R u108 Z3107 108),(R Z7242 u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z328 79),Z4756,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R (R (R Z5491 u42 42) u87 87) u106 106),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2344,(R Z6484 u116 116),Z2344,Z2344⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7640 u94 94) u116 116),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z562,(R (R Z4945 u42 42) u106 106),Z562,Z562⟩,⟨(R Z1340 u94 94),(R (R Z5819 u42 42) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2538 113),(R Z6752 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3589⟩,⟨⟨(R u79 Z748 79),(R (R Z5120 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1492,Z6054,Z1492,Z1492⟩,⟨(R u127 Z2837 127),Z6974,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4316 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z984,Z5336,Z984,Z984⟩,⟨Z2083,(R Z6284 u116 116),Z2083,Z2083⟩,⟨(R u127 Z3163 127),Z7303,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4796,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1262,(R (R Z5525 u42 42) u106 106),Z1262,Z1262⟩,⟨Z2377,(R (R Z6536 u98 98) u99 99),Z2377,Z2377⟩,⟨Z3351,(R Z7722 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z621 15),Z4988,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1388,(R (R Z5852 u42 42) u106 106),Z1388,Z1388⟩,⟨(R u49 Z2598 49),(R Z6814 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3641⟩,⟨⟨(R u15 Z765 15),(R (R Z5175 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u32 Z1514 32),Z6102,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2940 113),(R Z7042 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z887,(R (R Z5228 u42 42) u106 106),Z887,Z887⟩,⟨Z1782,(R Z6158 u116 116),Z1782,Z1782⟩,⟨Z3004,Z7117,Z3004,Z3004⟩⟩,⟨⟨Z263,(R Z4600 u102 102),Z263,Z263⟩,⟨Z1057,Z5411,Z1057,Z1057⟩,⟨(R Z2214 u44 44),Z6404,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3237 63),(R Z7436 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4885 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1296,(R (R Z5637 u42 42) u106 106),Z1296,Z1296⟩,⟨(R (R Z2475 u40 40) u44 44),Z6616,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3458⟩,⟨⟨Z690,(R (R Z5066 u42 42) u106 106),Z690,Z690⟩,⟨(R u32 Z1411 32),(R Z5970 u68 68),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R Z2724 u54 54),Z6889,(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4142,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,(R Z5284 u102 102),Z922,Z922⟩,⟨(R Z1918 u102 102),(R Z6198 u99 99),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3057 127),(R Z7199 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z296 u102 102),Z4710,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1093,(R Z5440 u87 87),Z1093,Z1093⟩,⟨Z2312,(R Z6450 u94 94),Z2312,Z2312⟩,⟨(R u127 Z3261 127),(R Z7584 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4922 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1318,(R (R (R Z5796 u42 42) u102 102) u106 106),Z1318,Z1318⟩,⟨(R u113 Z2526 113),(R Z6716 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3519⟩,⟨⟨(R Z722 u94 94),(R (R Z5093 u87 87) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1445 u96 96),(R (R Z6018 u68 68) u116 116),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u118 Z2801 118),Z6934,(R u118 Z2801 118),(R u118 Z2801 118)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4258,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z972,(R Z5314 u87 87),Z972,Z972⟩,⟨(R Z2029 u99 99),Z6248,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z3119 u116 116),(R Z7249 u98 98),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z353,Z4768,Z353,Z353⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5499 u87 87),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2350,(R (R Z6496 u94 94) u98 98),Z2350,Z2350⟩,⟨(R u127 Z3295 127),(R Z7656 u99 99),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z576,(R Z4954 u87 87),Z576,Z576⟩,⟨Z1356,(R (R Z5839 u42 42) u106 106),Z1356,Z1356⟩,⟨(R u49 Z2544 49),(R Z6758 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3602⟩,⟨⟨(R u79 Z752 79),Z5134,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1497 u94 94),(R Z6062 u98 98),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2855 u87 87),(R Z6984 u94 94),(R Z2855 u87 87),(R Z2855 u87 87)⟩,Z3842⟩⟩,⟨⟨⟨Z218,(R (R (R Z4343 u42 42) u87 87) u106 106),Z218,Z218⟩,⟨(R u24 Z988 24),Z5350,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z2104 u42 42),Z6302,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3175,(R Z7340 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z434 65),(R Z4807 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1268,(R (R (R Z5552 u42 42) u102 102) u106 106),Z1268,Z1268⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6548 u98 98),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3357,(R Z7744 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5022 u42 42) u102 102) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1393,Z5865,Z1393,Z1393⟩,⟨(R u113 Z2633 113),(R (R Z6826 u68 68) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3651⟩,⟨⟨(R u79 Z785 79),Z5187,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1525,Z6112,Z1525,Z1525⟩,⟨(R u113 Z2952 113),(R Z7057 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25601 ok25601)
