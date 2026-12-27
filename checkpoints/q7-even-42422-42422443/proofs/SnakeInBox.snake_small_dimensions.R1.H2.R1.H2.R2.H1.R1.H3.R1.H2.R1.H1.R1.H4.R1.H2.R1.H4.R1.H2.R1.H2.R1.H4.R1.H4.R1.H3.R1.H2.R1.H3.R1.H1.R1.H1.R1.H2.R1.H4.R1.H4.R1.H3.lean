import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s28732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086916632) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 1117010363385823256) (lf 1368103) (lf 1368103)) (node (lf 1071970524325265550) (lf 74771019005960) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8658034805) (lf 6567806592340562624548) (lf 8658034805) (lf 8658034805))) (node (node (lf 4899151881) (lf 900827140072210486) (lf 4899151881) (lf 4899151881)) (node (lf 63225878470707) (lf 963869282075574316) (lf 63225878470707) (lf 63225878470707)) (node (lf 16846119115) (lf 1062960569982378058) (lf 16846119115) (lf 16846119115)) (node (lf 3293453) (lf 909824986230226994) (lf 3293453) (lf 3293453))) (node (node (lf 82209907356971112272592904) (lf 963849490866044944) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 138001260109979) (lf 7527172400960118521908) (lf 138001260109979) (lf 138001260109979)) (node (lf 6912794663) (lf 1098953083654176776) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 10537361547) (lf 85767544340504) (lf 10537361547) (lf 10537361547)) (node (lf 4899512329) (lf 927851480038883400) (lf 4899512329) (lf 4899512329)) (node (lf 16175194319) (lf 9002920912068589207564) (lf 16175194319) (lf 16175194319)) (lf 3309929))) (node (node (node (lf 1204363) (lf 107212853379100) (lf 1204363) (lf 1204363)) (node (lf 3825524745) (lf 1080949679992438812) (lf 3825524745) (lf 3825524745)) (node (lf 12396716465226405969936) (lf 76972189941772) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16846119099) (lf 1098968476816965668) (lf 16846119099) (lf 16846119099))) (node (node (lf 11476770955) (lf 927851487487967304) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 109956800512044) (lf 64325255864371) (lf 64325255864371)) (node (lf 16980222109) (lf 7231754255613330292744) (lf 16980222109) (lf 16980222109)) (node (lf 3490073) (lf 1062958370958917688) (lf 3490073) (lf 3490073))) (node (node (lf 10403094675) (lf 79170474704912) (lf 10403094675) (lf 10403094675)) (node (lf 581699) (lf 1080962874132299828) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 8707809033486695284744) (lf 1925227) (lf 1925227)) (lf 3195211)) (node (node (lf 1279039888305586188) (lf 918829986595848216) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 129206509478091) (lf 9150666034429723279432) (lf 129206509478091) (lf 129206509478091)) (node (lf 7718199347) (lf 7231871355800711905300) (lf 7718199347) (lf 7718199347)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 119859854393388) (lf 9463472261) (lf 9463472261)) (node (lf 1053937981793255562) (lf 7896107269240841109532) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327135158293) (lf 90166329475108) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072827) (lf 9003074047650059616292) (lf 2072827) (lf 2072827))) (node (node (lf 86321394720907) (lf 1135019269370642508) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499191) (lf 1080981565829988396) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 6125057697579801018376) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 9002956971651933814852) (lf 3260709) (lf 3260709))) (node (node (lf 83418980840616371454885892) (lf 7527172381168909221904) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1026932878649893058) (lf 8855337975369133785142) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1941613) (lf 738667310071709708) (lf 1941613) (lf 1941613)) (lf 3342673)) (node (node (lf 516123) (lf 1135007169977434136) (lf 516123) (lf 516123)) (node (lf 59928551710733) (lf 9150566957436944203852) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867061) (lf 909808493555810324) (lf 68727597867061) (lf 68727597867061)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 963865988708352046) (lf 9597689991) (lf 9597689991)) (node (lf 11745452199) (lf 1116978477548601372) (lf 11745452199) (lf 11745452199)) (node (lf 135804116164807) (lf 129749620351032) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056431) (lf 801734195918815274) (lf 2056431) (lf 2056431))) (node (node (lf 5301985295) (lf 1117010368419266646) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136281) (lf 8855337970971087274030) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852630117) (lf 765686707202113544) (lf 7852630117) (lf 7852630117)) (lf 3440943)) (node (node (lf 14429905047) (lf 9298086833846011674640) (lf 14429905047) (lf 14429905047)) (node (lf 127008023060679) (lf 8855337977568157040698) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091597) (lf 891789696731381772) (lf 139104396091597) (lf 139104396091597)) (lf 3539287)) (node (node (lf 319523) (lf 963882476215304216) (lf 319523) (lf 319523)) (node (lf 15906480269) (lf 1080983764853276756) (lf 15906480269) (lf 15906480269)) (node (lf 1135043461982748852) (lf 945837291111841812) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 1116999919636250640)))) (node (node (node (node (lf 155659) (lf 131954482479128) (lf 155659) (lf 155659)) (node (lf 6912663591) (lf 1117024657037197336) (lf 6912663591) (lf 6912663591)) (node (lf 62127843434569) (lf 74772159913992) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712122612) (lf 765702101975515172) (lf 16712122612) (lf 16712122612))) (node (node (lf 900799099506311300) (lf 107214598209590) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617462112403) (lf 1135006070465789996) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410684874907) (lf 134148203872319) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440913) (lf 882803388868755506) (lf 3440913) (lf 3440913))) (node (node (lf 10035389081661512712200) (lf 6641530507245635469328) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 2072763) (lf 8855337974269622157364) (lf 2072763) (lf 2072763)) (node (lf 16577781927) (lf 8707745983091911983112) (lf 16577781927) (lf 16577781927)) (lf 3227973)) (node (node (lf 12550627467) (lf 1134992876326060056) (lf 12550627467) (lf 12550627467)) (node (lf 110514274869385) (lf 9150512912042392404040) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040714415) (lf 9002956940865608237068) (lf 16040714415) (lf 16040714415)) (lf 3309933))) (node (node (node (lf 7158066364012550996100) (lf 1116999920441557020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 466981) (lf 783712102706954268) (lf 466981) (lf 466981)) (node (lf 102157552558725185994768402) (lf 738671709124853780) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926889558125) (lf 8707745998485074772004) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11476885643) (lf 981894683016511560) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 1135017065582231596) (lf 31339638464533) (lf 31339638464533)) (node (lf 778319) (lf 7748263089678137262088) (lf 778319) (lf 778319)) (node (lf 3440925) (lf 134148203872312) (lf 3440925) (lf 3440925))) (node (node (lf 14161207443) (lf 1134986279256424464) (lf 14161207443) (lf 14161207443)) (node (lf 1630403) (lf 9150548929844295155764) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 6272559594774731063308) (lf 7449960491) (lf 7449960491)) (lf 3342667)) (node (node (lf 10537361549) (lf 819754091852234776) (lf 10537361549) (lf 10537361549)) (node (lf 120410416439435) (lf 8855365009061525962828) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662515) (lf 765693304271880212) (lf 16443662515) (lf 16443662515)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 136352529055788) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 9298059818845317169180) (lf 59926403964965) (lf 59926403964965)) (node (lf 1531287650685304852) (lf 882796792805621798) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2072813) (lf 882796790993584166) (lf 2072813) (lf 2072813))) (node (node (lf 112710479126669) (lf 1080977173353726030) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968418983) (lf 1117024657037197356) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 7231862342004387381256) (lf 1990891) (lf 1990891)) (node (lf 3424553) (lf 1062958370958999622) (lf 3424553) (lf 3424553))) (node (node (lf 98966516703378) (lf 8855337954478412857360) (lf 98966516703378) (lf 98966516703378)) (node (lf 1026932878448541828) (lf 918834385179476022) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129722466349) (lf 747674507715854348) (lf 62129722466349) (lf 62129722466349)) (lf 3277139)) (node (node (lf 516111) (lf 1080966172666970136) (lf 516111) (lf 516111)) (node (lf 59928551661581) (lf 963883575726997582) (lf 59928551661581) (lf 59928551661581)) (node (lf 112434528969722038816768052) (lf 1098959680723943444) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3539327))) (node (node (node (lf 11208351879) (lf 1116999921649516590) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 9298122869240100470812) (lf 16040452263) (lf 16040452263)) (node (lf 2040023) (lf 909834883244310596) (lf 2040023) (lf 2040023)) (node (lf 8658067569) (lf 93463857528874) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892722831) (lf 1117012565295038554) (lf 13892722831) (lf 13892722831)) (node (lf 8120639513) (lf 927837186387722286) (lf 8120639513) (lf 8120639513)) (node (lf 7852564517) (lf 765686708812726280) (lf 7852564517) (lf 7852564517)) (lf 3162419)) (node (node (lf 31337759285257) (lf 1116971880478834704) (lf 31337759285257) (lf 31337759285257)) (node (lf 7896134315035445444742) (lf 9150512904345811009594) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080994218402152652) (lf 1098955282677432332) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3473755)) (node (node (lf 1368227) (lf 1135019264605519896) (lf 1368227) (lf 1368227)) (node (lf 61028331806795) (lf 1135043453861691476) (lf 61028331806795) (lf 61028331806795)) (node (lf 7986667575) (lf 9002956945263654748180) (lf 7986667575) (lf 7986667575)) (lf 13086588952)))) (node (node (node (node (lf 1138821) (lf 107212853051420) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 810733698323677212) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388905489) (lf 1098953083654496264) (lf 44535388905489) (lf 44535388905489)) (node (lf 8255266875) (lf 8707664933691781955620) (lf 8255266875) (lf 8255266875))) (node (node (lf 109960827576452) (lf 918841538850160698) (lf 109960827576452) (lf 109960827576452)) (node (lf 133603213631667) (lf 1116992771199516716) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794253) (lf 1098993765584724050) (lf 1794253) (lf 1794253)) (node (lf 3178773) (lf 9003074055346641010738) (lf 3178773) (lf 3178773))) (node (node (lf 79724123619464) (lf 7895909104260166680592) (lf 79724123619464) (lf 79724123619464)) (node (lf 1482909) (lf 918833285667848244) (lf 1482909) (lf 1482909)) (node (lf 991335) (lf 8707754990291166740488) (lf 991335) (lf 991335)) (lf 3162439)) (node (node (lf 1286173) (lf 112155286667288) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 1080973869248577608) (lf 1663051) (lf 1663051)) (node (lf 7584194641) (lf 6567779561946705330196) (lf 7584194641) (lf 7584194641)) (lf 3408241))) (node (node (node (lf 2483101701) (lf 107214463729708) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 810733700471226396) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 81370236452884) (lf 133605092909203) (lf 133605092909203)) (node (lf 1711438235534573676) (lf 9002902910864219226148) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 1155085) (lf 927853686511222860) (lf 1155085) (lf 1155085)) (node (lf 12148170917) (lf 1080976068271767596) (lf 12148170917) (lf 12148170917)) (node (lf 942187) (lf 6124985639985762959368) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 9002902928456405270596) (lf 3359007) (lf 3359007))) (node (node (lf 15944596496403) (lf 7527082309176361648144) (lf 15944596496403) (lf 15944596496403)) (node (lf 46734412161093) (lf 9298239976024551850036) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726091) (lf 7748299120674179547148) (lf 15906726091) (lf 15906726091)) (lf 3408207)) (node (node (lf 1286293) (lf 1080962874132037656) (lf 1286293) (lf 1286293)) (node (lf 8634058123378647646346) (lf 981896874993287244) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315699) (lf 7231925398996240449556) (lf 16846315699) (lf 16846315699)) (lf 3375485))) (node (node (node (lf 13221666949) (lf 878300895061114926) (lf 13221666949) (lf 13221666949)) (node (lf 1351139264859291684) (lf 8043699236229295472668) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 12618104422856248672278) (lf 882798991828877354) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1056863) (lf 1062940778772758566) (lf 1056863) (lf 1056863))) (node (node (lf 918820095555379338) (lf 119859854393428) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135252212596902) (lf 9150395804158429397038) (lf 135252212596902) (lf 135252212596902)) (node (lf 1990819) (lf 8707601867903835865096) (lf 1990819) (lf 1990819)) (node (lf 3375405) (lf 1062960569982255178) (lf 3375405) (lf 3375405))) (node (node (lf 1237015) (lf 918813494458548240) (lf 1237015) (lf 1237015)) (node (lf 98531217821735768226848834) (lf 9298077847537477845046) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110016824881924623630434348) (lf 765688906225369100) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3391829)) (node (node (lf 1269903) (lf 109956800512024) (lf 1269903) (lf 1269903)) (node (lf 130305886871749) (lf 9298122896727891165262) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664576181) (lf 7748515297854340235284) (lf 139104664576181) (lf 139104664576181)) (lf 783715955024183312))) (node (node (node (lf 13356032135) (lf 878301994975412276) (lf 13356032135) (lf 13356032135)) (node (lf 1071952929991475342) (lf 9298275991627431346204) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1794139) (lf 1098986069003329604) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 8707746001783609655338) (lf 3219847) (lf 3219847))) (node (node (lf 13892706439) (lf 1135039060579942512) (lf 13892706439) (lf 13892706439)) (node (lf 11585104751532957909018) (lf 1116988373153251374) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906676901) (lf 801715505831755784) (lf 15906676901) (lf 15906676901)) (lf 3473719)) (node (node (lf 10330428896601853558792) (lf 8855419019271705673744) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1646665) (lf 9298276008120105762874) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 7748515293456293724172) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 3557138469) (lf 1117005965339246616) (lf 3557138469) (lf 3557138469)) (node (lf 131405532717255) (lf 9298239994716249522262) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130743) (lf 747687701855387684) (lf 16712130743) (lf 16712130743)) (lf 100066497314840)))) (node (node (node (node (lf 1138823) (lf 900827138327379996) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 927827290380140572) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396576851988690042896) (lf 765688908842614796) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980598971) (lf 909817289648832548) (lf 16980598971) (lf 16980598971))) (node (node (lf 5033271307) (lf 1116994973108994106) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 1080966172666970156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14698520733) (lf 6124949611188743929864) (lf 14698520733) (lf 14698520733)) (node (lf 3375385) (lf 945863679390810168) (lf 3375385) (lf 3375385))) (node (node (lf 3422740499) (lf 810727101253910544) (lf 3422740499) (lf 3422740499)) (node (lf 516155) (lf 927840484922605620) (lf 516155) (lf 516155)) (node (lf 991345) (lf 9002920909869565952008) (lf 991345) (lf 991345)) (lf 3293511)) (node (node (lf 10477894764999764770828) (lf 131948911886360) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99740291179273090748661770) (lf 9298122893429356281928) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990771) (lf 7748371182666264117268) (lf 1990771) (lf 1990771)) (lf 3539313))) (node (node (node (lf 4630618117) (lf 112163272884268) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 9150422815860589019164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089990970752647314) (lf 90164181794852) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599029) (lf 1062939679261327396) (lf 16980599029) (lf 16980599029))) (node (node (lf 42334217805837) (lf 1080976068271767587) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443154597) (lf 1117005965339246636) (lf 16443154597) (lf 16443154597)) (node (lf 1925349) (lf 666607517010395144) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 9002920942854914785348) (lf 3490079) (lf 3490079))) (node (node (lf 46732801155093) (lf 9150395787665754980368) (lf 46732801155093) (lf 46732801155093)) (node (lf 97926681115941660810297348) (lf 7527172402059630149686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846250187) (lf 6567779557548658819084) (lf 16846250187) (lf 16846250187)) (lf 3211601)) (node (node (lf 270351) (lf 918834384642424856) (lf 270351) (lf 270351)) (node (lf 59928820162635) (lf 8043744298613848326220) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867123) (lf 8707664924895688933396) (lf 68727597867123) (lf 68727597867123)) (lf 3473789))) (node (node (node (lf 1006706695) (lf 918841538044854318) (lf 1006706695) (lf 1006706695)) (node (lf 11142112669538808283150) (lf 7896134290838605381660) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134423) (lf 97862910869554) (lf 14430134423) (lf 14430134423)) (node (lf 974959) (lf 8707745999584586399782) (lf 974959) (lf 974959))) (node (node (lf 1140973575) (lf 136352529055828) (lf 1140973575) (lf 1140973575)) (node (lf 3825655861) (lf 837765193840148526) (lf 3825655861) (lf 3825655861)) (node (lf 893029) (lf 747672310303211528) (lf 893029) (lf 893029)) (node (lf 3506477) (lf 1062964968028782672) (lf 3506477) (lf 3506477))) (node (node (lf 12282159251) (lf 9298077826646756917264) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821735768159698950) (lf 7527172404258653405242) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057873101) (lf 9002776796880513089548) (lf 132507057873101) (lf 132507057873101)) (lf 3408215)) (node (node (lf 2214830097) (lf 1117002666804314136) (lf 2214830097) (lf 2214830097)) (node (lf 130305886871693) (lf 981902372551442516) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298276040563618513076) (lf 9002902902068126203924) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 927848735286345744))) (node (node (node (lf 1677795333) (lf 981891933230809140) (lf 1677795333) (lf 1677795333)) (node (lf 1974417) (lf 819754091852234796) (lf 1974417) (lf 1974417)) (node (lf 12765696389844702937114) (lf 1062958370959122502) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326211) (lf 9002956957358282653738) (lf 3326211) (lf 3326211))) (node (node (lf 44531361898509) (lf 810727101253746704) (lf 44531361898509) (lf 44531361898509)) (node (lf 16845856947) (lf 7527091336166825705524) (lf 16845856947) (lf 16845856947)) (node (lf 1099008066820014244) (lf 909801896486043656) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391803)) (node (node (lf 3959660571) (lf 9298275985030361579536) (lf 3959660571) (lf 3959660571)) (node (lf 44535120453641) (lf 8043699260418551283784) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584210991) (lf 9002902897670079692812) (lf 7584210991) (lf 7584210991)) (lf 3309923)) (node (node (lf 125356406513826) (lf 136347495596056) (lf 125356406513826) (lf 125356406513826)) (node (lf 130855776895174) (lf 9298276037806919712880) (lf 130855776895174) (lf 130855776895174)) (node (lf 16577781943) (lf 747687703466000420) (lf 16577781943) (lf 16577781943)) (lf 109964249595928))))) (node (node (node (node (node (lf 90117) (lf 117658683621400) (lf 90117) (lf 90117)) (node (lf 3691372583) (lf 1135024762163740696) (lf 3691372583) (lf 3691372583)) (node (lf 44535523156041) (lf 882780300131205128) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121131065) (lf 765702100364902436) (lf 8121131065) (lf 8121131065))) (node (node (lf 110510650499207) (lf 918841538581725238) (lf 110510650499207) (lf 110510650499207)) (node (lf 92484965266054652776169490) (lf 981883680853491756) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14698504347) (lf 1098989367538212938) (lf 14698504347) (lf 14698504347)) (node (lf 3326221) (lf 97861904039986) (lf 3326221) (lf 3326221))) (node (node (lf 10035389073414974177288) (lf 1080943082922508304) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1126002723126591642) (lf 7600959377255090946100) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16040911047) (lf 7305793433487435923464) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 14698127515) (lf 963856087935844376) (lf 14698127515) (lf 14698127515)) (node (lf 5436416009) (lf 7896134315027861192776) (lf 5436416009) (lf 5436416009)) (node (lf 16175194287) (lf 945832893065330700) (lf 16175194287) (lf 16175194287)) (lf 3178861))) (node (node (node (lf 1597579) (lf 963877533110681628) (lf 1597579) (lf 1597579)) (node (lf 466983) (lf 1116978477548273692) (lf 466983) (lf 466983)) (node (lf 50033618231379) (lf 945832893937762316) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298289549712696230074) (lf 7305793448880598712356) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13624254603) (lf 109964249694280) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 981894675969933356) (lf 29140480991253) (lf 29140480991253)) (node (lf 138553096503452) (lf 7305541231908302716936) (lf 138553096503452) (lf 138553096503452)) (node (lf 3522841) (lf 111056043720760) (lf 3522841) (lf 3522841))) (node (node (lf 12013707411) (lf 963849490866208784) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 1116991671688134708) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 9002956938666584981512) (lf 7449976939) (lf 7449976939)) (lf 3244363)) (node (node (lf 10537361557) (lf 95663149137944) (lf 10537361557) (lf 10537361557)) (node (lf 113813212455051) (lf 9298239987019668127816) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577896691) (lf 7748380189865518874644) (lf 16577896691) (lf 16577896691)) (lf 3375481))) (node (node (node (lf 10000343173) (lf 131952334995500) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578863022218) (lf 8043681221830785957916) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135043605) (lf 945846088077295652) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549869) (lf 765703199876530214) (lf 16980549869) (lf 16980549869))) (node (node (lf 112709673787531) (lf 113262784577614) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772796967) (lf 1117010363385823276) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 6272631650169745866760) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 9003074065242245660740) (lf 3309861) (lf 3309861))) (node (node (lf 83418980840616371656237060) (lf 7600959357463881646096) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 918844288368394372) (lf 9150485880549023481910) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 68726792478765) (lf 7748371178268217606156) (lf 68726792478765) (lf 68726792478765)) (lf 3162451)) (node (node (lf 778267) (lf 900822184887795736) (lf 778267) (lf 778267)) (node (lf 59928820162629) (lf 9150666036628746534988) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528305913909) (lf 81369229623316) (lf 66528305913909) (lf 66528305913909)) (lf 3408255))) (node (node (node (lf 10134560903) (lf 981880387217866798) (lf 10134560903) (lf 10134560903)) (node (lf 11745452175) (lf 8043744272225569259548) (lf 11745452175) (lf 11745452175)) (node (lf 135804116066455) (lf 129749620613176) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023663) (lf 9002812842170206535722) (lf 2023663) (lf 2023663))) (node (node (lf 9731956875) (lf 1135024766928781398) (lf 9731956875) (lf 9731956875)) (node (lf 3825639449) (lf 9150485876150976970798) (lf 3825639449) (lf 3825639449)) (node (lf 7315693637) (lf 7231889363602151653384) (lf 7315693637) (lf 7315693637)) (lf 3457327)) (node (node (lf 963870385950048390) (lf 963849490866536464) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023109831) (lf 9298059835337991585850) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104127590605) (lf 909804095509299212) (lf 139104127590605) (lf 139104127590605)) (lf 3359067)) (node (node (lf 352291) (lf 981896874993221656) (lf 352291) (lf 352291)) (node (lf 1062962225558880396) (lf 1117012562409111636) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 1062930883168305172) (lf 2023543) (lf 2023543)) (lf 1135014318145765392)))) (node (node (node (node (lf 286739) (lf 136350381572120) (lf 286739) (lf 286739)) (node (lf 56628540137479) (lf 1135039055815114776) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535523123217) (lf 74773166686216) (lf 44535523123217) (lf 44535523123217)) (node (lf 2056315) (lf 9002776810074652622884) (lf 2056315) (lf 2056315))) (node (node (lf 900799099506311300) (lf 981891933365026870) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 133602945179827) (lf 900819985864507436) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407855771) (lf 134148203995216) (lf 138003407855771) (lf 138003407855771)) (node (lf 3457297) (lf 9002893911361545863218) (lf 3457297) (lf 3457297))) (node (node (lf 9731956877) (lf 7379400270195359711248) (lf 9731956877) (lf 9731956877)) (node (lf 12550840477) (lf 9150485879449511854132) (lf 12550840477) (lf 12550840477)) (node (lf 15503777959) (lf 9002893888271801679880) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 14698111115) (lf 98959536521240) (lf 14698111115) (lf 14698111115)) (node (lf 13490512009) (lf 9298086864632337252424) (lf 13490512009) (lf 13490512009)) (node (lf 8855513644349823500462) (lf 9003074034455920082956) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342701))) (node (node (node (lf 1089541) (lf 1135014318951071772) (lf 1089541) (lf 1089541)) (node (lf 303113) (lf 9150368772665060474908) (lf 303113) (lf 303113)) (node (lf 102158438002440724053245970) (lf 882786897200971796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 14020102025499227619436) (lf 9002893903664964468772) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13624369291) (lf 1080973874818842696) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864357) (lf 927853678659469356) (lf 64325255864357) (lf 64325255864357)) (node (lf 876645) (lf 8707493781512778776584) (lf 876645) (lf 876645)) (node (lf 3473693) (lf 1098993765584617528) (lf 3473693) (lf 3473693))) (node (node (lf 12013756563) (lf 7379481334988652527632) (lf 12013756563) (lf 12013756563)) (node (lf 1663171) (lf 8855419039062914973748) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 666609714423037964) (lf 7181262891) (lf 7181262891)) (lf 3391821)) (node (node (lf 1286299) (lf 900818886352863256) (lf 1286299) (lf 1286299)) (node (lf 8634058124478226456770) (lf 9150512914241415659596) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880275) (lf 8707628896098669903892) (lf 16577880275) (lf 16577880275)) (lf 3506553))) (node (node (node (lf 11074117765) (lf 138549404860460) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 7600977378459460927516) (lf 59926403964941) (lf 59926403964941)) (node (lf 1531287650685190164) (lf 1062940778773078054) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1056891) (lf 891803990382542886) (lf 1056891) (lf 1056891))) (node (node (lf 702640716170477700) (lf 1117005970372755534) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968418967) (lf 1135039055815114796) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925315) (lf 7305649318299359805448) (lf 1925315) (lf 1925315)) (node (lf 3457321) (lf 1098987168514834502) (lf 3457321) (lf 3457321))) (node (node (lf 98966046916740) (lf 9150485859658302554128) (lf 98966046916740) (lf 98966046916740)) (node (lf 1630279) (lf 7896125297933001785398) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 7231871351402665394188) (lf 68726792233005) (lf 68726792233005)) (lf 3293523)) (node (node (lf 778255) (lf 1116994970222805016) (lf 778255) (lf 778255)) (node (lf 12249124497688531386380) (lf 1080977167783460942) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 112434676543674628493180980) (lf 7305793440084505690132) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 878287698908119056))) (node (node (node (lf 13355835527) (lf 1135002774548742190) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 8855419025868775440412) (lf 16040452239) (lf 16040452239)) (node (lf 16711868617) (lf 107758515519556) (lf 16711868617) (lf 16711868617)) (node (lf 8658034801) (lf 1062942977796014122) (lf 8658034801) (lf 8658034801))) (node (node (lf 11745222795) (lf 1117012567442522202) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 963865983540953134) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 7748398197666958622728) (lf 6778560549) (lf 6778560549)) (lf 3309875)) (node (node (lf 84626873552489231146975240) (lf 1134986279256752144) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486430125394151096454) (lf 1080966172667183162) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135039063399416012) (lf 7305793435686459179020) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3490139)) (node (node (lf 1400995) (lf 113255335444504) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 8855419057754612645974) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130803) (lf 9003074038853966594068) (lf 16712130803) (lf 16712130803)) (lf 95668450738200)))) (node (node (node (node (lf 1204357) (lf 783715955829489692) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 819740897712635932) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62127843418129) (lf 666609717040283660) (lf 62127843418129) (lf 62127843418129)) (node (lf 8255135803) (lf 9002812838871671652388) (lf 8255135803) (lf 8255135803))) (node (node (lf 1138699) (lf 927848738104918074) (lf 1138699) (lf 1138699)) (node (lf 6863008549520194945170) (lf 900822184887795756) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2072795) (lf 1099008059235991647) (lf 2072795) (lf 2072795)) (node (lf 3277077) (lf 891820483057057848) (lf 3277077) (lf 3277077))) (node (node (lf 1204243) (lf 8855139796094808195088) (lf 1204243) (lf 1204243)) (node (lf 2072757) (lf 8855355988668131672116) (lf 2072757) (lf 2072757)) (node (lf 843849) (lf 9002902895471056437256) (lf 843849) (lf 843849)) (lf 3211591)) (node (node (lf 15944730714125) (lf 5637505048) (lf 15944730714125) (lf 15944730714125)) (node (lf 50033081294923) (lf 1117002666804412488) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323242064) (lf 738671706507608084) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3457393))) (node (node (node (lf 4630585349) (lf 100066497314860) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 8855247889082935050268) (lf 32438747504683) (lf 32438747504683)) (node (lf 1089990970954113218) (lf 945837291984273428) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1711436586065756268) (lf 8707773020082839044132) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 24740957921293) (lf 112163272949836) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170901) (lf 1117004865827602476) (lf 12148170901) (lf 12148170901)) (node (lf 876611) (lf 6272559592575707807752) (lf 876611) (lf 876611)) (node (lf 3408159) (lf 909834882237677636) (lf 3408159) (lf 3408159))) (node (node (lf 29139004465171) (lf 7600869285471334072336) (lf 29139004465171) (lf 29139004465171)) (node (lf 97926681115943860034904130) (lf 9298276004821570879540) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906726059) (lf 8707529812508821061644) (lf 15906726059) (lf 15906726059)) (lf 3440975)) (node (node (lf 1286285) (lf 1116991671687872536) (lf 1286285) (lf 1286285)) (node (lf 8634058124478159274122) (lf 1080976068271833164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 7305712375291212873748) (lf 16309182643) (lf 16309182643)) (lf 3391869))) (node (node (node (lf 13221798021) (lf 819750800632234030) (lf 13221798021) (lf 13221798021)) (node (lf 1351139264859291660) (lf 8855355975473992138780) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12618104422856248573974) (lf 1062942977796333610) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007735) (lf 1098969576328593446) (lf 1007735) (lf 1007735))) (node (node (lf 918820095354028164) (lf 131948912214051) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135252212596886) (lf 7379517380278345973806) (lf 135252212596886) (lf 135252212596886)) (node (lf 1597603) (lf 9002749773083725561864) (lf 1597603) (lf 1597603)) (node (lf 3391789) (lf 1098989367538090058) (lf 3391789) (lf 3391789))) (node (node (lf 3691192343) (lf 8043699229632225706000) (lf 3691192343) (lf 3691192343)) (node (lf 98530627489893313900199942) (lf 1116992771199762486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110016824868412175078228012) (lf 7231889365801174908940) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3424597)) (node (node (lf 1237135) (lf 963880277192015896) (lf 1237135) (lf 1237135)) (node (lf 112713566560397) (lf 9150566958536455831630) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028021) (lf 8707745989688981749780) (lf 139104933028021) (lf 139104933028021)) (lf 878300893047848976))) (node (node (node (lf 1122313) (lf 900827139937992756) (lf 1122313) (lf 1122313)) (node (lf 1433745) (lf 900815587817930796) (lf 1433745) (lf 1433745)) (node (lf 50033349713947) (lf 909835982755938374) (lf 50033349713947) (lf 50033349713947)) (node (lf 3285391) (lf 9002893906963499352106) (lf 3285391) (lf 3285391))) (node (node (lf 13892968591) (lf 1135043458626453624) (lf 13892968591) (lf 13892968591)) (node (lf 11585104751532957843482) (lf 1135002771931168814) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443547845) (lf 9002812823478508863496) (lf 16443547845) (lf 16443547845)) (lf 3506487)) (node (node (lf 10330428900450345598984) (lf 9150566924451595370512) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 44535120453701) (lf 7600977402648716738632) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584211051) (lf 8707745985290935238668) (lf 7584211051) (lf 7584211051)) (lf 3162467)) (node (node (lf 88255274414894044026257412) (lf 117653516222488) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 113813078204559) (lf 9298276023513268551766) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880279) (lf 7231871364596804927524) (lf 16577880279) (lf 16577880279)) (lf 107214597963800)))) (node (node (node (node (lf 1204359) (lf 918823944650850332) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 85767544471580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 101553901283135817486237712) (lf 882782499154460684) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16846315739) (lf 90165322645540) (lf 16846315739) (lf 16846315739))) (node (node (lf 5033517067) (lf 1116999922454822970) (lf 5033517067) (lf 5033517067)) (node (lf 1482805) (lf 1116994970222805036) (lf 1482805) (lf 1482805)) (node (lf 2072781) (lf 6272523563778688778248) (lf 2072781) (lf 2072781)) (node (lf 3408153) (lf 1062957271447273528) (lf 3408153) (lf 3408153))) (node (node (lf 3422773267) (lf 900799095143497744) (lf 3422773267) (lf 3422773267)) (node (lf 516151) (lf 8855364995867386429492) (lf 516151) (lf 516151)) (node (lf 925769) (lf 945830694042075144) (lf 925769) (lf 925769)) (lf 3342663)) (node (node (lf 1279039888305635348) (lf 136347495268376) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 99740291233316286277107722) (lf 8855419050058031251528) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679251) (lf 8707601874500905631764) (lf 7852679251) (lf 7852679251)) (lf 3178869))) (node (node (node (lf 2483200005) (lf 113262784528428) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 7527172387765978988572) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 882795693293994020) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599029) (lf 1098968476817162276) (lf 16980599029) (lf 16980599029))) (node (node (lf 81000833945388945089052676) (lf 1080976068271767619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16443154581) (lf 131948912214060) (lf 16443154581) (lf 16443154581)) (node (lf 1990885) (lf 7748299118475156291592) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 1062957271447371844) (lf 3522847) (lf 3522847))) (node (node (lf 46732801187861) (lf 9297969740255699828752) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681115943859833552900) (lf 900819986669961270) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846250155) (lf 738667308461096972) (lf 16846250155) (lf 16846250155)) (lf 3244369)) (node (node (lf 778273) (lf 100061195714584) (lf 778273) (lf 778273)) (node (lf 44535388921869) (lf 9150548943038434689100) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528306159701) (lf 9002812830075578630164) (lf 66528306159701) (lf 66528306159701)) (lf 3506557))) (node (node (node (lf 4764803079) (lf 927837191689322542) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 8855364982673246896156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16577650887) (lf 1062947375842844722) (lf 16577650887) (lf 16577650887)) (node (lf 974943) (lf 9002893904764476096550) (lf 974943) (lf 974943))) (node (node (lf 3154255887) (lf 138551552344148) (lf 3154255887) (lf 3154255887)) (node (lf 31339772813337) (lf 9150422825756193669166) (lf 31339772813337) (lf 31339772813337)) (node (lf 958565) (lf 7748380183268449107976) (lf 958565) (lf 958565)) (node (lf 3522861) (lf 1098993765584617552) (lf 3522861) (lf 3522861))) (node (node (lf 14429642899) (lf 927820693713305616) (lf 14429642899) (lf 14429642899)) (node (lf 118211393167559) (lf 7600959380553625829434) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104127639757) (lf 801717703244398604) (lf 139104127639757) (lf 139104127639757)) (lf 3424599)) (node (node (lf 2214797329) (lf 1135017065582231576) (lf 2214797329) (lf 2214797329)) (node (lf 15906480325) (lf 1080981565829988436) (lf 15906480325) (lf 15906480325)) (node (lf 1135043461982863540) (lf 909808493958610964) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 107212048072720))) (node (node (node (lf 1677860873) (lf 1080971125033140276) (lf 1677860873) (lf 1677860873)) (node (lf 16107552912) (lf 900818886352863276) (lf 16107552912) (lf 16107552912)) (node (lf 14698569931) (lf 1098987168514957382) (lf 14698569931) (lf 14698569931)) (node (lf 3178765) (lf 9003074050948594499626) (lf 3178765) (lf 3178765))) (node (node (lf 44531361882121) (lf 900799095143333904) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550758555) (lf 819754093865517108) (lf 12550758555) (lf 12550758555)) (node (lf 974951) (lf 74772159856648) (lf 974951) (lf 974951)) (lf 3440955)) (node (node (lf 6107144219) (lf 85764859985944) (lf 6107144219) (lf 6107144219)) (node (lf 4899528713) (lf 8855355999663247949896) (lf 4899528713) (lf 4899528713)) (node (lf 7449731119) (lf 909804095912099852) (lf 7449731119) (lf 7449731119)) (lf 3342691)) (node (node (lf 125355399856260) (lf 138546787287064) (lf 125355399856260) (lf 125355399856260)) (node (lf 113813011087502) (lf 630578720997998600) (lf 113813011087502) (lf 113813011087502)) (node (lf 16577650871) (lf 7748380198661611896868) (lf 16577650871) (lf 16577650871)) (lf 112161125400600))))) (node (node (node (node (node (lf 155653) (lf 117660831105048) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 1080983764853276696) (lf 6912598055) (lf 6912598055)) (node (lf 62127843434573) (lf 891787499385962504) (lf 62127843434573) (lf 62127843434573)) (node (lf 13872528070710259515448) (lf 7231889378995314442276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 110510650499205) (lf 927848737836482614) (lf 110510650499205) (lf 110510650499205)) (node (lf 92487031301390908245950482) (lf 1080962874132037676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16846119067) (lf 115455096930384) (lf 16846119067) (lf 16846119067)) (node (lf 3375377) (lf 1062947375842525234) (lf 3375377) (lf 3375377))) (node (node (lf 10035389081661512728588) (lf 1116971880478343184) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1532085) (lf 900818887158333492) (lf 1532085) (lf 1532085)) (node (lf 16040911015) (lf 882780299124572168) (lf 16040911015) (lf 16040911015)) (lf 3178821)) (node (node (lf 12550627475) (lf 1080949679992307736) (lf 12550627475) (lf 12550627475)) (node (lf 12101424440460528091144) (lf 8043708267617806041160) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040943823) (lf 1062926485121794060) (lf 16040943823) (lf 16040943823)) (lf 3195245))) (node (node (node (lf 1335443) (lf 981891931620196380) (lf 1335443) (lf 1335443)) (node (lf 319497) (lf 1134992876326191132) (lf 319497) (lf 319497)) (node (lf 63227757748243) (lf 1062926485121916940) (lf 63227757748243) (lf 63227757748243)) (node (lf 2072701) (lf 882795692287361060) (lf 2072701) (lf 2072701))) (node (node (lf 11476787339) (lf 963880284506996808) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 1080973869248479276) (lf 64324987412517) (lf 64324987412517)) (node (lf 778331) (lf 7453115184498247565320) (lf 778331) (lf 778331)) (node (lf 3375389) (lf 1062960569982206008) (lf 3375389) (lf 3375389))) (node (node (lf 14161191059) (lf 981863889644126224) (lf 14161191059) (lf 14161191059)) (node (lf 680003) (lf 1135006070466052148) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 9003074032256896827400) (lf 7315742795) (lf 7315742795)) (lf 3260747)) (node (node (lf 10537361557) (lf 1080959575597105176) (lf 10537361557) (lf 10537361557)) (node (lf 120410282221707) (lf 9298276015816687157320) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846332147) (lf 9002758786880050085908) (lf 16846332147) (lf 16846332147)) (lf 3408249))) (node (node (node (lf 11074084997) (lf 131954482479148) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 8855337961075482624028) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1531287650685304900) (lf 1062939679261450276) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980549869) (lf 801731996895559718) (lf 16980549869) (lf 16980549869))) (node (node (lf 86321394720901) (lf 963883583041880142) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730989123407757334) (lf 1080983764853276716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892547) (lf 6567779555349635563528) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 9002920943954426413126) (lf 3326245) (lf 3326245))) (node (node (lf 810733704834072708) (lf 900799095949033488) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8412634141899923931268) (lf 9298059833138968330294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930637) (lf 8707601870102859120652) (lf 68727060930637) (lf 68727060930637)) (lf 3195219)) (node (node (lf 188431) (lf 918836583665713176) (lf 188431) (lf 188431)) (node (lf 44535388872717) (lf 9298239989218691383372) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727329169461) (lf 945837291111645204) (lf 68727329169461) (lf 68727329169461)) (lf 3441023))) (node (node (node (lf 11208302727) (lf 1080959579020197934) (lf 11208302727) (lf 11208302727)) (node (lf 16040452267) (lf 8855401011470265925660) (lf 16040452267) (lf 16040452267)) (node (lf 1108003719927611542) (lf 134148203995192) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16779231470) (lf 882798990016839722) (lf 16779231470) (lf 16779231470))) (node (node (lf 9731956871) (lf 1080983768276009050) (lf 9731956871) (lf 9731956871)) (node (lf 8120639541) (lf 918829987132964910) (lf 8120639541) (lf 8120639541)) (node (lf 7315693605) (lf 7305676339897124077576) (lf 7315693605) (lf 7315693605)) (lf 3506479)) (node (node (lf 13745439023113) (lf 981863889644453904) (lf 13745439023113) (lf 13745439023113)) (node (lf 118211393151111) (lf 8043699252721969889338) (lf 118211393151111) (lf 118211393151111)) (node (lf 9298240007368016167116) (lf 76971183112204) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391835)) (node (node (lf 417827) (lf 1080976068271767576) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 1117024657037197396) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1098959680724140052) (lf 8121147479) (lf 8121147479)) (lf 107212852920344)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136352529055768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1135043453861691416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843434513) (lf 945830694914506760) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389615707) (lf 801730897383931940) (lf 8389615707) (lf 8389615707))) (node (node (lf 109960357789828) (lf 1135014320695902262) (lf 109960357789828) (lf 109960357789828)) (node (lf 133603213615283) (lf 918834384642424876) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003407790235) (lf 1062964968028889170) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490065) (lf 9002902918560800620594) (lf 3490065) (lf 3490065))) (node (node (lf 9731956873) (lf 7526974222785304559632) (lf 9731956873) (lf 9731956873)) (node (lf 16980074677) (lf 9298059832039456702516) (lf 16980074677) (lf 16980074677)) (node (lf 1108016365720617126) (lf 891787498379329544) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3293509)) (node (node (lf 14698373275) (lf 100059182366744) (lf 14698373275) (lf 14698373275)) (node (lf 13490495625) (lf 963880277192114248) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 6125057704176870785044) (lf 1974385) (lf 1974385)) (lf 3285391))) (node (node (node (lf 872488965) (lf 95668450738220) (lf 872488965) (lf 872488965)) (node (lf 466953) (lf 7379508363183486566428) (lf 466953) (lf 466953)) (node (lf 102158438020455122562727954) (lf 891794096455729172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 14020102025499227619436) (lf 891802891542118436) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13624500363) (lf 1117002671837872200) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 112155823800364) (lf 64325255864341) (lf 64325255864341)) (node (lf 942181) (lf 9002641686692668473352) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 1099008059235991608) (lf 3490077) (lf 3490077))) (node (node (lf 14161240211) (lf 783705505637187600) (lf 14161240211) (lf 14161240211)) (node (lf 1728707) (lf 9150566944242804670516) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 7231790286609372577804) (lf 16040960235) (lf 16040960235)) (lf 3490125)) (node (node (lf 10537312397) (lf 918833285130780696) (lf 10537312397) (lf 10537312397)) (node (lf 8043708269824413548682) (lf 9298086866831360507980) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880243) (lf 9002776801278559600660) (lf 16577880243) (lf 16577880243)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 138551552344108) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 918820091528314908) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 1098969576328912934) (lf 1761367) (lf 1761367)) (node (lf 1056887) (lf 909818389160460326) (lf 1056887) (lf 1056887))) (node (node (lf 7526974222789667537028) (lf 1135020368882270286) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135801968320663) (lf 1135043453861691436) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925283) (lf 738665111048454152) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 9002956972751445442630) (lf 3162411) (lf 3162411))) (node (node (lf 810733704834072708) (lf 9298059812248247402512) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 47834058006599) (lf 8855355989767643299894) (lf 47834058006599) (lf 47834058006599)) (node (lf 110016824881924623630630988) (lf 747674509326467084) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342675)) (node (node (lf 86441664369572614215221262) (lf 918844280247222296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12249124497688531337228) (lf 1117005965339295822) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 112434676557187076642734132) (lf 7453367392674450538516) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 89619861700624))) (node (node (node (lf 11208417415) (lf 1135014320159031342) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 9150566931048665137180) (lf 96218744414351) (lf 96218744414351)) (node (lf 2040009) (lf 945863680263340100) (lf 2040009) (lf 2040009)) (node (lf 3162371) (lf 1098971775351849002) (lf 3162371) (lf 3162371))) (node (node (lf 13892706443) (lf 1135026965952036954) (lf 13892706443) (lf 13892706443)) (node (lf 11584834533905444192282) (lf 981880382318870574) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16443613413) (lf 8707628889501600137224) (lf 16443613413) (lf 16443613413)) (lf 3326259)) (node (node (lf 10330320810210796666888) (lf 8043744265628499492880) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8486466154191170060422) (lf 9150566947541339553850) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413930598604) (lf 7453367388276404027404) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3539291)) (node (node (lf 1466531) (lf 963883575726948376) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 9150566962934502342742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130791) (lf 6272640672762163413028) (lf 16712130791) (lf 16712130791)) (lf 98966985670680)))) (node (node (node (node (lf 1335429) (lf 878300893853155356) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 900805692213264412) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62127843385361) (lf 738667311078342668) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980599027) (lf 882795691481956388) (lf 16980599027) (lf 16980599027))) (node (node (lf 1006739467) (lf 107214866645050) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 918836583665713196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794205) (lf 5460866824533992112136) (lf 1794205) (lf 1794205)) (node (lf 3293461) (lf 909834881834975288) (lf 3293461) (lf 3293461))) (node (node (lf 3422724115) (lf 9150287701274697891856) (lf 3422724115) (lf 3422724115)) (node (lf 2072733) (lf 9150503893848021368884) (lf 2072733) (lf 2072733)) (node (lf 991333) (lf 909801896888844296) (lf 991333) (lf 991333)) (lf 3227975)) (node (node (lf 18143888187405) (lf 117653515894808) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233317385855918146) (lf 1135017065582329928) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194349) (lf 7231862348601457147924) (lf 16175194349) (lf 16175194349)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 102265520603180) (lf 1409392645) (lf 1409392645)) (node (lf 58827026571307) (lf 9150395794262824747036) (lf 58827026571307) (lf 58827026571307)) (node (lf 981902380672499858) (lf 1062930883168428052) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1711438235534524524) (lf 9002920925262728740900) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 42333143965709) (lf 963882483530252364) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443154611) (lf 113255335444524) (lf 16443154611) (lf 16443154611)) (node (lf 106994141370981130044981282) (lf 666607515399782408) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 7748542345840383574084) (lf 3440927) (lf 3440927))) (node (node (lf 29139004497941) (lf 810727103401459728) (lf 29139004497941) (lf 29139004497941)) (node (lf 97926090784102505085681668) (lf 7379535399074901999670) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040943819) (lf 9002677717688710758412) (lf 16040943819) (lf 16040943819)) (lf 3457359)) (node (node (lf 270363) (lf 1135006070465789976) (lf 270363) (lf 270363)) (node (lf 1679437) (lf 1117004865827668044) (lf 1679437) (lf 1679437)) (node (lf 9224480056519836713138) (lf 801722102901522452) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 837765199141748782) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351139264859242508) (lf 9150503880653881835548) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14430134471) (lf 1098971775352168490) (lf 14430134471) (lf 14430134471)) (node (lf 1007727) (lf 882796791798988838) (lf 1007727) (lf 1007727))) (node (node (lf 918820095555379332) (lf 131948912214083) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135252212498582) (lf 7527091332868290822190) (lf 135252212498582) (lf 135252212498582)) (node (lf 8929278100447367282850) (lf 6272640657369000624136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440941) (lf 9002956974950468698186) (lf 3440941) (lf 3440941))) (node (node (lf 5838675991) (lf 8855355968876922372112) (lf 5838675991) (lf 5838675991)) (node (lf 98531217785703672605851654) (lf 9150666024534118629430) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016824881924623227781164) (lf 7305676342096147333132) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3539285)) (node (node (lf 10335993998) (lf 981894675969933336) (lf 10335993998) (lf 10335993998)) (node (lf 15906480331) (lf 9150666037728258162766) (lf 15906480331) (lf 15906480331)) (node (lf 136905641205941) (lf 9002893894868871446548) (lf 136905641205941) (lf 136905641205941)) (lf 900827137522073616))) (node (node (node (lf 1140924423) (lf 107214463991860) (lf 1140924423) (lf 1140924423)) (node (lf 1974447) (lf 918829986595848236) (lf 1974447) (lf 1974447)) (node (lf 12765696389844703002698) (lf 108858027147334) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293443) (lf 8707755008982864412714) (lf 3293443) (lf 3293443))) (node (node (lf 7600842263877932630150) (lf 702640708586242064) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824107) (lf 9150666020136072118318) (lf 12550824107) (lf 12550824107)) (node (lf 16443547813) (lf 882780298319167496) (lf 16443547813) (lf 16443547813)) (lf 3522871)) (node (node (lf 10330428900450345582600) (lf 9150666003643397701648) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4899528773) (lf 918844280784126024) (lf 4899528773) (lf 4899528773)) (node (lf 7584211047) (lf 9002893890470824935436) (lf 7584211047) (lf 7584211047)) (lf 3195235)) (node (node (lf 125906229436549) (lf 119852807913496) (lf 125906229436549) (lf 125906229436549)) (node (lf 131405532717199) (lf 9150666044325327929434) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880247) (lf 7305658340891777351716) (lf 16577880247) (lf 16577880247)) (lf 102265520603160)))) (node (node (node (node (lf 1335431) (lf 918841536836894748) (lf 1335431) (lf 1335431)) (node (lf 2617548809) (lf 963856087935975452) (lf 2617548809) (lf 2617548809)) (node (lf 12396716465226540220432) (lf 891789698409218060) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16846315707) (lf 945846087204667428) (lf 16846315707) (lf 16846315707))) (node (node (lf 9597722763) (lf 1135014320964337722) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 918844280247222316) (lf 31339638579237) (lf 31339638579237)) (node (lf 1679517) (lf 6567671468958578475016) (lf 1679517) (lf 1679517)) (node (lf 3424537) (lf 1098986069003108408) (lf 3424537) (lf 3424537))) (node (node (lf 5570453523) (lf 918813493921415184) (lf 5570453523) (lf 5570453523)) (node (lf 516143) (lf 963869282075836468) (lf 516143) (lf 516143)) (node (lf 991305) (lf 1062924286098538504) (lf 991305) (lf 991305)) (lf 3424585)) (node (node (lf 1279039888305635340) (lf 138546786959384) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 99740291233317385788735498) (lf 9150566955237920948296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 9002749779680795328532) (lf 7852679219) (lf 7852679219)) (lf 3277173))) (node (node (node (lf 4630683653) (lf 13086916652) (lf 4630683653) (lf 4630683653)) (node (lf 837765199679471754) (lf 7600959364060951412764) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135158341) (lf 891802892548751396) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599021) (lf 8707809048879858073636) (lf 16980599021) (lf 16980599021))) (node (node (lf 81000834017446539126980612) (lf 1080976073842098252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322458773) (lf 136347495596076) (lf 134702322458773) (lf 134702322458773)) (node (lf 1876163) (lf 8707529810309797806088) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 1098986069003206724) (lf 3178789) (lf 3178789))) (node (node (lf 83418980840616371656237074) (lf 7379535378184181071888) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 125907571875973) (lf 7896107283534492270646) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772246187) (lf 7231862344203410636812) (lf 15772246187) (lf 15772246187)) (lf 3260753)) (node (node (lf 221207) (lf 1080963973643681816) (lf 221207) (lf 221207)) (node (lf 59928551710789) (lf 9298122895628379537484) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867109) (lf 882786895388934164) (lf 68727597867109) (lf 68727597867109)) (lf 3539325))) (node (node (node (lf 4764852231) (lf 95668451049518) (lf 4764852231) (lf 4764852231)) (node (lf 11142328850567594852366) (lf 9150512887853136592924) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430036119) (lf 107758515421240) (lf 14430036119) (lf 14430036119)) (node (lf 115457138689183988937637950) (lf 1062940778772955174) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301739535) (lf 981902379597906006) (lf 5301739535) (lf 5301739535)) (node (lf 3825655833) (lf 7527172397661583638574) (lf 3825655833) (lf 3825655833)) (node (lf 827461) (lf 8707610875103090622472) (lf 827461) (lf 827461)) (node (lf 3359023) (lf 1099008059235991632) (lf 3359023) (lf 3359023))) (node (node (lf 12282159239) (lf 8855364976076177129488) (lf 12282159239) (lf 12282159239)) (node (lf 127007486189767) (lf 900822185693216826) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104396091621) (lf 9002812825677532119052) (lf 139104396091621) (lf 139104396091621)) (lf 3473751)) (node (node (lf 1335331) (lf 927853678659469336) (lf 1335331) (lf 1335331)) (node (lf 13758931085) (lf 1117010363385823316) (lf 13758931085) (lf 13758931085)) (node (lf 1117027414004498612) (lf 7748542319452104507412) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 981891930814890000))) (node (node (node (lf 40133852274697) (lf 1135014320561684532) (lf 40133852274697) (lf 40133852274697)) (node (lf 1466419) (lf 918833285130780716) (lf 1466419) (lf 1466419)) (node (lf 16846119123) (lf 111057050402890) (lf 16846119123) (lf 16846119123)) (node (lf 3195149) (lf 882803388063350834) (lf 3195149) (lf 3195149))) (node (node (lf 44532435656717) (lf 918813493921251344) (lf 44532435656717) (lf 44532435656717)) (node (lf 16845856939) (lf 837768492375031860) (lf 16845856939) (lf 16845856939)) (node (lf 843847) (lf 945830694041878536) (lf 843847) (lf 843847)) (lf 3473723)) (node (node (lf 6107389979) (lf 900805692213133336) (lf 6107389979) (lf 6107389979)) (node (lf 5436416069) (lf 9150503904843137646664) (lf 5436416069) (lf 5436416069)) (node (lf 16175194347) (lf 7748542315054057996300) (lf 16175194347) (lf 16175194347)) (lf 3178857)) (node (node (lf 1026919682161262724) (lf 981902372551442456) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130855776895118) (lf 666607518017028104) (lf 130855776895118) (lf 130855776895118)) (node (lf 9150697582724241866934) (lf 8707610890496253411364) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 112163272884248))))) (node (node (node (node (node (lf 548869) (lf 119859854393368) (lf 548869) (lf 548869)) (node (lf 3691307015) (lf 1117012562409111576) (lf 3691307015) (lf 3691307015)) (node (lf 44535523155985) (lf 909801897895477256) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712130805) (lf 7305676355290286866468) (lf 16712130805) (lf 16712130805))) (node (node (lf 79174032212100) (lf 100066497560630) (lf 79174032212100) (lf 79174032212100)) (node (lf 92487031319405306755432466) (lf 1116991671687872556) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407855819) (lf 129749620613200) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408145) (lf 1098976173398360114) (lf 3408145) (lf 3408145))) (node (node (lf 10035389081661512728584) (lf 702640709660016656) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1532061) (lf 8043681235024925491252) (lf 1532061) (lf 1532061)) (node (lf 16577781959) (lf 7748515291257270468616) (lf 16577781959) (lf 16577781959)) (lf 3195205)) (node (node (lf 14698111123) (lf 1116978477548142616) (lf 14698111123) (lf 14698111123)) (node (lf 13490512069) (lf 8855365006862502707272) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 1098955282677628940) (lf 16040911055) (lf 16040911055)) (lf 3244397))) (node (node (node (lf 1597587) (lf 1080971123422527516) (lf 1597587) (lf 1597587)) (node (lf 3825508361) (lf 7379481341585722294300) (lf 3825508361) (lf 3825508361)) (node (lf 102158438020456222141603906) (lf 1098955282677751820) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727732084845) (lf 7748515306650433257508) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13624270987) (lf 981894680869027912) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 1117002666804314156) (lf 64324987412501) (lf 64324987412501)) (node (lf 778327) (lf 630578719991365640) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 129749620490296) (lf 3391773) (lf 3391773))) (node (node (lf 12013723795) (lf 1116971880478507024) (lf 12013723795) (lf 12013723795)) (node (lf 1614019) (lf 8855401024664405458996) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 6051198665889813790732) (lf 7315742763) (lf 7315742763)) (lf 3293515)) (node (node (lf 10537361549) (lf 1116988373152940056) (lf 10537361549) (lf 10537361549)) (node (lf 129207314800843) (lf 927853679062138956) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662547) (lf 6567806583544469602324) (lf 16443662547) (lf 16443662547)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 136350381572140) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 9150485866255372320796) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531270608053633044) (lf 1098968476817285156) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2072821) (lf 9002812839971183280166) (lf 2072821) (lf 2072821))) (node (node (lf 112709673787525) (lf 981897981551394894) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617327796375) (lf 1117012562409111596) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 738665109437841416) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 945864778902536262) (lf 3162407) (lf 3162407))) (node (node (lf 85771907383428) (lf 8043681215233716191248) (lf 85771907383428) (lf 85771907383428)) (node (lf 1026930679425286276) (lf 7600977392753112088630) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930605) (lf 9002749775282748817420) (lf 68727060930605) (lf 68727060930605)) (lf 3227987)) (node (node (lf 778263) (lf 102260219002904) (lf 778263) (lf 778263)) (node (lf 59928820162573) (lf 9298276018015710412876) (lf 59928820162573) (lf 59928820162573)) (node (lf 112434676557187077582258228) (lf 1062930883168108564) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3506559))) (node (node (node (lf 13355786375) (lf 1116988376039227438) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 9150548916650155622428) (lf 11745419407) (lf 11745419407)) (node (lf 1761481) (lf 891820484734795844) (lf 1761481) (lf 1761481)) (node (lf 8658067577) (lf 909820588183715882) (lf 8658067577) (lf 8658067577))) (node (node (lf 11745239183) (lf 1080983770423492698) (lf 11745239183) (lf 11745239183)) (node (lf 66524279119897) (lf 9150503890549486485550) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852564549) (lf 7453250292487068925960) (lf 7852564549) (lf 7852564549)) (lf 3522863)) (node (node (lf 31337759301653) (lf 1080943082922999824) (lf 31337759301653) (lf 31337759301653)) (node (lf 8486466157489772093634) (lf 9150503897146556252218) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135039063399416036) (lf 1062926485121597452) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440987)) (node (node (lf 1351843) (lf 1117004865827602456) (lf 1351843) (lf 1351843)) (node (lf 44535523139655) (lf 1135039055815114836) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147447) (lf 8707809040083765051412) (lf 8121147447) (lf 8121147447)) (lf 10939105304)))) (node (node (node (node (lf 1106053) (lf 138551552344088) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 783712100156801052) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843418185) (lf 1062924286098661384) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389615675) (lf 801730898994544676) (lf 8389615675) (lf 8389615675))) (node (node (lf 109960827576454) (lf 900827140340645946) (lf 109960827576454) (lf 109960827576454)) (node (lf 102816619585683) (lf 927841584031383596) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126020317460381850) (lf 1098993765584617535) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522833) (lf 9002956961756329164850) (lf 3522833) (lf 3522833))) (node (node (lf 9731940489) (lf 702640712344371216) (lf 9731940489) (lf 9731940489)) (node (lf 16980074653) (lf 7600977391653600460852) (lf 16980074653) (lf 16980074653)) (node (lf 925799) (lf 7748524298456525225992) (lf 925799) (lf 925799)) (lf 3342661)) (node (node (lf 8043618171440365453450) (lf 109955994976280) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 110514207752328) (lf 981894675970031688) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584211053) (lf 6272631656766815633428) (lf 7584211053) (lf 7584211053)) (lf 3375473))) (node (node (node (lf 1409359877) (lf 98966985670700) (lf 1409359877) (lf 1409359877)) (node (lf 1333096278577676296) (lf 7600869292068403839004) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 102158438020456222074355730) (lf 909808494965243924) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1711438235534573684) (lf 8707755005684329529380) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 7453250302387237781643) (lf 1135017070347386952) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 963882476215304236) (lf 64324987297813) (lf 64324987297813)) (node (lf 876647) (lf 6051198663690790535176) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 891820483728162884) (lf 3522845) (lf 3522845))) (node (node (lf 14161436819) (lf 7379508356586416799760) (lf 14161436819) (lf 14161436819)) (node (lf 1613893) (lf 9150666023434607001652) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 666609716033650700) (lf 16846266603) (lf 16846266603)) (lf 3359055)) (node (node (lf 10537312397) (lf 98961684070424) (lf 10537312397) (lf 10537312397)) (node (lf 8634004080183119200394) (lf 963882476215369804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315731) (lf 801722101290909716) (lf 16846315731) (lf 16846315731)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 810743601377476654) (lf 11074183301) (lf 11074183301)) (node (lf 1351104630041640972) (lf 7896125283639350624284) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12617996332616565440534) (lf 93462716678186) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1056879) (lf 91264834273318) (lf 1056879) (lf 1056879))) (node (node (lf 918813498284261508) (lf 117660831105108) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617260679318) (lf 810743596075876398) (lf 100617260679318) (lf 100617260679318)) (node (lf 1990851) (lf 7748371176069194350600) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 945866977925791818) (lf 3309867) (lf 3309867))) (node (node (lf 98966516703364) (lf 7600977371862391160848) (lf 98966516703364) (lf 98966516703364)) (node (lf 47833655336967) (lf 9150503894947532996662) (lf 47833655336967) (lf 47833655336967)) (node (lf 110016382146554406048989228) (lf 8707610877302113878028) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375445)) (node (node (lf 1269911) (lf 927851479636181016) (lf 1269911) (lf 1269911)) (node (lf 13758980293) (lf 8043744299713359953998) (lf 13758980293) (lf 13758980293)) (node (lf 136905641320629) (lf 882786896194338836) (lf 136905641320629) (lf 136905641320629)) (lf 107212047745040))) (node (node (node (lf 13355901063) (lf 819754099167117364) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 9150666010240467468316) (lf 131403384971407) (lf 131403384971407)) (node (lf 16644751560) (lf 1062957271447494724) (lf 16644751560) (lf 16644751560)) (node (lf 3187075) (lf 7305793452179133595690) (lf 3187075) (lf 3187075))) (node (node (lf 11745222791) (lf 1117024662070427760) (lf 11745222791) (lf 11745222791)) (node (lf 11585104751532957909034) (lf 1080959575597416494) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15906676933) (lf 801715504221143048) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 10330428900450345598996) (lf 8855401004873196158992) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8486466157489704943750) (lf 9150666026733141884986) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399366860) (lf 882782498147827724) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3318163)) (node (node (lf 1351717) (lf 1080977167783411736) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929432590) (lf 9298140915524447191126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130775) (lf 6567788577942053109796) (lf 16712130775) (lf 16712130775)) (lf 107214463729688)))) (node (node (node (node (lf 1597573) (lf 878301993364799516) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 918820090991181852) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396716465226540220488) (lf 747674510333100044) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16980599003) (lf 891802890870915108) (lf 16980599003) (lf 16980599003))) (node (node (lf 2885787659) (lf 1080971125435793466) (lf 2885787659) (lf 2885787659)) (node (lf 8929061900174174208146) (lf 102260219002924) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16980336845) (lf 6051162634893771505672) (lf 16980336845) (lf 16980336845)) (node (lf 3326229) (lf 107757508788280) (lf 3326229) (lf 3326229))) (node (node (lf 5570207763) (lf 9297861653864642740240) (lf 5570207763) (lf 5570207763)) (node (lf 138550948823196) (lf 9298077846437966217268) (lf 138550948823196) (lf 138550948823196)) (node (lf 8121098313) (lf 8707773004689676255240) (lf 8121098313) (lf 8121098313)) (lf 3260743)) (node (node (lf 10477894764999764770828) (lf 119852807585816) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99739700883462732043010058) (lf 8043744296414825070664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175186156) (lf 738671708118220820) (lf 16175186156) (lf 16175186156)) (lf 3506545))) (node (node (node (lf 2483134469) (lf 109964249595948) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 7379535384781250838556) (lf 58827831877675) (lf 58827831877675)) (node (lf 1089988771729391762) (lf 1098959680724262932) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139105067245805) (lf 945846087204864036) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 42334217707533) (lf 981896882039767116) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148056213) (lf 981897974504865836) (lf 12148056213) (lf 12148056213)) (node (lf 1892581) (lf 7231790284410349322248) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 8707773037675025088580) (lf 3473695) (lf 3473695))) (node (node (lf 46731190542357) (lf 8855247882485865283600) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681079912863791333380) (lf 9150422830154240180278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 6125057699778824273932) (lf 16040943787) (lf 16040943787)) (lf 3178833)) (node (node (lf 270359) (lf 900819985864507416) (lf 270359) (lf 270359)) (node (lf 44535388921925) (lf 1135019264605585484) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007157) (lf 7748434233061047418900) (lf 2007157) (lf 2007157)) (lf 3441021))) (node (node (node (lf 1105927) (lf 900827139535339566) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 9298077833243826683932) (lf 1433647) (lf 1433647)) (node (lf 16577650899) (lf 882803389875388466) (lf 16577650899) (lf 16577650899)) (node (lf 1007711) (lf 7748515307749944885286) (lf 1007711) (lf 1007711))) (node (node (lf 1171471) (lf 131954482479188) (lf 1171471) (lf 1171471)) (node (lf 1107986125593821334) (lf 819750795330633774) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876069) (lf 747672308692598792) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 9003074068540780544074) (lf 3457325) (lf 3457325))) (node (node (lf 5838921751) (lf 9150503874056812068880) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821732469624815622) (lf 9298276005921082507318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091627) (lf 765688907835981836) (lf 139104396091627) (lf 139104396091627)) (lf 3359063)) (node (node (lf 2214830105) (lf 1080973869248479256) (lf 2214830105) (lf 2214830105)) (node (lf 13758980237) (lf 9298239990318203011150) (lf 13758980237) (lf 13758980237)) (node (lf 1135043461982863588) (lf 7748524305053594992660) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 918841536031588368))) (node (node (node (lf 1677795335) (lf 963877534721294388) (lf 1677795335) (lf 1677795335)) (node (lf 16174669969) (lf 95663149137964) (lf 16174669969) (lf 16174669969)) (node (lf 12765696389844703002650) (lf 945864779774967878) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3318163) (lf 1062942977796210730) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 79167790186512) (lf 1187857) (lf 1187857)) (node (lf 12550824091) (lf 7379517383576880857140) (lf 12550824091) (lf 12550824091)) (node (lf 15369543845) (lf 891787497708126216) (lf 15369543845) (lf 15369543845)) (lf 3359035)) (node (node (lf 1269787) (lf 9298239956233342550032) (lf 1269787) (lf 1269787)) (node (lf 5436416071) (lf 7896125307828606435400) (lf 5436416071) (lf 5436416071)) (node (lf 7584211023) (lf 8707754992490189996044) (lf 7584211023) (lf 7584211023)) (lf 3260771)) (node (node (lf 98967120789636) (lf 131948912214040) (lf 98967120789636) (lf 98967120789636)) (node (lf 131405532684431) (lf 9298276025712291807322) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577781975) (lf 7453232293481722200100) (lf 16577781975) (lf 16577781975)) (lf 107214866432024)))) (node (node (node (node (lf 1597575) (lf 927848736091652124) (lf 1597575) (lf 1597575)) (node (lf 319525) (lf 981870486713892892) (lf 319525) (lf 319525)) (node (lf 12396716465226540187664) (lf 909804096918732812) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16846250203) (lf 1062939679261130788) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403029131) (lf 918844288233209928) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 927851479636181036) (lf 31339638579221) (lf 31339638579221)) (node (lf 2072733) (lf 630578718380752904) (lf 2072733) (lf 2072733)) (node (lf 3473689) (lf 108857020432440) (lf 3473689) (lf 3473689))) (node (node (lf 10134659219) (lf 927820693310373904) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 981883680853753908) (lf 565315) (lf 565315)) (node (lf 13282196226605658701896) (lf 1098953083654373384) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3162443)) (node (node (lf 1279038238836817932) (lf 900815587817930776) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 120410416455883) (lf 9298140907827865796680) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255332435) (lf 747678905762365460) (lf 8255332435) (lf 8255332435)) (lf 3309941))) (node (node (node (lf 4630814725) (lf 117658683621420) (lf 4630814725) (lf 4630814725)) (node (lf 1053944579064422562) (lf 900805693018800156) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 46734814781461) (lf 909817291058266148) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599021) (lf 9002956954059747770404) (lf 16980599021) (lf 16980599021))) (node (node (lf 81000834017453136196747268) (lf 1117004870861127756) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1098977826827436180) (lf 138546787287084) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1876131) (lf 9002677715489687502856) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 8707809066472044118084) (lf 3227941) (lf 3227941))) (node (node (lf 83418980840614172431630340) (lf 9150422809263519252496) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 125907840311429) (lf 8043681236124437119030) (lf 125907840311429) (lf 125907840311429)) (node (lf 9224444023324234301610) (lf 7305649320498383061004) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293521)) (node (node (lf 221199) (lf 1116992771199516696) (lf 221199) (lf 221199)) (node (lf 42336231399437) (lf 8855419052257054507084) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867093) (lf 891794094777892884) (lf 68727597867093) (lf 68727597867093)) (lf 3359103))) (node (node (node (lf 4765048839) (lf 107214061338670) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 1080949679992766492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16577650839) (lf 6375997496) (lf 16577650839) (lf 16577650839)) (node (lf 2056439) (lf 9002956955159259398182) (lf 2056439) (lf 2056439))) (node (node (lf 3154239499) (lf 1080981571400237142) (lf 3154239499) (lf 3154239499)) (node (lf 8120639543) (lf 900815588623450158) (lf 8120639543) (lf 8120639543)) (node (lf 827429) (lf 9002758780282980319240) (lf 827429) (lf 827429)) (node (lf 3408175) (lf 9003074072938827055186) (lf 3408175) (lf 3408175))) (node (node (lf 14429642887) (lf 9150512881256066826256) (lf 14429642887) (lf 14429642887)) (node (lf 113812943986823) (lf 8043681238323460374586) (lf 113812943986823) (lf 113812943986823)) (node (lf 132507057823949) (lf 882782497342423052) (lf 132507057823949) (lf 132507057823949)) (lf 3490135)) (node (node (lf 303139) (lf 112155823800344) (lf 303139) (lf 303139)) (node (lf 130305886822541) (lf 1135024762163740756) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135041812513980596) (lf 9002920916466635718676) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1080971122617221136))) (node (node (node (lf 4899086345) (lf 837769597188259894) (lf 4899086345) (lf 4899086345)) (node (lf 32439284441139) (lf 98961684070444) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698569883) (lf 945866978798223434) (lf 14698569883) (lf 14698569883)) (node (lf 3244301) (lf 891810587452309554) (lf 3244301) (lf 3244301))) (node (node (lf 10035172900632860393480) (lf 79170474541072) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16845856923) (lf 9150422829054728552500) (lf 16845856923) (lf 16845856923)) (node (lf 843815) (lf 1062924286098341896) (lf 843815) (lf 843815)) (lf 3506491)) (node (node (lf 10537361555) (lf 918820090991050776) (lf 10537361555) (lf 10537361555)) (node (lf 44535120437257) (lf 9298077857433082495048) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194343) (lf 8707773006888699510796) (lf 16175194343) (lf 16175194343)) (lf 3211625)) (node (node (lf 1026919682161262724) (lf 1080981565829988376) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130855776862350) (lf 738665112055087112) (lf 130855776862350) (lf 130855776862350)) (node (lf 2039929) (lf 9002758795676143108132) (lf 2039929) (lf 2039929)) (lf 113262784528408))))))
set_option maxRecDepth 524288 in
private def p28732 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc25a46bb8ef612d235cc7790969073635c81cc8d6f1adc0e646b58d760732358c6b5039919e635881cc801b19e400646758cea0032336c66d00193ee6028871085db0c6417642f186320bc2179c31905e511de252847688a3129c228444f894e113a229c4a708a50fbe25483ee872f0c8c1cb439b86460e6a1cac323072910b6192842c9f4307ac7d0477f864e1dfa1a3c327068d3dfe0f48f7e9e0b0c9c7824f8b864e3e2a7c4c32d1f1107de0f381f69ec714ac7b146dd86561b727a3c5b31e8d3cf61958f3c9e130c7c7844f1d89ca3c72774c32b1dd13cc61908f309e0f013478341f983ce07e211ec1eb047909060f58240847f07ac11f4031865600c21a2c32706890d06193834087670cac1d943ad86560eb21d5c32b075510ce1968432843307a410c421583d2085210dc1e90435090e0f5824284db0294136429383da0a4a14ac1ed052910ee196843a886b0cb421a421383d2084a1b6c32906d90a660f68298852f07b414b424583d609121b7c32906dd0dae194836a86cf0ca41b3436986520da21d7c32b075d0ec619583b088730cb421c40ef865203ba7c8c4f11e7119ee0f5867a89a7134c7c842bd89ea0af20fec1e703f93cde0f68f369f6f01447774fb58f6a1ecc3174fb38362052234ec7a90d393ec60ec80b30bc206fc0cb4faf8b22386a7d6cd491ca2092c7214fab88fe0752359c6b303993ea601e83388d931ea4364475f8ee21d7a377c7a90ddd3e9e2e48fa586721e7e386879e9cb7045472f4da19b42396a7d1c27912713e8613180a504813e7e34a879e9f3b1424304477f89de1dfa077c0710a160dba075c0ef01d600a219cc31f0671395e00b84bd03f5368e262801f042d10de19684369b4336846d184431cad3686220843d1b413e6e0bc819a9f33062c07181d48d5f1c0c3574f9782fa184c2118476868f011c1a34f958afe15f426a47a78f521e9a7abc4f71ead397e18f803d027e3d6419c44378b6610da72dcda51cbe10fc72d4437825e10da7c9c9f900f625a27c8c4c5003e0862782c04d1e093e3e0228f8d80ca021a1a4c3cf06913e2e02983489f13049421c4f87802e007c0434f859efa3dfa7c1c043028e3e0600d80869eff019410c4f7d8a121414332428583ca0a127bdcac308462b1a7bcc32d024a10da7bbc32d086d3dd627881fa9ee7010c0464f7185aa05740464d799af236041f38d869edf3ac475c83e71d793db606d825e8cf714f40568242847719ec11d4335863e0cd211dc1e3012e08ea7b5c941147602cc54e46cd84961b327b4c987120a02cc4cd467b9dea19ea7b3c6690c5d1b3e191852b0d9e3d8a7b2c0391ec13d8e0f1809b047507fe0f381fe9ec3138c19d46cd8792138c293831f03c6025c01c823b0d9a0cea386c76f0e1907f627b805303f91a563b7869483ef012c0fb4f5f85d217220ffc04b03fd3d7627686450bb13d6e32385da9eb31c3c34bc7010d2d3d5e02981fa9eab130426186229ea712e425d86229da3142c7684f518276066a7a5c0e907f91e46334860d0a8a18c42c987b30f6a1e4215ec1e7057a3d2a7a7c31f0786138c19b402d812e00b27a6c4e50a4e078c04b8f1d04723bd435e46e98f5a1ba27a5c04f03f93d2607481109e8f04bc21d4f4580660cda36ec0a307591a9e3e086dc81ab1ed435340d181a2004406a421783d2085a774c0a3075d3b460f48ee89af735ec75d8f411d6535ee6bd83bf077a36126bdced1079235ea68acd051a3a0ef468a4f4382f611e27a0c3c1077a35ba79fc5790406097a77dc0f31df53cf605183b09e77341468e83c9194d3ce602581fa9e6f16cc09782949e6b168c26a85ed0bb93cce1538443022a0502798c50100be0d5a797c10f010d3ca60918f289e5b06442388f2b8c4a128a794c049035a0512793c1b301a53c963c386be9e471d5c3e08698805b00b41e380fb01793c8633787049e3f12d43c187ad0ee53c760ef8037049a07ca78dc5250a9d3c66020810f019d3c5e293824b0a9d3c5617d81d49e271c243c3c7a10f0d3c460d381d49e1b12fc25c82408d9b3c3436646738ce61e742e54f0f8bf60584169471f8e3e3c363d687049e1706bc0a34f0989ce00f4221833a9e0f133c25d8f0587ba0d22780c441022e0502274c4e9055e07ca349c78d0d25155638f87ad0cf5053e35087710f5505260a780130291024605080ca811f0244007808e8aa30cac78044ab8aaa12ac2a84f0382420512780c53d015a0eba77fc2b91b913bf6050826104810486090811f03a93bee2c483fc9df316242004343864e0d0a38cc76f0e313bde3d6871e8e230c9c1a4466f8cde1c42777c3271ddd3bd63d686cc9de71c4c390474983ce3bca003c6730e910006003800109fa0d523bfc3db069119c6338877e9de70adc0fb47138ce21c4a778c327068d1b3e1cc86770d9d154e2a9871f0f5a1e0a777c4f306911c9e0f381f68cef19dc39341fb83ce07ea363c7ad0d8d3bb60f381fe8d1704940a6456f8f2a1a2a0afc15b02be00a22b5c56f097215aa775c15d02b200a2774c071043107260e481bf0c1e0bcc3188ee78dee1f043d845e1816603fa2edc5e10976176a136c1e904da08f2772c8b71dc7108c45a4ee180d201b40ea4031809a3b82017c02f1dc600b40188d269dc700bc6578037192900be01780350076325a770c3d30691) (q (ReplayFast.packedGroup 6 0x3bac16a4b0b81c20fba57fc621091d2b463b186a4950f03543594a358c621ef635787bc936709346ab493982fa184c17947c59f7e04123b4c17d08f10a3e14782ce8db7019410b42278db6089c18a8a350ed22c2c13c893900fe1f144d946db96662b4411386db093a0c1c0d98495162a2a1c57f8b2d1646152c5948b0b066209e449c80b71b0a35bc7e0c4ef06812ca6307846713662ca40aa8fe88db7089c5688a350db62c542488fd9165a2c2c13c817b1272076403f8a8701663f0236dca3515a23f9c49c80b503b21b6c4d98b230d0e04dc06a81a09fcf09e41134fa382aa05ca568cad109362c545688227062a1da47d14ad19fce2c54113849d092228d45968fd902f62c2c13c893903b201fc13a8a8715a202cc06d819d1f7e03fa7f3cb33044e3e8c2338fe7164626cc5948307092a05545438aff165a152c3078fe988461ecc3b387630eb61ec4228864d0c613e8e58584111f453f9e51a822708ce26cc5918b2903ae055409b8279127202d403d81a11fcb3d0c0b64fe389e207e27f0c50b06d93f7e0e881109fbb183423c46538e021eea113c2270936089c24e86529fb70e8c0574b2f873e3bea0e4c60f0c6207243d886a704b9194e5978653146a089c7eccb331366119c0eb849116463f645948b2d0d4a1d8c7e64fd989222cb4591817b1faf04dc0cd4fc782da1a8c3b646538a362c2a113c2271f8e2c2a113c2270ca6127c51a46db821201ec4d946538ca626ca113cb2f162a2ccc3348545044e2c8c2338b29060e2bfc30786310f761c043d984951659089e5978b15166615143348a351366075c1138939016a104c03d81090d0e1a343ce87970c6219542c94227966628d44d98b2f162a151436d8149164604dc543856b017234cc6e3810f044e32f279dc5830b2d1b6e36d849f1e753f560bc819c9fa7028c0694fd18aee0d341f74fc98cda1c1279dc9b3146a1b6c79d8b0b01023f4449c87c583ae126c3e28b150d56104405a8fc89fa31b6c0eb849b09262c8c58a8b2d026e05ec0cd82790d562a1c59786d70172152412a4fcf83363d0e06a869a9e771da436d47c583ae126c5918b15026e02d40d047699366194c51a41c58d521aac34e856f01fe07140b6465383ae119c2498b2316522cb409b815502f6108c0cd86a90d4a1d6c3b184510ca611da36dc769136602047a1837116660c1c5438aff0db624e404787c503fa07dc0fc84f1093a2c542088f3a9f9b05ec3068fcb884611da7e4c56f02113d0e3b483711e863f240474f439366020451a8f4303fa07dc5438fc9127202cc653837d19413f2613c8fc78a362cba7e2c57b04bd3f0e7df819c9f8306740848fbf8ade1aaa7dec0070e153eee30684769f2f1c3435c476996161da47cb8307150e07e43938aff097613c4009804513662ccc23386db16462ca47bb893900f6125424e8b2d162a108c2a58d209f2f2c2c51a81fd150e07e439381f7096e003c022804f1f2d3e9e03d80b302113e5e23389b3164604dc7b689391e923e161b7838e9edb01ec0598c949e9b029405683fc8ed33d34585876916653d96030806303a91da61838aff150e1b6c3b489388ceb19d435c476988ce2c8c5948495093a2cb458a87b3016e152c3b486d704a91f160d9849d0f8a325a36dc2790db619a459746db8c1e09cc13c8ad1165e08cc2a382510c621b6c3de4799839a1dea347c1050b261a3c3cc4f4d96163d347a14f618b020ffa7a6c38d00e626cc51a8149164604dc6ca8d9703ae119c594815502da1a6c06a81a103360f140bd8b1509222cb27a2c041019600640434f43936628d40a48b23026e32bc7a0c22d1b253cce2738fa69dfb16042cb47718c1a1dc23e4c0dd020d1f1e02287268f8b02dc58a47c3995e110466947c1801e006c0a647b583d23e122f0c1d90bc11ece2528f968f5f0f247b246cf81361b3a1a4c32b06911eb618e8f6c8f530c7c7b047a1849a3d323cac31f1e8900b6125802c8ee312947a144e9807613a23b7c3b91e811dae01e8f328e0707ac77e428383ca0a0a12ec31d04b908e60f18238873b0c8c1ce435186420d421abc32106ad0b1618d82c4841b0784106425f863a097a12cc31d04b10e66191839885df0c64177425b863a096a0f9c1df03e50a1e0f28286866f0c7c19b4333863e0cca19dc31f067510ae192842a86a70c841a9435586420d521acc32106b1109e1928426885f0c942174429864a10a223cc4a508f10fb625483ec88eb129423a46b58e061ad237ac7030de91b9e38186e68db71c0c36d46a38e061a8a347c7030d1d07363b881cc8d5b1dc4356472d8ee21cb2380c7710ed51a363b8868c8d431dc4350400d8e020032362c7010d891a0e38086828ddb1c0437646758ede19d239fc76f0e7d1a063b786808e971dbc3a547938f2a1e4a39ac7950e691b8e3ca86e28daf1e5436b46cb8f2a1b2a3a9c7a90ea51d6e3d4875a8e3b1ea438e479d8f6a1eca3b2c7b50ec91d463da87508e571ed439546f98f6a1be2369c7b50da51dde3e087768cf31f0433c47638f821d8a3abc7c10ead1cbe3e0872e8def1f0437b478d8f1a1e7239dc7a10e751c8e3d087228cff1e8433f47398f5e1ce23b9c7ad0ee519b63d6866c8e871eb43a1465d8f9219723dfc7c30cb91dee3e3865c8ef31f1432e47778f7e197225ac77709691dd63ba84b48ee7) (ReplayFast.packedGroup 6 0x165a66fc531219532ce29985688f87098481d44b58a620eba1a7c2410982085a19fc53d07610cf6026804700a60144008800f096e135c25c84f309de0cfc19e834f096a11046598d250f8632b4880824d1e3a1afc3c38cdf0962347c68cc3c70b22153a66fcf1d0d7e1e1c35e8743049a045c68f86931a320ec41d78471085e11341b6903f043e085c66f4f2b84c2085a659c00f096a1104115822d1c4132c604c83c1017912d625b8f2b197a32bc65f8c95096a087c658821704ae09843d08cb29e5708ac7a046c18306123a349c5250b2242921a7c34f0d261b041158d268d831b04652c22b1b351b0687e822b1b2d1a5604c852521f51a4e26b8cbd195e32fc64a859b096a3c74360878d0b92180c65a44b5855632d21a7c4b909ae12dc0158011001e403c881834f192e334466683c70b222dd45d983770b2e332c2c0836a869f166c08b832503be0abc1a78cab0d2a10ac216844d08e20db41d88ca3194a13f429284b50f1a1a4c7954695855e077c3a680070e861b143cd84e90b961724288854309690d3e15781df0b360d3c3a687430d2e1b143cd8f0109d2172428e80b916e90d3e34a859b022e10ac216844d08e20db41d88d111a2e026487b834f16ea0eec68e4695855e166c08b8f1d0d7a1b0c36087430d2a1e342168f011e5a172a881d10321fd016e27e837b00b5440e115822d1c3e08b487e8e1aa1ff08ac1168d3aa01f403c656822b1a8d403e8078e4104563492807d0ff201e334a880c2a91a0143fe87e822b1c7543f61e3838316e943ee1e083989e573c042e581911e5543de15781df0b36045c192866d001a1e6c3a690f6827f1a5c09f50f98b36045c0ef824d055e13a435e86c10e861e3487bc42b0b9211342ff846ea1eb0f2419b50498bf64122879c03f03e5154e04c85250782154c1cc50f18042034a877c47b1f1119d60f08207041219d2876cafb04062b3a875d09f0ef543a627685dea1cf14c42b6509187ae4242872c2870dda1aea871c47b219e10e2870c04921bf04940a350dd8972436e26485d6a1b311541b650d7876a034a86ac0130042033a869c5270a9d434600c80cea19f004c01080cca19b0cec789854ea19719242b650c9897613242b64f0b80923c2a862c5450d1d426e1ec909a9e4b3c942a7405b80b64312863c6b50ec2413a862c3e706a9430e04c8398a18313dc79c4ef39de60e6285fc5a71eed42f607b80cc8e331c6435c50bb898215b285cc00f03f5427611f909d047942de27685d70992159285ac155208e42ce0a7816ea1630e3c23750af89da190c2eb50ad88f610ca72dc4431cb5176626485d8a157025c05e50a988f60ec2122c53d015a0912853c75f0ef542961dc854ea14714ac1cc50a180261c4284fc4a901c2073284ec4c10032086a84dc5311e7942661c48346a12f0064066509580ce0232849c6bd0d861afc77b86810f0e0e6405e840d0a9d0d4627e8350a12311ec79e508f88aa4236033836c8737026c295839aa117026405f508989e63c121efc3df0e21421e2d385d6a10b04bc2d98298a107011c1a2508183361b9635686e48cff19fc05e507f8dce197283ec6e30d6d41ee27a81fa9f3f08fc11e84b9002207ea7afc59d022a3e7c14286eb0dd21a543cd8f5f027d3e7e16e82df027e3e7c2e45079812e02fa33fc67f0d7d41de27783db06810d5e1bd84fd00b60d5a83ac4f3068d41ce22a8f78a0e3168408e842aa0df13cc836c38d068d41ae2ce85c8a0d3011427a8eeca0cf019410950658af2164a831c3190c1e1dda218c4c306d610c423245ad8b6216b2830c60f0c61417e6e18ea9055e386a82ec1cf091d0fb607083eca0b7029c04e83e2a0b30d2c1c7505781c60394014505582f2183c17850538bd2055c162505184663fa2827c1550bca1142826ceeb00520a24169504b85c2054c2f382c4a093058423250478bca1812822c12d02520752821c5490a8a2b32820c1210086051a7b3c60d1ecd0d7e078858106bd2e268209043174210345c45043881610545ea504192ea257c204894a9ff301f47fc500784821614803503f8b1203cc1ff4fdb81da3f6a81ec16303a940ee29982409ea305ec7a850398082032a81bc07d02e540d629d8242a06704d40eb819aa063183431846f382e61a843795021a042066a817c159059d40b637a865c839308cc0e4502b9e86065a814c66903b2151c059868ea04f061c0ea50258c1e18345b650238f7a0672810c6ad0dfd28d60bc860f146a0672358c69d0d61407e3de862ea03b0124065447985e611e438086fea03705ec23b501980720cdc80bc0bd202b1a0c387501382aa2a1a808c1210295403e1148d00a01b0d6c1fc500b9eca021a804c0470685401e29e83fca00b141c1b64fc382f63f0a801c0d503394006021814a9fff12e426485dc9ffb13d40fc4f0d8e4e07e40088f0c86bf0d7c1ff4ffb999a087c66c44759bc63b7422184411d763b640268f070686119c2194199826e06620c0c42308e905fe0bf818100513fe60a981729fef075416382708e631d943984ff58d061e2a7f9c5f30cc93fc61c983ed8af60fb22d6c5ad0cc93fbe2bd825c9fdb013c7764feb81b604127f4c1790c1e0bca7f3c533047d3f661988eb29f7f13cc7784d5784660bca599c04d06852cb60b9869d0d112ca6362870e9647184c1c98478962b))) (q (q (ReplayFast.packedGroup 6 0x48d646588ad080622fa919c17b02f22db2909c4c5242548c629a83aea45f027c04e81d4a45b003c00880f4852704ac17b8292a45714dc120522981520752913c00f0032034a912c0d30042051a146c28d236148561709214a43b487434c4ee79dce4182911c537047d48860318162a42b199c90a4b178a8e152458b521f8812103c587521583ae04dc2df9218a38f100c90a471d8816076c03e8385869a055458587330d3a1c743ad816d070a10fc227516ba2d6471a7ecc4031fb148760bd8678a437130c264858a964712a45918613241548660a985e72165057616982d102ba085a90bc1530bce43aa90ac1370662373a909c4cb0b1543960f290e4a42314b42b3520f83d207b4168520d8a6e44fa905c7650f7d48262968568a2cb161c8b252078cce16fc3025205802e008c06952038242051a900c1390b8642ca8ffc049028d1fa63f387e909a947f68c7898b23f7264c09d897aa3f3183c8fbc5bf0c5d47d607a81d4a3e7080c6d051f1814a0902247cf77091d47be5e385c3162d1cc659187311fe147b62df85c1135d47ae306817b23d318bc3dec7bd0335479e2e28226a3cb17146f551e380e641628f0c5c50c69470605c91c09d3f3a7c1ba8e96a2d745ac1bb8eb0a3bf199c2df8634a3bb02e409b91d8879b0cc41e64f439e8605aa859d0b30c09476e17a823ea3b3152c0ba87bd0c69475e05a8a14a3ab008400d80f4a3a7058416b51d18baa472a8e7c15708a147368e791cd1465473e09a81371641473609c8a5ea31f47348c78a10a39b04d409b8a7ea397198c30451c9860a0a6415f502d826a05ba7e8c30906260a5a3b0c31b0bd240b4829475d826a298239acf2302e51a8e204840f1555114e0a9834d0bd2114c3ae87610e6a1a8c7e881b902e5471e8b58ebc9c5b38b471251c582aa4712815c135205547161a691c38bca114a815c1d7205605ba711c38106f6388a8e0c13502e91ac6358816e8a0304ac0ea414f829e05ca1acc50106b146fe0c68185087146f60b9814f0c0946ee0b082d49d9334741bd8ec8a34b24dc2058b1a836f1054204891e836b04ac8d241a1a08a10e20cfc17b204640c20bac19f036a06820b8c175036e05c2883c2af0886441a8dcc06d043146de1ee8342834f027c0d3518ba31638a41e28d44a36b2ecc2a38bb6a367151c2a48b7ea363063418151af80e2085a8d6c0b91a8946ae2e09046a353344c1ba8d0a830706340c18316a34f01bc22e836ca34b0bdc14b51a38a9202e41c98d7ea34309048cfc0110032023287ec00f21f9069e0d380caa33b027c0d380d2a3370bec12151999512151453e5197869a114a8cac1b301a1464e53f8abf0b822af28c8c0210195463e09c8a1aa31b3e5c7844ee987ae3ba28c5c3c3078e34f2566c5c50b862b328c4c06706d5461e2ce8115050d461608a915c8f471ddc3d18604a307006412050e5864a4392796c3b91e593d7e1568f5e9f4f07647d3514d89ca453268cc4d91a313fe60ed8ff8a2d30e048b4510789d6441a8a7c4ed229d442e01c910aa2b713748ad4ced83be33b2349c4d90d25427e18e909e9fe303847f84b2382fa2c8a7e8c4091fa13cfe18e8f3ea2ff13ac8bf4239849608e23d7c31f0f5d13a60ef84e8a30303a47b0517f807e0cda8bec37706fa388a892c4dd224945ee02683d31fa508e604b8527047145e602781b1056e05328bbc3a301da0fea8bac04309e60e24778517380ce0e2c7b9517185520ab46694d0f87060ddc687443180de0da20adc01b02b610c28b7c535076545b6281836a9d5f01ac0ea4d039a060dec681916906ee3412681ceaf22d2340a757c38107063aba716c37506fa38b28b5c37506fa3b2a3d0cce9194e34743d08ccca2d30df41ba8d0ca2cf16b414b480581d20752401c803100a1352530c987027229828b2c58509a9458e2d485d6a2c302ac24183b0a20f00fc883515f8142090a3e2c7c51fa9428621a84bb21413e2e27b8f8aa2bb1674142515b86ea3ea28acc4f5057207e28abc7570f4545562768f5d0c8a13242b35153857207f28a8c021076544de27b8053226d41a615c9068a29f19142b3514d849a1a4a80ec1ad2039172628e85c8a2970dc47785149808a07ea8a3c37101193d0637481e50ee60a1c2908f40a28b0104087808aa287011c88d454d8e121e1c2a65141809206b4048513f8142090289ec5330e0544ee0328f2f80823cba89cc04d1de144de1c38ef0a26b0adc0fb5133809641ea872c11d0b424392898c0210022051a897c6af0cb944b63878683215544ae08e8286a2530f9c88940bfa02a02fa88ad1150e0d449e77b8694a24b0e043ca4749809e1d22891ca61016625a2890c5330485447e34c8172a23b429c827511b80ca023288cc5330acd445e26f803703e54456338851ea1e713ac879511380be14041aa43df809a13bc1ef51118972090a887c6730e1542ee25b90baa21b0f6c7dcc4ef1f71442e1df833aa213004c21a510786762ca4879413f827e1c3a882c0ad0a7a0eca881c5a9052d43f600c80ca83ff13d40ff50fb8246052a7f7c0e11fdd3d1e1968f46a1ef01147ba50cd89e23fb615b8feca14b019c1b4509389c643327f0c0711fc1403e8228f769e830bac1214ced849a13a22cfc24719d90bc62cf85a105e13cb604c852521251a463a186908e971d2c3754d258cc6) (ReplayFast.packedGroup 6 0x463884a9094a13dc2778c47192614941ca87211dee1ce43c1841d0d26453407b8249184e450462a4c4da1ae00046388051095244341e78c9306924a847c584b709ae0dc49688c470f0a164420b87370cde31349698c26989b093411590d3043e304462a8c4d25ae3caa96ccb7b1dfa2dca968c37121ae12a496e50d7a5a2435c64152d1800231c41dc92d0a1af4b6486b8c26a5b3000463883c725a3443464950d7814606bc0008c7100a2435a000c001188e4b441158c10a5a34b8c96c83c525a2309a96cc0430002311c254917f0e0a1c1c3378739083203dc04392d78952129c02b806706a631ea96ad17f257e1062968c04325a94b1e0749202809f12a49634001a5a2304496f92d9184e4b5c02784a921ee043c6498591082e1cdc39c866f0e0e3d3c0008c7b25c3019c04352df86fe0dcc9708c10a5b34b6460892df25c70dcc970d17318f54b7e96c8c1100720f1425490f719263d3c38392dd8e724b6e2c88416a5b300e41e2804f09520e0c07d84190e721c1c7a78f7519254b461c184a925a24b6461383c508321ce43839124a5b300cc968838309524b5c20c87390e0e3d3c7c88c92a5af013c96ac3b719064b4e0d78d3ca5a30e0c25480f701f6309c96891250e0e1ce420b8f910b22324a968c3b5035e0342967c5a105093d362c08f4d20750916911824507f94b362f88664a3af07c42a38e1e867f02b419f4ccb80e2332a737c5ef0c11338e737837b19c5388e05b91d69993388c6644ccb8a160daa664ccc906ea332a81ac2fd20694b2e03d897ca04305e48108fe8a5934b2446d88f30b8621f2964d1e711b2170443a51e78b7e479a2d5c5af0b5619925dbcbb7162217045da52c7a2fe4afc20b52c583ae076447e52c3939a01ec4a052c188424afe39d8708a57b16942d18664a5770764059819ca57318343154fc581c23f12791c13702de3c8c2284cb18bda17ac26a45559962155434a51c382aa470a95bc0f30b120da477d503783b640da95ac1f104a94ace29883b2a5630d9c91c92af8a0e1992956c4b907654aae2778ef0a34b13dc7784b03a34a2c0c497840912652c0e20a840d160546968d28b0886d319ec138406b80d60da283fc4a9063a15ec83f825ea1b713b486d8566a55312dc2608566a54f022c030806707fd4a96033808aa5470764059819ea54301441a1529d8a720eaa870c52f0acd050e3308596827b050c002813c96170ca494e461d835e4382146c61d051917ce2bd8b0a82b717cc0ad51bb8bf646ea8d7c50b235d43e622090f8a53f0f1c1dc8d62a53b140c26a529b843e390a940ce1f043e39426bdcd7b1aff4a046bf52999c9e087c70d5295a52a4a641e183c71abd4a666b283c91d2d4a5e1258e68a52b3a9c74d83c51acd4a4e1268e02a25b0ee474a503da25a0cda7e9cd651cd2091c70d4eb79ca6087c7104e779eca40f2702c013003602326a9c0411a7926ce4d98e771b0a091c71c4d3d87ae3f4a46fc8df049a092c70248df9aa6092469e48d791be239c21188d69aff35fc1dd83c51d6d35fe6b983b71afd4a4600a801d01194a3e023877ea51b13bc1a3528b8a060fc48c4528780ca1412244c0ab0912063a52dca5b250d49ce2208d709b3336649398d9c9b3310f42218d989f4b139c01e84431f4a1732944c0a307b2034a704ce0919853b1e6878ec706f6346a73bc9b31ced2d6e5ad8b59080a2d82943ca3d148a101451d52858726108c6ee4e678a4a149c7334e099c06092c69d49b39c1209244d94e099a82092c7044cd58446335264cc22319313376116822319b94a0e67f82251ca1330e70f8d67048e39aa64dcc9b0496093466152818ede0f1c1e18d6c81cf039c0884ca386ea328a93fc51d0a362f92851c09b214543ce1948327071d397e724822519e937166de8dc9087a371268bc117087e397a594d0f3165245fa660cd1724f233041118cc6a4f308a493c4d17845a08ac1128df09a2b34541db83c31a2d14162828216a4fb087c663527b8a0a09a410b5279843e335a93bd277088610fc75552779d3a110474c52758092480a691cd23196e32ec21e8cbe9a4749d4221843f1a4549d66858d078882341a939c43f1c7d49c62ce85caa1e3004c878526f8b36172a713c71f073136567138d95088238aa936c423026e3782935c22d044a393a934ce4f044a33ea931c5851e7a29827fdd2631ff5499e74b838119f5499628e851b178547ce59c8b7523e62b72931c225045637e264dcc9b0492325a2cfccab0b3e33422d9c03d08863cca097c5b3025d498632382bea4bf33841248cc6a4bb0c645914a5b94b6103c2048a4a94b7294c2018a5aa4b7359c1dd8ea496bf05ec0bc8b5e9d3f3a7c1be83771d25496637e86e31fdd3eae0b08fab2091495e8228434a4ab08cc12d525387c20442928c6630ba7174c304524f8186031c775524d83a60442925c98f026e2a82924c60f02f21ef280dc60d20351ef63de8630a08f0efc751414f82aa053c8234ee79dce3fa2923c6e30de149162968564889304e42e28448825f04bc21c435980be0d62921c0410111425e0079096a2571674895524182c211ba093c1270a01484e1949212a47f140c1b7523d8b520a52909c32b2426298607483fa8ebb1d74530523b80420a5a91cc50306cd1d763ae813b13f148de2e191ed13f52cf60aa81531679)) (q (ReplayFast.packedGroup 6 0x1e146228c150b220f1c20b87370cde3bdc1a88f2b187a30fc1c383cf09524b623c2c4ef096e1e1463180471859318e6128591095212946318343076a105c39b866f1dee0d44886822b183a307c5fd918925160e7c7dec5971735318e1c68c2d84562fea3c2c4ef09ae1e041148c628f0312a42c883c7049a105c3a087390e7e1b143c287811e3a153c25584af0b82147a0bfcc2b009234f2027c001009e3ef496b8c6f078e306c25c83b918d2424463683b5014630b40d987450e7205fc254859109f2107c02590bc9f7b013c96b8fbca5b7129c557846715394b5e27892d3987631761148c5c9f7b013c000817f095231bc7de92d30e6e4b6a596c1b318e203342208b2ca5a712e477b8743221a31a48488c2d18d93ef6027800118363ef41f184f902fe12a46378591082e1cdc337835118ce1d0434184b925a2300c0168c51015a0904130822518914b46022806707160232893c0f701f6300c02292e09f7b013c637800102fe12a47de84190e6e3bdc8868c690e821a0c3a1866f0972129425384f90b220d446339125180600b462880ad215231b42cd8c71085e11040899179185544961c58b7b2516165a7dec04f18de00040bf84a901ee03ec60184f90b22011420b87370cde0d449708c669833004404345538aa6171478e4b2d809230aa08fc11f08ce2dd234bc3d90146033a1a9c4a907864b6a08fc4a7175d013e000817f0976135c254804f023e0f1401c8c91066e1c14383866f1dee1ce41a88f2b082e164434b84f1188630f41a98c3e8d2f323463c8c8106a711ec22a8432823f013c000817f097e12f425c84d70d2e2cb421e8c9118e200ac019803d0e8a001c389870b06a20ccc1da83c3076e30642788c3518f2303c6408353023d306625f84bd09722ffc6148c3d187e019c08fc0a31dd200a408f8c36965b00040bf804f0d2e12ec25c84d70952129459684f107c2310c8488c3f076e306461e83511aa71c5433787230e0a0e5c00183369833129c83984551852110c5d74b2d800205fc027869709722cb41e183b719052cb625d84a9094e30641a88b2d08863c243838739082e16446468c7908aa10cc2488bae983312e426b84a9094a1c54337873b0e461c1420b83370b22000c1cb8c82965b12ec2548b2d082e16446468c3520e631e2596c4bb0972135c25484a50e6e1ce477b8707224a0cdc00183971f7a2cb463f907318e52cb625c909118ee45cc60646978976135c2548c1509e230941e18591082e1cdc39c866f0e0e072e1a88f09066610f4785404f800205fc0f784f9224e013a09ec049219e051a027c04f076e0ed426b803f192212e4324856b0b1a30646a980d1032206bc7de803f095206ec0e381cb08860ce438787070d2e1ce409e82290456107c59680fe9aa7135c01f8c91097612e46118c1f215211ec01084389833163426b803f192212ec25480f7083e1cdc39c866f0e0e0d4419c84431e1606cc25c822b1832043c6034c19a122354c6064c178c3a30ba027c4d7007e0cdc02787050b1a3bdc95584b9095212941f083d5183e0e5c049809b18320904130821f182d449e26b817f007e324425d83c5066e013c382858d1dee3cac8938c7f0c9215ac2488f891e0230ba955c6490ad5452e60391278c920f542b54f2b895212947954fbd985e42446194f0b9846304c8398c1c827b110c157813c9e03110c649c4a5094e2e3c2338bd886a712a4253805700ce0d4c63c4c91887a0ce47de8c70990730946409091191931c625284a70b36109a0bfc37d06e20e0c601808f06e20ddc6338383180612dc846845518da462403391a709ae03a40bf806706e2315461d8c71088241046154c718b36129425384270e861e6c2e4c5c90d2345cc61545c9855e17220bfc59b097e12f425284a7032207540bf802b008601146158c3b08820abc21386911e01311e07b9242986f3cf41f9848303a930b62cd84a5094e10bc08981171e1630aa613c0a300511ea67b98c2a8e7b1294253843d0b361cf43d44c1188861874616473d9f7a109a000c00106e21cf48938c708e7b0df4000c73d000230dc25284a7182231c401e83c507860edc6138c93190614c48488c91022e10fc21480070e160ce42758f91188d449e39e83b5224e13bc64983c71666309a893c73d076a0d02608d14b18221cf41da9126a54b14c4854514b8e7a45061da8c65871a402239ec73d18e231941149140813b027405183fca2833d5c62351279f1608ac623510d89521294292839486a312a425383508e7b31940008c37007a1cf425484dd066e1c1c39c8229082e10646238591192613c487b8c1101f63ce461350d788aa2e32795c099072d31ee26e83368e7b1cf41be8c7098ab0114046473d8e7a0e0c608473d86e2011c39e91b7184d313620e80f725491cf60008c3706e2011c9558c93095212942538ef10686469425b8c4706ee16441268c7b00ce423422a8c91022e1cf4003842f096234641e78783224e320a39ec4a90e7a107407b808a8d2712942538117085100060008c7121ae31346418f2b0e6e12a48868c930b221a4c62a8416a21b000463890d7189a320c79587370952129425384ef07be31546138419013203ec1cb8c110e424264389835118f53cae25484a51dee0e541cb85250132324c1ef8c2698ab0004638805122951a4e6268c8321ae) (ReplayFast.packedGroup 6 0x32a1cac4a9094a354a001c1cb009e0ed400084db095212946078395073a0df438d8c1506a21c5433787230e0a0cdc0018039072e307a38dc00109b60ed41be843d0e36110c254834b08aa308c2c684170e721c1c19b87950072426a611c00109b60ed41be843d0e36110c0058c2318ba304c7858125099210d424b856698470004221800b201a30bc2b38c1d824a125c21a471b9846317463f439d983631a479587210e261ce41ce8c0307a6319c1c580670e3631b422087a8872b013c0e58c0f076a00041ca8c1b18d23cac3928721000e1c4c39c8c71073a31b4601871b18ce0f4e1bb8350872b013c60783b50002136c00584a9094a0df419987050e0e19bc77b87430e720d4463884170b1a30541e98c1f072a148464984930acd0f4e1be83330e0e1ce43828ef7094e31741e98c7f0716435a60acc1d18ba31ca607c3d5009d1c6e1c585128397013c1ed81ca87a70e747958c06873b12a41c18c628397013c1da800b095212948368c0f0706072c612804d07a63bc4640838718f20d4438a8723072a0e742908c530e06089462541cb801641b46078383009e0ed425480fb08321cdc77b8f2b079e3202027c04f03961c6c6224bfb8a62135238dc00b000242f47c583df1f7241b46168bfb08823f041c3800b0e2200448368fb907be3e2c00084a90e3630545ff8c3d01f60d4420c8c298e761c5260ac00b20da30541a8822b1e01305625487150e761c8c11584171e56310a5fdcbfd045630a238dd0cb182a0eec1a8871b0e2a1b1439d8bfb18664a9461750bd801600043888011009a01440238053023e3f041c390bd18e2432c1a8871b0e2a1b1439d8c1517f608ac5fe4bfb895208ac2748bfb016e0eec20f8c438b1a452a60acc1518860eec9528c3ea197307463b83bb254a31ca85ec7450e260d44780822b187930b66168c149e030d041c38c0498c703ec20c4c458396002c2e4cf8b18c60d020e5c04f0002136c25284a70b92072c62283c500723174648833719023234382866f06a211ec63c84551771311602785c90396000426d800b184a3c04648803f1e723112780cc25191a320c64083b7023e110c85e4c8387223234641847b09923e247808c3499bf1c4c1a84c5d80723cac38f83368397000400581cb078a0edc66f90cb18ba12a432491950ad603dc2c6841e98bb136c39b87390cde1d0c3838351201a31c419c803d18b94036221843d18b9337e66f8c1e8f0b165433241cb8016000425484a725b61e1486c8419082e03dc2c68569241214842648531093e03440e580b31ed6292c8068a4e8397136c25484a5183e0e543908ef70e261c140e550d989b612a425287370e7219bc77b870706a20cdc3ca8f09066600ac0018039087a0e5c60b90d92137426c61150d9893e4a2284dcf0b183a2fec261908f8716423a60bcc1f182e31fa62ec4c90a6231fc6399073185d1e1600084db001612a4252856d0ad6148426485310b1a105c39b87390cde3bdc3838351072a3c241998c73185e10f48398c7e8b93013c63785c90f0a306c00584a5094e43e439b866f1dee1d0c1a88c670652317461d81e721360eec63485310ad215b42ca863d0cca141c86c84d4a1373cac84d50f9801643e407d8c0321ee4b4a87cc4a9083e10642c683bb0ad214c463450d98b3216b42d58c5718da0474217509b99be31a21cec4a9094a026c295839c8f0b002c00084a9094a129c3c28521098214b4298853318d2314404d839d0e421c4c1a88c672136127c24a8c9308ce11b45f785bf17d9426e06892271e964256233836e8f0b12a425284a70ad215b424f80d108ce124c5e7909b0d2316047a545c998de013c96985c91f22306a2e4c00b095212942e4852d0a6231a41dd8b7316f23d2c24a8f6a8b931724252856d0d22124c5bc4691893e129405c8493148517262528a9d15460eec6348531092615b2027c00b00020dc41be837707060d046378c67180643dc61d851318da013c22086908a27019c8478455098642942198f77030e004c09488050111135e0229094809f31c43a1879b0b36136c2e4400b8002013c277878500160ddc1c18c79181e019c0239146864b06c4159814c80170dc427b84d706ee0e0c96e90d9067a4b5c1da800b180e30fc63983dd183e43e48b98c2e8017166c19284a5094e149488687250cee001c217800b0a261ae286cc4f7096e4ba486c83b525d64bb48868ef70f0645341ee8c1d211e2fea976cc07211e31ca975c3b518fe443477b8783229a0f7461150d9896e436296ec38306ee0dc425b92dd079e43661a19009001e301486c8c0ca5d32ffc61e908f18854b7619e83cf25af0dc41a14785809e13dc000878525ae164496e92e5045630fc973c1b322f54b9625483b9221a105c971c7390e414b7602792dd00014b7e0879194a5bb1e1496b92dd25ae1e1425f84bd09720f7402692df071a0d0a96fc591009a4b7c1a88c05070e0d0a96fc04d0952129425387170e2a001c39d84170772301c1a180a31dd242441af8c0d0052166c089842ea5bb164425492dd06a21c5439d8417083e0ed407b9194a5bb129496f8c05070e4b72970c49501994b7e252838d25bb2e6c2488b32a5af13dc2778c4525ae1e12631cc6318894b6600d8146a5af08ac607810f071a023a85ec61d1869318e1c6822b181d1e1627784f70952)))) (q (q (q (ReplayFast.packedGroup 6 0x119400085a7065a0fd42c285870b6e195c0e181bb0ca2125423384930e36175c39f871711c9172617491bc86c70df41c18c02809f000427985c8805b00b40008491092a119c23483a106c617443d486910f020ea41958001074216043a090b712ca175c25f897108f6013c35e815e92e300042db865b0376071c3288591148a275c09b82e9216525961f88581065600042db865b0376071c32884d10b4e4124027815f0d7a164452289d7168204dc17090b28d7b3234637843f078a30d40248c248d230ff434887170b02491435e47a988d200042e885db06c6119c0168495092216dc32d8657038606ec0e386510f520ff42c088e512a6244428b8a5292a7145c4f247a986c600b423384950f521e02488c5b7026e42cc17088a716a223a615a8f0e91cb2dfc51d89cd114f407c7eb47a9800212441d085b70cb606ec0e3865107e21d0451d89cd026e42cc1708fab16711746249802c86c700b4249802d092a0d8c248846708d217443c0c3ff08b61b0a3bec4ed0eeb4af42eb46c3890219922e8c0010742195c0e181bb0ca21d0452389d9174a04dc2c08ba10b221ef21b1c0010922119c1d0846907fa124c2c090b706c50e86279834086c71b0c1adc9e716fa148452a402d86c6000425285d1005a0ff41fd85850b020ca41ad84690e360e845ce88e9140e2fd4585840f082a13b45e08973093a0f8c24d80c7240629b45fb8ac7026e151c61a471b89e63bc400a84d4874311a4252817307421c5c20788e509a905ce00084a5173605cc4ea43a1894a0df41c18517180628145df849d208229ac09b8c2a805b119c2e88363000212941d0802d08aa0ffc2c0873f173611a44ea8b9d02e71cdc3ba402d800217441b183a1094a11a401688a7173a275438d817307e21cdc3ba8fbc8e6f1cdc17382b5160d1dd62528b9d000216dc32d86570376071c32890b30c0a04dc3d28a430f3a127c5cf85910c5505ce25280010ba20d8c1d0802d13aa11a45ce85b70cb606ec0e3865107fe41242c28581167e0b848598605026e1eac52186a1093a05cc79e861f00e604421b1c58706c60ffa016c02d0e830fc439fc37d06ee319a016c3ff08b6199429c85d1000200b431c873b85fe188a2e8c46708d219440e381bb094a195c32d80010ba21cec95e84a50b02146c5fa473b8ca2071c0dd84a50cae196c000851d0ba316a42db846913aa2e7439b860524021e94583879d0ba218bc5cf473785c23c3c59f43a1865613cc7788341002a0e8238dc32b09da2fea38bc00109da13cc361c6910d7b32041db8c6e8d230ee41e18c68830f061c014461f8d222e6c30f8b788d231a444b8840f12a51a462088415177d12be2578b8e8c3f104c4a343a18742135230dc3f907f6198c0e984648a4304dc29045bb9e5a3c7229ac18d15fd14860e181bb038e066c0408fe4896712a42538a4f14822964207841114ca1a4448844af92ca10545f0441f8c36187c26a439581d20ffa1a9c5ab0865072e2738c90827b2e342088962809f198c1f88464805b1174005c3f303a9000e00a8025028d000600080030b22013c1a9839500160ed41dc83c718d2306c051817f18da00b409e845b0396107629c85350cc9072e22e8c371dd104f663480a302fe31b42a081cb1dd23cf41f884a7092a04f42cb8c2b08822f6a0e5c4c10a6a072c1d3836f092a425a0e5c4a5094e165c5f5417f88aa11ec85484c9086500b60278591036603dc254802d0e8a1ce420f8383021e300a016cc71088205fa005c39506a60004001804f094a129c0058c1b005a31a420e87370e86072c636859b18e210bc0d98441022647fc615441d809e16442548417083a0dc41c180f71806019c921402d809e1644254910d25ca1c841b883830e72300c20e8067188d002e1ca83530002000c02785910952002c634910d0e423bdc39c8783083a45348938c3a80170e541a980010006013c2c884db0952002c20b87810e8230ec34192d1180600b4628822518920f4e13091ae80170e541a980010006013c005838318060f4c8a48c3a87a7013c1c18c0300ce0dc43d4804f0706300c1e983710b2212a467686c30e7e31321e9c24d009e164426d8011008630ac1578ced0d7a1afc3c38d1921a612bc25884b318a219ec17a8c57022a3d021cac3530006000426d800b070e426478283411de20f3c015805100a630b41ca8383180e2ff45ff824d1e5a33b21cac59109b64b943c08c3e86a70004001804f00160d4c1bb838318ce41b460243538002000c027859109b6002c972839518ce31cc1e783531f161e0461e4395800616449728001009e136c00584a9064213f41a887170e2a19bc38980070e761df420b841f0a3e0ed41e380f7072a0d4c6368c691836028c596439589b60d4c6348c1b08f642440978c930a42315c2dd81e50ee90d4e8368f051f1630b2027c5910a82136c1be83c306a64b9439b87390cde1c1c1e98f0906663d3c3ca843d0072426c60b8333087a1e5402781cb181a0f5c89241cb88aa129425383d708f62ee2027c43d182231da001c00109b6013c1da81cb000631bc1be871b088610f461a8c8d181e115463c83510cde0e543828c81066e00e46414c0f824a10d423d861d07c51c6e26d8c6f06fa0ed419987050cde1d0c1e98c7118f2323422a8491094a129c5ec4003809e0f84001439d8096) (ReplayFast.packedGroup 6 0x5644b991a702ba0fec2c5916692e71304264829702b924062b58f5b12024a543d4897112e6089c4fc85c5141925ce17291ed13691ea63d48d8b1aea0f0c6c349018ad625b4480896312e235a4756824d1c4124064f3890105ca26b24b8c2e305d2089a4b6cbb723ce47ba4b2c12f2091258e55887fd8a322aca0d2c1a51ec91fee3fe87fb0051254e787846e9223108c827490193be27844f389e913c61794211920722ae1142472c3b5064e15946bd48df823a4b3a3d4c7a9078a0f2476e47a99d860f1c75e47818cc64a1c16a47418a620ec239fc73f1abe35941db8d628e7f1cfc74b83bb1d291cfe1e290468e6f0f1401c8337202a02ea0d1c1a303a91c6e1e283c91c7116ee01b824d0b751c5e2a4854b17cd1b0e8218ac90a962fe22b2c4cb097a1592280c1590a021af62f882d285130a24167469191be39c471482471ae5014e029834589ee0d1232dcff520f1195e87b81108c9b078c04b866c8c3f014c8d245d180323062290c3b71c4e45fa257c1170882166c216436386c636ec21e8db686c7110c21f8e8e83873d4456887b283171934325842308a211dc3b28758805b48740b740018952000401684a5094e2f3c2338b8508d214745e94001892200b400085b70cae12a40e181bb0ca2129c24a8493095e0e840c5846917061cfc85283628317000425386510376070c25486570b6e00b424a8493095e062c51e851d14b9062e24a84930002129c32881bb038612a432b85b7005a12bc1d085210ba2175c26492bd0c3e15b4068818a8c3f09cc13c921a895f119c25745d1800213b425c802d0e2e3ba40c54521975a27744538ba6895f2f245e889ed114e29620c5c4af0ba231ba0c3c18b030d12ce0208c26895f0f1c1e18c1a88cb19142b643f7a04618ba1adc4f30bad04f61c383a0809f13b42b2402d809e00b400085b70cb6195c2528651094e2f642488493175e2f7c09e8bdb0a8a103c3158b8d0f6e11b43d389f317ba0ba4302413d809e00b400084a7027a0fdc4b1413d80021604253802d009e12945ec8491175e124c07b813d257a047e2c0837908da175a027c02d0002129402780f708ce11a408f849109361484257411f809e047c20a841108d2000401684a517622ecc2498520823f11a42338001009e00b42528b8f0922124c08f84130a422e42027c02d094a119c234804f171e14745f1404f88d2119c01680010b6e196c32b86510926013c4e88b93172a0ba40b9c6051f6a1e92027c469092200b4027851d1769013e00084670922124c234802d081e013c259896701d21e047a5404f881e00041d085810e82259c0748690805b00b43238000805b05cc2ff80010d7a175c2d285a30cca129c027802d094a2fbc24a8a6909222ef435e81730bfe00042ed8581248a280c09b82bb08c9013e00081730bfe1af42eb85a30b4e16942cc91630bb60a6c01685b70cb6195c2528651094e1b0c2488495009e187c3328581248a29942a2862b191a316c3db811d0f4e10bc4c186050e9a0b8437692ce809f00040b985ff0d7a175c2d185a50cca1c6c36184910b021af4922800102e617fc2eb85a7005a16dc32b81c30376194445380010b6e129c4ff835b0a8a013a38dc6c3092200b400085b70cae070c0dd8651094e229c4f046c3800205cc2ff86bd0bae00b425284a7257a160428c8bea8d7b00b400084a5094e12e427984ed1dfa1af424e849517de2fac5dc85450e2e31bc79e85d08d7b00042768efd02e600b425386bd0a32299235ec6c3092200042768efd09e605cc01684a70e6e2ef45f88a030e2e164409b83a908f61c6c35e92c708c90d6e32b81c30376194425389ff0a8a0d6c8f44737800216dc32b81c30376194425388a70a3227fa361c001005a16dc32b84a5038606ec32884a717de229c4fe461f894a129c5318491149d14862c084b3a57a0de42eb4465800230d41e383c318264224615435b991a10fc6374173805a00040b984a5094e11b45f68491092a2eec24984a714ce28042db865117e647745614173805a05cc248849506b611940168001094e2784208840f120227fc1fbc0e907ed1196016800109220e8424a846f0c0e1cfc1b1908d0b0e148436184b286b700042db8657038606ec32884a71482274c4538493173105ce01684a5094e2e5c252802d094e27f400085b70cae070c0dd865106b60fdc5f5840f02e50fde2c0859707fa13b432183f587aa439a1adc02d000216dc32b84a5038606ec32884a701d225b420881739772127424d8a63114e2fba016c001094a00b4074835b02e6119c2348b9d12e610545fa858107e74af4857859686f313b42cb41738bfe0004233817306f213cc1d083cf0936421c30d437982e600b4233835b01d20fcc1bc83f506e6023c60243f5811e300a1bcc37f06f2319a1f9c0010b6e196c25281bb038e19444ea89470e6e01ec8de4173805a119c2ff835b01e203a400084a507ee0fcc22d92bd0cca42bc31c85d709e6165c30f817307c6490c1b1435b805a03a400085b70cb6195c0e181bb038e19441fa92bd092212542338469092642bc2ed85d70b2e119438b835b11ca254c488890d082a294a232c001074203b407483f308f61cfc82484650e3616444b88ba08e371af463780cd0ba30f14612446596fe2ce44e68a3b242a2df21fac4690922198c01681d307ee)) (q (ReplayFast.packedGroup 6 0x159c3c880b30322008c00b80cb03b21004195832d1cae1f1446480dd0fba041434380d525763f540bd88970a6a239a3eec3270656101c1f188bc8f8b1e4405981d908021f745e888cd0f8a22725e8c0b303b219a42a38a3517a2224a3eec32d065614d43c88305016607643ee887d10f219a42a3819e8fbb07c469d8d4505c6151c40747c581ba10343e247d9a092220a0ccc1910f221004011801704ea126c066849b097a132c193832b0ad206646bd88388333126c193832b033235ec45e41998166124c24d81d9004e007c01180170fb2152445988b7116205ec06e840d020a1a1c06a81990ff51f663e788b1081a36123e7c327065635ea3c8c401097a008c265801706561f6413a87df0f9e1e443e580cb17be126c24987d70ad2468c3ee4bdf897a132c193832b0ace23941f187d691cb0cac47247918aee127424f84950fae1f8c3ee84050f212f7640b904910452f4e34386d325692f4606e840d0aee40a2200c58906520cac0798400979f16041fc4bc186520cb40a98155119d2efe0798ef8919f222482488ce977b17c41688f9d02b929c653882e913112eee00980110356063a243c665090e26ea31ec63d0cc92ee695f841a976f060c17f8f54974f0b5428385fb21192e7e31f92a8973b3af45cdcde5087e3b6a5cbc0ab07652e3628385ef21192e0e296852f0cc92d468e68985027626c22ecc4b90bb12cfe1de8ea29673137c26e84d91c512cb615c85da829b06c40a64b0b815a0f8a583c5070bde0dba57fc3c500720cda568c3c71a9529b601c901694d700f419b4a6981d2038c1d74a678b3a0a1a532cf0f01dd1cd60aa8735238529762c0923e867b0d0c19e834094b3104c8324a01940201fc04088f69403246c03d898e93f717ec8e949f988f604ba4f6cead13da35a2395c3c9078e1cac74449f39c46246a4f5c53909020ec24e3c0ad0a7a09024ddc5ab08712606240929c8e571cac1da8f8b078e08ac707472b878e450467846b58b4e1aae23d843886cb16041b283fe848b08f407682448c9f12e426485de84171ba40f0859d022a1dcc336820b22b90fb60929178879716b414c42ef8cd243120dcc267042d042617b82988207040c0dc810884ab0c6c0a986b4837f1b4c36f411f8c9e23fc08f89f908da27440df8981132602cc12a80d113be104435542558c9e23fc17789f7023e27e423689d100fe06fc4c082751346036c4c982550bc10bbe08f8a5913f1047e4dd864f11fe06fc4c081d9132602cc08f827513463fac343872b0d0a1cbc35382ef01a21aac1e58ca7044a08ac6a68d41235e3d5c1c743cb8d56277c632838b07da27ac2c083f91dfa0e442a083ca87db3f141f6821f0722350487b8d7a8d5723fc4e8808f00fe329a12ac68701aa193c47f81bf1302124412a42ef823e193c47f81bf1302264c05981d904ea12444d189f51f863faa08fc11f05de124c4fa42ef837e26040bd864f11fe06fc4c08993016607640ce864f11fe047c24d89df082627dc13a89a301b6264c0df89810d4a1aac353856f0bc20bbc1128258823f000432788ff037e26044c980b303b227ec3338a0113ee09d44d1831d01b6271c4e88467023e27cc4f585e50af6101c4ef849113ea05ec306912f0339271e32788ff037e260403f84110bc2277c343849101aa09564fa817b2575047e4c989fb0cce28044fb858104ea193c47f81bf130202cc0ec8467023e0ff40e885970a823d3451a92a3138e27d429a8621086e0c0a08fc99313f6199c50089f70b0209d432788ff037e2604059825502ee05e40bd89c713ea12441d483a70902034412083030b5a0c1408f89af23da0b946b442558722193c47f89a301b606fc4c08993016607640ce86a50d561d8c2b786d70bc23f744fa849113be08ac12a4a018c9e23fc0df89810a8e104c4ef8491254627d2327c64f14010bbe11982ee8c9f296432742558172152c12a4a598a3611b44e84a43a2b21822500c9f904f226ee28c89f68c9f09e44fb42ef8612271a0dfca0113f20c444d783150c9e27dc13c8275132623fc4d181bf03e2036c4ef8307138e08cc4dd85590abe08fc0fc82ee937726ec8ac8d250c1126ee4d18993138e08cc47f80db135e07c417792230b2d0bbe4fd89c70c1e268c4d78e0305b226ec2f882ef04fa0a840ae8e0b148312dc26185de85df0bbc70086fd0dc6096412e82010ae20b540ac91669407085410984c12305193e50181bf0c9d280e18a89fb060e271c4c985470cd20c444d7827311fe07c424e89df016e095436b87b920c128061888993062a27ec4d791ed0bfe176c0f882e51c421c9c0fb81f9060e00446b484b909e2090c75689ed849639b2327c49d13bd06fe4c989a3062a27ec2a583070622271c4d7860f046607c412886d10dae1a9c37b87b905e60bbc0df827d04fe096412e89bb0402193c168862d0be248dc4fc49e3847a1bc605292288d971b2c378498388fa10ca2ddc4e50b7525ce93b8dc4920306c424f8273093a31944b9898304f20c440d581b31eb604342b587c71eca075410981511202119c22c845d233e278c6bd896d22d647ca4f1c3ad076216141ca498392e611a42368e050356043473b4973893a3194139849f04f20c440d581b3060e04343e381d502a205840ac89010be211b48cf89730762260c25b84c31eaa177c8e586649307) (ReplayFast.packedGroup 6 0x236c5fb849111da0954082886c84ab12a40bc831906520cb42bd80e10cba1dec38087b311c64124446880f03ae09520ccc1990c0a20023ccc32906560cb4248861b07f223742b887988f4f12a45f84605833220f443d8bc103ae05e482886ff0d5a427c95d88c3100e1f6a0ccc4750cce183c0c884cf097a0bcc2eb8027002e16fc31787b10dee415413e8147108a11d42df82f30cce183c31787bb0d5a1edc3d38179033240cc5ff87f30c0906660cc87ee908b395c15f482988ce238a3c7c2f31052183c3c788c090730644250482985e611d43c788c11166199c2df862f0f621bdc082885920a220e23c7c19109420bce24982f28ed3482c3d942f3893622fc0be86130ed21e3c45e82ef1162041442c883904664964179478f8936127c193832b11591da624d849f117e11d4194832b0cd621143b787690ae215dc1fc88c28edf11d4194832d10511da64598613094a0c640118327002e0ca4195877b0eee2c8c380878f11861da42008a6110be1f6c066876f14b1211623a866b0936127c45f8613094a0c64194832b065a211440e8bdd119e1dec5918701103e1ecc30d8822919f0ca419585710aee0fe440f48458b1a126c24f88bf08ea12f426583270656041490287f71089232e6b78c0d1b052116335849b02fa184c2528319004e007c011801706520cac196884510b21f6438087b3116a412430d87fb110622c40eb92168fb319ac194832d108a1dec2f285e70fb222d245fc3270656127c24d88b7115b48143248d7a9137108c8e748298bca179c467480d87ce23ba3f0cde5087a373a23ac4cf097a1f8445f849b0922175c47584751136238223ac4750fc222fc24e882905de232c46c8027064e005c195880d028e04dc4538467115a23bc4798dcf07ce3732479c43d06e63792477c3270652376421e8dca913711d43f088bf093a20a446c82ef1196108c44d88a7026e2032453c32906560cb46ee8de107ce375a44dc7e1117e127445347e188ea0bbc46588d9099e12f4195832d11de0cc4456846711c21f8424a849f11d6175c1c984231d9e3b541e28869888635f40d78ddc8fc311d446c88ef066222b423388e1101a0bbc4658027002e0cac1968829028e04dc3f08493250a23aa3f0c8d911de0cc4456880d1052075c3f083b506560cb42518535113605e443448ef91de23ac2498495094121a623a82ef119609dc43480e1063a12a446c8467101a23848098fd691df11d41da82ef11962364193832b065a0e4c7598eb5246a108c5f647e188ea0bbc46587e1080e0ed4011801706560cb447988ef1d9e0e4c1df88eb25c2360a479c47505de232c3f08407076a008c193801706563acc1c988eb092a20a406680b51add23be46c84cf004e12f400b8331087a10fc456846711c2108c4758493092a175c424c1471bc911d646c84cf00460c9c00b832b065a23bc42488bf08ea23cc24f882917fa1f840668413016a35ec6c18d6f215e303621e8d8697fb11d4479849311d6212445f88ef11b20c9c194832b065a2984465840507263acc7678331084622b45f6c46711c111d642488bf11de236426784bd064e0ca4195832d0c4a15142eb856508ea298446584051dba3aec21e8ed888eb133c25e86250bae23644248565117e23bc2a288e50046005c3f080cd082612540d784749093126c479849111d62ff41da8bed11de12f42658327065621242b3854707c602c40cf81d71019301e26e915b09fa3e5a3e5c1d703b61f2a5fbc329065a17945fb4c059b1e369c1528dac9807023468147f3899e12f426584c506520cb42f285e7100641243f94bff92e2203417287ee97fb19a433388ee82031a140804bfb8a8e20ea46ec4a7094a2372426c31d10991f76195832d0fb912861da84bd09960c9c195856d09412216194832d110a4124462481186520cb40aa815310212fde2f3881097eb036c07f4bdd86520cb42f285e717b92fc62bd90ea91170ca419690b524322374824888a97df3f4416745f3869a17ca5f6c829093a22fa5f5c027003e008c00b87e5093a1fea5f1ce211cda091c6b44bdf84f247d25e8c31d020a2142453c027002e051a0a6c2bb0299223e2f882d090f7041442f442f894e129421748758a6a128a426c10510ad05360138017029921162bc857710b210044584811911a4124471480786520cac53047918ada35ea250d2051af50bbe194832b179d06660eb887d2592229c43a410584e604140cc827505de0c4441342ef8a361464188881908da20a20ccc19905de12f426582750ace005c77684cf098a1fa440787ef1f0e20240f8854719a208b48eb42ef83321f94013801f097a008c2658327002e0cac13a84a1019e15a46bd87fa83331e440cc8f8705dd1fde2b48d7a85df12f400b8eed004e0c5440a814500f60b8c65a8cc7055e191c680419983321e447c3807b097a005c77682e305de12f400b8eed099e009c4088cc703620c1c65a8297054633ba177c1f1198d066625e80171dda1e4401184cb102a21f44188f8700f609d40d983070ace21ec12185470b3d04160cc8791020a06440118017019612f4265832706560bbc05a883904ea159c1f142ef880220ec06e884d03b212f42658327065609d42b38845081a15dc17783e31071041613a81048fbb201c29a87f68f8b0cac196888f0a6a22a2082c4bd0996))) (q (q (ReplayFast.packedGroup 6 0x20ac000832906560e4c46688e3080229841fd886d0fc6035c18e81d9101e204486342ef8322095424e80cf0002133c25e85d7019a11d4194832b065a230445b86670b7e18341778423116a412430d888311622fac18d85e705c20fa43d142ef8002033423a832906560cb47668c8f07ce22c4177861b117a22d45f587d90ebe413a12ac0cd03160cac19682f2829b03340c5832b065a09541798255019a11d40a68255099e12f42eb80cd064e0ca4195832d1ede3b0430284230d6222c430d88b48d63127412a4605819a127445b4255819a062c195832d04aa126643a889084ab133c25e85d708ea009c1938017065a095476085bf1056051c40781371ba1095619384cf097a175c12a832b06523dbc0c58475004e005c24883930c0a108c412814709321f72302c327099e009c25e84cb098a005c41181471006126609b8dd487270ca4195832d089a186c44288cd103e48543ff4255819e133c25e85d7031611d4013801706520cac19685bf0882227429a88ed0846238c30d88cd028e2032067c4cf097a175c0668475004e0c9c00b832b065a033c75a8eb90b7e11044608dcd093a051a067c0cd03160cac19680cf04aa0bce24c85351121095626784bd0bae0cb419582551daa0ca47628373019e033424e88b7113e108c23388b484ab033c0668475029b16fc32840cf804e005c195832d019e10f422181471bb9033e26784bd0bae009c00b832b065a0e4c76a40cd831611d42678027097a0c9c00b832906560cb412a80cd029a0bbc30285d705e614d424a889d112616fc7b783b7019e0e4e21f81471bbd0bce12a80cd029a133c25e86050bae0bbc1da847506560cb425183930d620f143608ed505e63602360c32b065a10f443446b1864e0cac1968eb51d7216fc46688ed0806108c41488ae872718141da8255019a053426784bd0bae0bbc23a84cb064e0edc1dc83930b7e15b47614605829a0954267832706560cb430286b1078a1b046bf8d7d215e10f46c046b1829a127c1da8023064e005c19586b101a635fa358c32b064e18141968eb5093e09542678027002e42bc75c8441028e3732302c14d093e09542678027064e005c195832d076e0eec3608d7f1ae242bc6ba8441028e34b2179c43f035e377a0a6c2f304aa0c9c195832d1d663b3c302843f1da605346ed4605864e0cac1968eb3087a3b3a250c32b1da50bce12a818b08ea133c01384bd064e005c195832d05e614d424984950bae22742df8ebd1db610fc42442f3819a0bbc12a83b508ea133c25e86050bae0e4c2df82f3064e0cb425181af17390bce19384a105e50e4e47683931199181612a84cf093e1b043e786b1215e0e4c412860510811b0624f83b524091ac606682ef093e207c12a84cf0f9e42bc41d860581720bca067c32b065a3b541db8eda819b0334196832b0316033c44b853504aa0ed423a84cf097a0c9c30288d7093e175c47885650b7e3b7c76d83c31d81181606786b10c0a2322358c0cf065a0cac0c588970a6a239c12a83930d62235c1c983270656119c7ec88aa8d63033412a80cf065a0cac1da8475099e12f41938eb5093e3b3c2eb88f10aca0f0c2df8ed6819b0ed4011801701a6033c196832b0316225c29a88e7019a23241c98255064e1ac436088d71d6a0f1476746c1904e009c193801708ce051c40491c711551ac6067832d0656062c44b853511ce0334464839304aa133c19383291afa35b46bd843d215e35e2066c0cf065a0cac0c588970a6a201c41383b500460c9c00b832b065a03343ef80b50c0a235c6b88d7d076e360a302c32906560cb430d40cf819e0ed425e84cb064e0cac3fb44a1877e3af2179c327065a232a067c3b50046005c069849f04aa0ed423a84cf097a0c9c19585d70aca033c2df85451dae3b0c1db8edc819f133c25e85d704aa0ed40c58023002e0ca4195832d113a14d425188ed11ca06bc17988cd14c2033a179c32b065a0e4c2028ed31bb61104767425584aa236c0c583091129095619583b500460c9c00b86250942095413c82f3019e35ea12ac8210c4a0952250c62510710bce25e84cb0ad9062e179818b09420ed425e84cb064e0cac0d9879084ab06cc472418b88ea0954333860f06320ca41968605092a1ac445988b70b7e12940c59049116a17943d987630e021ec43ec877b0c5622f42b885410b2d062e35888b304aa062c23a88830bce199c5f582e1240e1e943ce91f88d631274302c027002e051c0c587e5099e12f417985d7104211d4193832d05d225ca12ac2f306520cb412a904911c611d446d860511da1ecc21187670eb6413c407460585e6062c24a882a84ab0bcc0c5882b092a0bcc446818b1056236c23a88ed04aa19ac4788105093a0bbc43688c1119a1cc420382790fc50956082886d04aa12943028bf706321dec3af889b11c6119c28e88ae8ca31274460460586560cb430586130d8223b212ac57b0af2066646682ef11e1062e23a831905e61e3c0cc88db02f20644175802700460ca4196860504aa194433588f1020a0bbc43688cd092203840c788ed0316238c824888d101e0b8440881d7026e1ac20c5c01f0046062c0a88bde8c0b184c24888ec84ab11d418c82f30f1e066446d8bf706520cac1968255119a1004177849110da23c430d88dd11da15e43b488e284ab11d4179878f0332) (ReplayFast.packedGroup 6 0xafc427431b83ae3d0c7cd4023860a008a187d21510b9008e42783071026008c431817b004a0054184886b105a18343f58145206604d435687bb10d6213c26881ed03ce12fc0f5885d0bbe17146028d9d049218ca011c18d00450bbe31a864b0c650b0e1a6872f0eae0fbc32c919684ef094c12fc6d70df9095601e84e71ebd086e29d913e819b181c332408b9e420cda013c5830f01008e0f681eb0c420c0a00bc255002e0b0c41b4017804611b410d82ef002e0fa411588071142395c06683290656007e70b8e1907ce386a00bc02710e6005c00f808d097a022c2c68e57019a008c66084d31b4609a413085f1259a0cb42e990e08437008c00f8327002e0ca4236808d080100b62738338804f008c236801f002e097c0448017004e0a6c0a5802d04361fe418d88a284bf005c00f827704bd00b6187808b019a008c194832b07d611a423688a5109a1fe43ea88a302aa103420981db1142227c24883fb093a22a406b802d10310fae187825f86520cac530829b0046009c00b846908da22943fc88a11146052c12f813908ea22a2187c29b0116163401384bd0996005c194832b081e10240a5847714c21ffc46188b10272126c1f588cd0ace0c3c8f2447786e2007c193801706520224681431b82720c6a1f5c08b019a133c25e85df0c8616446e3431b819a370a12fc29b011616342678027097a005c249849102961fe445188af0bbe159444f81390a8a4792082c37b1d25022e12a831b01160414177825e84ef023410d425f819a008c19488810faa460413b88a110ae03842bd820304be1b84377905308d2229218dc25507d5022e07b8f8721e6005c00f80f7011604142628219063511d621188a68803340c3fc43eb9012033400f8327002e0ca4455808d01020e4c67a43e9810201ec3ea439399ee0dcc67d4105804604142f884cf004e12f4262815d1fa2182415a85de865b497c67f40cd85860332177c01f064e005c1948c02819b0334011846d0ff10336011846d019a0b0c16e82ef11010b0e161821b864e0ca468140cd819a133c01382970436008c2f884c5020a057218dce5719810c3e5fd88cc85df008c2f884c5020a182415a815c8587007c00b808d04ab11b4011421b85c60b74438418b9936167a0a6c57b08120e12067c5f105a9033618380cd10420c1c06680cf05c6075c196832b0a6a0ca482488dd004617c41828105098a21e44288bd1106221dc0bd8155029a1f4c13c815d05f2484c966414d81b62a1c95d40cf85ba2222066c30506120cb419585350652033482482e310fa205443c887703ae05ec7e6876d0d5e3f5a066c4cf061212f42ef8027002e051c082801f064e131419682950436368406682db058620541b181371b6103362678027052a0c2425e85df002e051c446881710e2171409b8dbb053a3bb46ce402d894a00b2011c0cf019a009c00f8023002e053424d87fa829b0ca4196814d2092033c066818b08ea126c44888b30636220c187815305c220740eb813702f63f3c0b7402d826e00b20a6c0cf019a126c24f814d04aa22c4066881d1166009c00f8023002e1fec0a38137114d0956067849b0636033424f881d02f6053445a849311ba11d4013801f0046005c194832b080229841fd88590fae035c18e81d90ff60554863414d819a22cc771831a819f09541c9882b05de053406784cf097a175c0138327002e203c0a381370fc2229a1c9c255019a194212ac14d08ea16fc1f5860d04aa119c18d814d019e133c25e85d703161f141c98027064e005c19683e887d7133c25e85d7019e053423a85bf19121284177839307d6199c25480cd004e0c9c00b8329065a18bc3d887770bce0954824888308ce22041f4cebd1db6127421f814711e50e4e1948eca863703340c5832b065a224429a88b685e7108c0dec451037a3eea177c14d019a11d4194832b065a095430d8393093a22c212ac14d019e03340c58475004e005c195832d04aa16fc44e88c111c6203c29a849d11da051c936882a84ab053406784cf097a175c0668027064e005c1968ebd1db610fc3f0814704aa1274772414d91b60cb4195818b112a14d446884a5019a22cc24e814d104106662de85b92319033e06788db019a22cc24e882100020536196832b0316225429a88d102f6183423a86670ede033445988011782075c0a688c310f60c745f8414d83ae2f04194832b08020fec42f80d7063a1e62067c4cf097a175c23a80cf029a0bbc18d847705e610fc24883e907ce0e4c24c866b0cce066224cc18b08ea0ca41958499118e1f7453087cb05d2222a24cc4cf097a132c26283290656108c47188c51046200c53087cb23d50fa621f8027002e0ca40a38dd885e711d4179814d06520c6c26784bd0bae0cb476680cf07ce0bbc23b839307d111de066818b06560cb424c43e9865a009c00b81471bd200f423a866706523b341b983e7191e03340c584cb064e0cac24886050c1a0fa423b87630f624ae42a08f4f07c61c143378ef72226428c6d087031cf1181641281370fb90fa6333800106520cac0bd860d103e1f945ee882307f2413c2b890a685e70ca418d84cf097a175c1968ecd019e0f9c177818b08ea0cac44e882b0a6a23b40bd82f286370bbc23a85bf10560cb4195818b113a14d4476817b029a110c21e8027002e0bcc0a388a685e7)) (q (ReplayFast.packedGroup 6 0x6243fd8d77048e39d23fdc249049a355229cc5390765122e24586648c2f185c0c744d589aa009421d80c3074b061c1d280ae8ff31fe4154829d1b691fe66e182a31d05062669f8e2f0496381a0c2c189030a0092231c46320091fde05583b08feb135408847f38af249523f8c395254d194e0bd86692062194c7dd47ef81d609c23f6c261138d18c61b983c500bb139c01c859d064204542218f090f9e0a9c3b587050e16075c79981930dd21e348c282870b96054c30786670c623b9c3ce864d00ba1aca215c59b08551fae8dd84368fd3139c7d447e7854e46123b5c4430ed63d6401647e58be218223f1c7e3154a2a742a28aa88fc746cc5bd854b1745193e27690e90c9e168c2d287850acd1f8633391f68fbf05e430783f68fbb1d7c1b547db806e00d46c947d98962172a3ebc5911e2d19fe33f91168f9f139c3e745dd898617723eac5d9229d1f4e00782168fa30acc79447cf854e396a19ac03d02823d6419a47cd89ba00f419d413f9e1200f409f468f81ba15dc2a3868e82970044010814a8f97132425d85688f8b003c86847b386860d0400784b706d504060ed81008f631eec38087b70eb60bca3d2cd8b048e39ea2b1c5590abe00522adc55b0ac61b9a3d1c04120151e662ea85cf002910ae08b843f08551e461eb91948cab097432a8d568f1f0db468147779a7635a41528d5a8edf0abc6d7476d8cd2151452c4769849639023b0c23324b241423afc06f1d5d1cc607880248e333bec66543558e320d52080c0dd02aa01f416181008967140c9574017802e12ca20fc017083d061e00b81868dcf005c65846e1802e2c52328c017249d192e00b916489ab005c82b44d1802e4132266c0171f290fae00b8f3482bf005c7754029802e057a012c0170051005600b84d480071944012801d03d2005432580030f9a1f9c04382dd0dc1000e325802509a212fc26684c700060b743f442db873e3d2a001c0250ca20b6c18288350c96000c18982791096210c1f5860f0af219a42008469107d0b6e3258025105e0b6432884d103da12fc0f482db1c8a09fc15288351ca60c242ef46e180f6335a1f5c02507d51b060f681e9111d1ac61be8afe8cd70c7c57f80391f91196610f8d928ca3000c101864b804a07b400e81e703d20054419888f0c96021c66043eb87d6211a325c025108e09e41f5c51910850b6e00181e703d2080c16c8df0840b34dc6fe824b1bd907761198e02804b19ac00181ed003a079c0ee81e903d600546608087021e0434046864b06e20e3416d8025053619447068e031be234ec70a82350466081418f84dd15fe43943828e1d0ee60fac2ce8be28ca3000c32882330cb20c1443f82dd0fe91966001825703da07a426381eb111e0b3c0ae81cf0cbe0c0c44c82e90fe919460f381e903d61962012c1e903ce330400a801d010e0b6c046838d06e2043c0f68025111e19444b8880b05ca1fb2328c64b000613440f681e703ba07a40f58e0d1c0637c469d86511c2a08d41028f5d063e13745f18aff0b3a3e5a012c1e903ce330400a801d011a0e2c1c68087021e192c33584d1004a40047bb86b10fe221bc44382e30272364a358c00303da079c0f481eb040637c46f68def1be637d46fd82d9046a08cc26e84fd21c919ae0f4801d03ce00546608467011919661118dec8ca3079c0f58e088c9708a40f481eb0c6618d6123929a8c67087c6a4462f877e3172316c22b24f1186e15d8fb28b5f16bc4c1436581e20d92084c12b02110a260ac82888c0b0f848ca45c9800230c22e0c00118d516f60008c0a8b3f000462f456580023102269c0011841133e0008c868997000463e44c58002321225ec001191512860008c7481d7005c12b800301d50e162bd8384893302e48ec4477865e345223ad26307291006253876087df45f471643eb8b4e403a1f4c2e11ff10d360008c5886571c8c851432982e20eba193c6e70ed90c6e11182291bf90c3e6cd829f1c210b6e0f381e9043b4a640a2c223045237e2001c00304e605140f381e9198105c624883b2828b007400a8086804704d403d8170800720b43f5814510a6000c0118855004a079c0f582dd061e0cac42783111026087416d91ff17c508760a288530fd60b7419383111026054c011885503d20aec42e81371b3e087418d43278622204c3f5800303ce388415d83291b250c3e187814510a6008c42a832b109d0c3e433814510a61fac189831110d60c3c40941458fd607b40f489fb10c205540118855004a079c0f58015111e0b4416788670bc6198c0e9832710d60c541898813028a213c4168179026a0b9c6c9902b048e36a2193c7eb10ce0554001802310aa183c33383e910ca0c9c1a6882c864f1fac253802310aa0c643db87b10eb61ddc8e1857706960c9a1f4c7eb000609e43e881db00f617221a6c6690a8e18b2195c27f06550ca609b885c80070ca4427800310d61704433802310aa07b40f4888f10a609fc416832b83da079c16c81f11c19000e001831510250ca6001831110250c9e1ff885a8007000c43583270626213a193c7eb064e219c0c88025002a0a6c1738135028a07b40f38daf054a364a193c5b7000621ac189802310aa064401280150fd6051416d40038322000c42e42db83da079c0f4888f057e214c42782db04fe04d46d740038b6e07b40f385c50006) (ReplayFast.packedGroup 6 0x26fa62dd19f02e10ece1d98f6498b319ec77d4c5387c6120c629453987c6120429c4bf189922fc25c9cb930a322e4261ecc3d06d9315e43483e298a70f8c20e8b9698a3165c77e923098933124626cd991b29312e202841312b5312610f8da0988f12742b54c4584f215aa621c13b027225fa620ca5d0b2d1c6e8c5871a987f00ec0f94c3d9eaa12ca61dc589247d0cfe19f8efa91cf239c1f142538172094a61bc55f0ee930d62ac86230f0930ce77d80ee98630fec1ca858522c130be093902e8a7f198c29f49a99352089a616c2972436459a548c2e905ba2a42615c127004930a61c5904896af0b745ab49a985d226a2613caa70a322a92612c4ed170618dc2b34c23883a0eaa610c63b0bbd278e85484c90d55122e24589e2983f049c91e4bdfa4ca2f7a60dc41d076126fe16c89be983314644f3471b9c4a1c6c6a04c1793a22c1409a8a3e982b486c95e4c13a50e0e52608c64b07292c6e23d84348477149c11d49339636104c2028932963724dc2038b1a981f2c0490f8b12981b2c642068b2094db29b457f4c0ba14a42342c38f4a980b4b3441d4c0394fa0b8c4c84bff85c6047a4d4c2df1351231e46389c6807700fc01d4bfda4622fee4f5866496a70ba416e8b5291ef0ba447b48c7a07e1542330c039118d00ee01b803b1a5916d61ff86630cc216d43254bf7938e0f8a414c8290cc92fc625d856697db146c28e8a6e97d7192c1ff4bdf96fa14645bd4bdd83ae04dc9244bd18a3229525e0c491167f3d547be4b17976a14645d9489180263e0222fc4dd222a0ce2036c06d08bd1f5e26c87d68203102c080471d8af61c723b5c1d7167d16c658b919886e70dcc448453d807a1daa12ac44304a90ca629e8328851f056414745638006158a095c5b102552ee623d83cf09720ec401084bb08712e9e15882f5097612e491d8242802b15742ab800300292e7615791008f4f0c743d34b3f82aa3c8a268d20f09a1143677d91ae899b13342864b23a0b603d258acf131e2d2a1e54383c3167d2a1e75283b71d4d05c60b883e2865302b419448019002417a52cce971b86110c75443b387660f8a519c109057d21b643681e9059d1b8690786e093f733d41e48cfe93c741144dd4837906e199243cc21510f2084a4c1c0ab075923e6770821691eb46bc1c748f386ee344a478c785170613b431b856c91df46bc5d3467f806e19fa3ccc57d0afe1e648e548ed9ef62af2475c4b310a1239e2cb8efd22dd23960d581d491c742ec2cb48e187a2439a46ec50910e10a660e780af02bd027604e836e82570c04095829891b713b42eb48c989fe232246cc621091d235e240862291a3199c2f280e120fd0fbe11483ee919f3f7c46746518ca24932467cf4910b123366cf88cb844a32d2464c4dd222a0cca463c03d1a4d2316724821f1c29230e11182291be518ce3198d3a918339946af82471c2922fe2779082916b499c1c188b4917b0ac43e348b783ce13d43cc81f8916b0df467a48b38e721082458c04d236d22be1128e42915b2bfc1e292c0915708a46a248a9a0de1822453c22d0315229670f822b19fd228e0c5822d10ed22861158d3a913f446c7b847d383f21c9c25b87d2913b12dc26185d68767120c1d9489b9d920ddc1c18d10912f0f0c5dc8f4e912b339c1f38ce488ef11dc684480ba2520f9c40548939ca23a844468ea491230edc446c52b01360f9c7799128911746ec237488986e61a42443ce9b1abe092c7324885802a20b42d6815c8a430f9c04c8520910735141dd8e3288370f9c34a92e30835220694f925a90ff327c663824d19fd21f61268e9a90f7203c73792b090f312dc85c4877998621dc125929290ef34ec1248d5090eb3df410a487385620572438c2b105a5203631f852f0ad917be2f781629003203440082ab1bc921be898901c90db20b4169486b8a5e188a054c0a9233521a62489104827f110c09f446188c21992433c1691bc5194e2a386528e9744ac3a590708a7f197c29f48659e2a278a431c2ff090a2eea430c64509da217e5c1856685fb14ec17e453f8a7e20b242ec62123611e8e02081a70f45216e91780d2904b006441248598ebe0dba42bc0b314510bf617e823e90ab16ac7bb446387460ff2005c4630015214e0598a3290a31d7c1b6484f9dc2084a426c6410cc9212e2ab855d0c7e21264168664908f197c17c82d2908b1e6430448439c4238341538d92907320e41c08ca290830c4c184883f8e4e07e40089110907b032c0ea48278616209a415ce1f1056371a2e9c5f10ba520ee7be8218907335ac1bd8ca0906f3fcc2fb8014905313044144835887e110c6c448338b56403a418cd2d1a6a10f4698482f89660daa416c5f90bea0052415c2a31d0920a626485fc904f12e48af48258042058a411c30d0cf520868e68b51023d207e2d8862288c701bc231481d99c60dd41c08ce48c2b15b430a801490331b9c3044817817202dc4854815970618f42b640cb88ba0e3a04fc09f0195204e2789118902316b41648b830029203e32f860888bf117c1668162901b20046cb480b9852106a404c95712a216fc4ac446589da1192045c08b2251201e08581d487ef05ec30683f69007200c40388f9027623d2403c13702722422401c8ff126a04d4487423b847642aa400c2a9055a38ea3ffc2f7031d1fee2d682948313))))) (q (q (q (q (ReplayFast.packedGroup 6 0x271c11e84c90042123a0a3cc3d0032006c0a34221874e20b20ffc54b0b95056e0099190828747c443241238246459a065c14308d2056c23680cb03fe088485d828f03560c4447888510fca3602147c0cb028609e40ad82210b2a42ec234846d03fe23c4251828f1a0621ec1b6885101e2120c1fe428f81a2068464242218006155c2ae84651031068640b8f6a82b7050c06580030abe156437388190ac21e1432784910b4a0c1461a414383fe06840a18311111626a20a1c1a10196056c2ca814303fe09e44458649219232046818cc109e2203440a845b0bf9068606581a10622355a0d0c0cb02b616543248467071e068486490bb0286000c25182211fc63ecc18b818300aa0a3c46c875f004a0ea41b742218c9206841448855198213c4158856d101a0b3c298905c834343242fe8d6b1019056e06585590abe158424e814303fe09e400182750b2a124461b837313520c140d08467106e32043118f551a0616ac0ad836516a62efc110415b82b61f741b58019031d06861a981a086e720b4442884905a2130c63a41a199822d4c866822082873264065c8b70342032c1b9837103fe165c77e81431a0600642188c5115ee35ec1c9437386e20f8c77e8d250286107400c8170819706840ff8f3b0b2e34942be80cb05a20b548ed81cf137e0dca065c2790b2e3cec06581a103fe26a4188830524460e4c41e8c808727335467140cb834207fc1f18f3b1dfa34941948c5301960dce66a8c8e8343349477e85971e7609e48ca81b3092243f40248b230afe07fc6608f3903ee44cc25d91d110e606841108b5283ff0dcc0ff8d531cbe31cc1e2926886e722d40ff83730b2a49a41c982791982397c63984f1219a07ec009839d1ed64b0c24a8cb516ea26ec21f8cfc873b07fc66084f103f6004c866837318e60e4c13c846d08ce0e3c42a834b073a127c31b82211af10e763ba8d3f044220244ef8bb5175e03f407d8734872707fc2ac855f000633041c9915910310e4e2c6837303fe15842af88b524d2165466090cd1eea004c7f1829b0726397c63b831f18e6322c15c846f09220f544578d3f09ba17dc4dd8d4b03c62bfc2cc82210a561c1479985110ee50e4e72f8c7718e622d42368467071e1dd442a834b1a7e25cc26e802d115a1c1407e80fb0e86335c67e8cb509fe345c215873508bd0dce6a981ff916a07fc1da8a5c83ff29741b980030b1a165c77e91cb0f320e740ff8cc0820b04141c08392902f205c4f949bf88ce26fa1b9c37314bb09e42c688b5232a4a549348cc119462c521b9c8b51dfa0ed42c68373073b315c58a926886e7297479d846f0b2e15f445a8efd093a09e487e913f00921e448b68cc122660e7422c8973023e251403d837294bb165c2be8efd093a09e41c7846714ba006487e81709b2b0f1476c843f1bc5361e22b8486844325cc69182211b412fde5fb887699ab3374639824b19a922de2cb857d0afe472c45b8cc09b03340c16c48f18c0e23c26bec63b019935e66618aac9ae735cc4d94d158a4e34526bbc305135127ee4fd8c9e820b041467a482f8a4e424a053c0a70761050e0a18d031dfa20ba6b9c69106fe062a6b8cf13066d2c569418c731cbe22bc2718b1515fd35be1d480ae85330b44167882d03a614c414c4d6d83a60a6266ac22d19a935ae2788cc09aaf3f8c6604d55814e075231bd2bd0c6e12cc00a4d539f22330241ec3b51a4a35ec77e8c2317fa120c41e4d4b9c9a089467c4d3f9ca608946804d3192e226b417289e6907b26fc053883c81970e3c13c89bf0ebe032c59181d4937f165c1c7875f14b926a64df89a89a5b385c7018e1b1be2223470c454d89c615347a7439da45e0e7268cccf50456385268ac4e51e4a07ca689cd01055e32d2662cd1305560a846624d1399e60a746694d11801e0db2543ca871d3644b474b4d0981423c9a04eced10422058404e815e98ff006c63f4ce78a362b22672c3c11d45338e55982df1519330e66180b9016e243a661ca4d016625424dcc2df137132c67cf83051e19328e13a8c8b1e19326e7be88f8993309e43024431999610c2649c3e101a1324617e86649143228464f4b0b961600925dfc27504261d2466043698b122efc0798368991f263c1748aa695232acc17489908917122c0ea498d9522266c16f898c991b20b416a4431a3760d9c218850705a9321e2c48c86991709d41828f9e990331cc6408c8985ba0ba45a14c8781e609c2640cc811ed117de13c8311060a0c4c7b58c350bee158a639cc73190b08b464c4b5396a6047a5a7c2dd169d0dce457926919ea33dc67c837319ad320e130830504d9320616f89b69407098450149d9936e0b7c4ec45fd8cca12cc2fe4c7f8032063c7704c7d801e4b6263cc82d05a11da66a387691c1531de019803d196931d617c86228fd71fac84248af915e3382639cc9f044a35220d6c1ad009121be4eb854713b517360e8827084db0bf484e922304da19941668864828f063c3af4049809221bc0a3810b0241171e2e684ad0b8d143628680ee98df151c33492a298db09d48d74c6b99f631a61158e1a98cf2fc48744af784ca48aa325c64b1e951b2e36582c485b32bdc16c82e3136d318e4b889d905ca26aa4c5c97113360b944c54c5f85c60b644c64a7993160b7453c4af795ee0b744d54c5d824e0a5a4dfc97105ca) (ReplayFast.packedGroup 6 0x55420a81070d121a1c346869d0f3a1e5c0b68449144a0c4c8c744498eda285c2488f67143d0fce07b84530a2e05dc23683f304f50dde229817706ee0fcc510858506ef112428b8a0f01b6076c0c08a1d02aa01f481b86990d3e1d5c2b781070822285c2488a1b143e108c1bb844e8d1f055481b45e9a59a11b47a5839509023f8461e82f9111d114e0c08a1d1436114c51185e9120e076c2f2807b05d23e8c34c86a10eae1eac827920708461ccc51245e988a6160e51182790d1d114e2f4890708da285413c8a21030228740bb872f101e18249668a130b06114c50c8395171a3d2459e88b48e5f11b40408a148bd311b428b8a0f01b6076c07b8181143a286c0aa8177142a01f42f490370d3e15bc0838411142e124450f8423011e0d4c67e45f38c12165c2f585ed0ac517a60bb880f259a160e16e8a128a2f09d4510858504ea28841f4c46d0e5d06060c084691445060628e8467142905ce333817282ef15c42f48a1502ee288c0c08753144209e42c08583120e2864507897b00fa076c3e486890d0a1a743ad86a707d247143d68a13143a08048dd418182ee288c2f48a150ece28642c08517144105de2f48a150be625ec3b38a190b02161c5108415081e241c50b846901d2126c2488181143a286c5128a1f07f60554211834b10a2113c0bb87590eca3eea3b3c40b08123162161c0dd0f920b0c34245f38be628843a9c5e90e5f146c50a45f38bd2285413c85810b06241c50c8a0f12f601f40ed87c90d0a1cbc2f98469143909ae1359256838317943068423209e1d643ad87650ef207047dd468f8a3228822f4c68f0bd11cce2498a1e8d1f286c4bd87530d1e124c512873308ce2872399c5bf0cce09e448381db05d201ec0a7468f92f61a3c50c8279120e1d9c50b84070ea6160c5078a1f1fe21ccc233875b122228723b3c491143e126c4bd87530b06283c18e868f143212a42b88a250cce18342338a1d0bca108c88e475388da288a347c5810bd3288423685858a32288a224c46d142906062c08a2109362894334839f143e183450d897b094a1624507831d0b0a161c2b881810ece1c0423487530ef628742f48423142611243478a108303286c24d8a2508d228741c8839f143e18340c04c59944209e44834bc788b6233a568ce1510fb21f46af495b9caa2b4472c4889a06a256a330cd291a660924693403b80761982366c877178e25cc6d48dc71a561b346de4189936622240c4445f87f20ffc0e9845e948f252c0598a4698af0a9c8c34c5384c2320c78649d388ba274a625cb7b128210345b94c37970210344a240f580c203d261ac0c900912f1e8c791fa967b11b44584af7a12a0daa479c38311e50dee68f837b1d95274e03781628e2f1c5c8da48298d862f1c2a38bc28483209457b8829048126de22c900e82af2cf44e98157136d0886110853e986708b46914c2789660db2246c0ab091a19925f6cbed148e14645224c258fee0afa102c877044608a41024b93a4fe2e4a1d4cc59075125964b28f0e959b479c5668a88980f329465e49bfa2f626fa5dfcea7176b08b468e448d891a0ec22fec63f0c7a09a42fe45dd896e17725d7c4b902e12eb626e84d909b63b0a41ccc270a3a339a40eccc9103a091c41c49838906260a5d5cfe104e2321c91c4b8b89ce443a5b2c65f18492cfe0c5837b03112c8e2778cb2962b152c1294a7d8d3a1d6c7d191e3238529761248d5888fb141c1b7443b88fa10ea4f9c519164127463fc8d97053e383a4dfc38707f526ee307860d16c918ae333862a92bf0b1c0ea40bf95fe0f1405f484598d608b41148ccc86bb0d745f547d7871e46bc06546c1979a25a42068be4809f42dc027860717051a3e36088448c6319a43474017a12e005a29bc2790ad10d561e387d684df14dc1374001800218c2105c2a704150c86190835483330c7c0cc48458be22112408c1ed10211a3e206868e8aeb0c8460345738ae615d43b945c78f1a171a4aec973044636824adcaf70cc924be6b682d2921302d4490433f867e321a478cc4d0456348a40bc58901e6205a46cc0b314f91d0605b890884df09bc8f8445f88be35543a045f5898617d40ae40bf807202fa45bcd0119ea10f467e48af915e104c2038bd6915f2f142068bac910b10345d543fd87fa0fec2c3836c81e33bec8d780f090f7259c204895a90e7242c522840d147920f641e8413080e2f5241ec975080a257a41bc4df09ba136c7154403881e100c208895c8917116422b848a81db03b41ff4463804a03b423148358a06423200bc003219e005a40acc7f042d1cc640a837d0e6120c66e78381197120b66258967080e2f2a230c5ab08c12066619838e8347068c63e40f187f60fe40788504902f0c0433247318706342a2fec5fd0cc903b60768730902b3af41c08d1e8fef049c1e5428f8b5e0a3c475847f24ad18de584892f08262c022fecf7d0b1511867c4847d08c217f2180c1d50602317230cc94d174610345c54617967e085a2fec5ab1ef117de4e8807b128904ae10a884f02563df2244c12d0911153e05a810288bf14c43fb442b824e0a521d4d03f1da2321a1d3c1610bf6122c824439d9ae2153a1c9c2151efa186410a8213109e3df400c801b0c2d0dce8d4838106f63ac21b2c365106108fe17e823e86cb20d49398d74851f0744475423f847e)) (q (ReplayFast.packedGroup 6 0x22f411a41ed83da02b4615423583da18cc0938025012602b49408245006e093405e86830f16087c8a68e4c841b0834055408b9c2e37c470c84dd01150836299827323b502ae12d80af010602141b8823b05220e3487b88c5021a43dc087929901ee049c0f680250c66024c13c831f00720a4c6968e031c2e37c405584dd03c613f402f8aff0cd61c14387870d0cde1b1c3418f31017a113473b82c1041a08d435c8599084a3f4470e84d50ad50a4e01c917f0e1e1a0c31a80bc8523043c057825b047643dc319823b015e096c87b9299078a02143bf88c48477096c057810f04760a449409299078e18ca148c10f015e08ec94a83b51f1508ee45e825b015e08ec94c42898b224a0211dc08501060434087825b05120a6c0f68127004a0a4c11d84671ced08ee08680af010a043c12d82890536049c43b827905222ac411d91030fca1ff2148c2e5051202140f68083021a049c012917705360c04148827904e630b2180c29b021e0e347d9825b237607b40868085010602bc0938025074a3d1c62e82eb1fa20c1c2ef86cc85cb0a2414d82e505db11b47ad423b85d60a6c43b80f7132218cc18381071e0604d43ed8da90476371a172c38d09f10a4e0f68293015606d425d853e851303dc08780af04b621dc04281ed01060434093802501260b94192828885cb359c33f8e1e851318cc3ed867f017a380c341878b06a909f64408ea719ca359212dc46d021e020c93d81e9015e0434042827904fa1f1c808828905ca09cc36d8f7d096e130c284835d0bba096c17e900f05da35b4180892e85db0bf443b82ed109a0d2418b897305d61b3453f42ed862a0c1c240861685cb020c172428984fa020c1448f0f05cb09cc109428983d204340418085024e00941448219098610aa144c1610bea30a213ec46d010602140f4810d04e60c4c182831120ce1b6c30b9203096e22740c381fb12be0afa12dc509098217f495442459c3e34ec70b8e190b22106a057c46d015d06fe8e587e51849067e114871a815f0434042819f015e0c4c18a87c713163c0c184827304f206fc17283a2837f09e450489a7044e261c4e58179044608cc0f887f30dbe1b4c37c825105da164413e89d0815f067c1398083010a09e41228a09134e266c5068615139635dc086800304f2282413989a7021e266c5068615139606140ea85790a8e0c143e3822702be07c418389870512088c057823104a206fc12d40af9fb602bc1d289f10722281c7e283270ee10a264cd8a0d04f228242a389e70ad646b2122c19f04f2091428c8a0a848b0b940cf8279048a0c141d14245833e09e42318311048a14644cc424585be000c0878273021a020c04282790a3226944c289c9137a08cc828876105121bf44f786d7048a2c544f2446385ca09e41d1c5191361067e174819e847f1254480419f92e20c4c378819f02f208fc0eb807317d2119c09b8bf3033605547f2423f84f20214041810d021e09cc378819f0626000c16e823f0cd20e8c2318a910d862f7455e4463833e183c378807309222af42338ac706ee2b0a1d1c6690006075c2a38bdd16a6118c17582890745118e2a386690dea28d405c8ae687470bac1228bcd0ec22bc211fc2eb15922bd45fc8b5520a208cc14486fd0dae1b8c58a8fef178609145ea419f84f2067c3be8970833f25c416e819f060a2cda0cfc3130ece19a413986f103ae043c0868083010a09e418288991536151c144802507462d9c2b580b9033e36145b68405030e1c0c233823f1add0e8e086827306260c141448767021e2a6c2a388990cd21dec1228b690922075c5b69025246640c43de87bb02ce427a122c24507450a261448159204e185a1d1c02508c60e8c6b687808efb0c145b746f18de225c4182831114711dee1828ada8ecf0c145b84703860a2da2378c9710de20c4408346f192e20c4c13983110de11bd62bc854703911bc613c8a6f145629c430ac2330a8e08a41118251037e1fca2facf99025d0a2e14585f48303198c32f800f00260602297c8250de10dde0aa81d706ee04dc7e3452d8c86119486490bb0a5a14bc857421b84c21c0c6418a03043648349668ffe8a5f13b4066852f0c29197627991388b8f3c2415685c70e1514fe6b6853f05a9184622187e885030c640f282812096179c3b986f50c2219723b2d24720951cae27783d10ad10d8e0329144856f0adc70982291d0d0ade74387650f8e3a1c3b282b70ece3a4426c80450ef635743958e871eae07ec74584b706c61c1477a82231c8e1b6c62982570472398a3bdc77b1d0e043c3b2477b86223a1c1168f4519e51816302877987c21db63248c448ecf3a1c87b8765845a33ca3a9c6490e670f6c2b543639b761f34535836306ea423c746472f821a075238ec03d007234d21f5c665019a3ffc1f5454d87861532344c341068612dc688403b80760cea2f7c9b703a9161621890488b07246403f8a7a8a2f24245564453860a063a227c6430ef90fce2c8837d07390fa605992b486ef05ec7e54181a59a17ba0bbc1af24e9041e4bd8107120e09e451083e9020e160c483410788a6145c5078181143a05dc07b837707e628540838a2105d2288c8ac808f05ba0b8c3038d7d1426284450d8cc1060a0ad438e815d14322f04224d0bb1df9041e1f98a1500fa060450e8517141e036c0ed84530b6e) (ReplayFast.packedGroup 6 0x4663098118810b074404243278002302a0dcc0690371096613c8258813b07a404e43259b0e2152180c4e307390b961e48d9480470b8c01142df83a230c214cc49b17810a4e2098407170d0a46028868a850f23cc1bd425984e60a1c2b582590a6600048d0428786123f9a13bc49f188d09662998fa124a50946000808c828714cc0a141dd84a209e454e856b050e0772128c29316b20a442b58b7f153a25042a0827515ba3f9c06d823304a20c4451d81a104ee4142128ca9d0a822c047f181f104a2380c36882230d4e0962149c2910ad62a744a08541060a0c1c5808fe3147603440d081f103b20fa436c82750d1a34ec56e822d17e90a464a08645062a0c241898a3b01a206845ac817903b22c0454e85411fc60fa40f886d91a8e1ab40cb82ad1a7507762b5831316020c244e681f105c62d641398add1fce0772143c3131fc50a0633486f484ff09e4430860884df0c44229425b8002452487b8c55233e3d5c25c83b28113011c1c68088848b13bc470424186fa32da11dc4ed0acd08de27183f2841b083465f822d1b9108d626f8ef70f06146c78d420d841a36741148dc8841b01147ba8deb041a16446f2420d808a3d5c6ea820d06e20dd404680671bb108367ab8dd50f8e01147ba8deb09b208dc11a820d1b5a314c6d282231dfd08d689d8234846f0f0c6f242359b4a088c6e4420d8a4e34d438e824b0739082614e82b680d73f84643806b1755081e2af84cd0ac507b613a861683d703bc16841859d4e224c735417d896e085a0b5c16b16ae28320b5c2e905be27020a0c179032d046e32f866307d504660be8478822700f40a08f59067502f613c886f131d02ee1fc826f07f502be0d983e281573afc76184411ba5024e11182291be9022e46188c4810b073c43240299a020a94677400987c635ec546820314e90006000800921ee02bc014838b1c2d00a610f800104b602bc1c58e4a8003096c057800921ee00046f88e4f021e35241a580ab010a03dc1b88003011600a472683bb07ce0e3496a8e48811739147278df11a920d2c13c80f71c86025c123808309de024c14c8a611c9a0eec1f3867f151e09fc36740839be2390c123809709be07b41e28e488003002487b825b015e043c319800921ee02ac0578001043e3832000c34b001243dc12d80af021e0dc40008029071a0d2c39f821f00bf386c70a8039011500a61ea88c68003017c0f0800921ee150412d80af010a09e407b83710052025c0419299111a087c61c8e190a62453c71084db0126231439b866b0002064408e8d9321be3872049c5310e55020e0048279076a4aaa014c0af001243dc10f8e0280130e3412d80af021e00246a4821f1a7641a407b810f015e096c94a80090156356c6b280291abe0dc46b385911a920c7c27f81e509ba35a41c5859d1ac2202c6b180831aa2271c463903f10d1020e2938f1f21a500a66af83711ace352410f8d3b03ca1f1c834829b1ad20e2c2ce8d6100521d24695402989ba29ac22185750e16150c3394009821e02bc94a80ab04b60dc4014800910ee221c3e390690e920c7c26e8039053627b419b87050e161ba43c680831cd63a147288dc7012e315c11b820a81070c7c1258e431cc236a40f084ff0b3a110c0c28772801300a408780af252a02ac12d83710462002411d84dd00720cdc382870b0dd21e34041824d0a8e3ebc3e390690e920a6c2c88e8314b249c4754408389ba3a14728821f1c3e09443e390690e921b4414d8ead1b8e1bdc2ce8c570a7a110c7f485ca801302bc014810f0156096c0868083010a09e407b8371017a137400488ad1d4d002613c80850106043408780af04b602ac01480bd06e2137407b824d00120a6c3e38092801300a41268279010a020c086810f015e096c05580bd06e2137407b800920d2024e4568e1a801300a41268279010a020c086810f015e096c05580bd06e2137494a8039066e1c1437481eb01ee00241f180ad0cf600941758113208a024c1438a670b423aaa049c8ad1d0500261b880390156096c057807301ee00247418e45112e0f942a88e8110160e2c73f400984f222e44f280f7001222b4754400980720cdc38386710e1e1a0c38280930012045408c811b0176075c7e7816a81271674374828502a6024c10484fb0d9608ba049c6e90b3a0a1c175867b050a0c7c2cf851f0ee63d0430085250a46024c1408ea3040e19aa05ed2951d3639f4724887d09b213fc70a87c720d21d2414d8e9d1b7a00d408a820d07c63a5404c80bc841b36f408a8e9d0b3a07ac056867b004a0bac8228a671d3225cc37490e50f3606162a185ca817b0a6c45d80bd0a4a150c74a8823178902f62ce81e50cea1aec376915c8053043c057825b021a020c0428371041a02f4049802904e608f2014d03504b602ac04281eb01060094817810d030a0754014827308da090205ed29504f203dc11a8e970476091405e88b30cf909160f59295006a36f40908b0b1561083694a80f7048a08d474b8e9b1cca0d5410687890d0202f401a87491b79091607b80971cd2399473584dd0b2222b2055c38b015508ee74b85911d3508d626e9018841b4a5459c92990c6607b653688c4815702bc087810d0106021413c80ab03da083439f83b5164609f2106c0ab04b602bc041808506e2083411a88bd253108d6086810f01ee))) (q (q (ReplayFast.packedGroup 6 0xdd4016867f9e420d4233ec22b0b79187630e85c88ceb159489a85c88ce70dd41a8467184561592335c4e321e919661de910c8c7310cc7bb8495219d183e307895a880f18e431985d1080e0c1c1888f19047a300c3e38204880f0c4478c87c7080d193632682e9137119365a789e68c730e340478633847e18cc0d9863919823d5c08880e5062226a47fe81f91cde12dc46784e9071e0b6231cc633036609cc7ef884e8c6706cc08880e504e618cc6608315092a0c1c30b4633822203949268f570c6646ec06782d50bf22f1c18884e9071e318a319c3110fa518a60dc81108b6316c45428b130a962cc2313ccff19f60f1c64f46139c3634ec1e38e1e8c03428421945e79a0612bc8848342895f340c19e8ec680bf017c045445f9dc207b2203c5e701150fde24f85da869707641fb40ff869603fc1fd892d1346076c53b8bff159e0c441828a2915b23e9c059828b8d0e03547ea40ff934603fc1fd892d080e2b7c205841508222ba45778ae5093a12442c0849b08d22ffc16e8acf15ae0a2c18285f1259a051c311841d179d101e23680fe869703fc4d183fb125a11b456f834b15ca124424e8aed08d228a40bd8aeb0d1e1a6c06a92bb14ed0d2e4d183fb125a03fc2368adf00fa10442348aeb0d1e1a7c2b78103016e29da07fc3fb125a03fc0ed89a281ff268c31383fb125a18a4575807b01fe3e8c34f86a10ade1eac1a58af3093e28a47d38a7686970fec496807b15e2199c2578acf0622040c42b8a7681ff184c57886270c522bac1fd892d00f61cd41a586011f461a643b1840715d22f3c2c080ff071e3bf41e782450926117a203c3fb125a101c1f38ae5093612742488af314521dc457640ff95e2189c3148aeb07f624b403d8fa30d3e15bc39a834b14ee1e8c07f8ae901ba101c2f08ae5093a28a207fc61314ee18041c6862707f624b47b08bcf1dfa02ec06b83d521ee03fc57283c5118118a623386008c4f268c1748af08c270fec13d460195e2147456f45f5892a0ec228fc469172513f628c8abc882f19a451a43fb882e0fec13c827315de11b428d8ade882f09cc13c851915dd0fee1398af084ff1984125824d1b1d077642181dd041a0a8c15b41dd854a1dba0e2c371038a21ea0a2d0f7043a0df487b832f010600040a28c6304fe0b620a2c10d21ee0cbc041805f028a07540008e05021a09e4189827306220c1495491a703ba0dec16e82e907f648842348b4287f746ec237827f8be209fa0eec3d507f50516000919f1c0a024e248826e80bf0cbc87b834500be0004041814506fa077202fd0f700be0872043c0431f060694043405f811e17d413d858d068a0dc487b92df0b9600e426e83370e0e1ce433887051dee0e2c19785d12076024c02f83e5082d024e0498229044613f46f6851f0bfe0ba45488d31134208cc18289c48beb0d14047837121ee4b7c2e5803909ba0cdc3828ef707160cbc81f85d1096a017c0498229044637dc1f390a313ba37b41719121060a2c3a02fc4b500be087c7258e4d07ce428c4a78aab1c8602cc0f8912114960c2c5874345876a0d1487b85fd01164b7c2fa45fd871a22fa2fac5cb0bfa0f140a245cb8bea18ca1a2c3b50b964b7c1a29295076a4b7c30082230c1f183c1e283c91cb9183e6a783c31a9918061da85cb068a4b7c3004345808a0e341a246018446256a2e5c3b50b96319404545cb8c02172c940460186360f0c0a245f5845217d22fed299078a18ca2f3c5e7045217d41e482231bf917d61118d368bcf4a041e48632833f067c94a45dd839e402a2e5c3c32531002679d859718a215c46bd800913222acc546891d14ea1d943d645ab84d24a1a2ccc945154202cc51f4575a43616aa2a8c29d055236c41ba8db28a9b0aac10645258a4a2a9229fca93016628da292c0b31489148e4f982268a2f2ab40c48b7489f71054204894e89f306440a484f712da176c10644f7832213dc4ef8c43135913de09a8137162113a61b8878e817740fc4e380ba89cb092486944db89ee452226ac081154913364be89cd0172263a17ec26105fa021464d41c5838a2f2c20a8b80838b10342058b9082eb07640e28174883720e45f680b30836291a257c2e7235511e66618517020d11364b589670a8a25421a4c3cf06910fae26e86b0841718e47be4083821e000413c80f7118a4a643198039078a0df463d87051dee082c12c8083043e0fac324856b25520f548c4805e87d70964701800107ca428c70c83d503b90b1607b88ac84170df426e80f7051222b20e6c455217d064e32c8d9e82ff46bc609413fa58601fc04088fc82270e04226409588aa05fa01ec443007a0c7c2ce811507920fac3d7813f022618a431387050e16075c0c986e90f1a1f9c62b906b02a63fa42f386fb0dfe1be437781cd0f7e0b1404a85230415113601e8443089905fe58d802102fd01660bc9061146a3b9c3dd864d00b20732231c7d90a99114e0008086889b2e2c0164425a596242a20dc51912910906418838304810fae27085cb0f3e1eba1ddc04b1a790ece18e907d1e7d0e967b28c548747012c069439d89262b2a1bdc98f133e273c4ed897d0ec2270a1aed22319210d265dc87110022004c4f141ff89ca1d343a186c50f3607fc0f942af85821f9a0ffc54b24dd074615784e10b361104257874d0e861b143cd81ff09d1) (ReplayFast.packedGroup 6 0x5541618a4b1dfa3f042c08a4d0676206c1a680ed011e13a2076c00f003631f40768855211a348a1a6c279121a076c51d807d02aa0b0c2248a4a867725fc13c890d08da28ec03e81db103611a452781550586292c2c08efd0aae1574373863c8587102c161432394aa294c28d832286730ba44bf432388da28ea185c43723763cda17dc2231bfd0b8655080b312890b5e09b813b13550af609b81391459056621a8f4706a6006c0ac850505ad068e07884810906326a005cefb00d602b4444867b05f6002a031c20b14810186030806303450a96304880f0be221d2148c665083e306a132c2bf06160f2a122c2a90a9900860e091670042073409341ff86d209ea0e8cf7d042d0736131823c838f0b24284821900360f2a0e0c2652445001600283b280b3001402c403d800a00f20ddc00503810176002805c835f00148314133800a1aca096c0050d6d0256002867880bf18ec33240359dc20862019c27900660e2c29891610ada13c485d85d11eca12d481f8217006100ce122838f18da032a018c5fd00bd00b61158cb4802f16943c24005806a00142de40078a621a5c1ec8536800b00140338f2f000d00162508031000a001c01685c1098a005c25c84ed099e19cc38a87230cb242442654017806217041ba80350b7a00cc3378705000e005c01885c1012a0d8c1a24035845a167a019c0310ce6170200bc0310b82001c1b8803309ba19cc3378705002e0ed48bf8a6b0ce9005e1b88007005a025409484cf006a005a094c0030a590256003917f1e72159201ac1b3000d00ce82c8031806204a40164031800e013401684f306e20d441ef8eef00621c5426783b50066132a002c005000e00b484485c0800b001421f812d006a0252096c5c905c2001a002c0050e0a19bc3394005894a129c01a8429084e00142568375067100d63a287130ce5001e003802d0c361722003c133099e06bc250802d000e1314269803509c6169c0e68455025a42b42d784cb0c5e0dc447541af89a600d401c8375075504ce00384c5006a137401684d30266132c317837106ea0e0425085130b7904ce1ea85312152008435a400789a600d4016843f0d261d1c00387230e161ebc26781330f9a0efc265853108c904ce1da8f2b07aa132a01ac02d006a0dc42e08129a0ea187c1ab412596ca047690880cd21b501d632180cd11b500d608e84d30b8204942e48035005a12a41ac83b5079e0f6c26584cf0646026479587290d061b14094861f20ea15942de81df049a3c748458555026601d400641298b921294253849108ce2f64531813713f9049624e8358823b134c016811d0b8245d42de802d04560af42b2411d894200b42e08fb7076a0d4438a87231e560f3c26540958b42047421740338e464432016c125097a134c0168033098a02542e084430c39025609284d307ba43041488564806710f422085c10b9201341ee81af244900b609284d3097a00b42e08033098a31c43a2871307ba01341a18f8b06e215941a881ba806700b42e0812509a60f7402683430952129c0198467179100ce78383dd009a0d0c23386011eee18e423f8129100900b625e802d099e138409284d3094a00cc2b2803f03a2131404a833b0e0a3bdc32c84cb07ae071a04ac1d1098a02540d983bd0996424426483b521c502561de84cb076a11ec36e809508e9074601f84a518e21cf40e881ff0b920a94170c7d1069900ce09284d3005a133c25e82e10b7a00cc27081b307120cec3828ef70cb20eec265438980960ef41c442e1824a134c25e802d099e0b842e481b30096005c78487051dee19641c4cd3d0995005e1da83bd0996043c00b42e1824a44d4269429198ca19f20ddc22b09420e242de4125897a00b426782e1098a0f442b2824d052217041e481bb0b9204941f684cb13f22c6c1a68455054a12841ba8b2887db138425484610d010a4617084c506920a4426543d1897a00b426782e1098a12a41e881bb0b820d2430f913709960dc4250869519be1c820ddc2e1098a138405884a5094e0cbc1e48f0908861a3c382870b08f627e433786e90f1a2f641a68455054e1f9c83584a1037627d21e8c4bd005a133c17084c507da1722148c4a90d2a1ca4362868307820b842628037049a33b478e908b05221722170c2e10b820f4426583cf06b10f4617085c109521a543928721000e1c4c63884610aca187c1b8838706a212821accc651f160d5e33885bc85c300e41e841c788f62ec20ddc2e10376071c253835920960d5c37942918536064414844618d2a1ca436284e1049a154a1e8c3c90e790d6625484a706b10eae33f866a805b12f4302846107a200b42e041cb88fe17ba016c4e706e2134c31784cb07aa0dc401c81cb098a139c31784cb0a6200b42e4847b21de02541d580a71ec21f2a016c3710072072c26284e70c5e132c2218039005a025425043d188c20dc4302838d070e134c2de84a106a21c5439183d104563e2c2b243d1876a0f4479584ca88c341dc2e086b10b921a2c35c84bd09ce1a0421e862f098a1b1c23086bb20e6115460e8bf08d8f12f4273868b0d721a0421e84c50c5e4aac230c59508c21aee1ba84a08d731814269468b8d16132a358d0770d16181425e868f89a6132c2e084e708861a02345c6490a620f542b684f10aca08a42cf4681877e3cac38f910a805b)) (q (ReplayFast.packedGroup 6 0x1f7a1d8c27911fa09d44d080db027e0c4403e8305132227142f083230d090d761d585970afe31947c5835d037233021aec3ab0b2e15fc79d8c651f160d740d588f919810d761d58f3b1a4a31947c5804d014201f41d983b11a620c141ae88a315210ec61d880068767014490143b189ee0c141ae8877132204dc5564265846221720c5c18b10ee05a411a40a188da02820abc4f7000d02861d092a1005e014c197846920120cf41a186092396203c00985e30be202844e6815716ee2dd422887590ea2111c09b813900fa099458043aba5563d5c1c485fd19810e26277880d0f0a1424388800f04ea085a105c5ed04161822169c85d0761084625b84c1042231e2159c2a11a71048e32f884705a60acc09143238d4e1bdc191438380023d221bfc3c319f50de630283dd21fa032c2828596869719a41a543698be21b821b1c57508710d368ea9044832b312c27d8ba9081625520b2c4f116ca0d3432292110199044e1258e6109ce0a9c1b140598b3a00e418f82a7022a044c308853d048a1f3c38281950cce0594374805918ad0d8e1258c4f007a398219cd1fd06710d66566919286af0194046435580c2023212ec2b50b52191c2ef412d825a1b8c12e408d88a60232128c0451f1e0194128401d801e007400d92270fe90d4617381dc816b02d405b81068677052400381a98352305a195c07d0e82041a162d1fd050f052400340d381a6209442d427f8bb6479c10640298052331a11ac27f0cc2366c1238daa82c73194017837107420d0c25783411f820a1c00984bb11363ddc21c81631dfa11a42498235058a16fc1958411081e25d2195c809082a2f0a162c44d082a10445d94235846a202420a8bc4846b1044207897682c7004c7bb843906e211a42498163038a2e242df88af12ee103c4ac4163802610e479d922d03950136632804c827b199417c9166809b04f40d984a3009a3c1425c84b71f1600bc8ca847510b643c413c8163109a09cc2c5416380da330209ec1b301a201348ce8f8b009a3bbc782922521e2042c25f8f071666201c2f7813d1dc20094051853508ce124c0b182c7057e0c5a09ecf8b198100be1c38fc1070e04f40178235058a402469042c580a608ac71e4235870e0cf209ec38708aa1a22017c38700a600bc19e8341096e0d0c007836d08aa38dc09e8387005e2ccc19e87b307ca0d0425b8343001e0db422a8edb08b600446c182351d9e0fc45fd4235849a1a541e08461046a2dd2124c2491a2900be1c38053027a2ccc1a08343067a4a84632802f096e003c1b68455058a0cac6a18ccf078e03ec2c88b7b04f22502162c3870686003c1a084b706da115402992a118ca2ccc017833d027a0b14195c22b0b22087c6548cbb173a336c12683c707a6345467542c58706333a104c2ab04110896164842a8123056c04887ee83cb0be446b419398fe0862050c5e71a0612bc1a18341177211fc00984bb091d025e6978dcf0792378a02dc3e31af601f2016c65b21a5001e6e180071b7a00b465a832b005a32d40038dbd008e087c6cf806506a20232016c007032636f2003c02d0b1a016c6e380a1012e37040038da91082204a04bc4f10a620f542b44007805a016c6e38097196a0dfc26e80a1000e0cec1068fe3056236bc2ce81e50f2a1c1418f852b0a1e1dca003c0a1078a001c69540a180b608946e3405b8b2200b61aa8d2b005a36a419780a1012e0d54695802d1b5244f4466402d80b6364c1628249005a371a162c05b1b2600fc27582251b8e0f0c29383f2844b364c016c0970059016e02d8cb5012e371c1aa8d2b065e043c7c782c480b70d546958007009608946cf81f7056206cc69e8dc101e2016c6df8a651da1001e02583c3076e371c6e084f1000d0d561ab809706aa371a1abc37d09ba32d407d88ac86ab0fac384878706aa36a41ab8cb5119608ac6cf8c531b250d5e1f587090f0e0d546d4832f05fa0b166de859106fa13746cf821f1b2601141ab8d2b15fe1c243c382c506aa07ec6d484b90152402a1abc10f0f4502866e383570142314c6cf88cb021e3ce481c88270f8d0d5e6de83c306fa164426c8d93043e45fc6cf87090f0e139417e8da886a30d440c98cb486a3011c0008f8d032632d46cf821f0657136c6c9419384563d5c6c94097a1ee064c1a883b5012d02fe31f883b03a20b24134863c812f02fc6d48097227634aa05fc2590ba21f0a04bd0f71b26091c04b84df251e0f546de8dc31b820fac1be8b290e0a02fc14d8ef5032219241958f6286a319242b590bb04ea1b6a1a6c2b922a90cee8ac822b1b250cae175831680b7016c1f3832b0e290ce60a4820c85af17141064095812a447a15ec215109e2edc43a42458b3a0a9c2d941eb83d6091468941eb998e45c465741a9857a0b5c4be40158ac60054019415f8cca12047a940c59e1e0dbc28381ea818306a406280c102be201a191c17904661952161c1d705ce40b2099c69b0d3e03542b78fb081db400c099407d80fa0c8c0768279121a25fc0ed82c3149e01ec7d186990eae413c35087ab0bca2934903842314ae124c5284323867201f2161c4671476147403e40ed94a601f42ff8bd080fb29541918279121a25fc0ed846d147601f42348a4f02aa0b0c525858106763bf4076860706f22e0c2b640ed88da25fc13c890d03b628ec03e8469149e) (ReplayFast.packedGroup 6 0x36c24f8307092a06ac22f8cc081b709d406d849306121904660815998fe074206dc0db04ea05640b3831703da032c0d180030fae05cc770848508fe21d42c2846f0f324b320f6c1ed06ba09e406880b51982211417e8163034211b41c483bd0456228c47b41ed84f203440c6d0ff193e08a464b416784ea18840c68c9b1981056625180db892233046368275093607b4182839312ca036c08382c502ce262c4ca811f132e11b42f88423131e0564687884482cf09e44b882e315022a245418a7f08da160c306837681b70bf4636820104f20de4451854107b60f5440e88450fae03c415082cb147e03fc4a28b8f05c2075c18e80db058205ec076816711410b2e15082cb144e29242128a3d112a3f1411986df146e1e7418282ef0b8a28b2165c1d7026e0b044958947128605ec8408fc4858302cc15bc07b02e90a864be89d511f6267c4e7817b25761b947e241ed98fe07b214bc1fd0f8e1f4c065422b8c4e08ac3094295820a154466440a397a6040a029c279052e2f7c2b58053021e0134319822d045211dc66880a30745014e13c82970ad6014c14a42978fc61474414429584f22f7c2b5819f052a20a4319822d04462fb430780b904a232aa14ac60322b21ea2029c27917be014c3198bed017222aa149c04d071d0a163fb9260848b32846568c9d192a180c122428383ee0c4413c90fd04ea3ce47ab817d0302032a136c49d029108462088292839b09841364183883a12320c0c10f1e8902962638210813b02940e6406f80de027201dc32f0075051618d9280824b110c2e340f5891620ca05fc2fb006706041ef4015824a0054047827904e600cc3f2846f23761b6c32492a880674a3c00a808f04e6419c87b8144802b005401990670f6a3dfc13a8b9e806700cc09290f7017e0afc00a85ab000222441c687e51e1e215407a8275022a047c4b881dd0a4503d632480650402000c1c6838b21ee049436d81d107b212dc30581d30b6a03d408ac9730452313207ac2bf023e03fc4b881dd044e2c9458e88d1163102fe00a85ab00ca0004019889121ee049405f85ad00560c148e481c7058e2e0c332862309220f6413a856a80571fec164813c802b00cc015800111220e341c58125022a005407a818307a60a5a0c1c00103fe1fac2e8912111221e8c87b883706e20a6c1898bf10ad647241da87e507aa0f7c10e808b12ba172c3608611023e1c3c17486c51a5a18d461f40f5822a00540008891000643dc2ca85ad07963f441f68030802b04540008033112217441c6838b21ee049418282f705f2060c13a8595002a1e143fd83f9059603d40ea4183860a0c2c184818304f62fc481f82950fca0f7c10e895d104214643604183862a0c441839167052e165425d9210822b060c08a422585420ab46c84183a1ee127401841818886022a08ac033024a43dc15f80010f4600ac2e8838d022a448481d85331f422224054830904ea402c0ea8bf1030226dc1ac8c49057e047c2e5852306a2448a08ac12521ee0afc000838d022a060c4d486092396203c01880030be6156c13d83d1062d060e15f8007058a077440188c1088628c405985ca822b000c16782d1039e074c32f8663060609c418b884b04f500ae01580338002021a015c0011122174487b8125071a20dc1c5837105f6019489d85ab0f860234019827b207e099c3248bf10ad64aa47bf83eb074e00ac15f82c91fee218c332402b80560adc112813c80570b041da802b041a04540c181d5059a199421d83d5066e1bac46f82851db63b047668ed51c7e3624258852083070ed4015818325660a0c5dd4033a1ee049417d8065011a00ac00085d10b562244001838d106e0e2c13a82130db6074425b84c1006603d41f5850905821f0c1b8884b06be0afc18282c703da12140ea435f896e20341da820d027a0adc08a83d5093a0c5c141c2eb05061bac19bc70d0cee0cdc75c8f6f214639ca019cbcf07fe074c423886d0066459a00ac5ad052a04f42fc8014806714c41af8595057e0c4c18280330796157c1cf81ed19190fb62ac855f0922188c42443eb8536081c2d681b5052a04f416581d485f73adc11482fa87bf001c11482231b190f6603281d104261b6c423829921750f4e3e5849b17e10f462e68302840f083415b829f03b901860308f72802f436c00b88da824b13b41038645024905160a2808a840f081c1e890f70061081e13c800307a213b42b08559011e16541c592bd040e158c373889c802f168c00b43d18b560acc13c808f08da113a159c64317e22d9403a42098eee08241598d4687270e4c15e43c5816625542a389588783236449843bb87760caa1dec0b5124e02e448a43bb816a02e448c43b190522aca191c5911bcd093e7b2808c827f093c4e6846d027e30644f2424f827e146c4f2415780fa05240ab413f84f223f41d889ad027e0c2418a89c500fa264405982751342036c11981f106461b4412741738a0a238c10b413f93d20ec44d6827904ea0eec0b9808f027e0ef42e289de877b0ec44d6899106ba032c0f887d319a505ce4f483b108da119c4f38d3113c225b427c85e500fa05cc183849513750eee1d883bb08da176a1ddc991074227341d889ad04f23ff404781f1019631b466443b18762277c23689e704f223f41898311060a26444f4807d138a02cc33385bf258a)))) (q (q (q (ReplayFast.packedGroup 6 0x7b6898818e839714bc44441af839610e20b7cc23083a0ebc4128f98829f180c67d413182023d5c0984141997208b400341359aca08b46534119823239a2098c101108a011c1ab821c823b0bf410e4119845a33a2081d26b24d2088c66c4101820238941148e9682033a5c08082231ca904061288d05045a3a5a01ec2a70079037e03d899c81bb38ac1ba8e3081b32d94276811c81ab0c3c70f40a385520a746dc409582720b5a041c01900220232040c13f05c60b7457c407f90ce347203cc07d026e001a03bc2fd10ed009e03c849d001a01e403b856b004e0c44236808f00fe146c5828bff19fd01e6006807908da146c4a2407980ee020403c846d172901e6040808300f20c1404a80b3014611b45ae40a3801a020c08f81d7012a151c20b409588da2a8203cc079010702042368a3e8103146c0064079801a047c03c81350a3611b45824079829201dc003807917fe2c9203cc149000e01e45ff8a3080f3052403b808114fe24d40068c6f0a8e2c7c24880788103052410340798ad6034423c8d3280ef126c0cf849f0626052400680d108f201dc40189210a92192469940778936067c209811f093e0c4c184847900ee075c040854f0d0e035403c918f02822a5a03cc49b033e104c2a786870da60c4c2a4807907d22bf2040c46d00fd01e624d819f0826075c145854e80ef243c51881070826152403d80a2801b01dc108831317ce01e45f2807714be00344b388d313ee0c145b5808117b6119c5c9408182f20c64174807b0cce07642f281551f461cd40a780950d32147428885150b72036406e86f7035e0c842948fe880f301dc52f800d12ce11b45c889f704f6027c23480b317b604040058bca80ef127455d831506222c840f8800d04f6259c0cf80b70e2e4ad436c868d0daa1b240cf800d12ce27dc5ff807b045e040c100882d092a0cfa006c00d0102000403b81b31e9101de006849f17ce12545f0808108da2f942338bdb0bca199c08c819f07f62f2c2bd925d060e2daa006c09f001a297c08c819f07f62ffc590831317ce1c5c115400d93ee297c0eb80810232067c1fd831d11a62354233846d17b62f940aa80831642027c05c81ed1f4605bc03c807702620c145b5823302f23f5407686a90d4a037c3ad86f7001a413c49c874d05e210b20f6c69b01aa3f540f64083810211b45f28119033e27dc161869b01aa470455d4081847a08945c8811913ee020404f856b0e2e020c67f423d847a2ffc590423d844a2f9c08c819f07f6027c38b863314be08ae0f6823320a2097c129417781d205dc90180431e91046608c8225862a0c4c108411993ee0fec5f3849d0922297c5f081d70c1a05ec08c846708da2f6c5f281550bca199c3d382e9179603a41c189bf0162067453e86a88233127410883050a3e0462108cb211f662084103cbff000d046604f8be7093a297c2488be107f62dac0a382330ec204645e5839114c1080e0a48821000d07b61828b6a83bb492c08341b7842206520d5c067184d0696312827e834705244018006833f00245d9819f0a362dd2041c08f201209cc03991af09ae020a0cfc00908da2c5a03fc5f7010201fc47f418986b20ce2099c32f00e5008e03d8023026a04ca0b9c2790a322e8a0a6c1b7013d01ce1b88053011e340a02dc9831af5014e6818e9f02e6014c0d183ee80a70dc46818e9f033e043c08681731c0a467c0298469034a35ec09f82dd0c66016c0eb827900e609cc0a685f10fca222483481890a2e027c5558a75155e1a8c1c2414d96962d245a38ad5029a2d32029ce9f00a60fba0d2cbfd130617c473b41a3821e096a0cfc0151a0505ce1ca8e9f07de340c02990692395014e681837104a2222c74f8d0306e238148cf89a9074a0c4c137898d0922014a0b3c043011a06943e041598ed2093452e40db80021db406d838f04f2192495483e10002119c46740db87b61db204fc15901b62aec4cc8137013e2b040eb815502ce0c1454c8f9b0d521a740b6846d09a9059e54280db0322266417182c482b32b244cc8abb013e2b042f280db026e075c0aa81590ed605bc21186a1158a1eac903839c82b30ba44cc40db820e0c44542899905c626640838311150a2aec09c8fb3000d027e23384691071022e19583bb078102260ee820705560892043c015071d00ce278885e80631b0c1d840278e2e2afc2a28aac8017002c81f401f869a0d8a004c01f04ea0a5c1588f5722b21d2465882790012023c0658879177a254a004cf57050609e4233846d004e43dc8a485d100123bf45d740279eae1f5a004cf57050609e487b804504a2452444885d10bba0d1416784bb1eee1934004895d1f5a03fc1018b48803f009c182801f01b609d413c8015010e165c2d583df0ba206048fe922b0409009e00f80db04ea09e4013849b0926191c32080d102b20bec2e58479010e3194019402784f2007c013849101a2036c00a808718ca165c0cf85ab00fa172c1ef8479026e04fa013c01f062e09e40188bbb013e073c06d8279002a021c25185971dfa15f40138b9707c60e348378347097628ca018c01f01b63d9413c8015094617440c0808911cd007e06d827504f2127c1888307093a12540d981ab0362023c2e8900b08be3d94233846d047a011c01883df011631041fb820505f60d1477e840718a2441c00f8aaa81b7) (ReplayFast.packedGroup 6 0x14c00080a9234e04641398f49100a46bc7c881f72266030c03380cd06da006c23791cb05b609ba066d1bb019903a61b8829d008e040402980a9023210c41b3836b001e3dd483d8067019b39bc4c6854702d502a614e800100a6142c081406780020842030c06700c10216189830e80c30004081808500c20a74023811904e61f4c8d78305071e263c4ed89c30c2a267a042c085093604fa042c06122b21d2402386330232000404280a91f222ed42a4899281530ed40238633053a040400081350792133406d8bbe810b0ed414e8101010a04d426680db011b025c22187a8810b127c030829d0202042c02591352266216c13a84590926495a03fc00100fd017e0008651059d011e00080610206017c13980011eae09e445a8201008e04648d787d3071e0c4c0428ea71f224aa431440858a8e05cc5d2407790f245643f240618002211202fc00119f609cc152915918d1011e727800119f609e41398839235e0e3c7ab8c688003011c000807700c2043402f807309b641bc1a390091152450c11e84bb093a02142f8842b04e60224084824c80bf020c023846900022e34193908d106a18245fd805f010a290203bc0770936011c24e800100c202143e381a9000e0b643f2827314821b6c1ef4085821a011c0008061002a4a447028083021e126c248849d08d2023405480850be24b34454889f0a72003c2f440859cee02140c740a98106043c7ab914925a212e41ca8170811b11a433191cb106a22a42e785d507c62fac8b7408585ee0afc17f80cc80ef011c000807700c20234086808524a2174c1868284810b0004030849f0352001c16c86470fc901de00082790fc61db4804810f011a021494a8ea7153a2dec03b8288811b0434023800100c2020c087876d201211a41289149008a4b4483483a5097212ec1b491cb05be02a4807805b04e247ca042c0470eda000413c87e300c202140a28083021e0004804846904f201942d58fe1180a0e544f58d7b16f604fc5bf8b7305c609cc334857716020c1418e8add03922d6a042c001153a18cc1a281dd04a208a46cd4047800209e407480470eda05fc0bb832b011a09cc0428251063a20e20bfc0e900cf146c08c4047893a011c12d800101d23814041849100ce0c2c3e3826f0749019e96882730455011e000810d008e014c033817f047e0db48208491008e014c24d82790002043c15090db21ba0f8c945845d100a06ac95e873a854303a402382d100a6040422a827507f6095c162423f81d2011c16880530a1608720bfc0e9008e0b44029800119960872074c047000209e4074817f00a64624260823f09364aa40878c5a847f03a4023817f054208fc0008053214a1174033916d094606ac242872e854303a4000804702fe014c8c4850700ce45b4426417f81d205fc12dc0010542043c0238273047e096c00a806117ee0be2150c321092210c4150417f81d2000413c801502ee318c195863304e60c141bd8b5b05d22a9c5d08ba505022b8a0bbc10f008e000413c817e81d3011c000827901d2043c00a8177011a05fe94a8bde811b0054000827906420cac139808d0fc605fc0a24177802a043c07483e5008e000407b83b5083212740bb87390e0e0b2c190827302fe222a165c001000e0bac0ee888715a24b4405d40e9821e0004023805300ce315418d808301d20054165833681d303a41399006866f00044c68273248223ba18dc04700a6019c0008279021e315418d883886570c4c63143219912276218dc37d15a20964460430ba07e0b160bf821c811b000402292d1113e198c1ca40858002043c0238279043a43dc1d2825b00b62f7a023c085008e00040418e05228608f4237808d237626a2046c093068502160878047011a3d940008e050106136c139823f251a0d0c0428877092209bc16242f983ba001a08ec1f70269046608c8279013e0c2c17c811d13650be608c82f88617046417dc0151089046613982fb04f204648ac8131065e472c1528103008a4b4400082d1068a1fc412d8b7a85f704648ac810f054a040a08cc2fb060a09e404f8273063604c4197831d19620c2c0818119235e0e3c0398b6104662b82185c279013e04c419790f7021e0004168813513ae2e84174830a863b09e4422821d023a043c36d92a913650bee13c809f04e604c4197830f108a08ac08e800100e6318c17d431b862609cc1878845023a043c32489b2861f1f4c3e3810286174a5c75342fb9fa60be6087884485e3164446442ef811203342ec42eb89ba29aa165c37d0d2109d613a8b9a8587010c0464135826a0b0c6a041359aca0b2c09a42d780860d52165c25105950b461b884d700e50b2e1118d4c858708a46b242c1801215aa096c31d02590aae69180fb06c90a9e8b481308543259423741ab8716199422d81aa82eb04dc0ba429d865e04c213fc27f19ed0a5e64f8ce1048e331a149c93710a6027a145c3db07550a0e004873284ff0f9c67c4275888610f46f0425f88ae2152129c73108860902126ca79058908f6023824e8213126c24e831705d612440428109237e08f4624827907ba1d4c102423d84f228c400683fb135e2c948768b1f15f615e433486530c1a0b742008e530e963912117d1af052508b601c903c845746bc10e42258b7e3d9a108c3811a39081e09c800683e3067c09f813700f9)) (q (ReplayFast.packedGroup 6 0x449f40d7800224f206ac00112c1034e000891e819300044a640c7800223ea061c001123503060008942817b00044b440a9800225ba051c00112ad023e00089368103000449240698002252a031c0011245014e0008904808f00044bc40318002244a012c00112e900760008976800b245c000c0050001005e0778ccb06c22bda000c081000209e403180170222039c9268fdf00d2038c0dc884f0a0a0d3c0e884b70982130c43681230c82211c40f856703ca0a6424a808f003a228c04f401d806200042c888a3152208a444140178102018c0518025003a02a406180c9018e126c32e827908de30d400b889d008e01c4029805d11d20c8410a80070182095c0ee80bd0a8e0fec09b8a48808f08642fd84d0803b0004023827306260c4400e889d042d009603180a3010200940698047966609cc0d9804718c60cea069c02500020204139830506260c440d682bf02560074163861703a2121440340258216032406180a924ea0092054c49b0146018c040827308de124415e91af12c90096063808103d20afc093802501263b82051c0010146119c04080a907ba0e3a060c001114902a61eb850c814702040008273045d023e13e81f1000d018e04081e90002018c0dc811104e6085410b88f90be203040ae85010032007424887fe80c709cc23480811efa16bc13c820b2552130c0f4846d1fc212dc6088f9d00c600c40008311060a097415d8299003a296c257821306f62d6c3f186bd03ae0c640bc8c0702a2493409b80b101fe2e0407080ec810b25cc82281ae81030004660407f89e60e8423687750bae3e2c026906d00fe09a4660407f801230547a4827a80ef20ac05180d4809f02842ed831109e602842ed819f1dde0044027804d20da0cbc2db807d094604fc09b844b0eaa1abc0eb819f026e13cc2eb85a31f163edc444819b03160a340bc8a94809f002402740678002023a01fc03f00c30f0c11b405f8ed205643d2405d80ba017c1888a4480bf017404f805f1746275c0068191026e075c1828b61204208cc57082731292149415b405d801a275c584813900c201740d8800680bb0174584406196120174101405f93ae127c1898b0905c6080a02ec2e313ad01662c88cfe800b0164002831303ed0166000811100b20014030803106260c540fe81f9015212e45348d7f0102055a02cc005000209cc18981f703f21c9c3e9924d0976004c5f7400580c200041398005009644d486081f705620c4402c8d3d150e01748d7887900ee0e3c4a9405d800222d4003803101ee017472f82eb0e0e1ce42c8842080bb00049414059800a042c79c84bb096e07dc18283110562430489a804b226609cc0f380590922030c40a805f00ce411402e846d00fd0176002810b03ce44cc0259135218207dc79c84bb00b212440618273096e0c1418888150562017c0339045003634f402e8e6f00ff25745a9405d800213a41fe805c80cf0c4469e8305000209cc1378025035e1d7c530838f00e601761bd82dd12ba2cea02cc005009607dc1888d3d1e7212ec25b82b1218244cc1399227233a43c40be80592376057432f848f09450166878885b01a6274c737846700e60c82002c06100023d5c3a4915904e632c403f82b106220c149268fdf010a0164167827900ba001403381f10c9a374c120846d0fc5019e111860e800b000408880e301ca035c7a4827304f205c424884c115ee0e3c0398067000a0dea02cc059000d021643c88f90bf221c202cc001010a221c63988b500b10216000803104f203dc04f9295175a31cc45a8e5f045a1644735405993da044c6308cff00b23a1203fc0011eae044407180e51e9209cc018827903f21f4c25b84b902e22bdc1d7838f00e635ec3f18c0f027e0b8c0c240619fc60ac415c806104f213c432492110ace14c47a592a921c215ac866825901b600043a98779249a3f7c18182730cae1f740fd88f900e6217c06b8013059e0dec248825f000a019c03f89731729001604f8107151629cc0eb8b5f02a6001203fc27900ce25cc00683fb05022d72030c27904ed017602e832f0002493413981111e920394030808518be29e44c6831106264564182807f00e60e3c1bd82dd15150216000924d065e01747a4811101ca0184018915906fa000408880e301ca3d24197803100ce036c1c7807f010a03a41b084b30a7219340b78d7e81d300047a4811101ca0cbc066caf7071d021622d847c80ff2c1c304406780023d24139827905b20c44189830506f60b745698b41168a185459a40618002033c16a82cf237617e41b784e9071e0ac4631405d80023f7c926827311f2213c46e87d2808f46bc02940318002211413980850e92000402e8061008e09e42b5807f05d2040c03b803080bb0184023800100ba05a43a4814080bb000408c85190206314c6748749000232e4030804700ce0b8c02e80011a3a0a7408084dd076a046407b91591a3e3e9412a854719e208b4158811c80bb126c03383b503ce0a74080800104f2150406d84f125522fc42b385310c963fb40b281fb1e723f8c007813505620dac0668c091a1a32e468f805d19e103360308047000205a40a040a980020c4c39381f71fc607e40088f4907c6125c956406780ce0ed43128061053a040402380010e924564120873102d2053c092406781d20a74023810106e2) (ReplayFast.packedGroup 6 0xb467a828b10fe33fc68084e1007216ec0f9805919f21afc1e7878706ba02840cf84ab0b7e2f0a01fc03f005a33d4026c3dd009900fe64f803f00af00b47ab8cf4807f001c6808039005a33d41458cff198e07ac2dd8cf9079e0d2467e8441033d00e60168cf5051633fc1dc862725ce33e2016c02d19fe192401c800905820f8424e8c9f00ae00b467f864905821244115803f1a020cbc22188b71f12001a02bc00d0a36072201cc039198e077c67d802d19fe192401f8d0109ce0024197831f06e20b0423383b507aa0f84248822b22fe33e464f84330e0a1c1c04c8cfd116e3bdc39c859b001a15cc02b83e51df6428c1cb841901fe338423980fd01f204b40a8814280af00b467f8009065e00fc2338649058212441158433116e00342368cfb0a3205da01cccfb005a33fc324803f1a02139c18f84f1047a0fd46708cf903c614ac04d83b701960f842488c9f007203dc1b8846715fe433411582370e0a001c2198ef719fa0e6408b83e504fe19b402b836e81ef00b467f803f1a02032c24e83e1193e0cbc86688b5000e110c0e440cb805a33fc030c649058100fe01f80610572331c14d802d19fe13b464f80cb07ea33e41df80f7165218b4641829681ef0cbc45a40cb805a191467f4061805a33fc276811b1706192411d403f805a33fc01ec3e1025100b601e8749065e00b40d6803d865e00fc01e91591a0100f601f800719ea30040658c9f00c208c401e8cef05622e9c0fc40cb81960ed408740cb819600fc025800719ea03dc6808f090e0a1ba408881fb03ee12dc1588035055e33ba07bd133007f150401f832d05fa150401f80cb10fd00fe01f802d805a330201fc007198e33d401f80f71a0100fe0658cf5024a33ec8998541198e00fc10d832c807f086c733803e81ef0dfc88340cb99ae33d4065927d226a001c89984431a01032e66b84ff0196078467a84e319f622d41e18591043e0bc41998cc70e1644d40fb878d000e31dc899809f0536340411985430331018664f8cf500723384125852700c233ea016c02d0b2233ea016c54113f6327c07b887f19ea03dc663802d05fa3382016c03909c600b4417824903220a6c09d828681ef33d401c84e318a6338412585271e2e0c043c18ef50472095c8d78104819f033c18883050306002407b81a7026503de11781832376002c21840cf830646ec07b81d3019e11ba07bc183001230bc07b84b70982130c2fc817d18ba04f418385870a0604ca07bc183185e46ec237800901ee060c2f880cf111e04f48d385890c1204cc18391028307093c0c1825908de0c1c18a800901ee09a496687e5042e12547a9424f801203dc0c18fe1049d0966117831103063f84004824f801604ce068818b026a05740998130830717ec0b0822f04ce09a41d381d50862060c77d40698826170c03441bb8cce17940dd87b10b1e4ae205ac0d1016a04d2110c2210d21093624d8340848f13dc03e40278012009a038c009056500ce0048032802f01c400b41c78cc6071a11dc009047508fe0048b64847b0024409423780124aa2119c4e708c500f6270803c805b092c01641b986e212ba037c06f235d02e605c81b88053331401440d78a7e035a0ddc667037508be00480f6844308d4221805e83cb35d471582471ce5051e182814683bb020c137824e81b70c1406d41d19fc2469c22d88171e1d066e073818580120b041ea81e481cf08bc00480e70316192424e826d18ce00060008185033606dc10685c501ab035400e840b17ad035620a840901a906de5a884150255061600081a900ba05ac10685c50309039e324800925522fc407381b5010e054e3af8af681cf00243248bf121d2054c0a4822101cd054e004827681cf1924004856b093a0024117864908da1f542338bf10ad60a2c0a4818902a6124421981b701ce04ac0d280e8836f06dc1b28c0c836f0774059840d145d062e0c581d1036e0172043c28b010d00ae134802a845f00547f18844845b191406c422b80122fc20e2c1c500fa2acc05980a28447002495583d50a1a021a06cc00901b1061e0c38aa684433f8c04442178b4a308210ac14902560692109c27502010846788814e841742b46bd420393b6080603d80c8813b0274133820483ff38041258d3880ff191c03f41e9864637820f3c49f01a106de0db818b080a03020f2cefb01ed023e208840f011d00060008b0283bb000414940278002009a0e8c001080506de00081b6834700040d1401f8002007a0e4c0010b310536000814c838b00041de41b980020f120b1c00102c5022e000808a835f00048914091800202420d5c00105c1069e00081fe8007000c14841a1800217720cdc001038906560008478831f000420d418b8002065208dc0030235061e0008a46830b000461b417f800608820bec00318f105de00086c082e7000441e416f800221ca0b5c0010c310596000863682bb00040d0415b8002056a0acc0010f89054e0008c92829f000487e414580062faa0a0c001126504e6000889082570004401412580021e42091c0011401047600181868233000486a411380024b12088c001034d043e0009194821b00045c4410b80023e4a084c0011ed1034600080d081ef000413d40ef800223fa076c001120503a6000893481cf000449d40e580022482071c00112510386000892681b7))) (q (q (ReplayFast.packedGroup 6 0x479c113808f00ba119c08280270bca125404d860d08461ec4315803907861d3c222403f8012089c01f808b011a020c00482270b7e00b403e80f8811b127401680090bb605f476e408b807e00b4004808b004e00b400485db011a479c76e854703110236098832f005a00242ed89b5029225c452c408b801205ca041c5190019009e0a4802680ff0104014407d8a32002411340398eae1d8c0de40278306069407c4009805a11a4004806d08da187c013874900fe198c2f5860700721504160819b007e0f841ea8491093a0c140a383f9086601cc04b8d2306ca01740a0866901ae03ec5ee80c68073002403f86070bd61d24013846d0c3e11a401c8491086625cc0368c328073002403f86070bd61d24013846d0c3e11a4016810f00fa04fc041812900720c440ae81f11a65020e004807f0c0e1d24013846d0c3e11a40368073048222d41298731051e05a4683403980720254580407d841601f203fca43001311b4013822f00ce11a4005800902d62112004c469001601fc0338001005a124424e88451982007c04b80091fc223c4116807300ba05540a08669180e04dc06392a313a901fe03381b10c3631f440787e510763302000c469065e0a2c4588067000206c41d98131045e002c13188a30011000623488b1051608bc0058001045e095c03386071f7e13cc008825d1112228c0918009199a1fe43d04001865e04c4234822f001622c4145802d02d6002424e8001060a02740df401f86a609ac00f402f8eba089a016c49b005a01b43248313093e022c053808d01063e2c026807f005e02ac0a484130b2204ac60340ab8292060c04f820d046a02ec09685c30285020e04680ab0626127c0a480a7011600b4324864709260344034c0830f52119c02e806902790236323829d0626127c0a480a7005a1924068808d020102ae053802d00da0c4c24f8371066202ac080824d068600bc25d80130372124c21c40ab8292058c0c58240814f079c045802d093e029c0ca8134814f0034189849f082603a405e80ef05ce068a045c02701160c4c24f81490c92191c2498469005a0344041408b8626127c0a48649092611a4236806d067a00bc30081b900ba06a40f440839af601f410592570992029a03ec36505ca04041e380aa80f3146404f402d805a11b4189849f017100b6189849f029201f408980c9092601b4324802d08d201e4120802f02c60a9a03cc05d0a322df2016c19f00fa00b41208b0116f22ddc0e1830916b100b619e802f0c023b1c0cf805d005a2de45bb842303d101b6020806680cb104c20280d2808b0354059802480830104022808b0f8d010611780650082068409c8f2f01d60842032c065002a0e3403c82d7071608bc81f846d01060f8c10e849b065205c410290dd017e0392032c065058644ec11782670b560e2c81f846d00f2020c1c680150a720f8c09c83250f6a199403682c9093612440b881d521ba09bc08a808902e5028e43b82a90469022e03c84910272077203cc08b071602b423680a300f203041138519018901e60cf813f06220b5c03c40a3827e0ba411780a3019640fc44240c1827e067c0b38206815b005496f838d252a0d1411482510e35022e96f80ad026a0b5c18a864706261f1c400808a817334c40ab40ad85ae0e2c117903f0272020c00a92df026a0e34080846d08ce02b40ca80b91af6064417240b9838a04fc03e817705d202e475340ad820212541888435075a3d6c6bd8275033d021e0568888807f1504324860505160b0409a83d5093a124400d819b060a00fc0a3845b00660bea01fc07300ba00e406b866920c21ee43c985930ae215dc1fc80c1147a00fc54f401b8c9208dc1608491030a039c043801995ee054c00c801b04dd061632481848123053c61d8090832311ec8568b1b099245420bcc09f0102103455b40e5813e03942068ab482db26242a380fc82ab00e42a3805c8193126c123403993b600e406483050321032601c82e9174a11a45cc81551552066452480c9026e2e52064cb63033229240bc80c903b602cc0cb86a90d3a080c0b6419980720c440c8c2e3161900e61008038831f119c111413b8b223342016c07d033e04ec5804009801200b2047c009011d00060048000831700240db405d80120172006c0090019007e004801e813f002404f40b9801202e20c1c009104105f600485b082ef00244b141738012148a0b7c009031d05ae004818a82cb00245c94151801220e20a6c00902ed050e0048172828300240b7413d80120592099c00917bd04b60048140825300243f1410d80120432076c00901d9049600489c88237002450440a9801202a2018c009006104160048b2681ff00244ff40fd80122612012c00900490076004801c81f3002459840f78012281206ac00914dd032e0048bc2818b002458940a18012282a04dc0091655026616691b8812f00240b5800901a901663d48097055a4a5202bc017071d014695e835a809f0314768403f98de2e1201cc067005100de032826101060d3a016c09f029a2a7c20680c2805333ec0168cf5005200e4323803719f20f3c0274037805a33d401484f304ba33bc01b80072112327c1458cff007e331c15185ba807f00b467a9153005100de30d8029805a33d4026803f005a33d40288057006e0a6c87d8028806f015c6638c9f006e) (ReplayFast.packedGroup 6 0x151c92480da800308bc02080b3004601ec0138029060a004c0008f5700221d2415882b919423db464e825519590006020807b016600240008ffb02ea0532002c007000601040168029002a003c4c4807b00090056029807b0061001e004802d0006010453880070082003c06a400785d205b4003400f8a8e001a001c00b06220c1c001883f03820084013849f001e14ec0d882ee801f0c1c1888003107e090c0a58021004e00040448f5b08d6181c44781ca80070c44183822f0016004c020800303fa07e439384b7001e0332001c00b008206cc00188a28027000495b40118096002c00a800b08ce004424e8012802b0134036838e8027000408c8d0902b230ec3f7401180020242005c00b0a3a0042005c009000201b4081822f0002043481f8efb0016321c22d8086802301b40168155000f000c0008cdd2505000e00d8003000e146402e4007845e006c0088f57000e01ca008c001002a3302003c02d047a00cc22d806a8007000c016819b000200241888015008a354c6394003801200b40cd83110036000400a8d5318e6146c0c34001800216dc0168013046e08ac0088003045e099c77d80e70622001c10c8035001e480c51940078026000c01682c1045e3bec0738311060a00042db801504ce09a417e8237045600440038017024200ac16681d5092207b2015c02d0cca12444354017841e00ac0e38ff710221994277886b00aa0472009c2fd0022001c45180010b6e00440038037001201048a1911b008608840b24001802200b400380010026005c43b802f007608a46a2804102a900ee00380110002004c00b88a2805f001c00880010026005c117800306e200bc8a18719167d00be00380110002004c01e8017845a00040098011000e2f8c1148d46802700440168007005e002464180270bb60822000c011000e000400982fd0c36017a009c02d0002004c0cd8003045e005400483111df60aec665828306e605ba009c02d05fa005c008800700be0aec17640018022001c009802f0002017c2d482b5036a08bc13482671fee307a000c001005a005e141818e80030004009802f002200b400380d910ee019c453400180260004008802d000e000c106802f00be2f8c0f282c1033613741da829b009200ec3828ef70452382c71a852b0736430c23883e5025e005c71f80dd022e06ac19a4049802200bc003802d00be0b04248812f02290006008802d000e0004141805f005f0bd40e64001802200b4279800122c5004e008802b005a004c14d864f0026004400382fd005e08d414f8876802700440158027005a08bc004826900a208bc13492bd19060044003801310ee08fc03a40138622002400981c505d200fa009c22f04d2001c001807107c50046016822f04ce01241608fe31eea00cc11b800f0022004c10c82cd01260752024c0091eae01b400380031af60f8c0788057026500f61b880671ae500be05181ff00ed001e0878049009a001c01e8003015e191c18b8181029e002414c821911d211bc40c88f4800f001c11782fd035a012413482670056071c332812707963fdc431811080570afc0448026800f01b479c84b7045e44cc0258f570222099c13481d5006a01bc0b087e52161000e027822f04ce09a47ab806d000600243a483d7005607e40fd800f062245641588305053203d410c8f0f09d200bc0039277010500be61980828057000c24e804f09ea12dc7ab822f04d2099c3a4802f0e4e0c1401582b100da12ec00480030922064c63f8f0f09d20184041c00d0a32042c0d78245193d00be02784f509761d24004822f04ce3d5c036801303ea1aac017806198660212017c027001a2ffc28c802f000d013e00183d500060f5c3f6806d1145000e027822f04ce09a4001872703f612dc25c8313060a45840ea8035059a057a015d0450912121c0ea82cd0069000e027806d045e09a40418011001e099c7ab80610fda00b401582b103ea022c04680a5019e3c3c001817f1f0902361178011001e099c76882190982130c0a283ae8117004c008826f1836075428480988057004c008822f0fda07e4015831709720b4a041c04f062207e439384b9002217d2027c10f00da01843f688a2807f00fc09f4049809e0c1c024404f809e0c140fb404f860a0c24027819b060e060404185b7004e056c02680b119820bf4117802b04d201dc42e92bd01160a542858ed103a2332a045c15515522a8c061805d0696041a027c30701a2013c11783d71df5013e1838181060a053c0ad804d198208bc015804f071d020e1838305004e08bc0ad80890056330203ec5db0311014e04f8039001a00b4050805301fa01f407b860d02f64aec00486ad02361eec3f0407d807e124409f4053807e127409f403f807200fc04f80b7076a00b416080a10a96002408d866700a603f406881d9146a4a8c09280f7001a477c2df87b90932362c36b8183056a099458a4053807e002408d809f005a02842a58039016e125407b860d023e16fc31587b70f761d6c380872d00a603fc03e846700b901f620883cc80a71794179403f8072104c01f851900a601f43348549007202dc1888027256a1b5c3dc91e1023d01f6004802d1419014e28c8009133500fe1da80b4807303b4004851900a5009e01f8009005a01f40068039018a12740134039801200b403e80f9001a)) (q (ReplayFast.packedGroup 4 0x10404f802d0922001400f807913362ae4476807b081a346a001c00b0002000c81f80f30b123bec2488387076a027c236846700820dc40168007093a0f5407a807d0536001400688450e922cb4109400d801a07bc59482291a31001604f80e3000a00e2006c00d0e922cb4155400d831a03ec09d400b801603cc81f85891df600340ea8387005a000423680070582000c1b8800f00fa128c18284810cf60ea433282cd190d003e0d884950622009c1fb817700d20162006c02d039e120c47284a2801700b4000846708da0b0404f8003008205dc005838f065e0194098400b870e35ec02d898109662162002c06301c200140404003809a11b4020802d0006176c44e831101a20f5c248838f1df60062001c04d08da119c0208001035a06cc003809f016200b4068815b020e0f5c248843500063bec691821302f205ec0ce86a50d5a1d8c3dd800b203608947bd400b81be038a003c4fd013d0006000800a800b16fc0dd400383b2075c01c4001800a119c0008003000e146433381d7001a04dc2df82e900fe42d403d80a8800f000c000802d000e0074174807b00fd001e28c80008007000428c805280030024016822f0006000401c8053141a00fc08481d918de18c45038b2f13e10006004802d0006075c00080bd004a011c10a81370cd2) (ReplayFast.packedGroup 0 0x800300120542001c22f0002027c23684fd0006002c000846d08ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28732 : (runProg 6 (evenMask 217) (s28732,get4 s28732 0) p28732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h20 h52 h76 h84 h86 h88 h94 h96 h104 h106 h110 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u96 (R u79 Z794 79) 96) 112)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u108 := (R (R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112) u128 128)
  have u44 := (R u108 Z2242 108)
  have good : Claims4 f s28732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4096 u76 76) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R Z5045 u76 76),Z917,Z917⟩,⟨(R Z2029 u111 111),(R Z5981 u92 92),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u52 Z3082 52),Z7189,(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨(R u20 Z161 20),Z4432,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1248,(R Z5334 u86 86),Z1248,Z1248⟩,⟨(R u110 Z2329 110),Z6623,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3378,(R Z7570 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z375,(R Z4745 u76 76),Z375,Z375⟩,⟨Z1492,Z5542,Z1492,Z1492⟩,⟨(R u49 Z2610 49),(R Z6828 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩,⟨⟨(R u79 Z646 79),(R (R Z4914 u76 76) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u52 Z1834 52),(R Z5761 u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u127 Z2840 127),Z7015,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4164 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z978 20),(R Z5085 u86 86),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2056 u48 48),(R Z6075 u104 104),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u127 Z3166 127),(R Z7237 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4560,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,(R (R Z5375 u86 86) u106 106),Z1292,Z1292⟩,⟨(R u110 Z2394 110),Z6721,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3437,(R Z7658 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4792 u86 86) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5569 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6872,Z2700,Z2700⟩,Z3663⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z4957 u76 76),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨Z1900,Z5786,Z1900,Z1900⟩,⟨(R u49 Z2932 49),Z7058,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4296 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u86 86),Z5151,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2146,(R Z6207 u104 104),Z2146,Z2146⟩,⟨(R u110 (R u94 Z3213 94) 110),Z7292,(R u110 (R u94 Z3213 94) 110),(R u110 (R u94 Z3213 94) 110)⟩⟩,⟨⟨Z275,Z4620,Z275,Z275⟩,⟨Z1341,(R Z5405 u86 86),Z1341,Z1341⟩,⟨(R u113 Z2530 113),Z6748,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,Z7758,Z3493,Z3493⟩⟩,⟨⟨Z484,Z4859,Z484,Z484⟩,⟨(R Z1759 u106 106),Z5614,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2753,(R Z6910 u104 104),Z2753,Z2753⟩,Z3696⟩,⟨⟨(R u15 Z733 15),(R Z4990 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1934,Z5809,Z1934,Z1934⟩,⟨Z2978,(R Z7110 u92 92),Z2978,Z2978⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4346,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),(R Z5176 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2229,(R Z6485 u92 92),Z2229,Z2229⟩,⟨(R u127 Z3254 127),(R Z7411 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4688,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1404,Z5470,Z1404,Z1404⟩,⟨(R u49 Z2546 49),(R Z6781 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3539⟩,⟨⟨(R u79 Z557 79),Z4882,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1799,Z5669,Z1799,Z1799⟩,⟨Z2793,(R Z6973 u92 92),Z2793,Z2793⟩,Z3724⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5023 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u110 Z1970 110),(R Z5844 u106 106),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R Z3017 u106 106),(R Z7152 u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4112 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z926 20),(R Z5054 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2036,(R Z6001 u104 104),Z2036,Z2036⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z7195 u104 104),(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4444 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1264,(R Z5339 u86 86),Z1264,Z1264⟩,⟨Z2339,(R Z6649 u104 104),Z2339,Z2339⟩,⟨Z3394,(R Z7590 u104 104),Z3394,Z3394⟩⟩,⟨⟨(R Z379 u24 24),Z4754,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5548,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2635 113),Z6846,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3635⟩,⟨⟨(R u79 Z658 79),(R Z4920 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1848,Z5766,Z1848,Z1848⟩,⟨(R u127 Z2852 127),Z7026,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4184,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 (R u20 Z985 20) 52),(R Z5095 u106 106),(R u52 (R u20 Z985 20) 52),(R u52 (R u20 Z985 20) 52)⟩,⟨Z2105,Z6103,Z2105,Z2105⟩,⟨Z3188,Z7255,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z237 65),Z4572,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1302,(R Z5381 u86 86),Z1302,Z1302⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6725,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3454,(R (R Z7672 u92 92) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z447 65),(R Z4798 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5575,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2713 49),Z6886,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3670⟩,⟨⟨(R u110 Z706 110),(R Z4966 u76 76),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1912,Z5793,Z1912,Z1912⟩,⟨(R u113 Z2947 113),(R Z7070 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4308 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1083,Z5156,Z1083,Z1083⟩,⟨(R (R Z2159 u44 44) u46 46),Z6255,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u110 (R u94 Z3223 94) 110),(R Z7333 u92 92),(R u110 (R u94 Z3223 94) 110),(R u110 (R u94 Z3223 94) 110)⟩⟩,⟨⟨Z288,Z4640,Z288,Z288⟩,⟨Z1382,(R Z5415 u86 86),Z1382,Z1382⟩,⟨(R u113 Z2534 113),Z6754,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3510,(R Z7780 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4865,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1763 u106 106),(R Z5618 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2769,(R Z6920 u92 92),Z2769,Z2769⟩,Z3703⟩,⟨⟨(R u15 Z738 15),(R Z4999 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1943,(R Z5817 u106 106),Z1943,Z1943⟩,⟨Z2989,(R Z7117 u92 92),Z2989,Z2989⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4364,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),Z5182,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6539,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u63 Z3266 63),(R (R Z7427 u92 92) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4702,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u20 Z1414 20),(R Z5481 u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2550 49),(R Z6786 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3553⟩,⟨⟨Z579,(R Z4887 u106 106),Z579,Z579⟩,⟨Z1813,Z5685,Z1813,Z1813⟩,⟨(R Z2802 u86 86),(R Z6981 u92 92),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3738⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5028 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1980,(R Z5852 u106 106),Z1980,Z1980⟩,⟨(R u63 Z3037 63),Z7162,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4060 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4128 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R Z5074 u86 86),Z961,Z961⟩,⟨Z2043,Z6027,Z2043,Z2043⟩,⟨(R u63 Z3139 63),Z7225,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4480,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1274,(R Z5350 u86 86),Z1274,Z1274⟩,⟨(R u112 (R u110 Z2376 110) 112),Z6671,(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨Z3412,Z7632,Z3412,Z3412⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4762,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R Z5552 u106 106),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u52 (R u20 Z2656 20) 52),Z6854,(R u52 (R u20 Z2656 20) 52),(R u52 (R u20 Z2656 20) 52)⟩,Z3642⟩,⟨⟨Z671,(R (R Z4943 u76 76) u86 86),Z671,Z671⟩,⟨Z1871,(R Z5771 u106 106),Z1871,Z1871⟩,⟨(R u52 Z2871 52),Z7040,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4260 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5108 u106 106),Z1023,Z1023⟩,⟨Z2125,(R Z6143 u104 104),Z2125,Z2125⟩,⟨(R (R Z3201 u30 30) u46 46),Z7264,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨Z247,Z4592,Z247,Z247⟩,⟨(R u94 Z1319 94),(R Z5387 u86 86),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u49 Z2518 49),Z6732,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3460,Z7740,Z3460,Z3460⟩⟩,⟨⟨Z460,Z4817,Z460,Z460⟩,⟨Z1723,Z5585,Z1723,Z1723⟩,⟨(R u113 Z2732 113),Z6895,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3682⟩,⟨⟨(R u110 (R u94 Z716 94) 110),(R Z4976 u76 76),(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨Z1922,(R Z5797 u106 106),Z1922,Z1922⟩,⟨(R u113 Z2956 113),Z7097,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4316,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5160,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2212 u44 44),Z6311,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3235 63),(R Z7341 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4656 u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5429,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2538 113),Z6762,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3527,(R Z7801 u104 104),Z3527,Z3527⟩⟩,⟨⟨Z512,(R Z4869 u106 106),Z512,Z512⟩,⟨Z1786,Z5624,Z1786,Z1786⟩,⟨Z2777,(R Z6934 u92 92),Z2777,Z2777⟩,Z3708⟩,⟨⟨(R u79 Z748 79),(R (R Z5014 u76 76) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1956,Z5827,Z1956,Z1956⟩,⟨Z2998,Z7131,Z2998,Z2998⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4372,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1181 u95 95),Z5192,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2295,Z6567,Z2295,Z2295⟩,⟨Z3320,Z7451,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z344 79),Z4728,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1470 u30 30),(R Z5492 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2574 113),(R Z6811 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3577⟩,⟨⟨(R Z589 u44 44),Z4895,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1818,Z5707,Z1818,Z1818⟩,⟨Z2806,Z6995,Z2806,Z2806⟩,Z3763⟩,⟨⟨(R u20 Z875 20),(R Z5034 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2015,Z5861,Z2015,Z2015⟩,⟨(R u127 Z3051 127),(R Z7176 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4152,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R Z5080 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2052 u48 48),Z6043,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 Z3154 127),(R Z7230 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4506,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,(R Z5360 u86 86),Z1287,Z1287⟩,⟨(R u110 Z2383 110),Z6715,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3432,(R Z7646 u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u1 Z420 1),(R Z4785 u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5559 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 (R u20 Z2665 20) 52),Z6862,(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩,Z3649⟩,⟨⟨(R Z693 u46 46),(R (R Z4949 u76 76) u86 86),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1894,Z5778,Z1894,Z1894⟩,⟨Z2912,Z7047,Z2912,Z2912⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4280 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,Z5136,Z1046,Z1046⟩,⟨(R Z2134 u106 106),(R Z6185 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u110 Z3209 110),(R Z7276 u104 104),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z267,Z4609,Z267,Z267⟩,⟨(R u94 Z1332 94),(R Z5395 u86 86),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u113 Z2526 113),(R Z6741 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,Z7747,Z3465,Z3465⟩⟩,⟨⟨Z475,Z4824,Z475,Z475⟩,⟨Z1736,Z5608,Z1736,Z1736⟩,⟨(R u113 Z2743 113),Z6904,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3690⟩,⟨⟨(R u15 Z728 15),(R Z4982 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1927,Z5802,Z1927,Z1927⟩,⟨Z2966,Z7105,Z2966,Z2966⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4336,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1150 u24 24),Z5166,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2219 108),(R Z6423 u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3241 63),Z7360,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4668 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u20 Z1396 20),(R Z5447 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u52 (R u49 Z2542 49) 52),(R Z6772 u104 104),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3533,(R Z7821 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u79 Z550 79),Z4875,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1791,Z5663,Z1791,Z1791⟩,⟨Z2782,Z6945,Z2782,Z2782⟩,Z3718⟩,⟨⟨(R u15 Z760 15),(R Z5019 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1960,(R Z5838 u106 106),Z1960,Z1960⟩,⟨Z3013,Z7144,Z3013,Z3013⟩,Z4020⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4404,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5327 u86 86),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2319 u46 46),Z6595,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3327,Z7478,Z3327,Z3327⟩⟩,⟨⟨Z357,(R Z4737 u76 76),Z357,Z357⟩,⟨(R u94 Z1480 94),Z5512,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2593 u116 116),(R Z6821 u92 92),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3591⟩,⟨⟨(R u15 Z621 15),Z4903,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1825,Z5756,Z1825,Z1825⟩,⟨(R u63 Z2815 63),Z7008,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3773⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R (R Z5040 u76 76) u106 106),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5872,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z3062 127),(R Z7181 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4084 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4098 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z922 20),(R Z5046 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2031,Z5991,Z2031,Z2031⟩,⟨(R u52 Z3086 52),(R Z7190 u92 92),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨Z174,Z4436,Z174,Z174⟩,⟨Z1256,(R Z5335 u86 86),Z1256,Z1256⟩,⟨(R u110 Z2330 110),Z6627,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3380,(R (R Z7571 u92 92) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z376 u24 24),(R Z4748 u76 76),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1499 u95 95),Z5543,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2632 113),Z6839,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3620⟩,⟨⟨(R u79 Z648 79),(R Z4915 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u52 Z1837 52),Z5762,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u127 Z2841 127),(R Z7016 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4168,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 (R u20 Z979 20) 52),(R Z5086 u86 86),(R u52 (R u20 Z979 20) 52),(R u52 (R u20 Z979 20) 52)⟩,⟨Z2084,Z6079,Z2084,Z2084⟩,⟨Z3175,Z7248,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z227 65),(R Z4564 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1296,(R Z5377 u86 86),Z1296,Z1296⟩,⟨(R u110 (R Z2399 u106 106) 110),Z6722,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨Z3439,(R (R Z7660 u92 92) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z440 65),(R Z4793 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5570 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),Z6873,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3665⟩,⟨⟨(R u94 Z703 94),(R (R Z4959 u76 76) u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1901,Z5787,Z1901,Z1901⟩,⟨(R u113 Z2940 113),Z7062,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4302 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u86 86),Z5152,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2156,Z6211,Z2156,Z2156⟩,⟨(R u110 Z3220 110),(R Z7295 u92 92),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z277,(R Z4624 u106 106),Z277,Z277⟩,⟨Z1343,(R Z5406 u86 86),Z1343,Z1343⟩,⟨(R u113 Z2531 113),Z6749,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,Z7768,Z3495,Z3495⟩⟩,⟨⟨Z485,Z4860,Z485,Z485⟩,⟨(R Z1760 u106 106),Z5615,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2762,Z6911,Z2762,Z2762⟩,Z3697⟩,⟨⟨(R u15 Z734 15),(R Z4992 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1936,Z5814,Z1936,Z1936⟩,⟨Z2981,(R (R Z7111 u92 92) u104 104),Z2981,Z2981⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4350,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),Z5178,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2235,(R Z6487 u92 92),Z2235,Z2235⟩,⟨(R u127 Z3257 127),Z7422,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4692,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u20 Z1408 20),Z5471,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2547 49),Z6783,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3540⟩,⟨⟨(R Z562 u76 76),(R Z4883 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1808,Z5671,Z1808,Z1808⟩,⟨Z2796,(R Z6974 u92 92),Z2796,Z2796⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5024 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1973 u104 104),(R Z5845 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3018,(R Z7156 u104 104),Z3018,Z3018⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4114 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z937,(R Z5055 u76 76),Z937,Z937⟩,⟨Z2037,(R Z6003 u104 104),Z2037,Z2037⟩,⟨Z3124,Z7201,Z3124,Z3124⟩⟩,⟨⟨(R Z190 u84 84),Z4452,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1265,(R Z5342 u86 86),Z1265,Z1265⟩,⟨Z2340,(R Z6651 u104 104),Z2340,Z2340⟩,⟨Z3395,Z7596,Z3395,Z3395⟩⟩,⟨⟨(R u88 Z382 88),Z4758,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1532 94),Z5549,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2636 113),Z6847,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩,⟨⟨(R u79 Z659 79),(R (R Z4938 u76 76) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u108 Z1853 108),Z5767,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2855,Z7036,Z2855,Z2855⟩,Z3817⟩⟩,⟨⟨⟨Z35,Z4188,Z35,Z35⟩,⟨(R u52 (R u20 Z986 20) 52),Z5100,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2107,Z6131,Z2107,Z2107⟩,⟨(R Z3198 u46 46),Z7256,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u65 Z238 65),Z4580,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1303,(R Z5382 u86 86),Z1303,Z1303⟩,⟨(R u49 Z2510 49),Z6729,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3455,(R Z7677 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z449 65),Z4803,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5578,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6889 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3672⟩,⟨⟨(R u110 (R u94 Z707 94) 110),(R Z4969 u76 76),(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨Z1918,Z5794,Z1918,Z1918⟩,⟨(R u113 Z2952 113),Z7080,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4310 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1086,Z5157,Z1086,Z1086⟩,⟨(R (R Z2162 u44 44) u46 46),Z6287,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u63 Z3232 63),(R Z7334 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4644,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1383,(R Z5416 u86 86),Z1383,Z1383⟩,⟨(R u113 Z2535 113),Z6755,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3512,(R Z7781 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4866,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1765,Z5619,Z1765,Z1765⟩,⟨Z2773,Z6922,Z2773,Z2773⟩,Z3704⟩,⟨⟨(R u15 Z739 15),(R Z5000 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1948 u46 46),(R Z5820 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2990,Z7128,Z2990,Z2990⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4366,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1165 88),Z5184,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 Z2276 108),(R Z6543 u104 104),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u63 Z3269 63),(R Z7432 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4704,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R Z5488 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2551 49),Z6787,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3560⟩,⟨⟨Z586,(R Z4888 u106 106),Z586,Z586⟩,⟨Z1814,(R Z5690 u106 106),Z1814,Z1814⟩,⟨(R Z2803 u86 86),Z6992,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5029 u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1989,Z5854,Z1989,Z1989⟩,⟨(R u127 Z3045 127),Z7172,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z5075 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2046,Z6031,Z2046,Z2046⟩,⟨(R u63 Z3140 63),Z7226,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z194,Z4484,Z194,Z194⟩,⟨Z1282,(R Z5353 u86 86),Z1282,Z1282⟩,⟨(R u112 (R u110 Z2377 110) 112),Z6711,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨Z3417,(R Z7643 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z406,Z4765,Z406,Z406⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5556,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u52 (R u20 Z2657 20) 52),Z6855,(R u52 (R u20 Z2657 20) 52),(R u52 (R u20 Z2657 20) 52)⟩,Z3644⟩,⟨⟨Z676,(R (R (R Z4945 u76 76) u86 86) u106 106),Z676,Z676⟩,⟨Z1873,(R Z5772 u106 106),Z1873,Z1873⟩,⟨(R Z2883 u24 24),(R Z7041 u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4262 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,Z5112,Z1025,Z1025⟩,⟨(R Z2130 u106 106),Z6147,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3202 u30 30) u46 46),Z7270,(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨Z261,(R Z4596 u106 106),Z261,Z261⟩,⟨(R u94 Z1320 94),(R Z5388 u86 86),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u49 Z2519 49),Z6733,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3462,(R Z7741 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z465,Z4818,Z465,Z465⟩,⟨Z1733,Z5586,Z1733,Z1733⟩,⟨(R u113 Z2733 113),Z6899,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3683⟩,⟨⟨(R u110 (R u94 Z717 94) 110),(R Z4977 u76 76),(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨Z1923,(R Z5799 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2958 113),Z7098,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4318,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5162,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2214 u44 44),Z6343,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3237 63),(R Z7342 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4661 u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5433,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2539 113),Z6763,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3528,(R Z7802 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z518 15),Z4871,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1787,(R Z5636 u106 106),Z1787,Z1787⟩,⟨Z2778,Z6936,Z2778,Z2778⟩,Z3710⟩,⟨⟨(R u79 Z751 79),(R Z5015 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1957,Z5830,Z1957,Z1957⟩,⟨Z3004,Z7135,Z3004,Z3004⟩,Z3996⟩⟩,⟨⟨⟨Z141,Z4384,Z141,Z141⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5317 u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2313,Z6571,Z2313,Z2313⟩,⟨Z3324,Z7452,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z346 79),Z4732,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1471 u30 30),(R Z5493 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2575 113),Z6817,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3578⟩,⟨⟨(R Z590 u44 44),Z4896,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1819,Z5753,Z1819,Z1819⟩,⟨(R u63 Z2808 63),Z6999,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3765⟩,⟨⟨Z889,(R (R Z5036 u76 76) u106 106),Z889,Z889⟩,⟨Z2016,Z5862,Z2016,Z2016⟩,⟨(R u127 Z3056 127),Z7178,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4154,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R Z5081 u86 86) u106 106),Z969,Z969⟩,⟨Z2053,Z6063,Z2053,Z2053⟩,⟨(R u127 Z3162 127),(R (R Z7231 u92 92) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4508,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1288,(R Z5361 u86 86),Z1288,Z1288⟩,⟨(R u112 (R u110 Z2388 110) 112),Z6716,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨Z3433,(R Z7650 u92 92),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z423 1),(R Z4789 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5563,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 (R u20 Z2666 20) 52),(R Z6863 u104 104),(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩,Z3651⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R (R Z4950 u76 76) u86 86),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1896,Z5780,Z1896,Z1896⟩,⟨(R u49 Z2920 49),Z7051,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4284 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1048,Z5148,Z1048,Z1048⟩,⟨Z2135,Z6195,Z2135,Z2135⟩,⟨(R u94 Z3210 94),(R Z7277 u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z269,Z4611,Z269,Z269⟩,⟨(R u94 Z1333 94),(R (R Z5400 u86 86) u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u113 Z2527 113),Z6742,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R Z7752 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z478,Z4825,Z478,Z478⟩,⟨Z1737,(R Z5610 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2744 113),(R Z6905 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3691⟩,⟨⟨(R u15 Z730 15),(R (R Z4984 u76 76) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1928,Z5805,Z1928,Z1928⟩,⟨Z2968,Z7106,Z2968,Z2968⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4338,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1151 u24 24),Z5169,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2223 108),Z6443,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3242 63),Z7361,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4672 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1397,Z5452,Z1397,Z1397⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6773,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3534,(R Z7822 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u79 Z551 79),(R Z4876 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1796,Z5664,Z1796,Z1796⟩,⟨Z2787,(R Z6959 u92 92),Z2787,Z2787⟩,Z3719⟩,⟨⟨(R u15 Z763 15),(R Z5020 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u110 Z1967 110),(R Z5840 u106 106),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R Z3014 u106 106),(R Z7145 u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4412,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5330 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u110 Z2326 110),Z6599,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3372,Z7488,Z3372,Z3372⟩⟩,⟨⟨Z366,(R Z4741 u76 76),Z366,Z366⟩,⟨(R u94 Z1481 94),(R Z5514 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u52 (R u49 Z2596 49) 52),(R (R Z6822 u92 92) u104 104),(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,Z3593⟩,⟨⟨(R u15 Z622 15),(R (R Z4905 u76 76) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u52 Z1828 52),Z5758,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u63 Z2826 63),(R Z7009 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3774⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5041 u76 76) u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5955,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3063 127),Z7182,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4086 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4100 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z924 20),(R Z5048 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2033,Z5995,Z2033,Z2033⟩,⟨(R Z3094 u44 44),Z7192,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z180,Z4440,Z180,Z180⟩,⟨Z1259,(R Z5337 u86 86),Z1259,Z1259⟩,⟨(R u110 Z2331 110),(R Z6631 u104 104),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3392,(R Z7576 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R Z377 u24 24),(R Z4749 u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5544 u106 106),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u113 Z2633 113),(R Z6841 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3632⟩,⟨⟨(R u79 Z656 79),(R Z4918 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1840 u44 44),Z5763,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u127 Z2846 127),(R Z7020 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4172,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z5087 u86 86),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z2099,Z6095,Z2099,Z2099⟩,⟨Z3177,(R Z7250 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z232 65),Z4568,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1297,(R Z5379 u86 86),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6723,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3451,(R Z7665 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z441 65),(R Z4794 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5571 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6883,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3666⟩,⟨⟨(R u110 Z704 110),(R Z4963 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1906,Z5788,Z1906,Z1906⟩,⟨(R u113 Z2943 113),Z7067,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4304 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1075,Z5154,Z1075,Z1075⟩,⟨(R (R Z2157 u44 44) u46 46),Z6227,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u94 Z3221 94),(R Z7320 u92 92),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z284,Z4628,Z284,Z284⟩,⟨Z1366,(R Z5409 u86 86),Z1366,Z1366⟩,⟨(R u113 Z2532 113),Z6751,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,Z7775,Z3496,Z3496⟩⟩,⟨⟨(R Z506 u76 76),(R Z4861 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1761,Z5616,Z1761,Z1761⟩,⟨Z2767,Z6915,Z2767,Z2767⟩,Z3699⟩,⟨⟨(R u15 Z735 15),(R Z4993 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1937,Z5815,Z1937,Z1937⟩,⟨Z2984,(R Z7112 u92 92),Z2984,Z2984⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4358,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1159 88),Z5180,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2241 u111 111),(R Z6491 u92 92),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z7424 u92 92),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩⟩,⟨⟨(R u79 Z331 79),Z4698,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u20 Z1409 20),(R Z5474 u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2548 49),Z6784,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3542⟩,⟨⟨Z567,(R Z4884 u106 106),Z567,Z567⟩,⟨Z1809,Z5675,Z1809,Z1809⟩,⟨Z2800,(R (R Z6975 u92 92) u104 104),Z2800,Z2800⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5026 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R Z5850 u106 106),Z1977,Z1977⟩,⟨(R u63 Z3024 63),(R Z7157 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4116 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R Z5056 u76 76),Z943,Z943⟩,⟨Z2040,Z6007,Z2040,Z2040⟩,⟨(R u63 Z3127 63),(R Z7215 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4468,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1268,(R Z5343 u86 86),Z1268,Z1268⟩,⟨Z2341,Z6667,Z2341,Z2341⟩,⟨Z3397,Z7604,Z3397,Z3397⟩⟩,⟨⟨(R u88 Z385 88),Z4759,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1533 94),Z5550,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2645 u116 116),(R Z6849 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3639⟩,⟨⟨(R u79 Z660 79),(R (R Z4939 u76 76) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u108 Z1859 108),(R Z5768 u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2859,Z7037,Z2859,Z2859⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4254 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 (R u20 Z990 20) 52),Z5105,(R u52 (R u20 Z990 20) 52),(R u52 (R u20 Z990 20) 52)⟩,⟨Z2108,Z6135,Z2108,Z2108⟩,⟨(R Z3199 u30 30),(R Z7258 u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z239 65),Z4584,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,(R (R Z5383 u86 86) u106 106),Z1304,Z1304⟩,⟨(R u49 Z2511 49),Z6730,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3456,(R Z7687 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z450 65),(R Z4806 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5579,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6891,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3677⟩,⟨⟨(R u94 Z714 94),(R Z4970 u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1919,Z5795,Z1919,Z1919⟩,⟨(R u113 Z2953 113),Z7081,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4312 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R Z5158 u106 106),Z1095,Z1095⟩,⟨Z2189,Z6291,Z2189,Z2189⟩,⟨(R u63 Z3233 63),(R Z7335 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z295,Z4648,Z295,Z295⟩,⟨Z1387,(R Z5417 u86 86),Z1387,Z1387⟩,⟨(R u113 Z2536 113),(R Z6757 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3517,Z7786,Z3517,Z3517⟩⟩,⟨⟨(R Z510 u106 106),Z4867,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1770,Z5622,Z1770,Z1770⟩,⟨Z2774,(R Z6925 u104 104),Z2774,Z2774⟩,Z3706⟩,⟨⟨(R u15 Z741 15),(R Z5012 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1950 u46 46),(R Z5821 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2991,Z7129,Z2991,Z2991⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4368,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,Z5185,Z1167,Z1167⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6547,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3317,(R Z7433 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z341 79),Z4708,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1468 u30 30),(R Z5489 u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2572 113),Z6791,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3561⟩,⟨⟨(R Z587 u44 44),Z4889,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1815,Z5700,Z1815,Z1815⟩,⟨(R Z2804 u86 86),Z6993,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3741⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5030 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,Z5855,Z2001,Z2001⟩,⟨(R u127 Z3049 127),Z7173,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4066 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z965 u84 84),(R Z5078 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2049,Z6035,Z2049,Z2049⟩,⟨(R u127 Z3151 127),(R Z7228 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4488 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1285,(R Z5354 u86 86),Z1285,Z1285⟩,⟨(R u112 (R u110 Z2378 110) 112),Z6713,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨Z3418,(R Z7644 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z414 1),Z4766,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5557,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u52 (R u20 Z2662 20) 52),(R Z6856 u104 104),(R u52 (R u20 Z2662 20) 52),(R u52 (R u20 Z2662 20) 52)⟩,Z3645⟩,⟨⟨Z682,(R (R Z4946 u76 76) u86 86),Z682,Z682⟩,⟨Z1892,(R Z5773 u106 106),Z1892,Z1892⟩,⟨(R u88 Z2889 88),Z7043,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4266 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,Z5113,Z1027,Z1027⟩,⟨(R Z2131 u106 106),Z6163,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3203 u30 30) u46 46),Z7271,(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨Z262,Z4600,Z262,Z262⟩,⟨(R u94 Z1321 94),(R (R Z5390 u86 86) u106 106),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u49 Z2524 49),(R Z6736 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,Z7742,Z3463,Z3463⟩⟩,⟨⟨Z471,(R Z4819 u106 106),Z471,Z471⟩,⟨Z1734,Z5588,Z1734,Z1734⟩,⟨(R u113 Z2738 113),Z6900,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3684⟩,⟨⟨(R u15 Z726 15),(R Z4978 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1924,(R Z5800 u106 106),Z1924,Z1924⟩,⟨Z2961,(R Z7100 u104 104),Z2961,Z2961⟩,Z3875⟩⟩,⟨⟨⟨Z87,Z4322,Z87,Z87⟩,⟨(R (R Z1102 u24 24) u30 30),Z5163,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u108 Z2217 108),Z6347,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3238 63),(R Z7355 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4663 u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5434,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2540 113),Z6764,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3530,Z7807,Z3530,Z3530⟩⟩,⟨⟨(R u15 Z519 15),Z4873,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1788,Z5650,Z1788,Z1788⟩,⟨Z2779,Z6937,Z2779,Z2779⟩,Z3715⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z5016 u76 76),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R u110 Z1958 110),Z5835,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z3006,Z7136,Z3006,Z3006⟩,Z4012⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4396 u106 106),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5318 u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R Z2316 u46 46),(R Z6575 u104 104),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3325,Z7459,Z3325,Z3325⟩⟩,⟨⟨Z349,(R Z4733 u76 76),Z349,Z349⟩,⟨(R u94 Z1478 94),Z5506,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2576 113),(R Z6819 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3579⟩,⟨⟨(R Z591 u44 44),Z4901,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u52 Z1821 52),(R Z5754 u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u63 Z2811 63),Z7000,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3767⟩,⟨⟨Z910,(R (R Z5037 u76 76) u106 106),Z910,Z910⟩,⟨Z2019,Z5866,Z2019,Z2019⟩,⟨(R u127 Z3057 127),Z7179,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z973 20),(R Z5082 u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2054 u48 48),Z6067,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u127 Z3163 127),(R Z7232 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4512,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,(R Z5373 u86 86),Z1290,Z1290⟩,⟨(R u112 (R u110 Z2389 110) 112),Z6718,(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,⟨Z3434,(R Z7651 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z426 1),(R Z4790 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5566 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 (R u20 Z2667 20) 52),(R Z6867 u104 104),(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩,Z3654⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R (R Z4951 u76 76) u86 86),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1897,Z5781,Z1897,Z1897⟩,⟨(R u49 Z2921 49),Z7052,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4288 u86 86) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),Z5149,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2144,Z6199,Z2144,Z2144⟩,⟨(R u110 Z3211 110),Z7281,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z270,Z4612,Z270,Z270⟩,⟨Z1334,(R (R Z5401 u86 86) u106 106),Z1334,Z1334⟩,⟨(R u113 Z2528 113),Z6746,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R Z7753 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z482,Z4839,Z482,Z482⟩,⟨Z1754,Z5611,Z1754,Z1754⟩,⟨(R u113 Z2745 113),Z6907,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3692⟩,⟨⟨(R u15 Z731 15),(R Z4988 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1930,Z5806,Z1930,Z1930⟩,⟨Z2976,(R Z7108 u92 92),Z2976,Z2976⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4342 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1153 u24 24),Z5170,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2224 108),(R Z6455 u92 92),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3247 63),(R Z7381 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4676,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u20 Z1402 20),Z5464,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6777,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3536,(R Z7832 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z555 79),Z4880,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1797,(R Z5665 u106 106),Z1797,Z1797⟩,⟨Z2790,Z6970,Z2790,Z2790⟩,Z3721⟩,⟨⟨Z811,(R Z5021 u76 76),Z811,Z811⟩,⟨(R u110 Z1968 110),(R Z5841 u106 106),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z3015 u106 106),Z7146,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z4032⟩⟩,⟨⟨⟨Z159,Z4420,Z159,Z159⟩,⟨Z1235,(R Z5331 u86 86),Z1235,Z1235⟩,⟨(R u110 Z2327 110),(R Z6603 u104 104),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3373,(R Z7568 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z368,(R Z4742 u76 76),Z368,Z368⟩,⟨(R u94 Z1482 94),(R Z5525 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z6823 u92 92),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,Z3594⟩,⟨⟨(R u15 Z634 15),(R Z4911 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u52 Z1830 52),Z5759,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u127 Z2834 127),Z7010,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3793⟩,⟨⟨(R Z914 u84 84),(R Z5042 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5959,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3068,Z7186,Z3068,Z3068⟩,(R Z4088 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4104 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z925 20),(R Z5049 u76 76),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2034,Z5999,Z2034,Z2034⟩,⟨(R u108 Z3100 108),Z7193,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4442 u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1260,(R Z5338 u86 86),Z1260,Z1260⟩,⟨Z2338,(R Z6647 u104 104),Z2338,Z2338⟩,⟨Z3393,(R Z7577 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R Z378 u24 24),(R Z4752 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5546,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2634 113),Z6842,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3633⟩,⟨⟨(R u79 Z657 79),(R Z4919 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u108 Z1846 108),Z5765,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u127 Z2849 127),(R Z7021 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4180,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z984 20),Z5092,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2104,Z6099,Z2104,Z2104⟩,⟨Z3182,Z7251,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z233 65),Z4570,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1298,(R Z5380 u86 86),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6724 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3452,(R (R Z7671 u92 92) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z446 65),(R Z4797 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5574,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),Z6884,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3668⟩,⟨⟨(R u94 Z705 94),(R Z4964 u76 76),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1911,(R Z5789 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2946 113),Z7069,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4306 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,Z5155,Z1082,Z1082⟩,⟨(R (R Z2158 u44 44) u46 46),Z6231,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u110 (R u94 Z3222 94) 110),Z7331,(R u110 (R u94 Z3222 94) 110),(R u110 (R u94 Z3222 94) 110)⟩⟩,⟨⟨Z286,Z4632,Z286,Z286⟩,⟨Z1381,(R Z5410 u86 86),Z1381,Z1381⟩,⟨(R u113 Z2533 113),(R Z6752 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R Z7776 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4863,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1762 u106 106),Z5617,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2768,Z6916,Z2768,Z2768⟩,Z3701⟩,⟨⟨(R u15 Z737 15),(R (R Z4995 u76 76) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1940,Z5816,Z1940,Z1940⟩,⟨Z2988,(R Z7116 u92 92),Z2988,Z2988⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4362,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1161 88),Z5181,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u112 (R u108 Z2273 108) 112),Z6535,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨(R u63 Z3265 63),(R Z7426 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4700,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1410,Z5479,Z1410,Z1410⟩,⟨(R u49 Z2549 49),Z6785,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3543⟩,⟨⟨Z568,(R Z4886 u106 106),Z568,Z568⟩,⟨Z1812,Z5678,Z1812,Z1812⟩,⟨(R Z2801 u86 86),(R Z6980 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3737⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5027 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1978,(R Z5851 u106 106),Z1978,Z1978⟩,⟨(R u63 Z3025 63),Z7161,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4120 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R Z5073 u86 86),Z960,Z960⟩,⟨Z2042,Z6023,Z2042,Z2042⟩,⟨(R u63 Z3128 63),(R Z7220 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4476,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1273,(R Z5344 u86 86),Z1273,Z1273⟩,⟨(R Z2347 u111 111),Z6669,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3399,Z7622,Z3399,Z3399⟩⟩,⟨⟨(R u88 Z391 88),(R Z4761 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u94 Z1536 94),Z5551,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u52 (R u20 Z2654 20) 52),Z6850,(R u52 (R u20 Z2654 20) 52),(R u52 (R u20 Z2654 20) 52)⟩,Z3641⟩,⟨⟨Z669,(R (R Z4942 u76 76) u86 86),Z669,Z669⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5769 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u52 Z2860 52),Z7038,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4258 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u20 Z991 20) u24 24),Z5107,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z2109,Z6139,Z2109,Z2109⟩,⟨(R (R Z3200 u30 30) u46 46),Z7263,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨Z244,Z4588,Z244,Z244⟩,⟨Z1308,(R Z5384 u86 86),Z1308,Z1308⟩,⟨(R u49 Z2514 49),Z6731,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3458,(R Z7734 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z452 65),Z4816,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1712,Z5584,Z1712,Z1712⟩,⟨(R u113 Z2731 113),(R Z6894 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3680⟩,⟨⟨(R u110 Z715 110),(R (R Z4972 u76 76) u106 106),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1920,(R Z5796 u106 106),Z1920,Z1920⟩,⟨(R u113 Z2955 113),(R Z7095 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4314,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5159,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z2211 u44 44),(R Z6301 u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3234 63),(R (R Z7336 u92 92) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4652 u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5424 u106 106),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2537 113),Z6758,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,(R Z7797 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4868,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1774,Z5623,Z1774,Z1774⟩,⟨Z2776,Z6930,Z2776,Z2776⟩,Z3707⟩,⟨⟨(R u79 Z747 79),(R Z5013 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u110 Z1955 110),Z5823,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2995,(R Z7130 u104 104),Z2995,Z2995⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4370,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1171,Z5190,Z1171,Z1171⟩,⟨(R u108 (R (R Z2292 u76 76) u106 106) 108),Z6563,(R u108 (R (R Z2292 u76 76) u106 106) 108),(R u108 (R (R Z2292 u76 76) u106 106) 108)⟩,⟨Z3318,Z7444,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z343 79),Z4724,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1469 u30 30),(R Z5491 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2573 113),(R Z6806 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3575⟩,⟨⟨(R Z588 u44 44),Z4891,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1817,Z5705,Z1817,Z1817⟩,⟨(R Z2805 u86 86),(R Z6994 u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3756⟩,⟨⟨Z864,(R Z5033 u76 76),Z864,Z864⟩,⟨Z2002,Z5856,Z2002,Z2002⟩,⟨(R u127 Z3050 127),Z7175,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4068 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4140,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R Z5079 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2051 u48 48),Z6039,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u127 Z3153 127),(R Z7229 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4504,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1286,(R (R Z5356 u86 86) u106 106),Z1286,Z1286⟩,⟨(R u110 Z2382 110),Z6714,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3420,(R (R Z7645 u92 92) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z415 1),Z4767,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5558,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u52 Z2664 52),Z6861,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3647⟩,⟨⟨(R Z692 u30 30),(R (R Z4947 u76 76) u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1893,Z5774,Z1893,Z1893⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z7046 u104 104),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4276 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,Z5128,Z1032,Z1032⟩,⟨(R Z2133 u106 106),Z6167,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3208,(R Z7272 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z263,Z4604,Z263,Z263⟩,⟨(R u94 Z1331 94),(R Z5392 u86 86),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u113 Z2525 113),Z6738,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3464,Z7746,Z3464,Z3464⟩⟩,⟨⟨Z472,Z4823,Z472,Z472⟩,⟨Z1735,Z5596,Z1735,Z1735⟩,⟨(R u113 Z2739 113),Z6901,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3689⟩,⟨⟨(R u15 Z727 15),(R Z4981 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1925,(R Z5801 u106 106),Z1925,Z1925⟩,⟨Z2965,Z7101,Z2965,Z2965⟩,Z3876⟩⟩,⟨⟨⟨Z88,Z4332,Z88,Z88⟩,⟨Z1129,Z5164,Z1129,Z1129⟩,⟨(R u108 Z2218 108),Z6411,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3239 63),Z7356,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z300,(R Z4664 u106 106),Z300,Z300⟩,⟨(R Z1393 u95 95),(R Z5436 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2541,(R Z6767 u92 92),Z2541,Z2541⟩,⟨Z3531,Z7817,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z531 15),Z4874,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1789,Z5652,Z1789,Z1789⟩,⟨Z2781,(R Z6939 u104 104),Z2781,Z2781⟩,Z3716⟩,⟨⟨(R u15 Z759 15),(R Z5018 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 Z1959 110),Z5836,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z3012 u106 106),Z7139,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4016⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4400,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u88 Z1218 88),(R (R Z5320 u86 86) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2318 u46 46),Z6579,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3326,(R Z7472 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z353,(R (R Z4735 u76 76) u86 86),Z353,Z353⟩,⟨(R u94 Z1479 94),Z5511,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2577 113),(R Z6820 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3589⟩,⟨⟨Z618,Z4902,Z618,Z618⟩,⟨(R u52 Z1824 52),Z5755,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u63 Z2814 63),Z7007,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3771⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z5039 u76 76) u106 106),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2022,Z5868,Z2022,Z2022⟩,⟨(R u127 Z3061 127),Z7180,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z5083 u86 86),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R Z2055 u48 48),Z6071,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u127 Z3164 127),(R Z7236 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4556,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1291,(R Z5374 u86 86),Z1291,Z1291⟩,⟨(R u112 (R u110 Z2390 110) 112),(R Z6719 u92 92),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨Z3436,(R (R Z7653 u92 92) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u65 Z434 65),(R Z4791 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5567 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u52 Z2668 52),(R Z6868 u104 104),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3661⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4956 u76 76),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1899,Z5782,Z1899,Z1899⟩,⟨(R u49 Z2929 49),(R Z7056 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4290 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1071 u86 86),(R Z5150 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2145,Z6203,Z2145,Z2145⟩,⟨(R u94 Z3212 94),Z7282,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z272,Z4616,Z272,Z272⟩,⟨(R Z1338 u92 92),(R (R Z5402 u86 86) u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u113 Z2529 113),Z6747,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,Z7757,Z3491,Z3491⟩⟩,⟨⟨Z483,Z4847,Z483,Z483⟩,⟨Z1757,Z5612,Z1757,Z1757⟩,⟨Z2750,Z6908,Z2750,Z2750⟩,Z3694⟩,⟨⟨(R u15 Z732 15),(R Z4989 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1931,Z5808,Z1931,Z1931⟩,⟨Z2977,(R Z7109 u92 92),Z2977,Z2977⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4344 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R Z5175 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2225 108),(R (R Z6467 u92 92) u104 104),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3253 127),Z7387,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4684,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u20 Z1403 20),(R Z5466 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6778,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3538,Z7842,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z556 79),Z4881,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1798,Z5667,Z1798,Z1798⟩,⟨Z2791,(R Z6972 u92 92),Z2791,Z2791⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5022 u76 76) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1969,(R Z5842 u106 106),Z1969,Z1969⟩,⟨(R Z3016 u106 106),Z7151,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4040⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4422,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1236,(R (R Z5333 u86 86) u106 106),Z1236,Z1236⟩,⟨(R u110 Z2328 110),Z6607,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3375,(R Z7569 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4744 u76 76) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 Z1483 94),Z5530,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z6827 u92 92),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,Z3595⟩,⟨⟨(R u79 Z645 79),(R Z4912 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1831,Z5760,Z1831,Z1831⟩,⟨(R u127 Z2837 127),Z7014,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3794⟩,⟨⟨(R Z915 u86 86),(R Z5044 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5963,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3071,Z7187,Z3071,Z3071⟩,(R Z4092 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28732 ok28732)
