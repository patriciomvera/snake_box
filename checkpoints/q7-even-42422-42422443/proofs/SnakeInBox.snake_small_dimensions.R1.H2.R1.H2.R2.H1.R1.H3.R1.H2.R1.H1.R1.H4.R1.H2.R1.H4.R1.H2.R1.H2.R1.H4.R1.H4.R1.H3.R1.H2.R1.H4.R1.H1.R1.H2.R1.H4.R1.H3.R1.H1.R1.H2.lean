import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s39247 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 8560235087493820203028) (lf 90117)) (node (lf 51131384569869) (lf 927848737299611694) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 918829986595848236) (lf 33539064504365) (lf 33539064504365)) (node (lf 193522637078560) (lf 1004406083345154104) (lf 193522637078560) (lf 193522637078560))) (node (node (lf 79791760533807327459983364) (lf 3359031) (lf 1044946171204288548) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 5756068777307456864272) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 7527172400960118521908) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 7305577260705321746440) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731956875) (lf 3342691) (lf 8560172049193664806954) (lf 9731956875)) (node (lf 11745419407) (lf 7526974227183351070744) (lf 11745419407) (lf 11745419407)) (node (lf 44535388872717) (lf 9298276015816687157320) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 891787498379329544) (lf 2007157) (lf 2007157))) (node (node (lf 1677910035) (lf 819744752580083736) (lf 891820483728162884) (lf 1677910035)) (node (lf 31339772796967) (lf 963853890657894424) (lf 31339772796967) (lf 31339772796967)) (node (lf 134154513055892) (lf 122604942491660) (lf 134154513055892) (lf 134154513055892)) (node (lf 9445854497302812360888) (lf 8560181039900245147660) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597575) (lf 3277077) (lf 828755793682972708) (lf 1597575)) (node (lf 846763051944411276) (lf 918841538447507508) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139100906021021) (lf 927841584031383596) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 1004411581708681284) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 3260741) (lf 7453250308979743342630) (lf 2885804043)) (node (lf 2617548809) (lf 9150287701274697891856) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874311) (lf 9298086853637220974644) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 945830694041714696) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389081661512728588) (lf 3424633) (lf 846774592655032370) (lf 10035389081661512728588)) (node (lf 100617462112403) (lf 83570400264216) (lf 100617462112403) (lf 100617462112403)) (node (lf 61028197523471) (lf 1117005965339525198) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712114405) (lf 6789068428839538032652) (lf 16712114405) (lf 16712114405))) (node (node (lf 7896026202252887867526) (lf 107212853051420) (lf 9002956972751445442630) (lf 7896026202252887867526)) (node (lf 1107986675685277862) (lf 1116978477548273692) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1761481) (lf 1044957719029415956) (lf 1761481) (lf 1761481)) (node (lf 9298289549712696230074) (lf 882786895388770324) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 97862709297188) (lf 4630683653)) (node (lf 1826971) (lf 981891933365026870) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 981896874993221676) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1044957722653294666) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957888523) (lf 3440975) (lf 7231970444888118886438) (lf 24740957888523)) (node (lf 32438613270539) (lf 7896017190651223769104) (lf 32438613270539) (lf 32438613270539)) (node (lf 128106595131529) (lf 927841586313281590) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960527) (lf 7305676339897124077576) (lf 7449960527) (lf 7449960527))) (node (node (lf 10134659219) (lf 3441023) (lf 8560136028093227171896) (lf 10134659219)) (node (lf 33538661834773) (lf 810731503327019032) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448841) (lf 14966030399) (lf 5436448841) (lf 5436448841)) (node (lf 16712130743) (lf 1044912086343516172) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393367) (lf 107212853608476) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974297) (lf 7379535384781250838556) (lf 101717107974297) (lf 101717107974297)) (node (lf 67626072694859) (lf 1004396186532397094) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056891) (lf 6936741465019331723284) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9597689991) (lf 3326251) (lf 103360267517988) (lf 9597689991)) (node (lf 1319065) (lf 981894683016511560) (lf 1319065) (lf 1319065)) (node (lf 15369576645) (lf 9150404811357684154414) (lf 15369576645) (lf 15369576645)) (node (lf 16040911047) (lf 6789032397843495747592) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 3440987) (lf 1044926379995136038) (lf 86321394720901)) (node (lf 33538124849165) (lf 7896134284241535614992) (lf 33538124849165) (lf 33538124849165)) (node (lf 129207314784459) (lf 7600977402648716738632) (lf 129207314784459) (lf 129207314784459)) (node (lf 7852679251) (lf 828737104401334280) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182836929063844724740) (lf 900827137522073616) (lf 8560235107285029503032) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 7896107267041817853976) (lf 101716973740181) (lf 101716973740181)) (node (lf 12470512453668770955282) (lf 1044957718224109576) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872528070710259417144) (lf 7453313345080875483148) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537361547) (lf 7516553251) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648939) (lf 9298077833243826683932) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605901) (lf 1004411579963850794) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958111) (lf 8560117993903508357140) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 155655) (lf 3482023) (lf 801731996492808228) (lf 155655)) (node (lf 85837127663781805736280076) (lf 981891932828155950) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 819754091852234796) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 122607895183416) (lf 876647) (lf 876647))) (node (node (lf 110510650499205) (lf 3522871) (lf 127550328799268) (lf 110510650499205)) (node (lf 6912663591) (lf 7600743184681767469072) (lf 6912663591) (lf 6912663591)) (node (lf 127007083520135) (lf 900818889037381684) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108541542600) (lf 666607517815701512) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11745222795) (lf 3408241) (lf 8560199070791429079082) (lf 11745222795)) (node (lf 1071952929991475342) (lf 702645112269930520) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12249052440094493458444) (lf 9150512914241415659596) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13724936103172250681444) (lf 909801896888844296) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838659603) (lf 900827138058944536) (lf 909834883042984004) (lf 5838659603)) (node (lf 93696104730989123407757334) (lf 1116976278525575192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1540295949585891398) (lf 1004393986301149204) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 8389615675) (lf 76971988615180) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335443) (lf 3408153) (lf 909820588183601188) (lf 1335443)) (node (lf 516129) (lf 981891933230809140) (lf 516129) (lf 516129)) (node (lf 139100905971869) (lf 1116992771199516716) (lf 139100905971869) (lf 139100905971869)) (node (lf 1925283) (lf 122608700588100) (lf 1925283) (lf 1925283))) (node (node (lf 5033517067) (lf 3211591) (lf 6789203551122010554406) (lf 5033517067)) (node (lf 7046750217) (lf 837748699420786704) (lf 7046750217) (lf 7046750217)) (node (lf 44535120437257) (lf 9150566944242804670516) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772246187) (lf 6272640657369000624136) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956873) (lf 3539321) (lf 8560172053591711318066) (lf 9731956873)) (node (lf 133603213598867) (lf 6715398552731947221016) (lf 133603213598867) (lf 133603213598867)) (node (lf 113813078204559) (lf 9150566962934502342742) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549813) (lf 8559955859918876213260) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143619751945) (lf 878300893853155356) (lf 9002956974950468698186) (lf 18143619751945)) (node (lf 1515577) (lf 9150368772665060474908) (lf 1515577) (lf 1515577)) (node (lf 14430052505) (lf 122607492284452) (lf 14430052505) (lf 14430052505)) (node (lf 68727329235005) (lf 81370034765844) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 882806686598234148) (lf 13221568645)) (node (lf 999887088542466190) (lf 1116999922186387510) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1614019) (lf 1117005965339246636) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 127558314950736) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3162451) (lf 8560136018197622521894) (lf 42334217707533)) (node (lf 90067113590792198824411146) (lf 837748703044780048) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50033081294923) (lf 7600959380553625829434) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 8560054936911655288840) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 95668450910254) (lf 882806687403638840) (lf 12013723795)) (node (lf 64324987412501) (lf 7379517368183718068248) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965257) (lf 122604673597448) (lf 7583965257) (lf 7583965257)) (node (lf 16577781943) (lf 6936723446222775697420) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876937) (lf 95668450738220) (lf 10268876937) (lf 10268876937)) (node (lf 136901614297241) (lf 7527172387765978988572) (lf 136901614297241) (lf 136901614297241)) (node (lf 12765696388745191309338) (lf 1004406082137194534) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1007727) (lf 6789203541226405904404) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11208351879) (lf 3506477) (lf 909834881834975268) (lf 11208351879)) (node (lf 319523) (lf 963883583041880142) (lf 319523) (lf 319523)) (node (lf 15369543813) (lf 900815590502498350) (lf 15369543813) (lf 15369543813)) (node (lf 15503777959) (lf 7453115184498247565320) (lf 15503777959) (lf 15503777959))) (node (node (lf 702640716170477700) (lf 3293533) (lf 7231952432688632627242) (lf 702640716170477700)) (node (lf 1351112876580225036) (lf 9298086833846011674640) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 8043708269824413548682) (lf 9150503904843137646664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255332403) (lf 7305757404690416893960) (lf 8255332403) (lf 8255332403))) (node (node (lf 99516339626131) (lf 981891930814890000) (lf 7305793462074738245692) (lf 99516339626131)) (node (lf 134702322573461) (lf 9298059816646293913624) (lf 134702322573461) (lf 134702322573461)) (node (lf 14698569875) (lf 122604942032908) (lf 14698569875) (lf 14698569875)) (node (lf 16712130793) (lf 8560117989505461846028) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698111123) (lf 136350381572140) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393259) (lf 9150512887853136592924) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369885) (lf 122606955757610) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 7453331363877431509012) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1106053) (lf 3260685) (lf 891803990382395428) (lf 1106053)) (node (lf 88521223348365) (lf 1116999921649516590) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810909) (lf 927840484519739436) (lf 68723570810909) (lf 68723570810909)) (node (lf 106994141370981130044981282) (lf 1099000916973879352) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900799099506311300) (lf 3473723) (lf 1098993765584617508) (lf 900799099506311300)) (node (lf 127005875364007) (lf 702640709660016656) (lf 127005875364007) (lf 127005875364007)) (node (lf 7896134315035445444742) (lf 7896125296833490157620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 765686706262540296) (lf 1925227) (lf 1925227))) (node (node (lf 13892968591) (lf 3506545) (lf 9003056036550084984874) (lf 13892968591)) (node (lf 32439284441139) (lf 810731499300421656) (lf 32439284441139) (lf 32439284441139)) (node (lf 13758931085) (lf 9150566957436944203852) (lf 13758931085) (lf 13758931085)) (node (lf 139104933028083) (lf 1044909887320621064) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268893319) (lf 963859940656201752) (lf 107758314192964) (lf 10268893319)) (node (lf 101717107859607) (lf 810733698323677212) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419007622332438) (lf 1004406080929234964) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599019) (lf 9002956940865608237068) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 872488965) (lf 3375389) (lf 1098971775351734308) (lf 872488965)) (node (lf 516111) (lf 1116991674574110772) (lf 516111) (lf 516111)) (node (lf 516143) (lf 918844280247222316) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 122608834707526) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3162443) (lf 6936804525309719674918) (lf 13624254603)) (node (lf 7046897673) (lf 963849490866208784) (lf 7046897673) (lf 7046897673)) (node (lf 13490512069) (lf 9298276004821570879540) (lf 13490512069) (lf 13490512069)) (node (lf 16913350884) (lf 7748380183268449107976) (lf 16913350884) (lf 16913350884))) (node (node (lf 10805715081) (lf 3391869) (lf 97862709542962) (lf 10805715081)) (node (lf 8929061900174174208146) (lf 9150368770466037219352) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1071978770998018190) (lf 9298276025712291807322) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147495) (lf 828739301008506892) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330428900450345598996) (lf 878304192388087836) (lf 1098993765584617552) (lf 10330428900450345598996)) (node (lf 3825655833) (lf 7896017197248293535772) (lf 3825655833) (lf 3825655833)) (node (lf 16711753881) (lf 122608700391460) (lf 16711753881) (lf 16711753881)) (node (lf 14020102025499227422780) (lf 6789149498030877360148) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 882786900221427845) (lf 3162407) (lf 945857082320945188) (lf 882786900221427845)) (node (lf 270365) (lf 981891933633462330) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 119854284357676) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1099000918718709842) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000833945388945089052676) (lf 3293523) (lf 8560172046994641551398) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 8043681215233716191248) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829174300683) (lf 7600977394952135344186) (lf 58829174300683) (lf 58829174300683)) (node (lf 70926084153425) (lf 7231925392399170682888) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14161436819) (lf 89619861700624) (lf 8560181064089500958776) (lf 14161436819)) (node (lf 31339638464533) (lf 9150404799263056248856) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901283135817486237712) (lf 1004403881100640264) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 66528440393833) (lf 7231889365801174908940) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416393353) (lf 102265520603180) (lf 12416393353) (lf 12416393353)) (node (lf 1116994424628740248) (lf 900805694897848348) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1126021967331868874) (lf 122606687223846) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105591) (lf 8560090972305744085012) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 108857020432420) (lf 13356032135)) (node (lf 1400995) (lf 1117005970372755534) (lf 1400995) (lf 1400995)) (node (lf 56630687899719) (lf 9150512897748741242926) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032807) (lf 8559919828922833928200) (lf 8121032807) (lf 8121032807))) (node (node (lf 918820095555379332) (lf 3440993) (lf 9002839863767970807850) (lf 918820095555379332)) (node (lf 61026049810471) (lf 1116971880479064080) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 9150512912042392404040) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 8560136001704948105224) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268876933) (lf 734172511369134104) (lf 891816085681651772) (lf 10268876933)) (node (lf 134702859460757) (lf 918817894384107544) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728661) (lf 1004403881369075724) (lf 1728661) (lf 1728661)) (node (lf 141303956283577) (lf 846753701934104588) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8043618171440365453450) (lf 878300895061114926) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 9298122869240100470812) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827031) (lf 1004406082942500914) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 9002857866071852417044) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 91265639432228) (lf 1597573)) (node (lf 6936696433977169445004) (lf 837768497676632116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 1116991671687872556) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 122608163618876) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 3350935) (lf 6567806593440074252326) (lf 1138699)) (node (lf 1035923583015338118) (lf 7600761199080276983824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 9298077846437966217268) (lf 1646665) (lf 1646665)) (node (lf 1958123) (lf 882780298319003656) (lf 1958123) (lf 1958123))) (node (node (lf 44531361898505) (lf 3309941) (lf 8560118010396182773810) (lf 44531361898505)) (node (lf 63225878470707) (lf 918817891967926296) (lf 63225878470707) (lf 63225878470707)) (node (lf 61028331806795) (lf 8043744299713359953998) (lf 61028331806795) (lf 61028331806795)) (node (lf 16443662517) (lf 1044909887320719368) (lf 16443662517) (lf 16443662517))) (node (node (lf 14429642899) (lf 1116982327987077144) (lf 1044942872669552708) (lf 14429642899)) (node (lf 135801968418983) (lf 927827290380140572) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430036119) (lf 122605479264276) (lf 14430036119) (lf 14430036119)) (node (lf 16846315707) (lf 765693303332306964) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409392645) (lf 3490077) (lf 891810587452260388) (lf 1409392645)) (node (lf 1319055) (lf 837769597188259894) (lf 1319055) (lf 1319055)) (node (lf 1515681) (lf 1117002666804314156) (lf 1515681) (lf 1515681)) (node (lf 7852564549) (lf 1099000917913403462) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624369291) (lf 3293515) (lf 828753596270444582) (lf 13624369291)) (node (lf 1333122668064702472) (lf 1134986279256424464) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 13490512009) (lf 7896107283534492270646) (lf 13490512009) (lf 13490512009)) (node (lf 16913301708) (lf 6567806576947399835656) (lf 16913301708) (lf 16913301708))) (node (node (lf 5570207763) (lf 3539325) (lf 1098976173398655026) (lf 5570207763)) (node (lf 31339638579237) (lf 7379508360984463310872) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434569) (lf 122606687084582) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986667575) (lf 909804095509135372) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122774184073) (lf 963877533110681628) (lf 1044950569250947154) (lf 84122774184073)) (node (lf 8120639541) (lf 9297969746852769595420) (lf 8120639541) (lf 8120639541)) (node (lf 67626206978131) (lf 122609640030244) (lf 67626206978131) (lf 67626206978131)) (node (lf 17249050869) (lf 8560036929110215540756) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 2617368583) (lf 3522857) (lf 882808885621522468) (lf 2617368583)) (node (lf 10805813401) (lf 918844288233209928) (lf 10805813401) (lf 10805813401)) (node (lf 11953940559313576148996) (lf 1135043453861691436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 5460866824533992112136) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017453136398098436) (lf 3490135) (lf 8560199068592405823526) (lf 81000834017453136398098436)) (node (lf 8633913991695749628042) (lf 7600977371862391160848) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291233316286277107722) (lf 9150512904345811009594) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200723024) (lf 6936804508817045258248) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 15944596496389) (lf 878300893047848976) (lf 945857082321141816) (lf 15944596496389)) (node (lf 64325524299813) (lf 9150422813661565763608) (lf 64325524299813) (lf 64325524299813)) (node (lf 63227757748243) (lf 1004413776705437704) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528306077753) (lf 8560054939110678544396) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 113260637044780) (lf 6107144219) (lf 6107144219)) (node (lf 67623924949035) (lf 7896125283639350624284) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956382669815962) (lf 1099000915765919782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 7305739396888977145876) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1677860873) (lf 3227955) (lf 1098987168514752548) (lf 1677860873)) (node (lf 6778363941) (lf 1117012567442522202) (lf 6778363941) (lf 6778363941)) (node (lf 98531217821735768226848834) (lf 9150404814656219037748) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121098345) (lf 6272559592575707807752) (lf 8121098345) (lf 8121098345))) (node (node (lf 5301723147) (lf 3539297) (lf 846770194608521258) (lf 5301723147)) (node (lf 11142328850567594819598) (lf 6420169582758764707864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132458688581) (lf 9150566955237920948296) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846315731) (lf 882780299929878536) (lf 16846315731) (lf 16846315731))) (node (node (lf 12147990677) (lf 783715955561054232) (lf 1098981670956695612) (lf 12147990677)) (node (lf 1098979476296319124) (lf 927825093638864920) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2007237) (lf 1004413776973873164) (lf 2007237) (lf 2007237)) (node (lf 17249018089) (lf 7453367388276404027404) (lf 17249018089) (lf 17249018089))) (node (node (lf 51129505521685) (lf 878304193596047406) (lf 51129505521685) (lf 51129505521685)) (node (lf 1126003273486450842) (lf 1134992876326748188) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 193522637176912) (lf 1004418177570586674) (lf 193522637176912) (lf 193522637176912)) (node (lf 3187075) (lf 9002920916466635718676) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 1044916484390486036) (lf 155653)) (node (lf 85835946946058649289785356) (lf 963865988708352046) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 33539064504349) (lf 927837185984806956) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 1004410481391730744) (lf 843877) (lf 843877))) (node (node (lf 84122371432583) (lf 3424567) (lf 1098989367538040868) (lf 84122371432583)) (node (lf 3691372583) (lf 684626311150501904) (lf 3691372583) (lf 3691372583)) (node (lf 113812943986823) (lf 7600959377255090946100) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835899593) (lf 7453151213295266594824) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9731956871) (lf 3211625) (lf 9002893906963499352106) (lf 9731956871)) (node (lf 16040452263) (lf 7600761203478323494936) (lf 16040452263) (lf 16040452263)) (node (lf 51132727140365) (lf 7896134317226884448332) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727597867123) (lf 891787499184635912) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1677910023) (lf 878301993096364056) (lf 8560181070686570725444) (lf 1677910023)) (node (lf 30239992635415) (lf 9298122867041077215256) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1044957718492545036) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 909804095912099852) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204363) (lf 3293461) (lf 846770192460890148) (lf 1204363)) (node (lf 846764701413179532) (lf 927840490224205876) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12685058205) (lf 963870381587218476) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 1004413780731969604) (lf 1892515) (lf 1892515))) (node (node (lf 5033287691) (lf 3293509) (lf 7748398214159633039398) (lf 5033287691)) (node (lf 7046750245) (lf 9297861653864642740240) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453641) (lf 8043744285419708792884) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 74772964999176) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389081661512728584) (lf 3449251) (lf 8560136024794692288562) (lf 10035389081661512728584)) (node (lf 133602945179827) (lf 1116976278525018136) (lf 133602945179827) (lf 133602945179827)) (node (lf 12322920481182758551566) (lf 1135020364117442638) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16712114357) (lf 6936642381429482881036) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 783715955829489692) (lf 9003056051943247773766) (lf 1253401)) (node (lf 1107986675685277846) (lf 1134992876326191132) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 2040023) (lf 1099000914557960212) (lf 2040023) (lf 2040023)) (node (lf 2072701) (lf 891794094777729044) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 1044932977064558628) (lf 4630814725)) (node (lf 1237135) (lf 100066497790006) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 112157702848556) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1099000918181838922) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143932939) (lf 3457359) (lf 846767994779959334) (lf 42333143932939)) (node (lf 58827831877675) (lf 810727105280507920) (lf 58827831877675) (lf 58827831877675)) (node (lf 15638012041) (lf 1116992771199991862) (lf 15638012041) (lf 15638012041)) (node (lf 7449731119) (lf 7453250292487068925960) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 3506559) (lf 9002857885863061717048) (lf 10403094675)) (node (lf 64325524299827) (lf 9150395792063801491480) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535388905489) (lf 127558314950719) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880279) (lf 1098955282677268492) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715631349909) (lf 1116982328255512604) (lf 101715631349909) (lf 101715631349909)) (node (lf 136901614297269) (lf 7527109337371195686940) (lf 136901614297269) (lf 136901614297269)) (node (lf 50033349713947) (lf 1004400584578973734) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056887) (lf 7453250299084138692628) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10134560903) (lf 3375405) (lf 1044938474622779428) (lf 10134560903)) (node (lf 1319057) (lf 109962102440008) (lf 1319057) (lf 1319057)) (node (lf 13490495621) (lf 7379535394676855488558) (lf 13490495621) (lf 13490495621)) (node (lf 16040911015) (lf 6936606350433440595976) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 3490139) (lf 9003056034351061729318) (lf 112709673787525)) (node (lf 11068316684945203691532) (lf 8043708236831480463376) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 120410282221707) (lf 7896125307828606435400) (lf 120410282221707) (lf 120410282221707)) (node (lf 7852679219) (lf 8560117987306438590472) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182836931262867980292) (lf 927831143100301328) (lf 1044936275599786040) (lf 10182836931262867980292)) (node (lf 134702591025331) (lf 8043681219631762702360) (lf 134702591025331) (lf 134702591025331)) (node (lf 14698602707) (lf 1098953083654234120) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710125199416) (lf 828739302619283468) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12550643867) (lf 10939662380) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648923) (lf 7896134290838605381660) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 1004413778987139114) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058960071049438) (lf 9002839851673342902292) (lf 1153058960071049438) (lf 1153058960071049438))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 828753594659684388) (lf 155659)) (node (lf 86322065875085) (lf 95668451278894) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 837768490630152236) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 1004418177973239864) (lf 942183) (lf 942183))) (node (node (lf 110511187435657) (lf 3359035) (lf 134148203872292) (lf 110511187435657)) (node (lf 6912532487) (lf 684626315713904656) (lf 6912532487) (lf 6912532487)) (node (lf 127008023109831) (lf 9150485879449511854132) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425608) (lf 8559955857719852957704) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13892706443) (lf 3441009) (lf 93464663031850) (lf 13892706443)) (node (lf 1433745) (lf 9150287705672744402968) (lf 1433745) (lf 1433745)) (node (lf 13758980293) (lf 8043744298613848326220) (lf 13758980293) (lf 13758980293)) (node (lf 13724918087124272316468) (lf 9002920909869565952008) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5838659591) (lf 918823944382414872) (lf 8560199085085080240196) (lf 5838659591)) (node (lf 101717107957927) (lf 1134990677303492632) (lf 101717107957927) (lf 101717107957927)) (node (lf 1540278906820018198) (lf 1004396185324437524) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8255266907) (lf 1044912086343876620) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 1597587) (lf 3424537) (lf 93463857414180) (lf 1597587)) (node (lf 221207) (lf 98966986162228) (lf 221207) (lf 221207)) (node (lf 1135011022429913244) (lf 900822184887795756) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990851) (lf 1044957722250641476) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3260743) (lf 6936777503711955402790) (lf 9597722763)) (node (lf 3825508361) (lf 900799095143497744) (lf 3825508361) (lf 3825508361)) (node (lf 57729259970569) (lf 9298140896832749518900) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980467917) (lf 6789149491433807593480) (lf 16980467917) (lf 16980467917))) (node (node (lf 88520417976457) (lf 3187075) (lf 9002893911361545863218) (lf 88520417976457)) (node (lf 6863008549520194945170) (lf 6862972505321892069400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1071978770998051014) (lf 9298140915524447191126) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443547829) (lf 9002677717688710758412) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759285257) (lf 819744752848519196) (lf 9003056054142271029322) (lf 31337759285257)) (node (lf 3825655861) (lf 6862999529118679597084) (lf 3825655861) (lf 3825655861)) (node (lf 2040009) (lf 101159298072612) (lf 2040009) (lf 2040009)) (node (lf 14020102025499227619420) (lf 1044916484390027284) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 891813885987192868) (lf 10000375941)) (node (lf 1318945) (lf 1135014320695902262) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 1135020364117164076) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 134155384815696) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888517) (lf 3195219) (lf 9002857875967457067046) (lf 24740957888517)) (node (lf 90068884478223274941366282) (lf 7527172381168909221904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 8043681238323460374586) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 9002776794681489833992) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 119859854393379) (lf 882806688208945208) (lf 14161207443)) (node (lf 33538930286629) (lf 7527091320773662916632) (lf 33538930286629) (lf 33538930286629)) (node (lf 5436416017) (lf 1004393985495842824) (lf 5436416017) (lf 5436416017)) (node (lf 16577650871) (lf 7231871351402665394188) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393365) (lf 98966985670700) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 7600959364060951412764) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855819) (lf 1004410480183771174) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 6936777493816350752788) (lf 974959) (lf 974959)))) (node (node (node (lf 13355835527) (lf 3522861) (lf 107757508788260) (lf 13355835527)) (node (lf 352291) (lf 981897981551394894) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 8043699246124900122670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 630578719991365640) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918813498284261508) (lf 3318163) (lf 7453313361573549899818) (lf 918813498284261508)) (node (lf 1351112876580175884) (lf 963849492611383312) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 8634004080183119200394) (lf 7896134315027861192776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7718199347) (lf 846751502105542664) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312403) (lf 89619862257680) (lf 882808886426894396) (lf 10537312403)) (node (lf 103916265447573) (lf 7600977376260437671960) (lf 103916265447573) (lf 103916265447573)) (node (lf 8929206034056095482002) (lf 1004393985764278284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 9002839847275296391180) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627467) (lf 136352529055788) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393243) (lf 8043744272225569259548) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718491165) (lf 1044957720505810986) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034801) (lf 846758099175309332) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 909818389160312868) (lf 1138821)) (node (lf 103914654638229) (lf 1135002774548742190) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570745373) (lf 963869282075574316) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892581) (lf 1004410481660166204) (lf 1892581) (lf 1892581))) (node (node (lf 900803497552822404) (lf 3506491) (lf 127550328897572) (lf 900803497552822404)) (node (lf 127005338427527) (lf 6641530507245635469328) (lf 127005338427527) (lf 127005338427527)) (node (lf 8486430125394151096454) (lf 8043699249423435006004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960523) (lf 801715503818375176) (lf 7449960523) (lf 7449960523))) (node (node (lf 1187857) (lf 3539313) (lf 6936804531906789441586) (lf 1187857)) (node (lf 32439150206995) (lf 819738698689380376) (lf 32439150206995) (lf 32439150206995)) (node (lf 112713499443340) (lf 9298140910026889052236) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712114419) (lf 1098953083654373384) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282175639) (lf 963877532842246168) (lf 1044942872669454404) (lf 12282175639)) (node (lf 135802102669479) (lf 819740897712635932) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134471) (lf 1004410478975811604) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 1044912086343974924) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 828760191729549348) (lf 1409359877)) (node (lf 10551816850932691550222) (lf 1116991671687995444) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1548473) (lf 927851479636181036) (lf 1548473) (lf 1548473)) (node (lf 7852597349) (lf 1004418178912763974) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3195211) (lf 7231952430489609371686) (lf 11476787339)) (node (lf 1333096278577676296) (lf 981863889644126224) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 128106595147973) (lf 7379535399074901999670) (lf 128106595147973) (lf 128106595147973)) (node (lf 15705342156) (lf 747672311108517896) (lf 15705342156) (lf 15705342156))) (node (node (lf 720655664502898824) (lf 3416479) (lf 1044932977064804402) (lf 720655664502898824)) (node (lf 8929061901273685835922) (lf 9297942723055982067736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 1135043453861691504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 846753699786424332) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428896601853558792) (lf 900827138327379996) (lf 127550328897616) (lf 10330428896601853558792)) (node (lf 8120639543) (lf 8043591149838238384156) (lf 8120639543) (lf 8120639543)) (node (lf 136353804779672) (lf 122608834625572) (lf 136353804779672) (lf 136353804779672)) (node (lf 14020102025498824769596) (lf 6936723450620822208532) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 1105927) (lf 3375401) (lf 101161244229668) (lf 1105927)) (node (lf 2214797329) (lf 102265521045562) (lf 2214797329) (lf 2214797329)) (node (lf 11953940561512800755778) (lf 1135026961187029036) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449927751) (lf 127558314950748) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017446539126980612) (lf 3342675) (lf 9002893904764476096550) (lf 81000834017446539126980612)) (node (lf 1053944579064422562) (lf 900799097828081680) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99740291233317385855918146) (lf 7896125300132025040954) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132323209296) (lf 801715505831755784) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7748434236364146507923) (lf 107212047745040) (lf 909828285167910968) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 9297978751853001097240) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 1004406080123928584) (lf 1728595) (lf 1728595)) (node (lf 66528440393785) (lf 7453250294686092181516) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6789122479188201341064) (lf 109962102112300) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1531963) (lf 9150485866255372320796) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 1004418176765280294) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105583) (lf 9002812830075578630164) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7305658333200028598407) (lf 3506479) (lf 945864778902454308) (lf 7305658333200028598407)) (node (lf 1466531) (lf 117660831318102) (lf 1466531) (lf 1466531)) (node (lf 56630687948871) (lf 1116988373153480750) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274569) (lf 9002641686692668473352) (lf 7047274569) (lf 7047274569))) (node (node (lf 1171471) (lf 3473761) (lf 7231970447087142141994) (lf 1171471)) (node (lf 61026049810447) (lf 1134986279256981520) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388921925) (lf 9298086864632337252424) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443662515) (lf 9002857859474782650376) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147957909) (lf 878287699444989976) (lf 8560181066288524214332) (lf 12147957909)) (node (lf 846777897163571348) (lf 9150503878454858579992) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16443400389) (lf 1004406080392364044) (lf 16443400389) (lf 16443400389)) (node (lf 16712114409) (lf 8560136003903971360780) (lf 16712114409) (lf 16712114409))) (node (node (lf 1286173) (lf 819750800632234030) (lf 1286173) (lf 1286173)) (node (lf 138001260044443) (lf 981870488190664732) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827023) (lf 1004410480989077554) (lf 1827023) (lf 1827023)) (node (lf 2105597) (lf 8560172037099036901396) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 1044926379994693668) (lf 1138823)) (node (lf 720662262378037388) (lf 878304193998700596) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16980091067) (lf 1135006070465789996) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 1004418178241675324) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3547567) (lf 6789167522324991524902) (lf 1006739467)) (node (lf 1035927981061849222) (lf 7895909104260166680592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 7896134304032744914996) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056427) (lf 891787497707962376) (lf 2056427) (lf 2056427))) (node (node (lf 44531361882121) (lf 3342709) (lf 9002839868166017318962) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 927825091356885016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523106831) (lf 963883577471844430) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104933028069) (lf 1098953083654471688) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 1116999920173121560) (lf 9003056050843736145988) (lf 12282159239)) (node (lf 135801968418967) (lf 963856087935975452) (lf 135801968418967) (lf 135801968418967)) (node (lf 16577650839) (lf 1004418175557320724) (lf 16577650839) (lf 16577650839)) (node (lf 16846250203) (lf 801722100888141844) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 909824986230177828) (lf 2483134469)) (node (lf 1826977) (lf 900827140072210486) (lf 1826977) (lf 1826977)) (node (lf 2105529) (lf 1135017065582231596) (lf 2105529) (lf 2105529)) (node (lf 7852564517) (lf 122609103142986) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3391821) (lf 828753597075750950) (lf 13624500363)) (node (lf 1400875) (lf 7379508356586416799760) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 900819988549009462) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 6789167505832317108232) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 3359103) (lf 9003056040948131495986) (lf 5570224147)) (node (lf 31339638579221) (lf 7527082313574408159256) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583965263) (lf 122608700391487) (lf 7583965263) (lf 7583965263)) (node (lf 16712130803) (lf 76971182948364) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715094462613) (lf 981870486713819164) (lf 9003056058540317540434) (lf 101715094462613)) (node (lf 66524279119897) (lf 7379517370382741323804) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398278171) (lf 14966030372) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249050813) (lf 9002758786880050085908) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 4764852231) (lf 3162411) (lf 891816085010481188) (lf 4764852231)) (node (lf 10805813393) (lf 927851485340483656) (lf 10805813393) (lf 10805813393)) (node (lf 11953940561512599404548) (lf 7379508373079091216430) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 630578717038575624) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720907) (lf 3539287) (lf 945847186716491814) (lf 86321394720907)) (node (lf 33538124898341) (lf 7896125277042280857616) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416455883) (lf 9298140900131284402234) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132323209296) (lf 7231952413996934955016) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 29139004497941) (lf 878301992559493136) (lf 101161244426296) (lf 29139004497941)) (node (lf 64325524299797) (lf 9297996766251510611992) (lf 64325524299797) (lf 64325524299797)) (node (lf 12470512453668972421186) (lf 122604673957896) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445950943288) (lf 9002812825677532119052) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959644179) (lf 117658683621420) (lf 3959644179) (lf 3959644179)) (node (lf 94902964506261946789871642) (lf 8043699236229295472668) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241869901) (lf 1004403883382341674) (lf 6241869901) (lf 6241869901)) (node (lf 2056415) (lf 7453313349478921994260) (lf 2056415) (lf 2056415)))) (node (node (node (lf 40133852274697) (lf 3277107) (lf 111056043720740) (lf 40133852274697)) (node (lf 3557072901) (lf 1135026965952036954) (lf 3557072901) (lf 3557072901)) (node (lf 98531217785703672605851654) (lf 7379535397975390371892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161865) (lf 6567707497755597504520) (lf 7584161865) (lf 7584161865))) (node (node (lf 3154239495) (lf 3162467) (lf 8560136020396645777450) (lf 3154239495)) (node (lf 11745452199) (lf 6641530511643681980440) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 9298140907827865796680) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315699) (lf 8560172030501967134728) (lf 16846315699) (lf 16846315699))) (node (node (lf 12147925125) (lf 878297595049787416) (lf 1044938474623041596) (lf 12147925125)) (node (lf 1098981675319574676) (lf 9150512885654113337368) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1613973) (lf 122604942393356) (lf 1613973) (lf 1613973)) (node (lf 141303956185273) (lf 882782498147827724) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537050976269) (lf 900827139535339566) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486385306) (lf 9298275991627431346204) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 193520221159456) (lf 122607492628530) (lf 193520221159456) (lf 193520221159456)) (node (lf 3219847) (lf 81370035126292) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 9003056024455457079316) (lf 286725)) (node (lf 85837127537679366701088780) (lf 963877534318641198) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860085) (lf 95665028186156) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 1004411580903374904) (lf 876645) (lf 876645))) (node (node (lf 110510650499207) (lf 3473719) (lf 115454224498724) (lf 110510650499207)) (node (lf 6912598055) (lf 6641512492847125954576) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 7896107282434980642868) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 666607517010395144) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11745239183) (lf 3285391) (lf 8560181056392919564330) (lf 11745239183)) (node (lf 131403384971407) (lf 7895909108658213191704) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132458639373) (lf 8043708269816829296716) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867109) (lf 8560181037701221892104) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691192343) (lf 837759151089598488) (lf 9002902928456405270596) (lf 3691192343)) (node (lf 65424633258023) (lf 9150566928849641881624) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 1099000914021089292) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615731) (lf 909804096717406220) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1335435) (lf 3326229) (lf 882798990016725028) (lf 1335435)) (node (lf 270359) (lf 927848737702264884) (lf 270359) (lf 270359)) (node (lf 16980091061) (lf 981884780365135916) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 122608700489796) (lf 1990891) (lf 1990891))) (node (node (lf 2885902347) (lf 3342661) (lf 765703202292449318) (lf 2885902347)) (node (lf 3825524745) (lf 810727101253910544) (lf 3825524745) (lf 3825524745)) (node (lf 57729259986953) (lf 963869283820683316) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 1044909887320260616) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389081661512712200) (lf 3473785) (lf 9002857882564526833714) (lf 10035389081661512712200)) (node (lf 133603213615283) (lf 1134990677302935576) (lf 133603213615283) (lf 133603213615283)) (node (lf 12322920481182758518798) (lf 9298276019115222040654) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16980549861) (lf 7231790286609372577804) (lf 16980549861) (lf 16980549861))) (node (node (lf 13745439023113) (lf 878297595318222876) (lf 111056849076298) (lf 13745439023113)) (node (lf 1107986675685179542) (lf 7379481341585722294300) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1761433) (lf 122606686879780) (lf 1761433) (lf 1761433)) (node (lf 68727732084829) (lf 81369229459476) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 1098976173398310948) (lf 9463472261)) (node (lf 1826967) (lf 107214598438966) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 1117004865827602476) (lf 614467) (lf 614467)) (node (lf 2007269) (lf 122609640030288) (lf 2007269) (lf 2007269))) (node (node (lf 24740957921293) (lf 3490127) (lf 7748479278952925855782) (lf 24740957921293)) (node (lf 32438747488267) (lf 9150395787665754980368) (lf 32438747488267) (lf 32438747488267)) (node (lf 1044945627757707400) (lf 9298276005921082507318) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943823) (lf 765686708812726280) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 3539327) (lf 7305793459875714990136) (lf 12013707411)) (node (lf 29140480991253) (lf 9297969744653746339864) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965261) (lf 1004379691844468744) (lf 7583965261) (lf 7583965261)) (node (lf 16577880247) (lf 6272640659568023879692) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805780629) (lf 1116999920441557020) (lf 10805780629) (lf 10805780629)) (node (lf 12416639129) (lf 9150422815860589019164) (lf 12416639129) (lf 12416639129)) (node (lf 67626072629275) (lf 828753595129593894) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056879) (lf 8560054943508725055508) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208302727) (lf 3391789) (lf 1098981670956531748) (lf 11208302727)) (node (lf 1335331) (lf 109964249923656) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 9150422825756193669166) (lf 15369609413) (lf 15369609413)) (node (lf 16577781959) (lf 7231754255613330292744) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479126669) (lf 3539291) (lf 9002812842170206535722) (lf 112710479126669)) (node (lf 1351112876580225060) (lf 927820695592353808) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 129206509461643) (lf 8043699260418551283784) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986896979) (lf 9002839845076273135624) (lf 7986896979) (lf 7986896979))) (node (node (lf 10182836931263069331460) (lf 927848735286345744) (lf 1098979471933538360) (lf 10182836931263069331460)) (node (lf 103915996995733) (lf 900803495874592792) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134419) (lf 1099000913752653832) (lf 14430134419) (lf 14430134419)) (node (lf 16712130805) (lf 7748461250260765179916) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698127515) (lf 7516741676) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393267) (lf 8043708243428550230044) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369933) (lf 122606955659306) (lf 8389369933) (lf 8389369933)) (node (lf 8658067577) (lf 7231970434992514236436) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 286739) (lf 3178765) (lf 846767993437601828) (lf 286739)) (node (lf 103914386186389) (lf 107214061568046) (lf 103914386186389) (lf 103914386186389)) (node (lf 33538661785629) (lf 900818886352863276) (lf 33538661785629) (lf 33538661785629)) (node (lf 942187) (lf 122607895281720) (lf 942187) (lf 942187))) (node (node (lf 684626317392527492) (lf 3391803) (lf 115454895603748) (lf 684626317392527492)) (node (lf 88859811120685952352403462) (lf 9150269686876188377104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118211393151111) (lf 9298059832039456702516) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355080093896) (lf 9002677715489687502856) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11745222791) (lf 3457393) (lf 1044928579018293290) (lf 11745222791)) (node (lf 1425552) (lf 9297861658262689251352) (lf 1425552) (lf 1425552)) (node (lf 112713566560397) (lf 9298122895628379537484) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724936101522781798452) (lf 945830694042075144) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5838921751) (lf 918841536568459288) (lf 9002920942854914785348) (lf 5838921751)) (node (lf 101717107957911) (lf 9298275989428408090648) (lf 101717107957911) (lf 101717107957911)) (node (lf 1540295949585891350) (lf 1004400583371014164) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8255135803) (lf 1098955282677628940) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 7158066364012550996100) (lf 3473689) (lf 93464662720548) (lf 7158066364012550996100)) (node (lf 221199) (lf 107214464221236) (lf 221199) (lf 221199)) (node (lf 516155) (lf 918836583665713196) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 1099000917779185732) (lf 1990819) (lf 1990819))) (node (node (lf 10403029131) (lf 3293511) (lf 7231925408891845099558) (lf 10403029131)) (node (lf 7046897701) (lf 918813493921415184) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874249) (lf 1116991671688364084) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980418765) (lf 6936723444023752441864) (lf 16980418765) (lf 16980418765))) (node (node (lf 9731940489) (lf 3219847) (lf 9002902918560800620594) (lf 9731940489)) (node (lf 8929061901273753084066) (lf 7527055291976643887128) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 999912930287337614) (lf 1135024762163953750) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298276040563618513076) (lf 747674506507878412) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 84626873552489231146975240) (lf 878301993364799516) (lf 115454895603792) (lf 84626873552489231146975240)) (node (lf 31339772813337) (lf 7379508363183486566428) (lf 31339772813337) (lf 31339772813337)) (node (lf 1646745) (lf 122607894986788) (lf 1646745) (lf 1646745)) (node (lf 14020102025499227619388) (lf 1098959680723779604) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 909828284765110308) (lf 13221601413)) (node (lf 2214830105) (lf 900827140340645946) (lf 2214830105) (lf 2214830105)) (node (lf 1663171) (lf 117655261069356) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 122609640112210) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 3227987) (lf 7453367402570055188518) (lf 42334217805837)) (node (lf 90068884532266470469812234) (lf 7600959357463881646096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 58829040082955) (lf 900822187572265018) (lf 58829040082955) (lf 58829040082955)) (node (lf 16040714415) (lf 6789203534629336137736) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 878285499884830736) (lf 8560172056890246201400) (lf 12013756563)) (node (lf 33538930286613) (lf 7600878297068635340824) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843385361) (lf 1004396184519131144) (lf 62127843385361) (lf 62127843385361)) (node (lf 9150697582724241866934) (lf 747674509326467084) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805780617) (lf 107214463729708) (lf 10805780617) (lf 10805780617)) (node (lf 16711622837) (lf 7896107269240841109532) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 1004411579695415334) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093889000144529899582) (lf 7305712375291212873748) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 1044942872669356068) (lf 11208417415)) (node (lf 417827) (lf 113260637323342) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 918829989012013102) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 7748263089678137262088) (lf 1908841) (lf 1908841))) (node (node (lf 918820095555379338) (lf 3375457) (lf 828755795293700138) (lf 918820095555379338)) (node (lf 1433647) (lf 9298122862643030704144) (lf 1433647) (lf 1433647)) (node (lf 8634058123378647646346) (lf 8043708267617806041160) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577896691) (lf 7748479262460251439112) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925139) (lf 107212048302096) (lf 8560172059089269456956) (lf 12147925139)) (node (lf 134702859493557) (lf 7896125281440327368728) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728709) (lf 1004396184787566604) (lf 1728709) (lf 1728709)) (node (lf 16712130745) (lf 7231970430594467725324) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698111115) (lf 138549404860460) (lf 14698111115) (lf 14698111115)) (node (lf 102816351084699) (lf 963856089681149980) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492372788972978204) (lf 1099000916034355242) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1056889) (lf 846758099980615700) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 91264834125860) (lf 1204357)) (node (lf 103914654638221) (lf 819754099167117364) (lf 103914654638221) (lf 103914654638221)) (node (lf 11658900734477227950124) (lf 981883680853491756) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1925349) (lf 1004411581171810364) (lf 1925349) (lf 1925349))) (node (node (lf 900803498022609030) (lf 3522875) (lf 134148203970596) (lf 900803498022609030)) (node (lf 819750800901554310) (lf 7379400270195359711248) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466154191170060422) (lf 918833287546896436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255266891) (lf 828737101985251336) (lf 8255266891) (lf 8255266891))) (node (node (lf 9346855575561) (lf 3178869) (lf 7453313365971596410930) (lf 9346855575561)) (node (lf 63225878454323) (lf 837753097467297816) (lf 63225878454323) (lf 63225878454323)) (node (lf 1695823) (lf 1117004865827897420) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 945830694713180168) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429659287) (lf 981891931351760920) (lf 1098986069003206724) (lf 14429659287)) (node (lf 135802102669463) (lf 900805692213264412) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650899) (lf 1004411578487455764) (lf 16577650899) (lf 16577650899)) (node (lf 16980598971) (lf 1098955282677727244) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 846774590507466788) (lf 2483101701)) (node (lf 1319067) (lf 1116999922052169780) (lf 1319067) (lf 1319067)) (node (lf 1548449) (lf 981894675969933356) (lf 1548449) (lf 1548449)) (node (lf 7047258181) (lf 122608834805830) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3244363) (lf 7305739406784581795878) (lf 13624270987)) (node (lf 1333122668064718884) (lf 79172353753104) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 110514274869385) (lf 9150422830154240180278) (lf 110514274869385) (lf 110514274869385)) (node (lf 16913350860) (lf 8560036922513145774088) (lf 16913350860) (lf 16913350860))) (node (node (lf 1204243) (lf 3441021) (lf 1098976173398556722) (lf 1204243)) (node (lf 1482805) (lf 6715425574329711493144) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 122605479125012) (lf 5436465229) (lf 5436465229)) (node (lf 8121147447) (lf 882782497342259212) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598984) (lf 918841536836894748) (lf 134148203970640) (lf 10330428900450345598984)) (node (lf 66524279136281) (lf 810733702350274588) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794139) (lf 122609103093796) (lf 1794139) (lf 1794139)) (node (lf 16980599029) (lf 7231871355800711905300) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 2617319431) (lf 3424553) (lf 1044936275599491108) (lf 2617319431)) (node (lf 270361) (lf 1116994973108994106) (lf 270361) (lf 270361)) (node (lf 11953832472922519257092) (lf 136347495825452) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7986798663) (lf 134155384815708) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000834017453136398098442) (lf 3359063) (lf 8560181054193896308774) (lf 81000834017453136398098442)) (node (lf 1053937981793255562) (lf 9150485859658302554128) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99739700883462732043010058) (lf 8043699252721969889338) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723048) (lf 8560090965708674318344) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1220629) (lf 783715955024183312) (lf 909828285973217336) (lf 1220629)) (node (lf 64325255864341) (lf 7527109335172172431384) (lf 64325255864341) (lf 64325255864341)) (node (lf 63228026216531) (lf 1004410478170505224) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440295481) (lf 765688907835981836) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269787) (lf 109964249595948) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 9298059818845317169180) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126021967331868826) (lf 122606687322150) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105567) (lf 6936804515414115024916) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1122313) (lf 3522863) (lf 108857825738788) (lf 1122313)) (node (lf 3557138469) (lf 1117010368419266646) (lf 3557138469) (lf 3557138469)) (node (lf 47834057990151) (lf 9298276001523035996206) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121032805) (lf 666607514057605128) (lf 8121032805) (lf 8121032805))) (node (node (lf 3154255887) (lf 3490145) (lf 7453331375972059414570) (lf 3154255887)) (node (lf 11142328850567594852390) (lf 9298275985030361579536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132727140427) (lf 963880278936961096) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577880275) (lf 7305793433487435923464) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626117) (lf 89620398571544) (lf 103360267681852) (lf 99516339626117)) (node (lf 1098981675520925874) (lf 9298077831044803428376) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14161584277) (lf 1004410478438940684) (lf 14161584277) (lf 14161584277)) (node (lf 136905641238713) (lf 9002857861673805905932) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944730714125) (lf 878301994572759086) (lf 15944730714125) (lf 15944730714125)) (node (lf 846779546229620890) (lf 9150566931048665137180) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8657805393) (lf 1004411580500721714) (lf 8657805393) (lf 8657805393)) (node (lf 2105593) (lf 9002893894868871446548) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 1098969576328445988) (lf 1204359)) (node (lf 846764701413228692) (lf 900818886352986164) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 103916399665309) (lf 900819985864507436) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925351) (lf 122608163717180) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3178821) (lf 6936741474914936373286) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 8043483056850111528976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 927840486801653812) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925323) (lf 909801896485879816) (lf 1925323) (lf 1925323))) (node (node (lf 10035172900632860393480) (lf 3252619) (lf 7231970451485188653106) (lf 10035172900632860393480)) (node (lf 92487031319405306755432466) (lf 963853888912719896) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028197556295) (lf 9150566958536455831630) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980582645) (lf 9003056017858387312648) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642887) (lf 1135014318682636312) (lf 1044943972181082182) (lf 14429642887)) (node (lf 135801968320663) (lf 981870486713892892) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 81370034987028) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250171) (lf 828743699055018004) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 97861903990820) (lf 4630618117)) (node (lf 1269911) (lf 927848737836482614) (lf 1269911) (lf 1269911)) (node (lf 140750106329248) (lf 927853678659469356) (lf 140750106329248) (lf 140750106329248)) (node (lf 6778560549) (lf 1004418179181199434) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 8560118003799113007142) (lf 7453250302387237781643)) (node (lf 32438747504683) (lf 7527082309176361648144) (lf 32438747504683) (lf 32438747504683)) (node (lf 15638012101) (lf 7600977392753112088630) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 6936741458422261956616) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570256915) (lf 3383707) (lf 846777890384609336) (lf 5570256915)) (node (lf 64325255864371) (lf 7600869289869380583448) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465169) (lf 122609103093823) (lf 5436465169) (lf 5436465169)) (node (lf 16712130791) (lf 945832893064970252) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893333) (lf 981891931620196380) (lf 1099005860212703324) (lf 10268893333)) (node (lf 8120639513) (lf 7527091322972686172188) (lf 8120639513) (lf 8120639513)) (node (lf 67626206978123) (lf 127558314950692) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980549821) (lf 6567806583544469602324) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4764917767) (lf 3244331) (lf 909830483788398628) (lf 4764917767)) (node (lf 1319069) (lf 927851487487967304) (lf 1319069) (lf 1319069)) (node (lf 13758963909) (lf 7600869301964008489006) (lf 13758963909) (lf 13758963909)) (node (lf 15638257863) (lf 6124949611188743929864) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787531) (lf 3359067) (lf 91265639776294) (lf 112709673787531)) (node (lf 24741897609229) (lf 918813496337596432) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509478091) (lf 1116994970223247418) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657395039200673872) (lf 7305739390291907379208) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 10182728842672787832836) (lf 837759150552727568) (lf 1044936275599687736) (lf 10182728842672787832836)) (node (lf 64324987297813) (lf 7527172385566955733016) (lf 64324987297813) (lf 64324987297813)) (node (lf 12470404365078690807826) (lf 1004418174752014344) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872528070710259515448) (lf 6936804511016068513804) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107389979) (lf 117660831105068) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 918820093407363100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369947) (lf 1004406082405629994) (lf 8389369947) (lf 8389369947)) (node (lf 2023663) (lf 828743700665794580) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4899086345) (lf 3309875) (lf 945866977925742628) (lf 4899086345)) (node (lf 6778429477) (lf 136352529055856) (lf 6778429477) (lf 6778429477)) (node (lf 98531217821732469624815622) (lf 837768494254080052) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032777) (lf 6789068426640514777096) (lf 8121032777) (lf 8121032777))) (node (node (lf 5301723143) (lf 3260771) (lf 7453367404769078444074) (lf 5301723143)) (node (lf 11745452175) (lf 6862891440528599253016) (lf 11745452175) (lf 11745452175)) (node (lf 51132458688525) (lf 1117002666804641864) (lf 51132458688525) (lf 51132458688525)) (node (lf 16309182643) (lf 9002893888271801679880) (lf 16309182643) (lf 16309182643))) (node (node (lf 6641530511650192507012) (lf 810737553325326360) (lf 1098981670956793916) (lf 6641530511650192507012)) (node (lf 1098981675520925844) (lf 9298086838244058185752) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 2007189) (lf 1004418175020449804) (lf 2007189) (lf 2007189)) (node (lf 17249018041) (lf 882782498953134092) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129237020685) (lf 918841538044854318) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126002723126591642) (lf 810743593928343596) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 193522637176864) (lf 1044957721042681906) (lf 193522637176864) (lf 193522637176864)) (node (lf 3227907) (lf 1044916484390387732) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3326211) (lf 765703198936973348) (lf 90119)) (node (lf 85837127663781805736280084) (lf 981880387217866798) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 1116988373152940076) (lf 33539064438813) (lf 33539064438813)) (node (lf 942181) (lf 1004413779926663224) (lf 942181) (lf 942181))) (node (node (lf 84122371432581) (lf 3506487) (lf 6174670884) (lf 84122371432581)) (node (lf 3691307015) (lf 7526956208386795044880) (lf 3691307015) (lf 3691307015)) (node (lf 118210990497927) (lf 8043681235024925491252) (lf 118210990497927) (lf 118210990497927)) (node (lf 136355080093924) (lf 7748299118475156291592) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 13892722831) (lf 3375473) (lf 909820588586516522) (lf 13892722831)) (node (lf 131403384938639) (lf 8043483061248158040088) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 927853680941187148) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727597867061) (lf 9002902895471056437256) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838675991) (lf 878304192119652376) (lf 909834882237677636) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 9298140881439586730008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 122605478903828) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615707) (lf 8560199054298754662412) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1597579) (lf 3375385) (lf 891806189405683748) (lf 1597579)) (node (lf 270351) (lf 963877534721294388) (lf 270351) (lf 270351)) (node (lf 16980091037) (lf 100063074762796) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 1004418178778546244) (lf 1925315) (lf 1925315))) (node (node (lf 5033385995) (lf 3162439) (lf 8560054953404329705510) (lf 5033385995)) (node (lf 7046897703) (lf 819734300642869264) (lf 7046897703) (lf 7046897703)) (node (lf 57729796874309) (lf 9150548929844295155764) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250155) (lf 1098953083654012936) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956877) (lf 3506553) (lf 882803388868755506) (lf 9731956877)) (node (lf 133602945163411) (lf 6641611576436974796824) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405532717255) (lf 981902374027870294) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664461493) (lf 666609716033650700) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759301641) (lf 810737553593761820) (lf 1044946171204337738) (lf 31337759301641)) (node (lf 1107986125593821334) (lf 7527055294175667142684) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711868617) (lf 122606955348004) (lf 16711868617) (lf 16711868617)) (node (lf 70926889558109) (lf 945837291111481364) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 846777889042399268) (lf 10000343173)) (node (lf 1826959) (lf 1116992774085738550) (lf 1826959) (lf 1826959)) (node (lf 680003) (lf 113257214492716) (lf 680003) (lf 680003)) (node (lf 1876165) (lf 14966030416) (lf 1876165) (lf 1876165))) (node (node (lf 42333143965709) (lf 3211601) (lf 846767995585265702) (lf 42333143965709)) (node (lf 58827831894059) (lf 9297969740255699828752) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 7527172404258653405242) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 765686709618032648) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 10939293740) (lf 7453367412465659838520) (lf 14161191059)) (node (lf 64324987412517) (lf 6863008534118911098904) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 1004384089891045384) (lf 5436448785) (lf 5436448785)) (node (lf 16577781975) (lf 6789149493632830849036) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094446217) (lf 1135014318951071772) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622839) (lf 9297996768450533867548) (lf 16711622839) (lf 16711622839)) (node (lf 12765696388745191374874) (lf 1004403883113906214) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007735) (lf 9002776801278559600660) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13355786375) (lf 3457325) (lf 891820483057057828) (lf 13355786375)) (node (lf 303139) (lf 1117002671837872200) (lf 303139) (lf 303139)) (node (lf 13758931077) (lf 7527172397661583638574) (lf 13758931077) (lf 13758931077)) (node (lf 16577781927) (lf 7305541231908302716936) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 3277149) (lf 6936804527508742930474) (lf 112710479093893)) (node (lf 1351104630041640972) (lf 9150512881256066826256) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478226456770) (lf 918844282663174216) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255332435) (lf 7231970428395444469768) (lf 8255332435) (lf 8255332435))) (node (node (lf 10268876947) (lf 963877532305375248) (lf 9003056044246666379320) (lf 10268876947)) (node (lf 134702859460787) (lf 9150485864056349065240) (lf 134702859460787) (lf 134702859460787)) (node (lf 16309248211) (lf 1004384090159480844) (lf 16309248211) (lf 16309248211)) (node (lf 136905775554745) (lf 828739303424589836) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627475) (lf 13087146028) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 927827292662120476) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241755165) (lf 1004418177033715754) (lf 6241755165) (lf 6241755165)) (node (lf 8658067569) (lf 7305757411287486660628) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 882796790993436708) (lf 77978150488493595035746308)) (node (lf 103914386186381) (lf 1116988376039227438) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810925) (lf 918833285130780716) (lf 68723570810925) (lf 68723570810925)) (node (lf 876579) (lf 1044957721445335096) (lf 876579) (lf 876579))) (node (node (lf 7379382255801213173892) (lf 3440955) (lf 1044950569250865188) (lf 7379382255801213173892)) (node (lf 100617059360903) (lf 9297843639466133225488) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489772093634) (lf 7600977391653600460852) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136355080077512) (lf 747672307484622856) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 13892706439) (lf 3482023) (lf 8560235099588448108586) (lf 13892706439)) (node (lf 1466419) (lf 783709901133545496) (lf 1466419) (lf 1466419)) (node (lf 13758980237) (lf 981896876469731404) (lf 13758980237) (lf 13758980237)) (node (lf 13724936103172250566708) (lf 74772965359624) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10268893331) (lf 927848735823216664) (lf 945863679390908484) (lf 10268893331)) (node (lf 135802102669491) (lf 783712100156801052) (lf 135802102669491) (lf 135802102669491)) (node (lf 1540295949585793046) (lf 1004403881905946644) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16980599027) (lf 8560235083095773691916) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1089541) (lf 3490073) (lf 1044928579017981988) (lf 1089541)) (node (lf 188431) (lf 1116991671687872547) (lf 188431) (lf 188431)) (node (lf 516151) (lf 102262098051116) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 1004413780866187334) (lf 1597603) (lf 1597603))) (node (node (lf 11476770955) (lf 3424585) (lf 9002812839971183280166) (lf 11476770955)) (node (lf 7046733833) (lf 927820693310373904) (lf 7046733833) (lf 7046733833)) (node (lf 12101532530700077023240) (lf 1135006070466281524) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 138554170441932) (lf 747672310303211528) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 10805715085) (lf 3375485) (lf 9002920932959310135346) (lf 10805715085)) (node (lf 8929043885775664726162) (lf 783709905562746904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978770998050958) (lf 1135026961187209306) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023543) (lf 765688905285795852) (lf 2023543) (lf 2023543))) (node (node (lf 10330320810210796666888) (lf 837759151358033948) (lf 1044950569250865232) (lf 10330320810210796666888)) (node (lf 66524279136309) (lf 7527082315773431414812) (lf 66524279136309) (lf 66524279136309)) (node (lf 2039961) (lf 122608163455012) (lf 2039961) (lf 2039961)) (node (lf 114852675792889672658288700) (lf 6567788569145960087572) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 101160438923300) (lf 13221666949)) (node (lf 2214830097) (lf 927848738104918074) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 1117010363385823276) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1044957723190165586) (lf 7047274567) (lf 7047274567))) (node (node (lf 80999653353768227677749252) (lf 3277139) (lf 882796791798988838) (lf 80999653353768227677749252)) (node (lf 129204361715851) (lf 7896107262643771342864) (lf 129204361715851) (lf 129204361715851)) (node (lf 58829979639883) (lf 9298059835337991585850) (lf 58829979639883) (lf 58829979639883)) (node (lf 1076488969238724782) (lf 6936777487219280986120) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161240211) (lf 878287698908119056) (lf 891813886658396216) (lf 14161240211)) (node (lf 64325524332597) (lf 819738702581776408) (lf 64325524332597) (lf 64325524332597)) (node (lf 7583965201) (lf 1004400582565707784) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 8560036924712169029644) (lf 2039929) (lf 2039929))) (node (node (lf 12416458905) (lf 100066497314860) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 8043681221830785957916) (lf 16711622809) (lf 16711622809)) (node (lf 138003407790235) (lf 1004413778718703654) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 801722102901522452) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355901063) (lf 3408175) (lf 1098986069003108388) (lf 13355901063)) (node (lf 1368227) (lf 113262784806990) (lf 1368227) (lf 1368227)) (node (lf 47834058006599) (lf 9150503890549486485550) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161895) (lf 630578720796672008) (lf 7584161895) (lf 7584161895))) (node (node (lf 918820095354028164) (lf 3408225) (lf 8560118005998136262698) (lf 918820095354028164)) (node (lf 25841409253391) (lf 9298140877041540218896) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634058124478159274122) (lf 927851481917931592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 846751502910849032) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537345173) (lf 1116999919636250640) (lf 9002893916859104002108) (lf 10537345173)) (node (lf 134702591025301) (lf 8043699234030272217112) (lf 134702591025301) (lf 134702591025301)) (node (lf 2007251) (lf 1004400582834143244) (lf 2007251) (lf 2007251)) (node (lf 17249018101) (lf 846753701128798220) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698373275) (lf 810743601377476654) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109995) (lf 9150548916650155622428) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 1004403883919212594) (lf 1827035) (lf 1827035)) (node (lf 1056881) (lf 8560136008302017871892) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 945847186716147748) (lf 1335429)) (node (lf 103914386137229) (lf 878301994975412276) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107381) (lf 98963563118636) (lf 12685107381) (lf 12685107381)) (node (lf 1990885) (lf 1004413780195098684) (lf 1990885) (lf 1990885))) (node (node (lf 900803498022609028) (lf 3178813) (lf 1099005860212703268) (lf 900803498022609028)) (node (lf 1035927981531652258) (lf 7526974222785304559632) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8486466157489704943750) (lf 9150503893848021368884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 846751500763168776) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361898509) (lf 3277173) (lf 828760193340211250) (lf 44531361898509)) (node (lf 32439284424723) (lf 900803493190008856) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523139655) (lf 9298276018015710412876) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664576181) (lf 8560235080896750436360) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159251) (lf 107212585173016) (lf 9002956971651933814852) (lf 12282159251)) (node (lf 100617327796375) (lf 918820090991181852) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650887) (lf 1004413777510744084) (lf 16577650887) (lf 16577650887)) (node (lf 16846315739) (lf 9003056020057410568204) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4630585349) (lf 3473693) (lf 882803388063301668) (lf 4630585349)) (node (lf 1319063) (lf 1135014320561684532) (lf 1319063) (lf 1319063)) (node (lf 2105533) (lf 109958679560236) (lf 2105533) (lf 2105533)) (node (lf 7047258149) (lf 1044957722384859206) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3260747) (lf 7453313359374526644262) (lf 11476885643)) (node (lf 1333122668064718856) (lf 1116971880478507024) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 15638012103) (lf 7527172402059630149686) (lf 15638012103) (lf 15638012103)) (node (lf 138554170441932) (lf 9002758780282980319240) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 3422724115) (lf 3506557) (lf 1044932977064902706) (lf 3422724115)) (node (lf 33538930286643) (lf 6862999526919656341528) (lf 33538930286643) (lf 33538930286643)) (node (lf 5436465225) (lf 14965792804) (lf 5436465225) (lf 5436465225)) (node (lf 7986896983) (lf 891789696731217932) (lf 7986896983) (lf 7986896983))) (node (node (lf 10330428900450345582600) (lf 927848736091652124) (lf 1099005860212703312) (lf 10330428900450345582600)) (node (lf 3825639449) (lf 9150395794262824747036) (lf 3825639449) (lf 3825639449)) (node (lf 51133398278219) (lf 14965932068) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598973) (lf 747678907372978196) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 1098979471933243428) (lf 4764803079)) (node (lf 270353) (lf 1116999922454822970) (lf 270353) (lf 270353)) (node (lf 97926681079912863791333380) (lf 138546787516460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1099005867393450088) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017453136196747268) (lf 3424599) (lf 909818389563260966) (lf 81000834017453136196747268)) (node (lf 1053944578863022218) (lf 9298059812248247402512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99740291179273090748661770) (lf 918836586081779770) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792662138960) (lf 9002812823478508863496) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 15944596496403) (lf 810737552788455440) (lf 8560199078488010473528) (lf 15944596496403)) (node (lf 33538661720085) (lf 837753101091291160) (lf 33538661720085) (lf 33538661720085)) (node (lf 50033618214931) (lf 1004411577682149384) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926621122665) (lf 765688908641288204) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959660571) (lf 112161125400620) (lf 3959660571) (lf 3959660571)) (node (lf 67624059232299) (lf 7600977378459460927516) (lf 67624059232299) (lf 67624059232299)) (node (lf 1126021967331803290) (lf 1044957720237375526) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056439) (lf 7231952420594004721684) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1677795333) (lf 3162419) (lf 1044943972181000228) (lf 1677795333)) (node (lf 3020201989) (lf 119859854573658) (lf 3020201989) (lf 3020201989)) (node (lf 56630687883271) (lf 7379517383576880857140) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642313) (lf 6124985639985762959368) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301739535) (lf 3514795) (lf 846770193803214890) (lf 5301739535)) (node (lf 11142328850567594852366) (lf 702645107706527768) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388921869) (lf 981894677446475848) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577880243) (lf 882780299124572168) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 107212584615960) (lf 1044938474622943292) (lf 10537312389)) (node (lf 9002857885867424759956) (lf 7896134288639582126104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443400341) (lf 1004411577950584844) (lf 16443400341) (lf 16443400341)) (node (lf 16712114361) (lf 7305793435686459179020) (lf 16712114361) (lf 16712114361))) (node (node (lf 18143888187405) (lf 837765199141748782) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126003273486450858) (lf 1116978477548830748) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6241787937) (lf 1004413779524010034) (lf 6241787937) (lf 6241787937)) (node (lf 3162371) (lf 9002902902068126203924) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 801734195516096548) (lf 1335431)) (node (lf 846764701413228684) (lf 900827139937992756) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139100906021045) (lf 918834384642424876) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990887) (lf 1044957721713770556) (lf 1990887) (lf 1990887))) (node (node (lf 5033271307) (lf 3195205) (lf 7231889380094826070054) (lf 5033271307)) (node (lf 3825524773) (lf 702640714223419408) (lf 3825524773) (lf 3825524773)) (node (lf 40136939708425) (lf 9150512901047276126260) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925291) (lf 74772159692808) (lf 1925291) (lf 1925291))) (node (node (lf 10035389073414974177288) (lf 3375481) (lf 846774591849726002) (lf 10035389073414974177288)) (node (lf 102816619602099) (lf 981868287690637336) (lf 102816619602099) (lf 102816619602099)) (node (lf 43435743043599) (lf 9298140911126400680014) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028021) (lf 666609713080860684) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429905047) (lf 89620667007004) (lf 1098987168514834502) (lf 14429905047)) (node (lf 828762948696850582) (lf 85769423519772) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9076798001593970114710) (lf 122605479362580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 846758097832935444) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 945853783786012708) (lf 2483200005)) (node (lf 1269903) (lf 963877534855512118) (lf 1269903) (lf 1269903)) (node (lf 1597507) (lf 963882476215304236) (lf 1597507) (lf 1597507)) (node (lf 1908965) (lf 122609103241290) (lf 1908965) (lf 1908965))) (node (node (lf 1155085) (lf 3408207) (lf 9002839861568947552294) (lf 1155085)) (node (lf 58827026571307) (lf 7600869285471334072336) (lf 58827026571307) (lf 58827026571307)) (node (lf 13490495625) (lf 918834387058524214) (lf 13490495625) (lf 13490495625)) (node (lf 7584210991) (lf 7231889363602151653384) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570453523) (lf 3408255) (lf 846777891189915704) (lf 5570453523)) (node (lf 33538661834789) (lf 8043591147639215128600) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843434513) (lf 122609640030271) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130775) (lf 76971988254732) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893321) (lf 89620667564060) (lf 10268893321) (lf 10268893321)) (node (lf 12416639157) (lf 9150404801462079504412) (lf 12416639157) (lf 12416639157)) (node (lf 51133398212635) (lf 134155384815652) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975676) (lf 6789167512429386874900) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4765048839) (lf 3309867) (lf 103359462211620) (lf 4765048839)) (node (lf 10805780625) (lf 963880284506996808) (lf 10805780625) (lf 10805780625)) (node (lf 112713432342661) (lf 9150395804158429397038) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 6272523563778688778248) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093899) (lf 3391835) (lf 1044926379995037734) (lf 112710479093899)) (node (lf 33538124898317) (lf 9150503874056812068880) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813212455051) (lf 9298276008120105762874) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990771) (lf 828737103596027912) (lf 1990771) (lf 1990771))) (node (node (lf 10182836931263069331474) (lf 878304191582781456) (lf 1098979471933440056) (lf 10182836931263069331474)) (node (lf 103916265447603) (lf 7600959361861928157208) (lf 103916265447603) (lf 103916265447603)) (node (lf 12470512451469747699730) (lf 122604674056200) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872496543863466164280) (lf 7231952416195958210572) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537361555) (lf 119857706909740) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 9150503880653881835548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869853) (lf 1004410480452206634) (lf 6241869853) (lf 6241869853)) (node (lf 2023647) (lf 828743701471100948) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4899151881) (lf 3326259) (lf 111056849027108) (lf 4899151881)) (node (lf 88255274414894044026257412) (lf 138549404860528) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118211393167559) (lf 9150422829054728552500) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205487820872) (lf 6936642379230459625480) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5301985295) (lf 3309923) (lf 882798990822244394) (lf 5301985295)) (node (lf 16040452267) (lf 7379400274593406222360) (lf 16040452267) (lf 16040452267)) (node (lf 51132727140421) (lf 1135017065582559304) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224480056519836713138) (lf 7453376393276635529224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 878300893584719896) (lf 9003056046445689634876) (lf 1237015)) (node (lf 1499191) (lf 8043744270026546003992) (lf 1499191) (lf 1499191)) (node (lf 16443285653) (lf 76971988475916) (lf 16443285653) (lf 16443285653)) (node (lf 16712016057) (lf 8560172032700990390284) (lf 16712016057) (lf 16712016057))) (node (node (lf 51131384569877) (lf 927837191689322542) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 819750793317302316) (lf 1548349) (lf 1548349)) (node (lf 1585337443753263136) (lf 1099000916571226162) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3260675) (lf 1098959680724140052) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p39247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7216bc27105ad0cae139832a865f09cc197456b889e15aa14ac26f0529125622584948b3f17c42cf433384e60cca196c27306590cc6139833085b309c416c44978896125a249c44b0925123e225848e8923112c24844eb889a13aa276c44d09d917662f785d88bab17bc2ea45d38bde174a2ebc5ef0bad471e22691c6a567112c96f43c987924b5a945c271251518be31792b2844709cc11153038dc21eba980c047255205f297fc6410e594bf609b831b24ca058a97dc1b125f323c4415c92310554bde12780c5239a08b410142998cd20a6241fc83f04654bd693b8458a5e7187c39648559246215246cc8f711b1220e4918882a5e34bac38552ef8e164bb622c92eb91462462974c13725694b9e17e80b305a9214e9258852a5cb208c48c52e38cce197c3c052e183da47e2183c7e3060e092296fc0710cd2125a96ec2730f2a1e3c19952db821a042401644598882116296cc6210042490296bc74125ab064c1d1524d8a8a4932969c7930f7d4b460eb8206a59f07b40808248a59b18fc34552cb84a223e4103883b913620ea964c25f03a54b1e3ca83f6a58b197c34552c383260e7a960c8f11243248c49052bf9de239c40fd8e8aa5774aec95f81ff0402396295fce8903f639ba95ec65f0d0d4aee73f8e6303fa3bba95cc065008e023295bc2fb05a54ad6220804102c249dc22c52b38c42008414d52b1846a08f40e9486191322182957c23b048a074a951d2a304b208f410e52ad8032008404652aba54a4a9a954c01d01194a9e032829aa54b199c33187e2863709b418d52a384b2074a950c79507f14a7e3f9843ca53b011c0e48092a5370e940c9819b01254a668c2918d0a2e465294bc26f0cbe0a5a94ac26123cb109421e486da3ca21b2949c0f505f14a4612d842125194a3e3ca83faa51b078c10f528b8d5202ec16b52898fca1c1c3d75283a5060b32164c26b013a0b22943c6cb0d8e18c2166c26b013a0b32942cacb1792031461851898a06140427b9188a507216c40648b9888a1a5c45c928184d602a416648a391d6228a903c139007e0d74907920702c1208e4758822a4ff18ec464892b122a49f61de870aa4f719143de872ca4f3110428281fd2426489c93bc8a5104b226441252758c3a187c3d051d78cd2475a939c63f0cbe1e42938c7d90fae0a441d3926f84860c22404c6bf101149b635f843101ea0bda484c93112662422935c6bf0db149a63f7854f0bfd499e42d8846a4cb21dc40f52638f221fc43f15261889617cc2f884968ed71dac3bd87e2a4bf0c2405a811109d5497605482ca90ef24ac43b525b84be49660838132901705442b54387885e0e1a040c03708ae0204405889ea4af00dc22b5255889601ac0888496853309bc03883030531494e1c591d6a4a302c4274524f83ca0784274524d8a9e14ec56c524b927a21b2924c5ff040a491e4779245926620ca916c7352459490e8f288bc8f231e443c7863081e32e5c2ef8c4081db03b400980f0a48309bc14c523f816213aa8ebc26f23ad48f632087750d0d48ee0ec85c8a4731afc36d52378d7e0a0c17c452f8be604442975235816213b2919c7970ace1752918c63f245f1a7435948f591ee23d2916c42f05061afc17c822f071148ae3c681dd07b948a638e87be84471bf40a8832e8443088411a8222a44f0d2409b8162a44b195c02f847c901724b44055223913a1162910c8d5127a209a90fc7f91139114e2208452a43b011409680eaa43707cc0b1521984ce0d6416d827e88b7110422d521781d2082c10882488257085409580e89003200448b870ca42b1d2c0cf83a2916322c4495889ca42718e4020845aa42304e40b1520f8c760d7413f520d84a208cc2fe883d127a23b2905c4470dc204e42b0520982c6481e4258821920a2082902c04d08d5480e0c38733036a1d84900c82f11ee249a8ffc4c3012947f621781850e6a0e248fdc761110224f448f51f98f26175204bc0af01d1025604b8011012947de3b487790fc547d60a08249037605f23cec79d07ed47ce05782fb05a947c60be8023028204bc074414182860504124452f8d9a14ba8f7c5f30d9a14ca8f6c06f0059472e1398369239547ae2f9852e915b23ac45651e985f60c328f3c7cd0db624ec8f2c93d120d478648a88a7925622c23fcc7f9114d001600280030686478242dc92b10b5478e45488b2832b065412448cf9002233a481c64f08f51fee3fd8902a3c30f54371831c90f7200443d48a98ff622a245cc4d710be201640288b890f3072c0be48519256214242ec879123a21728efc125103323cc35cc90f103106660cc819d00591ad635c86150d6947760cd81970059476e0c8818f005947663c981e50ba9475e038829aa3ab17bc26d852ea3a708c4116878907be1ec48e8c88b127a24ba404c8f31012243436c51cf86c2051419751cd818a04728e5c1450de60cba8e4c237047a087a8a3d147229613ec8aa514789fa14148a351c783c2079427651c58c661d6438451c3847208fc10f5165a2ca0d648294337866e470c8e390650672449219bd1c5069e0cdc1a59044a38f0cf41a99034a387470c8e2d1c506860d6481951c5a0ae0cfc88d51c3a08e444c1a39142a383153c56551bf8a8e2b4a22ac44108a900c68df91c1006200d478f51c1a37e39d401d8e58a37f00cc01c803f1cb5) (ReplayFast.packedGroup 6 0x1904345534384a20ffc2a085fb268323bc922841b183231fc066933f83ae082299ecbb7023a4cd42f38c970f7a1aac60c8c8b192e11743d1841b061631fc1698c5f057a4094818863908a64bac3875335976e047499a933b9832106c1858c7f18be0af435582d320594ce605880eea66b325c60c80cd266a09441ff841b18fe32b40eb87ef266f082492385fea66b151465653338f26175a996c7f711394c869228828a52708bc0d7411d9962047499092930fd217942ee8c97195207949968b4304b205bc10d80bf01ca2b1403e82570a964cc6092932f8d7223cc300532d8fd201fc12a932d158a152c30088f111e620ac35c8125024602fc11781af04ba055410d532d84aa1fa41858cad18be15244a2932ba63a1802949d321023a32c41ff8419183231fc3c487e925262b142a5825725c217fa994c22d07bd4c9e0ed8090a64b1e243d8532199622edc2f49320a6471af436d5321976e047465887e904a24c84562854b00fa17fc60c88f3018a1ae409253218fd20c2c6568c5f0a92251498fc5ff263b23d4488531b8a9232b217cc6c305f14c6632f92a6a607048c40ec81d0db51e163c385c68cdf13ec835411d991616b4219811d0cde2d0c2d68c8a8cdf32c45db82510bd21fa4337878519160ffc2d085fd194e23c447781870e6e235c48b93030b194c5e48b88eea62b2064091531381ca086a988c7870f614c3e451884290c32184422530d91fa23b2985c1e519514c2640388eca60f01e40628124a467125c262466f991616b4219866f023b097420c8c8b196228d45188b43260e09542f285dd192e32a42f781e525562b1408e81db011a0114023821a83b701840318248823b01e464585a1194e061c0f285ef192e117463f842d03e628d45188e991d2a0ec463c9233043639d405f80df01ce01048ee8455049222940798825023a058c40b81db100d48ce0f2923302ee05ac2b883310baa174c3eb84e323ba0e8a955c1e501ca4aac099821b0202040c0bb816b00594c1e20c8c7f0f1230641ff9293158a094c982c7e925cf17f4970c8ef259f245c3d852b79006210a949d2930fce32b2955c1e508ba04b404280890436144c0b584e300594a4e3c4830b18be0af417287b110d624e293fc63f0d0d19be64585ad0cdd477e2a791df24d128be11989009283048436c881d903a244a337ca2f176e32c42f48075168632c45db824d07fe1fa42fe88ef11e6491443289170d7224343378ac5183203144a0822d041149e602280e91467006c0464a2f968632c45db85e9049a0ffc3f485fd11de23cc4328917121a19bc56280791d451ece31c92ee8cdf28cc517830b18be32b460c86bf05ca1ecc36a82bf0c661c2c33789050c2149ce31f92bca4bf037c016525d8f0e48ea92bc0f7024549263f4922d8bd217f2914c3df112a23e2913c1510dfa0cc2911c935105606d290cc639244547c602591f0a42f012c90b520f84de4aaa903c35324fd47f612892488103110404051f3889a497a8e6c3b3245925163f3926a92870ed48fe4941849e473249fc5ef259d22e605488b8927b09bc95b493388624a4a498c26f24e524b613392069257110492b4923808249e248ec69724b9240e2218902921f00fc90748f78c764862095c045025523ae020922691c71fc4914489b84e247ca17bc43105ed0b2e13582ca88f3110c23c447d888611f21c4c42f07110a36134828c85f310c417c44d7888a135a17ac43105e909fe133827e863b09b418e44578882115a2afc4470abd11ee221847a8ab7111c2ad455d888e1572420c89b1081225644d88949113226c4444875913621d2435c89b10d5216644d8858903b226c40e423391ee08ca41cc8f71071231647b88c4913323dc471481b91ee206a417c8f7105d003e44c800e909f226442748159132205243fc89910fd200e475880291d323ac474481391d6204a468c8eb11a12436487890c9187243c4614871921e21c2433c90f10cd215e487885691af248c46b48af924622ba48bc9331261237e49988de917724cc45d488d92662232432c93310c923f649e88fc900f24f440348dd927a237246ac93d11a922f649e88bc911724f44454881927a2202482c905122d239e48288e6916b247445a480f923a203a463c92d118d23ee49588fa8fef24ac3fb48c9925623223e6c9450f9924ee49f87cc9203250c3e648ff92821f3247ec93b0f99184647e861091f723ec308484592021842421c8ff0c2108ce421823290832114119483d908208ca403c83d0465003e403800e9007200c00747ff8ffe003a3fec7fd001d1fde3fb800e906709442ff88ef126620cc0eb820712621e243d788ed127a222c1a483dc87b710b41ed43dd885a0f721efc42d07bd135622284d489b3111426c44d3888a134a2b0c4470ac14b7e13892e6a5af17bc97051f98bde47e2953c26f254d4a460729290a52b0f2c94a52538cd2494a934c25724d14a0634b9280a49f11349275251889a4942405c6fd101548d62269234a4271104909522b885a48aa91fc44d247d48962219224a40b112490252338bde48ca299c5f30a650b4613882d085ab09c416a42d384e20b4a235c44908d517462f785d089df113427744e9889a13a2273c44d09cd473e13991ce8a5b17cc296452b8be614aa298c5f30a610a6e137829a852f09bc14b429d84de)) (q (ReplayFast.packedGroup 6 0x87c63f81e1276547d665887c5102e096c656830b18be251448888f50fce4e942fc4e1985b63cea40bc817192e2edc65687c504a249aa40bc817176e1f141288c191c32101c63f830b0f2a32b462f87ef0d7e47d436c891111ea17fc2ef8ca90a1e4dc28fac7c518322edc70c8cad0616317c35f88170fde101c63f87950fe6094408e86d9122223d42ff85df040207fc3df8ca91e4e07bc2bb85d4a3bf0b5416886a926e138663e28817023a38640968eeb20be0a8415790c322ee1ab495e4e198f8a3064656830b18be1afc40b87ef023a098c94f8e19176e09447b786d90d56244448388f52496417c2ff82dd0bbe07f487b936919523fac169813303de011c8fa481799622edc08e8c19082617a48ba458b830e18042c588d711e11f169db80bf260e4b84562811d04ba1fcc65687c527624edc40b91df19594f468ed91dd07a11f163f787c4a763325c2ed8ca926ff17bc9d8481798be32b4562930725c2095c9db80bf01ea048440b924b183204749bf926d18fe0aec9dd53b7a76e32b29d9d3b3057a0b447aa53b78fde0474970930704ba4a7c9db8ac4a76731fc60c811d18be0b4415e902b05c243da9accf111d3e0a8c75752e1995a32c43f48ac525c202fc9d98c5f0f8a17942ee9359192d1f1612b87c50bfd4b866588cad0fd22b1412b930704ba4e942ff88f3121a306408e86d90f924b84204928d18fd4c1e9838caca79f143c2975307a79e0c3407691df958a1fbc287852f260d1f168ef908711e60abc3e253cfa79e32c460c8bb7023a2b140628f6f080e31fc3ca87f31f121efc2ef81ff19523c9c0f7857723f14f3e5db8cad18322b149a4c4132691237e46f88eea79b094c03c8122a79703dc09053c9a702116243dc6bd01ee25023ffc8d511da18020c0c18303020c6c43d87fea72f075c9cb53c78d7e48dc43686d8a78b077c0f0802ca61704742ed930aa4d71fbc2f385ff11e62434185926b18bd4e5e2059396a78706140da53c183ca087a9dfc249072e0c2245fc8df117d4ef633d807d26054eee0f1928ea773077c0b5821ca76f0ea412b811d044205540b78b4300f2180497c81b6a76b241c36c53b38fde095c4048600a76307948ec92d30aee08729d7c7430fc54eb626486c30a454eae37b87e2a7531b0c17b53a784ba4a329d2c11d0bba4c2e985821ea7471fdc423827ea74303d435f894098f30f1463c537388164dca9cfc0f502414e762f487e90bfd24ce479890d0d7223b492580f50d7e48e449982a902454e6e3ec83faa733075c9cbc78907bd4e5634f82d2832b17c40ca5393857a0f7a9c8c8ff271f235c2c7538d80f6048a9c5c7932713079499a538784ae01ec9c2c60125f206d29c1c0e702ee086a970c7ef25c249a29c0c84f11494cc603d9330a6ff03d415e812124da492c40b537d8486074a9bdc78d099217229bcd1dd07494dde07f8524a69317a49a445d98f3e17629a4c2510a9e0314934934911e608b435c8120a6eb1ce40c6858ea6e71e242f487e925c14cee35e933a86531e640f3832907f94dc60f785d6a6df491441f536d8f6224e641d8938a6d707742e4536981e6041c17b86c3193d4d9e0c983a4a6cb197c9b05363890218c29b0c06524814d7e0e88094a6bb061c0da535b83ca175a9aac66909294d3611f81328b2307642f187870b9104762c8842702394cd626d85d6a63719ec36b411d976e164499a83ff08364c6c08e8cad18fe075c5628c19018a4d242ef8ca926aa4d329a4c25126914d5612887ef0dbb03dc9978120823b0ffc08e8cad0b22306420d8c7f04a21fbc0eb93470dba4d5298dccad266a16445db8a351462153c29d8ac5193e041c98d85df19521e4c26d86ad23d6174436486c50ace18c298dc5911832106c63f83ff023a32b45db854f158a1b7412887ef03ae4c6c9aac873112624441ef87c906161b5462f82a305e94ca612c816f04354c1e9aa8c9ea3a7137c05e4591995a4cd4658859107fe106460c8c7f23a64ca462f87e706162b1498385dd26b332a49aa8c9f26af136c297535584ae1af49a9d32b0db14c1e3f3930724d14ca63c489450d7e0af4955c9072496222c99482f6a3a709743f38a35146215242a78c8b158a0c2c62f86bf057a329c2ee92ab1951329e3c487b123a624bc92582f68b2332b465887e707fe2edc2c885e904a24c1c2ff4591995a16442a48c8a8b232edc656933519621f9c1ff842b0bd209442a7853b158a327c13185f3020e17f447888ef11ae245c3d887c70f061e1c65484db03de14b412485d908da11fc0bf85530b22329a9a8c4db269f07bc3cf85d6a5cf09442f4878725cd4d0649b931b91ea17f23e2c90d0dad1b7615e931a8daf1b743e286d6a66b325c65687ef0a8a4cd46589341084e2eda9a3c8f50c014d061ff82510bce4d042ff53358a8a1fbc1ff85e5260e17e298dc30b18bd4c1e47788f3122e24343d887c90db1047608e8427023a2edc98393350bce325c356931b158a32b42a785ad268e322a9a6cc9f09b64d2e297830ca66b2edc128811d07fe4cd4562841b183231fc65680c503ae4d26934933da48e082299dc0f70a454c1e5db931b158a2d0c12883ff183203141758cad10d2153c40d9306a6372edc08e933d09324cec2f38c9726361ab465693478d1e19ec8445343a6561b6a99dcbb7023a4d0c99d8c96a68b) (q (ReplayFast.packedGroup 6 0x20940b054ad8e965012144c04304fd0a1e134828705124adaa55c13f0dd6158266dc6450a1e51aa5e3ccdb0bbe2f1a050c31d10fe211202cc2690142016400754a98b6e1582a53c015004603aaa52c01b01d5528e00a802301dd52863ac870aa8f3143ca3c549f8b6e1362a4ec0a90d2e145c26b51e3a3c6135aa4dc62505b122ae45688429003200445548618d2e218494054998c3a1adaa4bc883107952560ff8162a927184c30e86b2a9230514199548f830e4ffca46d2010361522e34e923ea9131d6408e54878c4a1cb2a42c09d01a5520e35480bb05b1520634b84d6a68f4d1c443547f8b6e2f6aa3ec847109a1fdc41180c302c551ee3348071053951e634e9234a8ef1e8c386547580ce1252a39c0a90d2e1362a38c4bd0d1951be0fd8162a8db054437e8332a8d71a7435754698982519e024846aa8cb190c25e9204a8c7212406954618a2211aa93ec6e3026e518418d887d10ee208c48a927d02c151861d883b328bf0584972870aa8bb027406b4849901e2122a2dc05708f9516632e8494a8af1bac09f855ea8ab2cfc2ee8b44a8a72414385545184fe1c2c482884aa89f1b8c385544d80ca0a52a25c42d0f1223f2566d44b0a9e14ec566544b95a614f467754498a9614dc57053ab8df64eaaa23cfdd22be0d7482754458e2a1c9494354438cee1b5aa20c733030e163aa1fc0e5287b096c10f51ed8492052c8f6543b8e66061c3f682550362209c41788d5124e163c3b0846d0cda1312a1cc1ef0f3e175298bc7e9262d50de0808103005950d60f081df2867021c041802ca863075ca17c78907b950b63a483a6a857176c264853523494f2e12b853d279550a622e8580a84f095c2a58600a84b1ce40c68388a847104c15e9398a84317a4104541f830e1ccc2c6541d9106223a90cc8fb2431506e446893aa8330c3c380837aa82f14ec58d4c9f8816327a369c8f111e6248448687610f961b4aa0ac88911f133c68ee802d06420e8a62fcc5f0a9214ec67854138a9214dc5f354118a762f42a07c25103b2177c99ed33d0bf932a61288ca8a7fb0ed49fe540d876a061439a8388a81719e44a154098e664ffc49388f511b21804112858c9747501c62985df1745501e2ee85e917394c8e33c9322a80b067c2cf54038bba2c32a00c25503694ffe399875c984706140c38c22a7fb06149fc414b829e052c12444af8cf612ba9fdc17904314fe63f6938584aa4e129fbc3cb03a54fd60f18248a7e7078c1fd53f183ca13842eb53ef971a17745c253b7a7064edc0164c5f99fa14dc6904af185aa1b1462f4ae795ce2bc429e8d2095cf153c29d8ae6a7db1b340888530a7cb4f9462a53eb83c2474e08591d2a6d306349b453e9866a4e9419b53e7815e4f8a9f2c54f156d4f8e34f82d4a77710849dd53e191160f7a9b5c78d26d54f7e29a85470a822b329eed3dd15e2151456f53dd8a8e153c68a53dba66a07bc8ef83faa6c708fc96f83fa9953075c3c685df07be32a41044c198f26136c60c86ad0ba208fc2b386ab26c614b29dac8fd27691a3634686130d1d4f66063824f0a8e04869ce8819024121ee3f7825710f54f5e0b3817100594cbe12b932f02454f5602280e8a613061c9848600a7a7056c1268206a7a317a42f28bde9187230c47953b783be05ac10d53b3862248aa9d8c31107b94e960a2832aa62f17f498b87aea71f22243e653718ad61602653c2bd194d4db619583112241497e227844d0ba506460f1821c831f08f40c8818f26524e0c92f53698e720e1a99ac4e303da175a985c01d02f947d626d91f4a60f4c841014941849e03144a052e1a71e2302935c1e9049147d63e787d31963175c11f91ea995b24e41044ca99072224a64fc1d70f124db41044c97905620f2645c0550ca24ada5dbc04b01d120ce2f48832958b08fc2eb4a3590aa0ada518c0d3102f205445247c58442470c10f8cb1026504766568817158a32a464f8bb704b61f1408e8a35146215142a48c971916039492c8221043e32c60238085278932a629d87c498ff011c0ed802c98f3076c0464c5f8d5247aa60cc79326692ede5db8c7923ea02fc08e8cad04c61f1451a8a3104a215143f785490a76325c6458c9f01c603742f98107183249ac658929f061604b49e88c5f0492075465492e1080e31fc0f3802d0a1e4b9e241852c995328d451885df1952143c0f4852d090600b2970c6bf04123bbc8308837055e243436a526b8f8a04746568545192e306429d8c9f020e17a4209812d0a1e3bbc8f5852d20c20a8414c90c6a3eb1f1463c830b18be04746568263176e28d451885450a9214ec64b8c8b193e17cc0839259011602140448c1923ea32c494f83d108ba144c26d84dd09be32a48ee802d05aa177c12481e718fe101c15e90f8a3eb31e408e8cad0f8a14ec64f8545192e30643f7830b18be1afc5db85e908263dc483092e705ba32a4653935118fd31e65628cad102f153c3e2cc190f8a205c12d811d146a28c41858cad18be1afc63c80e501b603840938c9723ea4a7c9e887ef0db2244448388f5249649ac2ed8ca90bde0794124526b8bfe45d4843822705b60bda8fac7c5102e31e407286b498f31f14656830b18be1afc218881704b604748fa929f0fde49ac64b930b0db2244447a85ff044e09549e38c79168549ae62f8c190f8a205c12d811d2522) (ReplayFast.packedGroup 6 0x328ca158c9095d7020456d85ad255e368472985f1159e2bac4668e4117de04b46c14bef89fa07f45ec4b779cf21602567cacf1c912b6e7298e0f0be217bc0b7817315b62ddc6938e570e3a2fbc2ef83b91a512fbe1dc8bee96ef17c42f78ca30bbe2ec256dcadb0be217bc5bb4d2786a636f2671c4b910bd2dde69585df17e12b860218dbc95b717c42f785dd0bd22faa040c0811c922b3c2d68b76959f17cc2f89449159e14f4675408195b62ddc123823b1c9202040e881328103044c27885f10be604b42888d611c5636f4254863d0102015402b8dd7256638da56dcb7715b62b842f885f31a06392429b88cd19c639040458dbd0a2e358471b82a12566375a570c5f10be639dc72485411a4d2b6e72485f10be639ec56d853515c139ee2f885f30a7a151c6814e778a6a39226bbd31d0db5358e3c6941b27652e06112860095d7091c2f8823b0be639245c08d771a3614dc29e8cf51ac62baa6bbc2470be208ec2f9853b0a9e15246758ae11ac7022c0994b819c92394c5c085f10be6177c6b18d1b17da14dc2d680e51599358e2f885f30a761524693c5ad19d52e062f885ef0be6349c29d8d1896ef17c42f98b77170214ec7244861828e15aa422cd831ac635cc43086351aee35c442283351ad2010c15182af1ad635140328e771ace0dbc1b08d851ade1b8c22c88a1120a1c343d48d809cef35cc6b480431cee0d8c1c58d85052a0bec22c8d6d114a213c47b4e779ae635a402183351ade04dc22c8d81114a07fc4128162908b21146a282af1ad121166b480431ad20a8c6b58d771ae207446b18d7310c218d42f885ef108a359c1ab8e770e9e1ddc6c292ef0dc21b8c6be8d6f1cf3113c4054e779ae61f6c12083d108b22294427828905b60e2c6b683f90d3e24f2422cd771ae207446b184510fb61f546b482a31ad6019495c830b0afa49043df86131089358e6b18d77855a35a26b1c4331ae124b66bb92b31ad523362f785f3116b1a7427348618be217cc24c84ab093a35146bb885f80ce1242422c6b50d621a7428946e98f3e07bc1fd468f8dd21e2418e44778bca1d7496085fc88e701c49aa4471883e4a82234d41328222f2a166d403160d0a2e09b86e306920584932831c830708d49a640fb87a60b5a060c0c108ce11a435940c181f6118c2348049009e00bc00a86910d3a030409f81391cf639d47418183108e229c7658e88830718ec312861d03060cd41a9832f1cfa0e2c73b82a30d123a2a060c0fb0d3a189434886e108c60124027802f002a004422380c11cea3a0c133863b013e11c44238183066a062c1ac835306620cbc73f8e7d07a60f841c58e791cee0b74166886110be0a2c40144718c3a1a4422388c911f61fdc2af858308ee3a020c1c27f05ba1a7c73c40c181f61a7430e86910dc2118c024801101823a7404f8d63119a22d474f84f729aa135a060c0fb0c7603041a4826d0d221b84017844708e2243c4968847109a212c43b88c911f6208c482831b0abe4844386870b076a060c0fb87e50c9e480a238c0fb01820d2416e869d009200bc34f8ec329d23b1a060c0c11e1618ec1ae80490d1e1a7430e86910dc2119c2318469005e004422388d3123621142af870b0b061d3c24a81830c9e11dc23984711d72243c16e868b0d3e3b2275cd47d19c21b14295418388c6004430e8583092a0d7434e8049005e3bfca748f02818300bc785863b24120d74024868f0d221b842238825109e48440b0890f03ee07f416e80c1001e060c75c8611120a233c386870b0ac21e1c3f283bd24461ec275cc61d009200441458f1b1dc21a7c75c94b51d51481e17d92409e371b8423180490022481c2af858308ee12547814f0b80921a7434886e11d3a358c46688b51d463b2e04f84fd293d358e02485610b6e3a8a347c26704d61a7c748418b83160d1c1a48e74831739ec1ae8e9281f7012478d8f0b1d4e099c0278e8d0272358c2338469005e005c00a80130022112422385530d3a13b42da868f10b623242b094ab0aba183430386df1dae48243188ef329965324765809d059a0b2c3fb83d301f6537c0c583311e3a0cd4a59884d1046058c0fb81f50466224ca72468f80260124753804f1d1a04e42318469005e0054008884729c20d141ab8ed71de6532434754e1903e53840b14f1b8092013c746802f29c63c6ca74c09f027207f427e85b702c6207c45388c909b2539e3068560a9cb1b9c37583dca9c70124a7184f71e25538e0088015005e01242348463009e3a347538013068a3b5c1ab8ef329921a3c04f884d1026035ca70c1fd1e351a3e1a88ee506ae3bcc1a28ed7066a3594a59868f1e39537e32f865d1d6e017c783468f8d121a3c30f865906620f943b554c985ba3b2c34f94c8a9bb1974249520985c24822a6dc8211021536631282d6a9af48442b088c9103d535628a851709263a6aa69d43909dd53463ec85d09d03125474048d191a221f2a67c55f001211f2a66c35905c209faa65c69f28720b5aa64c3e105ad531e1ad81fb242153163c985d0a9871a7c35b54c18d3e1acaa5fc2fb27c552ce31b827f068a0d441518ed71dca3adc1c594b30c3e0a6a904c35703f6482413f54bd8d3a13aaa5dc61d248152e635484ec839f073c0e08248a96f193c252805708f552d61c5829aa9670cd41a8832f07163b92a58c8d3295f)))) (q (q (ReplayFast.packedGroup 6 0x178c2e3840b030a23844728883112a2104a0680592731045e72b863908b6228448288a5104a17c42f781171c9e113c4058dfd0dc6394c2b88da106924b964758d278bd21c3208bc1171ca5332e0c382550fd24bec2fe4117801a395c31c845b11422414370889d1192156c2b081391b4204f409a800b030e239c45288150346350c6658075008e4b9419a8d2702fa06cc0f988270bda1e9c3d48255270a387c40382171b06045c06852e5801a1c3438587a704aa49f61de9202999718e422d889d11921b842b081390ab622844828451001a068c2f88ccb0e161d3c2d98d1d877a50ea665cd610c72116c44e88c90dc2158409c8da1027a002c006855b030e52ac45088a5102a350c2f785f31a4e49f43d287a70f521c1c70f8ccb0b56347412a85e903622fd44138217100e360c07b80d09997387c00685ef04aa17a40d888271056222c47883dd0c0212a46658419179d49f6482863908a2068c2f8870928763c6e3a785b29cef01d4a1d4b7f80ce4982582c5371c9126ee2f885f31ced003600689bb0af238aa4ddc00d16fe39042be8da11ca6010427c89bb08b618f46de49bb801a15bc7278b7f1c82394c2db857d1b42010409c8b050b5e227445288c9104a15840b0815d0dbe0cd40ff927b1c3d00360068e528103184ca4c400d801a360c58289bb010238ac32385ad240902064dd8b7f1c822c142f7845109f202040b9816f1e3649965d785df19253c6e78d8e569377395c0068d83160a13c42888e2b0c7202046de804308b6228448289bb1e37349c97249bb801a360c582817302e205bc5bf8e410bde26ec6fe8e811c9e1b842db870d0bd22eca4ddc7db04820c3c371870d0f461ea470f842b07fa02bc9f1830b012d02067158e570be217bc6d085810082484c227880b114a37f4412813706920582006c00d010215bc72740818af215f47298b7f1c8216dc58280bf04824ca4715803d013e111404085f10bde17cc6d081fd027216b44dd8be502ba2f3c40f846f0fee38dc02984909cef019c25a849095c7046c28b8ae2801b0034729481189f6116a006ce5716fe390404f84fd1cee499493e8da103fa035c4088813104221340ae800d1e3549f673b927ca5cb072c7074e77807200f473b8da0a4cb395c932927d8af649f42b88e4ea4fb395c71586391a52227446488a716fe390427e809f160a02042f786e10b6e13542b094ab026a37f40b981cb0b5a16bc707927d1c6e11bc67c83b9190d49f612285f10fbe17cc959848f074a187c197526596fe39042f885ef1b42499471584491b7a18ec170835d1c3e53a4727880b1bfa49f42198e0ea4cb07f45bf8e4109fa248c9098dfd114a3a044128e4f0272057278dc90f1b793c2e22d938105112dfe5bf8e4f1e363c2c911c5711b413c6e2f885ef0be613a427380230c4a15aa785ce8b1b0617c42f7844d16fe393c4058dfd0be61a7428584ef1c56394c01189230ad61bc472b4f03a95e2292745c5ef28f12dfe2f78b7f28f2360a5bfcb0516fe3a2c6d04eff8bde17cc763c0bb0d5213ba75cc6f306613a2e2f785f3119a1a7428584f11c9213bc7158099017600f46f5851f08aa229440a8e8301a6046c0e48d609d070b746de451f919a142c715851f1c912dfe09c8039119a142c2788e491c56394c0fe815d1042228422a851f8932126c73d8e368a3b161c2c2851f0a3a28ba5a1c01b01d12c7e29a853b16e103f65b5854516f103e607c80fd0fed2c1611d82410bde17cc7298b43059a2c145c38b7d0bb62dd475c821b01ca2a3c29e8e48960b394c58f8e8b1ca617bc5a182cd160a08ec1208e831c3e0874207836f16fd3a0e72985ef16860b3411d82411d06086c75cc57d1d153a0e72985ef16860b345828e8b06da36f43228e83042e36841a28dfd0de61ddc3964e8b960a10cc7454b1f8bba17bc58f4e8b9ca62d0c7458e831cae387c1ac8dbc9d173a2c6d08e530bde2d0c0bc82cc9d17394c2f78b43059a08ec1208155043a108c7298b431cae3a0c1ae8dbc9d0717bca2a4e818be217bc73c4e7b8be217bc2f9848f0922187400d84ee96872c142198b429cef15ec7154d298a0a116a5a1cb430fb61f54686c57d0f7d328e1d383d096872d0c3ed87d50f7e2dfc70f8da106ae36f25a1cb050fb61f545a18b838e521efa5a1c3350f460d7c3de836b1bfa395c6d08dbd026e1b8c31d803f02c22cfe972870c960b1f6c3ea8b0517061efc2128b050fb61f545c187bf0fbe1e0472b8e0f1ca6350c6938b430ea61fb42f785f3167e2cf42ef8afb08422cdc5a0878d19371af429d91e697071f543ef8b050f02395c72985ef17064fbc64d85dd0e0e2cfa64dce0f07722d125c1ce530bde2e0c1664c9188460872582ce530bde2c145bf8c910e520b3616685df0bd22e1a648cb0516fe2e0e11d8241084605e410e4b7f9ca608ec12085ef167e17742ef8b4515f615f43de821c960b383c6de8351159f15f46d040818faa17c411d85ef01022b3c5bf8e530bbe17745828b83084e10f25f7c4270f7d2bae4668e4095b703fc9d44acf8476020456d85ad1b42394c70785f1048217bc5759329043a2fbc5678c910bb617946954c918be217bc68585dd1a192fbe2148bef159f03945674bef9ca617c42f785f324a239045f785791c5636f427c835119212fbe2f985ef24a217c472b83551936) (q (ReplayFast.packedGroup 6 0x17a47078b628cff00342e1864b0c1a141401e80090c6a116c44e88c90b6e156c2b08189114e027c26a889f0ff6228448288a5102a182424c869525de1c2433f87a70b5a16ac2f78b850bd214ec1db93851c1f01e40684deb839636b234ac0090eae1d443068d370d29192e2b880bf001217c47118e2d1c4e13f42db864b0e9e1d6470181cb0b6637ac69dcd3b1b6137f62f885f30ca2193c6e592b31c4137ae71185ef0be612e471085131c4a145c6824d3b80120abc6aa46958d261a5448088d90b6e156c2b081890b1e22de23684c48c9738b42b88e27001218cc69d8deb1be636c4133864b0d2e377c15182af055a372c6aa8e0300ca0e2c17d82948f4b10cc701464b8b6e1b8431984451d9622dc4028905119e210c384855b0ac2192c326864f0f4a1e9c0c493909bd71b8405288c9122a1c2c1a38db09b7b0b746ef4da1808e071c6c1c065012535862f885f31bb24acc71c48618be217bc4304d41828a0cc22e1c5c30ae239322e1ce3f001a002472a8d610af638a427d863308b6227c3fd85c30e9e16ac71f8e2909f602fc2898d431c8e17cc253867f1a0714ec67045c3801a38fc0048e551ac215ec71484fb0c66116c44e87f91a86350405f85f10bde17cc6c18da10eb238340e585b31b7a12e42898e471c6a145c5b58d031a0a11ec0c382550362170c02d8c969b7b36f40044da1801236846decd5f055e36ea6d0ce3f0be217cc0e485b30972144c7238e350a2e34226c1c5f1093212ac2d981c91abd358601e857b1c51350e2f885f30ca2193c582cdd5256638d2575c7bd1c392b3e34f86b08dcb1fbc9a9400d817e002411d82410afa367c6cb821b09fa027c3728acf15d615cc6c98635007a34a444e88a5102a035c100800d1b212bae6cf80bf0476090410d8d9b0b6e17bc5ce8201280e36443de8c52959f027c27e8335159e23246c386370076236c42688131146035c22d82011b2636442b983671b3602946c64acf866a211c6c388db8c6e00ec13f46e58afa365c00486e511b60db46c382ad1b1d236e6cf80bf0476090410d86e50f7a10ac1e9856f1b36236c6c683e11b160b746c348db8b6e04fc37594ab11a621fc18e8d87067210cc6c746e59b220b846c340a58b6e52aa006c7bd1192229c215856f1b3616dc76594ab0d2e36341f08d8a8013002473b80a51b0600346de82e105ba387c6f587bd1dfe191428994c2801b1b9446d800d014a08ec12085ef04362e7246dc57d00111b960048acf014a360c0fe8e528beb18f4144400d801a394a28cc0152551003673b8e2b014a360c01e8519001a13ec22a88a5104a00242f885ef0b6e393c227880b0aee37f46d0813703fa4d540b1451f8d3a13ba006ce411ca602946c18eff1bd6146473b8e2b007a2bac22a88a5102a147c6d08aeb014a360c77f8deb013a39dc715803d001200340d185ef0be61a7474184ef01ae004c01181f3040205f41b88e1e8a3f2bac0528d831cee38ac01e81fd1d06517228cc0090ade393c72985b70a3e3902052ce771c56002400681a30be215f46d080a5093216cc3bb8e0f035635842fa80670a3117d62f880a5093239dc71585f30922146671b849b1c9102967248e771c5600242be8da10082394c5758455113a2324453856f1c9e04e40528e8b1c8216dc28b85610c1a134a052d2231c6e227446488a7114a00345828187001215f46d08e5315d615bc72781391a86158430686e70dca163c46d88d9014a390426985190bea2402052c5f30be24acc6eb8269001a2c140c38e771c5600242be8da1008215bc72781390882350c77f8e7b1bd612e402c8d610352015442080a5001d488e0048e530ade393c2f7934c960b17bc5829222a733248447f4d198a7633d2582ce771c5600242be8da10082394c575856f1c9e04e42f885ef0be616dc2ae8d19119e22845828454a6ab0d146de534d8b6e488ea3c8e4095d739dc71584f109f22baa73bc57900112f9602f865708f52b863708b3f24210026724800909e22b846c184f715d52b8600484f10bde17cc9288e4109ea394a004c0091c562b84729856d1c9e144472485ef0be6494472085b70bde17cc68285170a6e38dc2588ce495c300247158ae1137638dc6c185f1047609042f785f3097e15b42bd8e531c9e368410d81fd1cee39042db8be517d611bc5e74e77897e17bc2f9850b09ce1854a334e578bde17cc28b85b717c92b860048e2b1ac2394c6c18247047609042f9857b1b42086c0fe8e490266046c54c8a970a6e117454a48e188ba2b62004cae100111a3e26285b280131a3c00481550aa611442c0413b84aa1fb42fe8117a5821d82004ce570d1e1b8408b863908b6228448288a5102a0024470870c8013488c72b868f0dc2045c31c845b113a232442887f908a200341dd8e530b6e16ec7208eff1bd61d3c00681a30be209543f685b3001239dc90140098be200340d1874f0b6612643f682551a8617cc2af8009027606c4413882f100e249c3b087310e6a11f471b92b31bae0bbc14652239cae1a3c37081170c72116c4508905114a205438488e19ca617bc2f985b70bc6390477f88cd0a1e1a742778deb1b06026474180d68d1f045c72b863908b62284482889d10ee22940068d430be217bc727844f101637f491186e3104a18e4220834911d604dc386870b049a0764347831d0636) (ReplayFast.packedGroup 6 0x9540d8882f10d116f62f885f30b7922b62f794791b6a369c34b826b0c663a046dc86e1088e012c1b08145108622b47248879842e21e2724c5ef28f236d402583610fb609041fd93a5071636941548d49038e04b404680671b661e9c6db4e418d3e226a71bc5f10be6217a718c12d011938ae4228d749c3f15f46f54e0f825a072495c4df7838e04b495c4deb801600246b38d87055a0a8c1578d8f1b12351c6f2c065008a368609681d10119362e323804d28c1325e2f785f3016213ba5fcc5ef0be614349284be397c62fe2325c13f0dd60282005c00b1dfe17dc466850b1b0e192c6d38db71b1617bc2f9869d09de006c04c8013119a142c27880091b621d4445288151b42521406882df03e6129c31a85ef0be61a742778023002635246d781c9192e05f46d6833506ca0dc46d48dbf0dc61d649774da1822635240e4808c95c713c406b854f15c5362e466850b09e200246c58815114a1d446d84d8b9b16046c6db4d9185be080406b4d8b919a17bc2f9869d09de02642788009290a034416f81f31b5e325c1588dac9a7f1b843854d35804605f2697c8a5102a5212671c21f02f92f8e2ef8d2e8bef00ec004863700163bfc2f785f3119a1a74278850b09de004c04c801b17c60b741708d8b1bbe37942fb88a5102a34d40f980d10226046c6a686c119c534d60048eff1bba325c671c2ad1bb5325e2f785f30d3a13bc011801306d621e25f1c00b119a13c401d80090c6e325c45285f717c5325e2f7800b0be61a7427780230036026400988cd09e200ec0048815109e035c06988db055e07cc08982ad066a325c21981f319c605f40e38d5f0402354a671cd9f0402364264bcd8f1aa205f42d6809097c717bc00585f30d3a13bc0118099002623342858009017e08ec1208d931c522f8c409884d11b60abc15683351aaa380c0e3817d0866087a5f1c4f10076035c1008e1308660ab47014ae38bde177c62849bb828a05f23fdc13f06391e9e28b8be48f17116c40b80d68eaf26ec6d947518c6a17da360c1c70119192e01e8db08c1f1a7c16b46098702372a2fbc4570b8712ac24e84a71c62156c6ad45bd8ca2193c2c4cda5256636ca0c4c1d10b65003692288ef0bf9002e00485f10be600340058d9f1b2e06242c48d952566156c6c482a91a8d16266d18d9f1b2618cc01e8d29113a229c27e809f017e08ec120821b0b12135428b8d988b1317dc319803d1a522284482889d0ff2111469a85f10bde16dc2de8d9b089e202c6c6826d0dc6170c3a8875711f61a4c267890111b218242c4858d093a017423d46098be217cc2ef8be28bef17c42f986510c9e36249598d948b871b8c38583471b0d06260c480088b7f177c5ef447d8bbe2f4a0c4c56d1b3616dc05f8247047617bc6cc847d0b0e36544dd8d47026612b40c445878bde17cc250851719d911f66cc80bf048e08ec2f785f3096212fc6ca8d4702662b8a005c57b0015062608d8ad08017170c00680090ae2192c2208635007a141400581891c7a390c370845b113a11f447d82671b6911f62f885f30ca2193c6e792b31c5d0626282803d001218d42b8809f08fa04f40c4447d8a0a00f476588b108b5062600486350ae235742ad845b1c66227445384d70a2e3912005c5c3001a192c282803d001218d42208571017e17bc2f9860d001634fc71e8e5108b6227445288a1102a24142c38d5d0392156c719849d0312016c02e85131c8a145c6828b6b0b7e17742fb8807238a209c0da41898ae2156c71987f91c7a027c728860f0c1a18243fb847d120604d40c484cf0ff5161e2b8813d855e36e2005c009027a002c23ccd59055e36d2005c00d027a390c69e85c30c96141401e80090c6a116c4508905113a23243fc860f0c1a182422080bf00161e2c2dd855b1c5e127423c86c10f4e155c2c2858701f217743848757120208cc2fb8e3a8f4f183430494ce88eb155c23a87f688f3156c71781c900ea34f42f9847908f6161c02d85131c762dac2fb8c97035d156e2f885f319c5002e282803d0c6a116c4508905114a205444e88c9017e17bc2f994ab0ac237dc00581350ab6144c682455b8392011c03a87a70eb2381c1b08e3b02fa07cc29e80d0827b170c006864b0a0a00f4004863508b6227445387d50be21f7c04f85b709aa04f46df82af1aca07242ad85b30f02368469bc2a31bb1156e25c8e390a2e392a09ec60d001a170c3258505007a002431a845b113a23242db85610ab6062409a88a7013e135405286971142241445288150d2202fc09e87fb1a6e1c2438587a906a637ac1578d4f1aa635343d383e100260b5a6f5c0090faa1f7c2f781cb0b5a1e046a884ab19f134de3ac8d3703960abc6a84d378eb21d3c2f885b30a2617bca1d8b6e8ff7027c05f85ef00ea011c0e487a70ea21d642898b6f27f206cc28b882711aa163a3d3c7090e161e9c19a817d03e6034433fc53d01ee4cba09ec60d001a170c3258505007a002431a845b113a23242db8561027a156c0c48135114e027c26a88a1120a229440a867f008e07243fd87090e161e9c19a817d03e6034429e80f704ae18044768d37100d1fee0e485f10e9e16cc25c8db30d2b145c6db467f801a170c3258505007a002431a845b0b6e027c4508905114a20542f885ef0cfe352425586950e9e1d646f585b28d2b18343848cf90b5e))) (q (ReplayFast.packedGroup 6 0xcbc1968433003a1932347cde50afa37ac09c8d490d1e068c7248357101710cc6a9468f9bca1ddc2f8868e8b130194718455d85f60b42053c66d014e37ac0058d6b1b4a15c46e9863704ce0b2c22185bd0b123764370855d0af6372c24e892d08b2227446488fb1baa1a4464b8dcf05ce02946e1455d8aba36922c4c66d014e387a2aec2ad1b8d029e6ea82cb19da372c24e892d0c6a116444e88c9114e202c6e98d2b1a72162405388cd1b9d029e2f785f30b6e13e42ae85611a0a339430686e70b5a16ac26c8b6f1a22029c12a87ed0a3916261658ced1b961274496863508b2227446488a71016374c69584f11ada373c2db85610c1a16242694d6d9016374c6768dcb125a0b2c24e863508b2227445388c9114a205428784f11a5635ac0fe8d611b9e3bfc6e0945d05ba36926b0c5b729ce3b2a676c80b1ba615e46ea8155059637442508ced1b9e350e28588cc99db17bc2f985170b6e13d467694291a09202e405856d1b95202e6a184990c6a24b422c88a1120a229441285f10bde113c4058dc30ade37546ec83490dc64b926a1c2cb0ada372c31a892d093a15b46e585f10bde113c4058dc31a5615bc6ec83490dc64ad497781a31e3534ae2f885ef027204dc6e98e791b85314e011801501d124b60218da4921f099c48792671239193614a82fb07f5162628b8dd085970b2c2c4460b86b6182a2fbceff0fb609042f785f307f61a74198802309dd16262f885f30b11133e21087be85970b2c157892c8597156c32682cb0c3e1874309866d1b6618dc43c8e150bee133c0228d2a8bef17dc6298ca09a57184c30e88791c2a37346d980650c3e1f5411d8e1f18a63284267812d011a074421e4ca1807e4822629c5f10bde04d409c856b1a8521e63de86b0908f055470f4671842e2eda326c2cb0c423584326855b0ce119362f885ef0dc21b8c6a1880b0c9919c66d982671b9a358431982cb0c3e18742de866d108e19c40058deb099e218464b8d431c5e111c47d869711363782338cdb30ce237340328d611b66211c43b835d1cee0a5431982cb0c3a16f417d8de110f219cc7104429885203b243cc03f04ce17bc2f9844111f61a5c7178c9709ce133c27882dd08b64e0448748479b9a18cc44e8915108e00fc1ae82ad10f219cc710845916ff19f438548478cda002c2678deb1b9a0ab46fb887885972dfc6d982cb0c9a34ac338c2ad10f10b2e5bf8dcd00ca09143ef830f05960e8c14d40fb90ee09b447d831d0d2203ea165cb7f1b9a4a9c9b082cb1b65180e022812d01210b2e301803f068a18dc1768dcd0ce2133c17d8de105ba027413f884710b621dc165860d1ced19c60228dcd00ca3682301cdcd0cda002c6f58df7099d16f633686490ca2193c3018671125a2dfc6508deb0b7a314c32683471ad9314e32486510c9e19c44968d2b18a535b62be8d609a572dfc7294ca18ca2193c338892d0c0619246e685bd068a0d443268e4f10f119362f885f31ad9180e32786510c9232843018dfd0c9a37343398671125919ce0e884bf0092360a338c2af0b7919362f885f30962123a305c1ff0f522b82301c6730082193c3288ca107521934301860b0be217cc3388d610b86116444e88a5119220946fa92b30ab624b473d8dc31d02350c09c85611a56058a6fac6730082180c650864f0ca219c46b085c308b2227443b83a90c9a182c3248dcd1cee4a9c4968e7b1bea1bcc1b1832f003a0a6a73dc04108b222744648877026e4ad418d81a50712221c2b788d91a86163c2af4e7786fe0e2c6fa8137063519c633980410c06182c33846738c9e1944301860b0cda37ac2de857d00863584338c6730ce24bba729cdcd1c9f0194a5a4e49807e05826b6cdf52566370a6a1c5f10be6374c9598e329a6f19b470f4d2b8bbe350a671c04501253286328864f18a721e415685bc925b17c42f98d572566352a43cc5f10be638149598dc6899f17c42f9892c85cf002c00485f10be6133c328864f125a002426786510c9e19241738deb06c205140258c5310f20d843ed824107f64e941c58ca098a70024328864f0c92314c650cdcd24c2019c42244cf80120b9c6f58e1f099e34dc004838b239e187c95382af1ac9133e6f584cf03960e2c8e786250c3e0d849d281450fb608ec120829b002205f420c83fb1136087a629c38b239e189444d44cf9bd6072c267484585460abc6a544cf85ce37ac1b083a918a63a046f58145108a002431b8e1f0016328467184ce908b37ac005884499c7051474087db0faa09042f7804b28f205f410b83fb0f7e0cc436f86250c2e1adc2888ce31c36111c6954ce38be20d6416d8ce31622304c3d48cca9a5718dc1338e171c261a5c021921899c70d6416d8c1a899f099c3ed87d50bde35b46f3804b0dc205f410b8de90f7e37741ac87a928f2133c6f14ca19bd6051411d82410d3e4f9c16982d507c2004c6714c5385ce37ac1b081451d02387c00587e10fb6091c3ea85ef06123bfc6298d6b1ba6373c025817d042e37543df8dc90b6e0d643d48caa98a70b9c5c3c2a300112116422857b1ae922b6386804325d9133e22285ef0be61c346558ca1122a133c47d42e79bd63a041d48e1f001600243ed87d50be217bc6b48dbf1b7251e46da85bd115a0aec34f80af05ae0f846d781cb1b761efc2db87a918a634ac5c382e7030e) (q (ReplayFast.packedGroup 6 0x5040d0550f87da0922a86c735076a1d829a1c7ef2685542e23f86ceaa1348040da4dcf8c3618646e75507833e0e928fdd1fb28495416188911eaa0722041c454df829a537a988c1d9195a4c420dbc77f0d19062e0c58e8d068a3b5a0d9c1b7044a06caa80c22b040d53fe1ae8df890671fa441954fda9de01c43669180a9f7327429e8ac2a9f31e042d954f780da0a6aa7ac68d29e70f3c04a54f186923e627d1d0791f460d2481c54c9815a5322489c7ed01b121ae4358912a9df01c492054c780da531aa76c70719f953ae0c58ea695cb2b9429a8adca9d3154ca1454e78e0e4ffa783cf071e3a127477e54e383de079421554e180de166424a54df87c60cc2a6ec0130036024aa6ac7ed299f09543004b4380222d0aa65d08b067a40f2a64c20f01d151a60259468a98f0e4414d54c3815a083c077542180265082a5ac0f9122952ce1f382d6a9534bec30054a188de163aa4fc5a1189952660a2832ea8fb05040be546f8f1a4c32a34c21702fa008c0744117829615aa06cc1170c01035639a87608003036400080d4a8c312ec03394dca8bb14f46235455a5821802a24c09901a550c6490890aa85702bc07554218036023aa0dc149065d504e0c39384a823019c2495407826e35b255cc01b05a92aa65488aa908162ae2325c4470c954c2612a9308a663094c99854058c6652826c8c09d1b2121ee29f887aa8070944a1053db8f3e4f6a0c7c237031d4e1e2a5938690671014419519f8cb2467a73dc54b1cf5264e12889929b43177c6d053d5825a4f5243cc64510f1204601e8810a7ef00e4a634d29807a34a29f7c26127ed4eb607f93aca6f707749bd5237886248da9c8c63d2721386e3a58e1aa753102ca18539d84a24e7294ac7f3252947662f791d89baf029c6eb53918086115a9aac4a1094e419a99cc04d0a1a4ce26fcc63d1bf11f1612d87c4a69b019c25c929ca5df19043b984c325894b9632c865b0fc5481e32f9206a56b190ca3452a98c864812935c735070d460e2b19266959b460c566526783ca1752911c07f0762500290cc6210c321a12904c06f0921473e11e82370435467e34c863f0c61460e2a585490a6e2b928c0c66109253f3603582489df715042a5853715b13bd62a585490a822b7273dc5470a9e339a73bc25b02060922729cef51ca639ec2528e769ca73bd47298ef709423bea77acef51cf63f3473b4ef59ca63bd27e6ce7b095a460278dd089094641da73bce77232539ee2548e7a9e17127425390709e033c0424e849b236d3c068d184a7233d3b2e765834506ba44d2765cfff068e3f3a745ce8b068e0d147fb4e8b9f9a0d748964e839d0644ec1ae8fd09d070d1c1a290049cf712ac24f919c9cef12b425191829ca7394c788849d1e01394e253849b1e09393e9d583309c6317cc08382489c4309bc22586690f21386e2b794049327177c2fe49919322264c3184dfd8d8a18c26fcc0431e1537d605782d69be3097c49f94331bc317bc9354ddb84b6039492c4dd184ba10f26e7d1db03a536860ec8da09b8309441034da184a208226b9c7ed27fd2b8601f835d15c135b6371831a9ad717bc5e785e919f51ffe3f682550ffe507a69cc35d069236a2685c5f10bde179c2ef8d0a97d717c42f78bd90bb62faa69bc139295134ae22b892b008635225fcc363065d1e9629d8c328d1f04e409b8df88c9b1bcc396413d827a34dc32685791a561e92326c13d1a5615bc165823b04820554326868f1b6236e45fc8db51b6e36ec10e8b6f1cad1a3e0aa813d0ade029c165823b04820abc3478d391aaa354c5fc8d591ab6357c10e81ff1cad34e62bc8de51c0519363268637007e15bc2bc8e271c2635d409c92089a570ab4326c5791b610a2693b8162827b19341568289027a0b2c24e86350cda35a4005803902721164452882515c605741db8162923b04e4375833b256a0ec418d464d923a10cc3264ae39ad207f46dd464d8cda24742be8deb00820b2c24e863508b222944128289027204f422880a70c9a2b8c49681631a5635cc0fe8e1c9a5748247154ae3827201046b48daf125a51ba48ecdad0cda04f46b8800b00720b2c24e863508b2229440a889d10b60a2409c80a7055e48246a88e0100ca19b40058039048a1f7c32287bd123a1adc7048ae31bb60bec49e829507c20e8a571c4f105ba0274a428ae31c192476133861d0d3a1a7c9208e071bb60bb416e891c8d2b191434f8878851304f4165849d0c6a15bc3368d7d001600e422c88a5109e1a541448e0a99cb4ffc269c8d5123d0a26336800b0c6a15bc6dc84331c360d5c1708288827b15bc269813d0d2b0ab46dc413d89a6029c2b7813d0d1f382c6f28d5c89a719b470f80410596127431a8459113a232445381390d1e36ec2f794791b6a16dc27c85610c1a1a54269468f99ca0104165849d0c6a1164452882502721144053868f1a564ad40d185888d1f0ab415780a7059611b4336868f1aa134ae1a28357055a1914053804500ca34ac7008def0b1204b43de86f3012216c43964d2b855e029c165846d0cda1a3a676c6250d6133963368e1f066a0b2c24e863508a2029c236866d02724ad40d18ce50b121312672c5f10e4616ca2c4c0450b11325e3f6940e8c9b0d8c3264b6f9b7607fc6d7492d925a36a41ab8df0925b0d141a08dae8c9b1f6c12086f30716) (ReplayFast.packedGroup 6 0x22c495f960703f63eac1508fb8abef5834afb82af05424382b0fc663052d58763f7931fa63e1b623d2c7a5186d4bee12a92faac37097c0995619a9425562b0bc07f036958565af8b64ac27399c24e8e70a34712ac24f91a2ac23168c2474d039a06339aa40c0a92901583e81282df1e693d1617082db1e89397e16d8e5ea5af4b5ca5e560d9d663a8c1518f18ac172e7cb04c53b1731581e7a082a11e9d58161318425253d580e15582a1217d57eeafd8e5b2c030b7c74855ff8c8e5562afec05f256d57ee72e82dd1d51397672e82a31ce157e67a082a91e5957de84982a92031476e8ed92c8a79317d431e8043279157d631c9096abe742041549012a70317d49c09390abe30df41c5837a9d6b57bc7558ea51d1e0a9c74a4eab9d560ab414f8eb49d573aac77155efabde0ac415282ab203557beaf6900b05524152af6c2af054242f2af5c663248157a6331830324812e0e2128b829d570a8c75555e7806e1ecaaf2c6e10f65578e371870c89b3227445384d8abc341b480782a91d313aa676482a31d51577e370870c916322c47788e9705463ab2458c8b120c60aa480648b185420abc86444d79162135a32cc6592bbb18fc344553f8a92278a757d53f2bba3abc74f55dd854a0aac80a553fa172413c1508edea46b1b1491a9590a6b354fc9ac4eaf853e3abaaedd1491dbe12ac8ae55d98a6a33baa05c2832815575e33e867b1a295756aea82a9055e401aaead02f0542429aa9fd53f2ba70aa41579014aa7f422415090dea203440475f8ec9094e3b12880d53f095a4402ae8d5d11de23b9c2538eeaaba3574425684ab22d557468b684a922ed573e0b992b0ab9b107c1fd554baa9616caae5d54d094e12848a255c38fde570aae4c7ef04aa4d4aae3c89110e22b6aae2c017004a03baae1c54526a5570615e8adaab7f19dc36d55bd83b2177c6e0551daa3a56ee98e86d6ab730af417a55b7893e3e02880c4a9220156d629d9352ab670e2444282f4ab6305e41be5431a8621b5238fc71f0f0156be26d852cab5b037407191dcaadb4b1cab692a0ab5708dc1218132ab5315942d9550b9bf2464aa2ac6450c994c36330950a912b17942ff48898e664c323e6c7ed28aa35ca115c42d0e6a0ebc18887cd11122254935822b07b94ca60f29328a66f095c06385e7266d569e91394acaa13061ca8493feab4b05e41104aef8bbe2bba916c7e52459568e0aa81b0a72f0eeca8051d1a3a24e5a442c871110956861ab8ffeab3f1f643e98b82ab3b1fb439980d8ab374f7c77d8acaaafb0c7cabe83f8ab330114047559784ae1fb42a580d880e7123403947fb8dc61fea5afc54916bd4d062f49340a26f400c8498345226d2e062258b80ab2b44d419f908aab27417c88f834722f12e062268b812b23041c296558f820601ca643cc8d0bba321aab5c661091d528630994a09973061c0c28cb8a94318543674b818c4255aa460c6a109d514962378525118222f446b88ed17025282ac6c0ad01560922ac5c14d07c60caaac4c06b09255466399846f2a32163aac3c6a305a956161889368ab0702dc1245581841603baabfc30f245555f611e83a2aaf7004400d80eeaaf31f942f285fca3a34744992546fa8de264a986d30d0c01324e2f285dd19254a2638387ed2511500e2ef81d9241900362f4800d280555de35182d2a91b1ccc0c3948d0ec12d7e29d8b5eaaeb1f643e987be93a727544e98630aa530a0ca1248c38a6e11bc4618600a6ef196434448c391864dda94dd36125353c067809528aae7095c29e8600aae3187c31286ceaadf0e8c1d0819b248155b60f582d4aa031fa40ad85e92a0155763f282512ab955ae31386ce8c9709b432545678ace136c2e85569809605f2ab3c6990d6155960728220aac71174aac556184de09cc1d0555fa5821d7aaaec4112ab9540612685fd11e223bc41592452a0206c2aaec5e90e0e4a2694485fcaab7196434355598d321aca6fec6c91bf917162e28522aaaf159c933497792ea25dc31847c393d227ac3184763a0ee127c836475f8ec61f0c3af55558fd217942fc528991e223bc49089170eba1f1c9445553819a503a9d6c0b305a922fe9bd88bf2759488e0c29222a4434884a0052e181fe063497049398f0e07643d78939040d22de03a88b6a6834d0499252e188de1ce49705549aa9216caaa8c1852a9f1fa49c2554da2ba453c24e9148aa9715b42cf4f019e02466c2509184aa93158ca565321a64206b2aa3d48d0eb955163f68600aa87031c5ca52fba5f617eaaa0c31f242954fe88684ab21fd54e60cf83a69ac710bc6b152cba59617fa7d1c54f1f4553ae1e387809f4714ec5574e839d063e8ca9c90969d973b2c8458fa5069240f20c5c18b29d554f680284a71fe93e367c587591f1954ee0ad81b0aa730d241ae9042aa6f126c836551b8a92546aa9ac41b084a0cc2a99c42f0e724e3ca1252e1a5c21492a98cf0b211154be91081b4aa5b14ec12a9342aa5705542c055299e024652785cf0b20d5549e18f8470a67f03342f3933eaa4b0614935533f84a2101c99f55238fda4d1a983c15b260d4d1e12a9346aa431fbc300551f830a06c2a8ec7ef0bf13e8e7418faa9d173a2c7d15307849a4c1c0d8551b8cee4d0aa8cc22f0a494d1e9a3940caa2f12ac2529066aa2b3a7c83584ab2111544e021845aaa23))))) (q (q (q (ReplayFast.packedGroup 6 0x24b648e348c9317cc72385c3093612a40048e3528c2357a2aec57f1b3d12ce2bc80fb81f637a416d82dd1c3a36046f485ef28f238fc34b80a91c8e39542f885f307c237549598e350a2e12cc022812d00ca024424c84d7097e38a226bc4f309ae4e42259ce470bde51e471f85170c76357c25184b31c5213cc26b8d2a8967362c15784bd00110f8614f84331c1903ee72a96d30c763bfc71f96d92dba5b441ae80fb1b02027c34f83e11c52204444e88a110ee2414259870d127a1e8cb6b43e18d3e0d7401f96d11dfe38fc22296d304ce09142f887df0be615746ea92b3127a0beca5f8e3507c212cc00d887d052a200c1d180570ce6357a2aec2a305420a7c0048d5f1c1a13040db44b387a60f8418e8dfa81f73954b6e835d2da25b6477f8e3f088a5b4c31d80af16fe195c6fd921110ee03ec18e864909660f4c2ae8dd4a42302bc1ae881f2436484444d8dd4a4370d7440f8657015e09143ef861d0c2a48446ea82fb26c20a5c6af83a3055e00243bf84bd2589484601f96d10542357c90d93d48caf02bc1ae803f1dfe38fc22296d30c76099c74083e11c9a0b5c16886910c3a0bec6ea84b311f6207c90881f305425b6a259c5f10be616f432b80091c6a12cc2474b7f815e5b740aa8e2916fe37ec740858096ff5b7472a96d12da60d7401f863b0c1e0f4c18e887d10ee228c48a921308b21c3438584f109322dfc3d1874f01024b3400456ddadb2367c34f96dd001218fc35996df1dfe5b8e2bd8512adc305bc04956df8d3e02bc10b889b27aa37541508d5eadbb367c336800b1b02085c05782af2db74f546af56d98fb61f5470e87bf05c23604057869f297e5b5e6ea8b872dab18fc3584aeb85b62baab68c139026e5b4237cc009055a0abc1518e0d1abe057c0538e552da637dc1ae86f90cfa4f243398e289bef367c0058df71b015b4e37186e12da337ec7408e4cad9f1b842b0546b8c8e51aab66c433206947962f48251262d1c861e691e48e271c843898630ad971b2c3f1533d84a24cf2b64c65d091d5ae60f696b8ad8f1e5cb5085d6ad8b158c2e94cad995a1eba357c7b90c8a1abab61c3c71ba15b0605f8512ad7f07bc3cf83f8ad7b0f3c130843cad771b242458530ad43113432296a0ad7307a401644e189c21742b5bc4810d9214c2b5ac69d09d95ace295852d0fba090c2cf4ac58a5614b43ec8ac48bb307bc2ec47978f2e1e6c31856b18c761ea41ac95dead5f55ec0c156ad8c7234a2b55c1070a615aa632e8530ad4f1f74293859ead4b0beca7756a38d361a742e856a18d3a18c2b49c8a72d255a7e1aa94049167231c459569d80ce12d4049569b809212d4b2b559b8096566ab4cc0b1009603aab4bc50f2d2b02c40755693913a114ab48c2ed06192dfe1ae8b7ead1f0194903568d8c8e12fca33568b815602c48f554718efe51c2acdc21701dd55de375831aa7bf566c9ef853d19c124a6abb948323d5216614180d5056a216449456898e821f8a93ec25300f249f2a5cc0bb29715a1e0389688aa871cfc3c055178192550a3b1d6872a2e1d8ab44c66909255a1e7528e99093a3a6a2b2c44f0aca4b6aa28d3ab06591be631d94508deb1be437a5685849a093c543568396ba01e456546ef8dde1bb43f14209849e104c06282088acf1e5c2b3568182d605dc96d567f82d205d496d42f981fe0be239dc73d0e7618c2b3ec46d27d959ee34f8df4acf31fd41e69674acef1ccc3b056758846374291cd32b247159ce34096728e3f1fcc1e6871ea9e31fbca7856738d061e42b38c47f27d953c612b854f0c01407ea78901e8deb1bd43f142eb84ea0baab37c6bf01ea4ef2b36c17501ce0882b35c48f2ad659a633287e28d0b4b94342566784de0c22b32d28b061101ae0358490a35746ac8de85b7237556fe3f595be918b1af43f586770db6242c48888d7118954660c981d2918b2314a8c56638c4e18643585659acb214aab30c6770ec1597e0b7821cacbb184c30e86b0acb7024403080670a61596624a806b23d5595e033809089cf1a9427349438cfa250ab2ac69b0d61059638e878082bf04f4004400382ca000c0af55cb8cba12ec344476b8c7e187434d876b0d0d5536aa695cb229a126c8a84ae18c762b82ae6c7952b9954961da9524aaaf1e5caab56538f264d6aa83c74b2a0d53be33494eea7e31e6c9f851ed889647b223ac44308e9028613680a088ef1f9423b53c788624f1a9dec54d277906060c28180aca31ca41be54fd8cc653f2b27c6790cfa593667b85df17a1592e8ae90b90546413ab24c7ed0bf9591e7b190ed05ba413ab22d0df2c870a7c8445641854e0ab480c563fa17e0a8c82b4d118a0a13fc7b145bf8b7e3442b1ed0bb22c60a8c829563b802a00740495639987a14ec62156378a92150429b8d06ac6b005c00f809294c714ec531518180ce4602b19d0632c633dcc16e90faac5f4a2c289559f884a567ab16c49b094e45cab15c6610a4e5042b14c0652bd53e0e27c8f82ac4f02e42e681f0ac4b0b7487b4fa1a5da07ec7d056239e7613cc79c560f9e5a0b7c8034ff385c20b6c7a282a31eb13d46b0782db05c23d427dad0c120b20a8c8b64fa19f423ed41518ff2ac4341ac86782a323254bb67a58f3505463dfa387c63900824bb4387560d85ba243a077c0b10a1e03ba95fd2bb257e080415795f8a57f) (ReplayFast.packedGroup 6 0x5be65669358adef009c00c80e91cc5545e205951694f7177c53d4e63889a112428996f09037206c0914e5f9cc6397c72d56f5889a113ca6256f38d7a1b92b78c6190c4e1acab77d37327395bb62f485dd13795bae0bc8580add303a428956e788164c92b72c6cd089611340888532adbf08f411b821ca4bf079492f436988e21e541b487bea3df04448f756dd878e1d041d183a1048a066caf487e2a5c71d041d092e32add5b6e0eb82510fda264c47888ed11de248444592452456081c19d96d986924ffab6bc1df02d20872648c25d192158762a2961cada7095491694152a495b465fd83bd16195b0e11081f0ad7b457c845834b22f15a6632286b2accf599c1ac8fd2accf599c7d683431f35599e1a0835b20895986a7183eb24e957f61d295f58cca1d2ca3a55bb8f6e5972ad3c3c52585036639a80d8a67b075c2f38407019a4cf2ac1c2510bbe4b2aabbc7f102c9551605c84eeaa73199439f9474aa5f172c2c055198d321a6c3f1550f830a0ed4a00539788224e5a1cbc3972a1d545e3f485e923a15176a2e8ab4a90f1854a4344e582161392a88c7110e3618c2a81c547158553de08480b90491535e39f874b07a1533616a82d10d4e0fe2a5dc6650e7e125aa4bc501007a115aa45c2172ad128c601e8a30a8bf143ca4554499f560d0482144e589ca47aaa0ecf4103fa3eaa144c1370511501629e8b78a7c3061ca979440a4430ef40c392212881142626480cd0a1122be2a285e72c3912be2a4952111e222bc25752398cf61fbc2a49238895f1524257490984ae55123d5c7ab12121b529d9c19329ed4bd697a8002a75f4ebc03e807f15054ebe5558079162d4d163a59538a66f11fcb55531184c25462970c40524d30c449d9941d26d1486ea8b8aaa8d5302ec35482d49047208c0014fcb868e0d641ae8fca9fa73f4c1a2835722493f4e7f8833f1fa548463999660a2d70614a4b9524a28f178c9884f618fea5af272ad5a7242924a6168810b1251393630f86170d15391e0af86ee9c7f17c49d74e35a7c220c2714c3bf053538769d5833287b7075c1ed4e0d8dc204e4a2f41e983d215a42e94b1f860249022cec59d092d237e1f18332913718eca66486f84b60872303c13919420d5c30394d6824b0beca5d889a823f047c1138124908310bc0c2884081fb2c7c07e45ff847a0fe22e4c5db099217fc46f85c890cb219443747c78f8e0f726fdc2a505521d826fbc547266d37a6b2e927e9bab1f9c992486b85ca21ac36a4ab9852e0a5430e8ab89b77153cadd92689b3f1fd4b614d8183ca594c10e821f0a1e5a626afc2d10166560a6a1c3bf2a0d20263f794f10a9e20224a1c283128534ae1db83bd023926364c6898b0059336e33c82b696ff0d841d24b05827e55da337cb050cde41ea582c4f70a0241a2575c7dd2c520e9249ed16d22d612848b448e1aa220922424d1471ebe3d8c2798f60902f140401e845701a3205c06848118a3e144a407c6352be9033e01d827f1092033a401c61d0c2a1a1a3fec51709ad1d4631086190d0d1be6311861b0d0d195e138966686430c841cf4649a78a08622aec7732689089636192e081b31fb433e83b30506035406c891f044a540a259c45325d6501202ac0551b750f86135809d0fed03ee13495fc80ab03ec1f08e2900aa12f46c540fb81f6002437c82af05460ab401f8d5f1baa37dc70643e180aa0f842598e4687c30f846af86570c7a010c07d892b114a1be415082ab109e375470685f50cbe48f472a835908663872259c5ef0be613c427992511c7d0f8602180fb0df201542f783e128f238fa1f0c6491c8e17cca30893d1c69015607d8d81007601546af86f90986360401d80fb0df2157471480551abe17cca308e350c7a38a46c085ef0be6391c324850109661164452851f07c22054a24455d8be601546af8d81007603ec37c94611c6a13046a18e47096738fc2f985171866152462343e18be6044c56640559b02015472a84b31c7e0f846a18e2887c33bfc6f4809d0c7600ec07d865707c215742b9ca31125512ce02a8e550c76360401d80fb0be217cc04f86f905423754959865f1c6a12cc714865709f61d42259c0751b02091c11d85f30c860f843448e47026613dc28b88e080ab12cc2f885f300aa015c58244b39b0212cc2ae8e3f09ee391a2aec4f1119912ce6c0855d1c7e3bfc6f4809d100638a42b98e4d088e12ca2aecd81088a027c4018e29096712ccb68855c896700ec07d82670ffa203c2594803807603ec31e86570ea324ac45288150967034c1f0c11b1c8d03ee13380fb096638a422080430c7a200c3a88d5f15d638fc1f08b7f1b022044005809f09f65b44495932d00a601540af92071ba92dfe1f093e70ea2357c17d82a11ba90f865758e3f100612cc71485f10be637a416d80a90d2e387472384d70a2e38d495983e11ba92bae07d8eff1bd20b745758cdb1b011d463a8855b1c691d4640184b31c52010c07d8b7f0012057c02f8d2b1bd20b745758d8119b61d42695c0fb16fe057c02f8009100612cc71480431dfe1d4671f8e4709e6145c3a8921f12052dfe40184b31c5217bc4088d811c8e51e471f893d89e6145c9c8889d0ff2229c5f28dd50cbe0194920948105f637a2408c0fb05ba0b846f48e1d0d3e1ef4b6a4803896619247144657893217c42f984ab093e)) (q (ReplayFast.packedGroup 6 0xac313841b2ada4a7c1e2832e85b34a543f685ad2dea009c2248a1f14c20b644d989d5081a328ca078a59017e581c40842d98b5a4a5450f80270c4e18bcb7b89fb084e293416c89d5057a100487b420588961134b8e4115acc65bd40158021004e0064225844d130e288408a897f132a25cc39481d90fda177c11888ef11760814acf84710a362634284971d131d142631586190c4e188428489768a371124226844f0b020554b6091fc88e3112c2269591131e14ec4cb4205adea26544b9823111de491412885df03b21ca4224844f129a11c4a95820488e318ac30c86270c42554a118c7ed1325045651096632dea11242278187144a1ca408a89bd049a08c4413858102aa5ca2118d6632dea288408a89bd049a28940c3898711022354118851b14d65b945048431100e07540eb8a512a4e11c4520830f076a49aa28dd41f0f4614741de851a8a3b5bd429d8a768a371fb4126818729521f34ace81572d9e18cc21fc8c9122a577a118d441283e598cb7a8115129628844de8a25030e261c39985830f46112411887ed0b66126428d94d511e223d4415851d14d6148407b890112d21b9c2dd8783287605540ab843e8a3b5b94b0397011411146e079844b089a146c2968a6a822b598c5128729030e2884224844f04aa0454b03851d0b7654ac0d8478380ea50042ddc3a92c09147612a87ed030e209c41588d511e2507ca20964929aa264c2dd8a2d136e146c41e4369a5f2592208aca251442598c12a87ed0e52061c225844d25220554a5a94d50ffe52a447888ed135a0ea441588d711ba07642ef91fd259618bc0d7944107fe1fcc94f823504721efc1b487830fb248ec29995472806147408a8964aa8f10b421889f8a96b52d4b9f894ea96b09543f681872e56264a948c7290892113c2c049ad91e2220c476894f145a26b44038d7381ee03d44db96e5134926b60ea81dd136211c4a93830f2a4a26b2516c4312e4910fe02d8255030e1ccc21f95470f9a56740ac8633100252d438648018c6620044814a25930e2894b988d72944b112c226929112b25644512853b145928864c39663138225fcba08d7314422564948c54f14592886225844d2b222894b768535144135ce0c38449089e1fb412a87cd29521c04a9549c18892113c39496ea930f598c4e096f5132a35ccb7897430c5e25ec2189745129a581c9488997130e1e34ada57459012265aba1c449089a144c4cb80e50a9e2532ba0c3a92df55cf635f86bd12f65b944c74d739382598c19a802b08920064227817d12e6160438096f5132a0cd43f6899311e22484b988d72aaa703144bb4ca3881a554a4e0d6631382109c65182210c5e5cf2651c9c10c5e328cb9ec6190c4e1acc072830c9947598c19a89c10afa18bc3f984270f7e1e54315802b06621f5cb7d91c9194556d639987eb276a1afc35e8a0099474b6465149c1830e0eec19a8733005600640be89c12a8f112422787ed04aa551c38085809383006419a802b02fa598c12a87ed02b62704b9e894e938318bc4d289c12c0e26dc36195b4ae7b056cb9e87ff2e7f153c4e0573d8c5e056c4d280f50862061c1dd8449089e1604b7a8701137a35cc49388f5046616ecb244fbd9f323ef41a38fc6a74710649d1573b889611342a5853712de56445385739947619dc522573788663fc2b9ac6bf14595cce31586190c4e1884225844f0e661cd44c894ad13055cc6695899b077225faabcc2552af15cbe21988b091871b0c4614191883a0642b82c4312e095c0607a8968a5a35034a8782a92a19292620592d0947b112c2278a3d295a29a2420c2510bfa23e4225844f241a21040c3970114915cb63178a10ae5723c44159729877a06c2b93c44b089e27d4a568a04ae4b18bc4d2552984c218bc508862b00564b64a948a4903260f141cf9723aa6a4a7aa94c3ab2a515c86225844d0a76564452e571f8892112c0968e5290bb1bac42e571d820e14ca8f3c67923cd5c6e0b983cb06e55c6617093c8ae2f1afc537571589924972b89d05721e20b747b55711878a18bc96c92c2ae1f189cb6a570d886218bc4f8570b84821f8ab84c7410741217609f83d5063a217494053a383c60fd2133c2670076027c9d157078fd2500a006c7e900195c1631789fa8bff0c7c1d0839f0fae17fab81c5b728e513662db803708aa02a434b84d8ae0352b453a56f9818a4e7aae1c6bf2b855bde013862705aa4eeab76d6f5004e11240728810ac0f112c2269590994f10246534a7badda29ec4e3462f861618baafccfcb1fa54c0e3f580f70a7e1af433c9302a63f0e4c14d43c98c5600ac9568973135a3d84a9a83c8a55b109c6cf8f6113054a26afc82af2c0d46763f7853b263d398e11a843c8ea30954944462f8c5e1d442d5896f12da19e44b7896d0ea25b944b2853b0b5a16844a6896704aa0ef4ace446f92da258433b89650a720084224801908964674729846f011e16944b3475192c2008430c84490c42006422580910d12394a317d6e52dee598cb7d8751079e0f1c956862f2df11d46b3196fb084e5b943a88e6302de088405f81d10b5a5c0a731c7512dca4ab473180bf2e025c0ab7ec4490896279c51696fd14c95c0e224844b1ca6299443d8a5cae034ab43a8844908961312b7fc7ed0fde29f2b7ec2750ec55be62d5877f2df15bee12e8427253d) (q (ReplayFast.packedGroup 6 0x1e7c1fe42d98bd21ec2112c1fb0c0d036606c8ee7094a45b206cc49f093a3bc2013c63908b1006606c85af0a42006406c862b0c32189c31080270fde18bc4bd8809129a0b641288973079217e492f89950bba26742d185ab2c0e4ab44c88989044a263a1e4c02705b20944113852101b20064317897b11da23cc925890d246e25141e4899c85b3009c00c85210fde5cf49a940278a42006431782550fde009c0c2818708e24d4a013c0270a424e1406c82d90b56223216cd2d90032148412a952111e62434225844d2b220b64ae986da8a43210400c80d90b561482420c54900311486b9085208bff0a6c9ac444984ae00ae2a793a0804312948a240198c42009c06c86190892112c0158a650d1200641e7954c803300ac01080190126210430c86210d1203641e696fc805700ac52288c3004e17fc2d68a73132e1ce40c69401104e22041c482830c5e2832461c0d90b5e03642d58a6500fe265a015c0d9078e00aa446c07f00f22582420c997004e008430c84490c4200642258a6501261a2403f8edb0b8b3b7424e8ee28497127c2559150805703643fa862f0e8218ac015862104964b64ab7883d046e10f4a9a970f1d69092e1258840889f03cc29940278c5e009c24c83a900421864310801925b21a2412580931d69092e2d780d8804f009c06c824b0b5e2622013c02707520364315802b0c42113c19885c50e8218bcab7444f8496113c44683a900421864310829b0d123ad2227c24b089e0ea430c86210d1203643a086210c5e1fd4131843d0f020d9cab7488d8346210601080190496024a40dc5130d651b0e28b90808bff169c06c45d981ee14f498a9572889f18bc186424b8b560362013c3a90c5e009c06c87f50b821b0c227844d0bb229ec125843d04c608dc1db83b125b217fc218883d12b603d440d483d8e820e9240dc0d914962904b8385a3030e28fa2ffc9f50bfe27c2125c0d90fea10f4131824b138e253c3738d7311e61ae403c81230b56152c29046c3875203643fa85c1082e1b0c1db89a88d870ea420b85c5076e1b0a3c1c8071062080a373c7e90bf91b0e126844f089a176422594ad01b21d0420b80270fea18bc3108a37145227c4b8689cd144e178c0ec81870d86256496c956f074a0f941228b812d111b0e07a936f041117161d883b7142d170620c8dd0804f03643fa862f004e189c3ca841b087a08d416a83fa8a4709841e287f3083610f228ec7d70f7d0b6616c9717140114267a2960e88e31af435f8a3d2dca5c9a16cc6bd0d86283208ac54f0db1036606c862f142204544b7880914f9045606c972d022a0364225844d2b2229c429d8a7c822b0bb4013862705aa036408a899b0862598cb7a8a792c0e29c407f847113820b62238c0d9022a266cb3196f514f2112c22784712df64eecb7f83d114ae52b40ee930914e911c606c81151336598cb7a8a7905b327140ec85df2dfe210208ac0d92cc65bd453c85ad14ce5cec3178a1104c24a5490c811d022a25bc28e89eb08e2271452b825103b2177c206878d057a48a42fd411581b218bc50880f52cc6095c94a811d0b5a299cb9d85a514ea54a403e881b110d036616c85ad05b2169408a966314be142406c852312ce095c48488f30d7218bc50283c52df62774b7c89b88a47036416c966304be18ac015862f252a5c44238833081b3045416c85a514be142451f80d90c5e2812284c54914e511be33e83b32b2d0b66225844f0a1252b4b3196f5089a148c90c96b308de0b643f696f50056008401380190b8253542fc89950bbe176c4b996ed131917063f696f50892112c226844f11e223b441585c51ca601d4373899513065ccc4cb898f085e19dc35e91af234e170447e46e7adea1134227950f14825ce48d791a70b6e46ca2e2c8f112421fb44c48a3b0e6a4d1c6fd93fc88df1fb401084490032112c0478acd0dce11bc72988ed04ae26245328a612e0a28ec52e88bd030a1cd435e80f7100e171447e46e7a9aa24244a645bb84aa52a2291c5a10a13045453986270c421864315899104aa1424534851b8a765bca284c44b089a5b94ac88a051012259a102c7c90a45045610285bb022a152c2a4896c822b081401384490032113437396e92cc6045428d82570a121c04ba087cc8dcf1fb42dd851b284e23cc35c8783040a0454b3196f5004e006407586e7111a20f40b784270441223612b80c5273e18bc4fe89f11946282241ec7ed0b76146ca1388f30d72095c3c189b5019218bc9cf89a48a370814b3196f512d204543738959107a253c28d895f0c5e0984238483d840a598c08a86e712b21e0c2dd84990042188412c862f243211c4b7d842712be0f140e88401053a22c23c1c20512a61fb42dd942711e62434a2189e68dcf1124227872902e616022ddc2050b76258431789fb101229922ddc5ad022914864b0854f14c9081608a844b089a16b4102959105b30b64b908a6485b314dc2a48a6e840b0454b319295040a0b62284c449089e05bc2c042058fda04542d6825f0e66598cb7a862f243211c4aa3851d040a28a44d48a1b13e25cd4a374205aa8e1fb43998509137a26844d889a503ba1e3420082bd07be223449d86bb0d8608144db451d82de109cb8f82208a131fb412885090a362824461960714d5146e20185df2db5142612889f91186581c52744718c56) (ReplayFast.packedGroup 6 0x25e41c3801f04de005c1038955011a01e475647c784e609bc13890472226439c41690b081371f1c37589f301360db441d47c78dd627cc3ad807713ee27bc1e8869281371d6c4bc8387084a108c509809b13451bae4e487c7077e27bc13a87c7077e27bc1e383870866081c37547c78eb625e4139826f268a280c0c3838700ee27dc0148271002e5c241d0839f141e1cbc3e887dd046e090c21e87c714265bec21289a302fa27bc4e481d702b60eec7ce930705ba3efa3e3ca0f070e028c03b89f70f121f9450587c70eb625e403b89f7085a24d449788d711fa510435e846d0a6227fa3adc27304de1d6cad389f28eb71d6c4f792951133186c31486b08f8f1f9c3d6475b8eb60f3c03b87c713ed1d6e3ad883b941e0e1c05186290766282c37c867922ce21e48a0482d85860b0418c831704f209dc143469386221a4a3adc38700ee27dc13983cb13de0c444e482752d990e1e03b89f7070e20b41df89f3079a283c39a83cb12f20ea4051807713ee09bc13889c9061a282c37c87eb0cf21d6c48f88812a4a0f54aea902f1d9204b47f9482d87fe01dc4fb8273105a27bc1ba83730e52284c205883a905b01dc4fb8403080a268cb7d8a12870f0e1c4f740a381460ffc380807713ee09cc41689ef06f62724203883b82f2268a416c0a300ee27dc1c3c4011391028e1c389ef0146284c3838a0f105a1b044e4482d870e27bc0518a130e0e283c03b89f704e609bcb8489f30f8f0c444e4869384e60eac34946c184ea01dc4fb8273078e27cc18896cc81470e1c4f780a3134601dc4fb8273084e1b0410389c91b3e09d44f9831120691b0605189a32df6109c1c389ef04e6007c13780170dd60d1c7e590ab05421b0476746eb92aa01dc4fb8273003e005c81a831113e60f144bc808d00f23a5a1c3c0a313461c04139842302f20dea103ca0f04de09c450586f910761eba051c70104e609bc13880a31426081c507838712f21bac4f7842506ea0dec1d483bf02aa27cc0c287c7105a282c37c883b939219e445890fb05ba04b47b9482d92f209344aa8079035a20a441692450d724bdc4e447c7884a1ebe5078a0b0f0b1be433c90628dd70e1c4bc8207141e07cc0148017066a0eec0ad817d0dd61e142198f9e8f0b09cc2198fca8dd709cc7e483471f390e1e1038a0f0146284c03b89f704e609bc94a89ef070e4b0c4f989c9075e0c44349c27520650e1e0518a13252a27bc03b89f7078a27cc188838704ea27221c3c2732d99081e0518a130e0209cc34989ef040e0d741a4815b06aa40cc1e78978840f1c040518a130d2601dc4fb81f30052005c10385df140e1e4c47185af12f205f421983ac840f028c50982510e021a4c03b89f703ae081c2d78831111620d444189ef00ee27dc0eb81f30052005c4bc817d075a0ea41e389f3030a0c443e383868d2709cc1e6842506e9028e03b89f701461a4c4bc824d0dd605542f48a49107224dc6ea8a0a8dd707cc380807713ee0eb41e6843311f10eb6139826f2e120de44f989ef075a0c440ad8fc88d27028c3d18701079e3d8403b81f3085619d6139842f82e60de2051c70104e6283c38389ef013625e40b983cb06f1026e2f4824d141e1f9403b89f704e609bc1de842f013627cc9a283bf14060de40c395a2813701dc4fb8a0f0fca093404d842f077a028c9e1442f8f124b3c414441f849a4c8452440a38c3609bc31184330d0e57ba04dc3bd049a1f9403b89f704e60dd41bd83bf02aa27cc524862f106901de4a4827304de09c41e493a3140e268c0ec883b083e105c50983f507ee178c3c38235047a1f5c3e783a7087a27cc1d483cd079610bc50789790fca1cd4126818501361c04381870506f6055433a8207106a20c4415888311ba201c47e81ad2a4a503492e878501461a4c03b813f050d19d641d827304e24e8c4d1841f0cea284a04dc27304e24e8c4d1883b082e0fd411a83f70f9e10f41e5897904de08f43eb83a713e6107c50983cd141e0ea41e48a071292026c33ac4131391026e0c2824d0e6a1f9421787870bc607643d78939195a24d449b892f02b2055c4418921113208cc47e9525281a1d6c92e878501361a4c3758675050d20ee13982712746268c316861b13de20ec96383f507ee284c11a823f04821f3c208843d11f224ec4a6872d12960f3c0ad8978929b09cc7e99064929709cc13893a310764b1c1fa8235047e09041fb87cf087a24ec50989a313de10441e48a070bc63fb249dca1311f2268c4f784110c5a186c137801728fa071c7b0872d1203432c83282a11de523e64d189ef082209cc01480170e0e283c1e7897902fa056c7e58f9e907727bc13982712746268c1e48a0703b20ffc20d8a130bc624044bc93d3107623e2480c9ef0836284c48087070b5e283a480c41b142609cc13893a313460f24503878707fe479247cc3c9140e177c12888f90dcd0f260f783c8883f09cc138841f258d230e26d8cb091831b1c1844893877e59d2446c2bd0d7e4aac36a4841849a4ea42f4889311ea1b9a404c7d70fa2105c73183f88ebb4b741bd462f8e6a06144158883124206c4a92875d0c570554a0c46278d9a2302269d67709a65102310c7650ede1f8a30cd21f08ad181e210821c8bf3153c2a28aac8a431cf4335447180920242226c2a9202d112e7b7917503fa3faa1e4c27304e2)))) (q (q (ReplayFast.packedGroup 6 0x9cc13892c7035a186c3118859040e27420d6c75b00560e1413781ad04e2142403b8283058600ac44c81ad04e609c49638a390802569450a42c391321fcc0158221239209cc13783a70fae34320d6c75b00560c644eb82c301ca06b2161c2f30c5a186c31486232a7e274a0d6c75b00560c644eb943f030601d4110815500ee18b4139861b0c5209bc311808b12ea09541619345139e0a0c1d88185035a209c440940d0b4e1f0a161c9750eb600ac18c89d7287e060c03a82c313b50c66179854513c50b0e0c3802b113209541398271258e27443ad8077086209bca1f91c9044207940aa89df035e1e3441589e30d7e1fbc47f872f0e720b0a179c02b0eb62264143943f01ca060c1398271258e0c644e882f303ca277c3c687ef239201dc35f84310c5a186c314826f0c464ed439783a7139e1ce439a89db0f86169c01582210056007c00b96e086331d6c015828701ca0c62179c75b00560bcc1c2c0e5050d0c6613883191c323d52179c27304e22264963807704e2278c52982bd06323d52178c10723d50b0e1d389ce822b1fbc22440f5a9aa0ed431788f08057045401580f5133e0944139827111324b1c4e881d700ee10c41c283d507ae4a5418b897513d21fb416183a9077e273c39a862f22d60bcc47f42c3913209cc43640f58056267c128827304e2226496389d103ae045403b843104de03d4806903505e20bbc4f187ef0586273c3e3878513d103d6015899f04a209bc07a90c713c6226413786230bbe277c3c988e324fe1bac4f440f580ee24d4139826f268a276c4f187ef0f5e1f1c4ba89e9053e0a84151920280570454139827111324b1c03b802504de005c15e89af005623e416e893701d225747a480f505e2294c3f7854f128124de139827111324b1c30d86231276081e13a8937040d24ee096827304e22264963861b04de188c13a88b1126f24dc50c48f9805601dc15e885984e609c444c92c714a609bc8068077050628e43e3878514a900ae139827111324b1c03b82bd135e09441c282db05be0c5c52a87ed10b225740158a5290b309cc1388899258e0c5c52a80772c0a0ea41df8a530cf2216451c4115822a09cc1388899258e01dc176826f061a278c13186bf253e23e41c2909d0d8224d614189ce91f30ea444c8077252a0c5c1df897513d224d44e7411591f209cc1388899258e01dc49d895d022a294a49dc27304e22264963807704c6294c94f87ef12760e1494a8317077e261452a940b147124ee03b826f04e224ec84e48f984e209bc47c8407213a01dc49dc28304e2408c137909d0c36188c13a86c1054624e650a90fb126f0c5c34348f98eb609cc1388899258e01dc4df86bf11f20e1494a83172c0a0efc4b889c3075226ac49ac283030a1cd4ad948f980ee09bc138909d05061b044d5486d8e520dd208ac6bf0fde49b4436811491ef15b42e848e584b2597a002c00511ed21d643a88e4870f01dc14186bf08620c5c1c389e912ea1cd49c7940c8f8f09cc13787c68d83186c137862304e2427481182a3053e43ec36090e6907708dc21e482d8506290a40ec25d27811f1e1e397088f5f09cc13795a68eb75a4403b46eb8cf24322360c3c70d0d1a4e130929e8caf09bc2ecd72f1d69107e12b80790bb10e1e139971a862f09cc1e68316870b0e141c389d1081a26ba1c3c4010806267a1c2c9cb1432101c4d343838fde1af440e93ca863309c416f82e120550b0e1ec8383070a28ba13bc27704de0b0cb2543178e460dd2161c26f2c8909de137866d2c960a9c156901480ef01dc13b8623062e0e1c18c841f0586195c349866d0df248f41e68f61078e1b043758957144625f43f780f70d7a20749e646eb84e609d482f903d0686422a360c01f002e0234139895113a2272c4e78975062201e4769469384e6007c1378271002e4d6404681c707960f3c1e286930cf245dc8449133221a3ff41a282db13951a4e31682730c3618a43118a470f86047452a84012a09195e00f861b0c5209bc00b8eaf011a098494f86b0883f0c5c1c383190866107a18cc07704ee153c18c441f80ee09dc1378eaf00ea107c4a889d90fde19fa20fc2731132109c21287bd083e09d481e908b067a413a20fc07704ee269c4ab8a23018a21ea1d6d03d209e0cec7d2438780ee0c5c13b8273003e186c314826f002e25ac53689e30a7a0e1c2198eaf011a4b0c52186b1084a106c515869314a50e1e4f1896b003e186c1378623002e0b0c5298387137e0eb42008409145629fc94a9679011a1a1c9ac43ad93c6007c30d862904de005c82f90c304ea0a845158eeb0d624a540464387804a005c0f980c5080e03a47b743198a76258a18bc30b00ed0b0e139827107ea0fdc11f87d90cad0b069448e5d1cb50a1e30d86290d6509de08886cd0cad081e13782071e920a8c7b9420784de09c416e909d054643ea051d6251edd026e8be9061068e448203bc9c90eb625e437589f3030a0e1c051807713ee252413783b10136081c34987c713de1094b3c8a13134609dc39183ad2c0605542f4841e84ef028c3919056840f026c1c383cd0d8227ba04dc38701361ebc04d875b070e007c1378271002e09dc84e82a11d7a081c046427784ee09e44a4807713ee0e1c37589f301360b0c160882d054620ec18c8317050d20ee139861b0c461a1c891482d8eb6) (q (ReplayFast.packedGroup 6 0x14d446e88ed2aa920261df88092afa0e8c3e7883a93031aac356873a92ff0f34b02497d808a31e24bdc04109f211524bcc145291522b61aa81ab1c191f2631e88ac86bf0ccc197835f0dd10bde17b87c9272525de2b1849482430314090497586ba3f2236dc7ef0db50826922820892e70af4ae3942292d707944b5497180de3f324b7c7f3170525b64a5821a8c0f078c303496b84b64c4a4b4c07524b1259e14092a50cbe057a4b2c057256d258e83283492069258612e87f3084e4dfa4afc10f005923960f288e492bb53bc2979686915722ac23d4561827215824adc0ad2b0122be12888ae92b31f743e9878092af037409949558bca58724a9c6612cd1006600c95108e270064389495180325b1a3cbc0190f2d253e00c96b88c930064324494d80325a024a5c0192789252600c96728e77006439d4947803259fa4a0c01926f124ee00c91da926f0064ad64935803237f2498c0191be11f1600c87c491ff00648cf48f78032511244dc019286520b600c94348f230064a1b472d803233c237cc01927ad192e00c93b68c630064943418f8032063a316c0191831178e00c8c7e8b63006449843c98032498a1e1c0190f210f0600c91dc833300640cc402d803200b2132c0190c6100a601e84590a0a034200fc265005218b430d86290c46007c1d883b312ee16bc4f4428589b60bc200fc029003e0f0c14289d104ca01dc015842513da278c1e087890d7e1f9ca9985a313b50f0e132802913960eac00f802b04e609bc138843321520c444e883c92746106c4ef899f13da178c85d4265805209cc13789cf04ca272c49b92c32e1225d41db83c1805227a400f802b04de278c37c8679086642f2142c4170055007e00f807705060996014802b04e609bc4e7893713c64d1413282850846276c4ba89e90df2267c12683bd0fd619e4af79202858f3c6c752428584e609bc1e19708835b129ca4b418b8882525c01e932c81f7298c52d40259fc20a8c7ce401f803e01dc141802904e609bc4e789cb126e4b0cb8489751a5601dc14189cf11fe274413782732e1227a49618975268a276c4a3828504e2278c37c86790fd643bc88c8f6920aa134c163809d01f5007e03b8283005200ac4e785b1086600ac01489cb04de09cc316801f0c36009400b92c32e1225d41e0808d12a203a4a348079035a1cb40c545b1805200ac137827300ee0a0c4e78025002e24dcb8483c1084603a21e0c61b04de188c09686871d690996139826f07824b0a014c93b005610cc03b82ed061a09942d782650b6206fc0e4808b025204b412f802b0c5a186c311868b24f620b444d8249005600a430d80250c521ac4359842708361edc0f8864b0a1617342c0464b91ee144a2d8c2650c3609bc3118eb50d1216c43434265926a24dc13782730c36099431186872e121d3c3448499005600a431480172daa21e43d18427083605f44a084bd0c95250603b8271142a260451c893984ea0edc387c2bd2041192e03b827304de0a0c32590a91f6242fc49c90b3068a1c3a49ac93504c9028609b86e3014123fe03b82ed04e609bc311827111fd24e603b826f04e2402c80382bd129124d60158629084a5b52325c3b1075625f2132c02b0866099213bd5d51d523a42132c07704e6007c132826f04e2005c75a808d025a024c4168499097e09dc49c8335126a40cc810900b1e62415482482bf057a0a142208635292e192c44e905111f615bc3719712926b00ac03b8935057a250420b894994720ec44c2494180ee0bb4139826f0c4609c4b84839f2ade08f43eb83fd14aa0ef44c2493584de09c449a493984de3ad400b801f011a09dc04984bf093204b413989392e1225046958999077225f24a0c82d005601dc316827304ca09bc13890332042402c798905520920afc142927b088218d4b8994970dc64c3a49cc26f1d6a005c00f8093011a04b441685ab00ee09bc49c8981148e34ac82a8679148524e6141900b1a5624e249dc02b084a226249cc3b3133124de219802a926b401c153902e91ff0e7cab7823d0fae0ff247cc5d51021237e01e8454913709bc6d68dd710db0a9c004482d84de09c441682ad10b30a7c7a782dd214d20b613782710f5e203e16e909b0f870a8c87747af9e8e0a8c7b4431984a20c62006c251001917862f0971488df1cd4237478587fe599a3adc7f52db91ce63f592108e43095491c46eb9df64f7a13dc27b1d551676332859c8d83053446f45a78076226a292c63d101d13961e2931088ef1fd43904321832e0c82224c50b28d50f6636284e4870f0064176807725b50e1629b852486331fa49a0431784aa11da0c0c26d03010c5691a96aa86271044a8042f38d7a54b2162d3551e150b0e3f6940884fb152c998427b855657b2103c24d245906b6213802b840e06b403b826f04e200ac13d82bd0506427213dc02b0586081c0d6807704e609bc1388283213a42ac1ec831113960c5c1c387eb13d100ae161889900565bec1d487f3040e06b403b827304de0bcc9a28d9f0f5e224c37c8319057a0b1c162894713b627a44ba89cb0fd619e486490632246134c14280fb84fa09ec18a831301f50c6617981ad0d810bce10381ad00ee186c137862304e2273c15e909d20460a8c13a89388587081c0d6807704de09c44f182bd213a1b0441642078eb600ac44c828701ca) (ReplayFast.packedGroup 6 0x4946c244d1813217bc2f9869109a213bc72145f782ca13c422988a1120a229441283490dc623ac38681f30f4626aa2aec2e71a75156e252849d1aa90b9e09e877f0cbe4b32144c2810fb61f544b3855d02bd04f62f882e7051204f43bb8188827b04f46d2828905ce1ddc3468845001104f6173813d00121dd4144868c8aaf07f4583413d85ce0a8c09e447d88fa33e2144c4330aae375c00485f10bde211c6f582a3108a0a244968e790ab617da144c16508ba12644d78e810511211e2ab884705cd0a260b284f11b6236a45b7863508a6010414445578866155a2fbc16508ba126427885ef0be636946c38db11b7236cc6db82690082110409c805f08aa22743fc87f70f4e026428f8db48aaf26d425b82e70ade15f411d8241043a155c6c38db91b6636dc5b789af125a395c37985f71b69155e4da85ad134e0b9c2be87750cda126438083a9136e155c4d883571365155e0b284f12722229441280430476090410e85f10bde04743af89b11366249c0ff88d915f62ecc5d881630aae507a4dbc16508ba26da4dac9a705ce15bc2be816508ba126419a836306da26bc4da89b79b960a846aa49b582ca13c49c88043114a20944d889b30d1e52524d9cdc90542354a4d8cd890542351a4d7c16508ba12642788d871b6236e45b78139135b01040b1927708a926ae6b585df0bba2f52173c2e70fb61f543bf843324fe1efcb2e4573823615ca4d3c4c303a2269a4c7c5ef0be2263473c898f1b35269e2f8877f0b65269626181b6934317c42f984b72d91267631d83472bc5170e37086e3133a36e2173c0091bae0a8c6eb89a10012261c6df89a31b6226946f589a7042e36bc3d48deb10c200240b284f10b86114c17388a11b5224141a1870c934f00246eb89a1134626946f58269130e16f44d38dbf13521f6c3ea83ff0f7e26aa430c6df0dc221846dc49ab809636c42208dbf135636e40e589ad1b520d844dd49ad8dc236bc3ed82410bde0c3c1a183f92bbe2f1c48a83d511f6369c3488df4935736bc3ed82410bde3a044308da907f218945e38df507aa369a4d4c7a9134f10cc6d749a59b6236fc0b284f102aa16044cc8e81114a36a441288eb08662dba4d1c16508ba362a4d0c165047609044d0845d170e35a400581fd02aa086c2f984691b6d268600482a3133f36fc6d88d69001605544918581133b3a046d4499b9546177454e49998c6a010422d4995a426010478149859b8e0aac6d24845850221141548d48919b2b8c6c348899cf2382a3e6c63925e2544a36dc7330fd6479a2ddcdb50b6e36e22c2c5ad1b1511e60bc8c9087af04b402294a501210e1600d8090845716bc0fcc5ad0d1905960b281f30b0a11e42f788cd0bbe0944b798d0e82cb059435a81f90fb61f542138d0c8453061c2dd416583f2055423c85ef0b0a2fac5ee88cd02ca2c042d78bdf17ba23142d68bc882cb1fbc5f581870b7611e43f782550c0223cc48683a90b0a1af44ca87db0faa1f7c4b783d707761b6c5ef866d02c907e623c823b048217bc0fc821b0b0a23344cc8bdd0d7a08a4ae48b0084531f6c4ca87d50b0a1af43f782290f7e17bc23c8bdb130a08ac20d8bc3085a1e342d7888917bd08ae1ff85ef08f22f6c4c289950b0a1f6c1138257152e25bc20d83d717861e3411582c38b5e2f7a115c73304560e145de8bc901161392114c5ef08f22f6c4c289950e021ca438e83d717be1ccc1dc82c30f9a4ffc2dc822927312666120823b03f2086c2f784790b0a23344cc81fd1af5265623c85ef132a2f842ee8bda9333090411d81f90436161423c85ef119a36624cac5df0bd2344a4c8cc9319310f5e23c85ef24c907e63ed87d50d6a07e43df842707ad263e728835d1b7126364b28da31b0e0d1c6c649659a7237fc1a28dbe87af1f840fc85f10bde528c2b5858128ca07e4a5185ef0be21f842b5858508f20f5c466c53b17ba177c68747e18c4a185c35943d7801216046c584bf131a356a0fcc6b50bde17cc92884790fc21f6c12385f10476090432287bd0d66087430e86250d3e528cabd83fb0ad649840fc8deb02be0a0418483d71c2e378c0ff88cc87af0f5c3ed824107f611e42db85df1bce23365e18b97057a2e9a1ebc7db04820fec23c85ef17b6310466a8c6b03fe0af46ee41f98476090410e85ef0be6494423c866d07ae07e46ca8e151c6607fca3f41f98476090410e85850a2e07e22c2c4790bde17cc68285df17ad07e66cc823b048208743368e4508f217bc2f985b71a1e2f6c68286bd03f24d0a1ebc7db04820fec11d821d08f217cc69e8d971c2e378c71e8e2f03fe2fac5e18bd717ba16141eb87ef193511e64c788cd132211e425e898f08f2233495489651c75263e27a84fd09f2263c27c84f51c4a12f423cc8cd08f213d427c8e25119a11e44ca84fd09ea35ec6ad8997897e362a4cac009119a11e427a898c88f311e44c8ce2309fe38ea23cc4791c76362c4b2c5031af111e64c886910c4a1a7c6f1826b1c76140c6bc8479096a38bc096896488f311e400449918c8e1aca4c7ce251b1635ea4c6c2af1b6d259622180090b7a01342f885ef294e03ac2b580991c7a15e42bd84bf1c8637ac6ac86330dc200cc09c896493130044a5249878c6618dc6df49859a162faa284c509213a3d2416e900c93071fa49c342d98fce104c16c483ba6f6))) (q (ReplayFast.packedGroup 6 0x4f40148e031aaa0aac6d8422b8bd217745d9413d845604f2136c5af0d1904f62ad826d027a0b9c2d580291a920a94939898485cf156c136813d026a15f4268816509e217c42d9874f1b7e170c6a48639093e00dc49587b311420edc48282e70f461c222adc135098607248ff94dd02ca17bc2f9812d102109b60b284f1027a04d42be829f055609b41a98df90ab615740e4812d23fd15762be826d02ca13c42b88d5d1a961b8432f87cd0e9e49fa2adc28b1a96351416e8d4d240e0bec00d93e2851704d40b285ef0be6130c0e494dd102109b66b28dd90986019494e413d826a15f4014816509e2384431c813d066a09b46a881c9008e36b41a3951306b237bc4528e01137620544bc81f31ae209d48ff8113000109b60148dad02ca13c4268849f026a15f40148e110c7224ac4508905114a205409e8029026a15c4705857d1c225ac470083471bde0cd4370816509e209b438487a30d1e16ac2d782e7135625e40f98d7104ea01e4000426d80521d3c347413d826a15f40148e110c7215c470586e109a20594278813d1aa2127c01b892b0f6622843a789052bbe1e8c6f4413d8afa00a470885711c161b840b284f10be2130c0e485b30e9e1f346d6413589a200a42ad85811d020a2c09e84c304da259409a8e111bde18e42fb849b1c1104d61368041048a00a43ef8e8107464c64261816509e204d46ff8dd90702157422d863d1b7d157609b85f10bde22744528877104a0c6c0b086df034658ec2b54135848a00a43ef8e8107464c64261844302ca13c42f885ef0c72484c45089050aba370c02f8587026a15ac30f86df0c2e1c2c3a7868a8b0f0594278855d1b8609a490988a5104a227402087f702c602640f981fd27aa35ba2aed213113a21dc09b858684db091401487df1d020e8c98c84c302ca13c46c78da31b1a362431c833d070209b4a898d8684db1b8c2f885ef113a228443b89051ada1c2c09a874f1c9a15aa09ec28b048a00a42ad85811d0213440b284f10be208ec2f781d30aba09b46c78da31a8e363431c86e3093e0cf422d87b3113a228443b89050e1a1e8c1d98d6d026a04f42b5426d9d0200a40b284f104da35447088def093e18e490986e3069204dc4d688a1120a349a136ce8104da0d5419d8dfe84db3a040b284f10be217bc1368135026e15ac6a78dff0dbe127c0d5863924264bd445081f3120a51dc166426d82ca13c42dd85bd10ee161c6b2805704d916f60b284f1103e22740b09213035635922ddc16509e2353c6ff81ab132909b643b844302ca13c42f785f304da1fdc04c851f0b76161e3718587280d16ee6b28e43093e06ac781897a8b0f18e4909899511420ed4a29428b848a00a43ef855b0b023a041d184d1088617bc2f98e031b2638b46f9835504da04dc2dd85871aaa015c0d5828b02c20f4c40f87f70132147c711809f015235d4b3d8dde8b0f00a470193191b960a7c6d8455b8ab6161c2ddcd93007e36c22c3c0410086361a2aec55d008200dc6a3455d9b2600cc6aa455b8ab636c42ad80291c061dcc2f8855d0b664abc977829f1b95157626182ab1aa9156e3b9856f09a200a40b284f10ab616f42ae863d2a2622744528877104a161c24c84c30b76193409c8e490ce63544347c2a124e6371a339c63d055634ac48e83671a9d193670582ab1ab9161e3b986410ade00a412285f10fbe16cc9628e4d03460e942c38e49026a1a3c1b3832e8abb1dcc2b7816509e217c46dc8d87027219342d981a302c22084450845509361572326c0291b5a05942788499098611546a488a5035652ba2dec55b0ee6190401483350c9a36b46c3833b0b7a36a2326c3350ee61904014864d06a20d142de8dee8c9b0cd43b986410052363c19c8d8d0b7b1ef432645bb9b1e0aac6a345879b1e0a7c6c4455d82ca13c422d863d1b6d156e3ea823b005210f2268c9a11b6600a44d08e05048a17c43ef85ef053e0aac6e68d5709864bbc98c806507464a745bb42e78bde26ac0b78b630bba2da2165c04702f90a2630b8cec827b1894b6a41258cbe1a22067c36107160f42014c13d005204942d5816508ba17c42f992b324e61312014c1250b5a059422e813d0502269c0af80290b02055495c800b025a38aa014c13d0502269c0af812500ca16b40b2845d0932154c2b88de51bd600240b285ef0be6144c4088e2b1dfe004c04c81fd011a044c4c3899f131e00a46de80ce824b04f40b285ef0be60494339806503a253746718810824b04f414082e700120b2c1448165024a15ec2b68deb09a212942888247047609042f9821b02662b347258e451af607f42ad44d1827a0a04165823b048235946ae84d1043635140fe855b0942356a2adc1650bde26ac3d18bcf15c2142c2dd44d182ca14346ac8d5b0b6e161a092c13d05020b9c00482cb0512156c2ae8635024a359426881550bee16047408d4e89a304f414482e700120a04165855b0aba04946b2816509e218d422988a1120a37ac2b88d491aba5ac4405412582ca13c417380090c6a114c4508905027a0a242f881251bd6072c2d9874f055e36fc43089a90e11049600481550b023a0409282af1b510496004813d05020b2c0b284f10c6a114c44e87f9296e00dc02b84430b7a17c42f785f304da04dc3fb80990bee134447d86df0ad60074092851f1c850496054809f1bda) (q (ReplayFast.packedGroup 6 0x1c340c287890fca1ec48e8891707c2016c41f4573806e14042b9406180c602140308554919b04c4124488987da0922013c8eb24ee009a436c4f92e0521860238756908f1e5420d87be908b06640bb91ce904b1fb4a8692012a1d208e05b824890171d04a7547f78cf20ef43af40f781ee1af49de47e384ba078c20c821889d313ac27486a50ba91f7e124894b0ead1f6e31f85b12ca9002600489708fab002463c47cd801225f23e4c00912a5188600486208ed70024a284757801251f239bc00929ed1c2e0049518872f00241cb46f580122382377c00923ed073e00481ce8d2300246af468f80123872342c0092d9519ce0048e4e8c9b00243424609801256322fbc0090de917ce00486ee8be30024b3545ef80124c9a2f1c0090ed5170e00496888b7b002473b45bb80124b922dbc0092755161e00491ec8abb00249fa414b8012052a2adc0090bc5155e00493be83b700240ed430780120c1a2aac009242d134600492a48967002490743c980120f220a0c0090281127e00491f0887f00243f142498012092208bc0090dea045a123c52f15e10916004897109250906004826f0f6a1ee435592a504c9059601d80391f3905862aa87370b19057ea3188da82bb1b843e4413d8c7e1dfc40186b2826b0764ac140a78c2e1a1a02ac6390aad00a601182d680170044985400980aa04f42be813d048a04d40ae81a30012059427885f1130e15ec2b885b30932057c00580291b6236e46df86e1096500a60058135055a0022005c13d026a00240aa800b02ba068c0148dad1ae20a8c15780a70b1235420afc135027a0554005815d034600a419a815f1b5a35c4708834706b237bc4bc8e0082bf0edc0ae413d82ba068c0af813d1d0204d43ef80290faa1e040b083791a55057e09a816100120a9c0af4161826a0024014816102be0a8c6d6416182ca13c409a8deb001200a40b08e031332228448288a5104a18d40ae81a30bde04f47088e811bde23ac1a486e303e61c341bc822a82c305740d18135005205943ea85f10fbe13420aec13502ba057c00482a3087d057609a8009087e0ab409a8009087e091c0148d5102ba35c40b08deb0546383c053423b86ca25e20b0c16509e204d4004843f0c6e00a411d8e032a262294412804302aa05842c08e811bdd05760b284f1026a002421f8637005208ec7019513114a20940ae800a847704d401481650476090422e857b1bd6156c4d1849e8ab704d400482ad087d134622e857929f1127e6b8821b03fa38242f9846882bb00a42f885ef03fa00e40ae8161027222246f7443f887e04d400480291b5a36c42bc8dbf1346170c6b4800b03fa5a7c1aa8823123110fe1238135001205942788635087e01046a484d1093e38dc6d9849d08a64bac2ad44d1826a387a21fc135001218d4123816509e2116c4508905087e352471b8db3093a156c268815e8ab700a46d6813500121f543ef85ef0f0236fc3ac85c319f217748e24161805204dc0b0833b069238422abc34925d110fe09a8451048e3524268815f087e267a268c0291b5a04d4436449f805236b409a8009001635a4153843f826a002405385ad0b11091e09a8009056204d40048029055e36b2122c13500521f543ef857d0f0104f609a802902ca1f542f887df0f0250a42d94135805205941238245047609042f785f3026a11742bd813d03a6156c288850b043604cc21f849f0b0e2b3471d8d7b0b6e155a24fc43f048204d42bd823b02ca144410d850b0ab604f44d08d571ab235142ae8d5a887f090409a857b04760594288821b0a16156c4d08d951b2e13446cc843f093d161e12081350af608ec0b285110436142c2ad89a1005206ac7028e071ae238242aec1fd1cad156e09a857b0ada366c0148e0b027a35740d5823b048a074c0b282470482144410d8d7d026639140fe811b150104f609a856d0ab604f46dc455b82ca04d422e846708ca156c2b68029027a382c14f8dd28ab7019496285af012504f609e813502ca142c21f8db5027a10fc6db81350eae127e12081350af608ec0b285110436233472b443f82ca04d428585110af615e44d0802909e210fc6c78d951b46359c6cc8d9706a618ec28b85b7013e577c8f084d4887f090409a857b04760594288821b0a1615e44d0843f03fa2b8471c8e431cae392a21fcd851af21b8431d835d087e34da09ec13d134604d209ec13d0b5e127a268c1350af626840b28d950a16365c6cc85e91cad127e09a816508ba1a32145c8a71192358209ec165026a1174120857b0476086c2bc8467005209143ef963b1b060e9409e828b05cf0de41be841706650a2e09a857b0af217bc115832f131904f60b2813508ca117430f8688826b00a42f881350afa15c409e8e031c4e38b437082e70986072402385b30e9e13446d8863b06a61c2c48a8877093e26ec2ad87a91c26085c145455b826a0b9c0e4804709a200a409e85711c4e380c2be8e2d1b620d4c37085f1098616cc3a7863b0e16245443b849f137607cc48c88e902ca13c42f785f30bda16dc71194dd0a3d134609a82e7039217c426185b30e9e15f409e8e2d0ae2389c37084d1005205943ed87d50bde17cc19a8db10c761c2c48a891b10ee213c24f83650f7e384c3d485a71aea143c7128e230b6e145c68f449f9c0609143ef83a31be64c643048b0485cf) (ReplayFast.packedGroup 6 0x3cfc16f902c9a970b8416d8f569a9308f405e83c081a300f406888de9a8f008c05c89c69a8b248c16d95d51d8534f606d80e11a1d34ee4588d39abf6575416f92889a6f57444e582db2201349e1f8814d0665347e7ae904705ba439a689d0f91ee20b748304d118b4a217a687c3c1005a09240a683a69a1b0a8cb184d0b8b42271a682cf3320be140c8304c9182f21922337c66f19223cd267cc4f31f0d33c6ad592c894e33b848b182af20a516f6072825b2b56060c09985bd14e129060c18a40949f060c92c8a4e99db140c27a84ff1ef1271e0ed89c699c74a247344cd5926e56aa5c0cb8118cd33060208f1e99630124b4e466b8e8e19aa656d0b320920a8c8a64ca3854e0ab48074c9b853e438a648c66f2c4531fe688915b0a023d9a3d7c7af1e6131e68748f5f05ba4122635c64728cd3066aed8bf397e612b4254914c97e73b6c2538ee297d7187424b419585aa02dc0ca94dc97c315e42624923abe63a72459c4f711650c76491831c97b712b474d4bcf8942128c7524bc78942399a456c033115922ce28b8551116652025e1d05d1706416a5c3c4f317071a5c054851723c61e9a5c0c283196d2dbe28b809f09ad2da61688a050d212d8e7c7908f05ba443a4dcc0091372092259fc9cd2a8617c21f9c3f32e152c1e2f985b706f527263db869b0d6d263e4e4898f06a63ffa338c6090ce12bd634e91ea95cb1d141d14ae38e8a4b52551c0b729652a761b5946894ff1d141d34a1f8be6287a16bc0b705ad26864d08de894fb18fc52e4a7b8c7e1aca4d0c9a124fd29e62dd923c94ef1fac3b04a7581c6037449d4a738c7e4b34b2e87bb0f6e19324adc04b12b529c6080864a94df2f8c2f485dd17e529b60b6802c94d71fec468945693fb27f43484a69a2921d648ca4a679fba45647b191530516456a532d54b0a25298e2798f8494c31ef452fc64514bb1c2c3584a4d8d4e293252dd46d0b01296638587a0858b0b14a98953720ed295e3ac90308f9b0114a6487cc94a71914a4386b094a31ab43558744940b006c5024a4f8012125a526c3e905a5292e26f91ea949303145da480b8fea202a523c45d09892916004849494871ec414a4a4184b6086a51fc745087d28f682b903306923e72516ca2d2c2612acadb4a3b8012124251cc5e9199528de268829a945f10fc2688745053528b67bb8f7f094a3992515c393087d28a6827904b0a2e4132513c1530059289634d879904c9288e71f874704c928862f48bae9077179441d4a1f8bee160250dc01912b128663e49254942f1f242494a159dbe4574252914e8e8b1d243a2826494271e5c508c94f0bad283e2cb92b2941b16843a64771a49a1dc2505c6a5087d1dc62a38ae48ecf1d9c3b8843e927b24f47b44a098d3e0992503c45d0d69281601181a094072a14a1d8ac094032bd41898aa093ff0f9c05b860e93fb0f9c12449fb8f6e1eec21f477d8eda1df421f49f9ab3e559a49ecf63094e3d7a24ec93d2c5a45dc24e917093ef2cfc0b149f5a1d243bc25390ec93e71adc3c7826493d3362c28782f113d127c639d878093df03340648a94938b06f40e2824881b303644e2916893db3e347b149eba3d627a6b438e5293cf1efc3eb866b0785278e54f8ac906322bca4efc0b9297903a605680e893bb1d3438549db8cce4c7a4ecc9c10d61275e2db83990e1609924eac29b12960f0412449d38b4611ca4e8c23f139f08e410e49cd8fae1f3c3c049cbaa2a272c74c84ad20d9272e25384a91d4927264c78fa48ef718fc3bd92bc938f068412449c5a2e612ac77449c3a2860d747ea495392a645e24e0c73b079126fe3dc85f2937b013428880ea93731664248455da98e49042ae957a936f55c447f49b5837e073412449b386aa419230cc6190f4d26c630480ea935f3d043ac8f42935b051401649ab825e049c12449a9a50652124d3c23f0486054a4d1c94f0ba926863db85ba933f1cecacf83c8931b15244c649998f2e17424cac1490341263e1a883552115263629b8cc0930f0f8c0f848eb8e6a23aa4a9c35d1fd513062db832e81af254c06b813103b615ec260496392c614dc4b18549193913be2e784ee8983190c2609377130e196c34449878982190c4c3868d0d121fc430e96d4930f035c0968953087e261c385898d2da913be35284ee931b007400d87b70f2a5b0a4c3c43f0f261e6cb6a48fb91f62a9206bc4c104da0252001c09f03fa00e406b94db000526163c981f0851704e40fe80390516207c0b1497da44e4d3c73c497b8f2200b42b580dd12f3253c27180bc92e325c41a883391f9d25c67ee8345222d259e798905303fa3e724b2c4e30ba5258e644853b1905254e260804904da024a496c5e90bba2f3a495c1eb03ce00b248ec0b909d924662de957a91f730242378c0c91d70a0c1d991fa91d31e4409948e184724df243fc193049120fe35f95b890133bcc08d91788b8f57e44b18f9e87bf5aacb2d4181863e105c40440598f1a0944b2488ed11ba48ec22281d90b8e23bc922888b11e2220c21687ed1b4237041ef83dd29ca4f4c04f815902ae0604a2b920d11a6016443f940d160913862b184e08f6718f4a894387870e0c223d8c06d00d209221f0c23f249e471c3628530863b126c2808639007a1b8c2218137242601541a48027113a228412687b303ea21dc4829407063a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x456a55cc2fb15713ef696e896e9f6b10fc3e4874c9f43006c0f887b09f1b4fb41864eb39f1a3a8c14f8eb29f1b0aac15290189f0f1b84af34f858e521ad25b3cb650cf22d9a7c1c6410d0d3e0611f83089efb05241994f7b87da07c222fc45f01c601426d7cdaf256529b60bd8a6c9dbf457476f82af209d3de61ac913c893f049c24f4f77900629ea7b9d15f068e413a7b7c69d1eaf24d41784f4b8cbe5772785cf0b07560edc5a44f499a562d9c1dc8b389e8b3b8415090ba8dcb1afc3724f359a562c8c1dc8b109e4b19743444f1b829a0fea785cc7707622ce2781cddf2da9270e4e190469e0305241984eff8fea374277dc2630fea10f270bd29f0d69363e69583b91c2d31fe6c78c7f22913bc67d08fb49dd324d42954ed99542153c5fb4ed3ac4219e49c090889c5b3ef4716834506ba4392767d28b0a5d3af6780835905893ab68cc8df921253aae5af815b08d13aa696e87be9c47388c6874bc3a0462f0c8064e99a23e0d147f54e4b86b256824a9c95320bd38160228589070d33b65318ced1c963812740d103231a434c5c191849cef443416d908895e746449c0908695d32bcc29d854f15d139a68d990dd0546421a733c63f0d022762731c2a322f5388e0118e230491393e7278359067e44aa727d06f068640da2e3c7850b8d33e62808cf89b5b36b4727866e9cbb2e1c8314e4f9c9e588272bc67909a539463dc87b5147d393e97682a309ee462a726d4b90a5d392e2828f8285d303341744e49890213741324e458a5e4aca721c537188d38fe3f5927c95132a242a794049343200c31f89a10f761ac22fac3570be9083e10a820f049138f630992f2966b2cd408e4e3b866255c43394af395e614f46914e39877a0ec46144e378a6a311a719cdbd0d6938be3ca85ba9c5b407c8184b35877a2cd2715cc390cf230da713cfe120aa0d1488c4e258c8a1c2c3da86b09c470e9c0f58eb8829305340a482489c3f047433e86791911387633c86d329a9371eaeb8dc69c331a842764e1787562d4270ac7f10f01384e6d186f312e13846ae593ec9adf1fcc6b74a0baae217ca350c6a11415383e91e87f30f6a16ea5afd61516be14dc5bc4e0d82b606ca705d6292d55382649a96aa9c0f1a84352877c9c0b3dec27e91869c07493456e853d1a0d340eb1b8d02992b323c29d8c94957f53ec2a7853b157d1c4e38989589c030d0c1ac903c89f7464c27d91a6946328c4a4b4c9d8a6a32726ffc5c3146d0f261e489fb00552a2e6188c4316321c846004a89951614ec5444dfd876e2c626fdc6a70d461d9a59ac3b3166937ce543854f16e137c63a0870a9bdf32542a78abc9bbb010c6ee4ded8fe227c26f5cddf14f5379e3f887be9bcb45d47c481fb1ff513ee27d8f8a804f45d47c491911ff646d401391309bc70fb4a4d83328e931d249b04ddf8c3a18543444cc1807a33026eec03b007e3c922fcc5f91885375e6eb94829bb31c84613482597f2311458c8825183d1bfe3ee87d90dfe24d2013c1fb004d375eb5f8ec69bab153c55340a78c3e029a6e9c67b0cfa2fda38cc71915935a8428949e3953e278c2058ac89b9b2f9c29e8a9e9b9750e44084dc9926a14c26e3cce90cf2339a2e5c5cb0a25370e5ee853b17ad3706323850b28cd36fe5ee867917bd36f632287b90e161aca6dcd27509a136de2508b829b6b19e456f4d7d94a2567c4fd4bf9988619e46224b87970e0d5c19f8fd0970f448c1a28fee8ae712a42b9406180360182120c6ad04810e0e29d83828c9300ac324495789362e1a462c7d11af9009e02080268f3304044ab45398a722312192c79906491e6e128924889c31e6c27049658de62fe20f6c1ed12c9211e3f988469b6714fc99d4d278df6349a2cec06f0b391eae00f8264888b1f9c3d54267888a099a369c7eb0da5172629a85c89b631fac9914225807e08922f1c6990bc51f1601587c48e5b55843964daf8a5e53ba6d6d0cf219a13dc7a54da986ae0d647f14a33802628ca6d3c6e91cf13696834900f20ce41ac5c190249b47263ca234d9b86f21b041be438580260e126ccc1d727a5365e1ac834320812346a5588d116092b96572826f073d33b653191a51f1213ec8c84a6399da298a6cac61d003649026c9c5b32b5252b24a0d5611281363e63f8d8f0a063d7a192c32507ed363e63f914a9b1b3d9c27b91549ab3296c1bd4a639ab246245314d899e1e464425591b280b3177c02c4a23944610fa18cc40b0631361e2f385fa9b0b430c82f82a11dd535f613787d70e8a12ca6bdc7b1248135e606d80e1005935d62d98571295929660f28a589ae7007c00c4d718416060a6b7c793087d35b60968ee29847308c0d8416982d205d40164a59ae16078c52c4d6b84b603940994d699ad235ac83182ab1de135ae15682b11d2d35a68a09047055e3b626abcd57208e403415390629aaf355c156829f2191359e73f8fb305423e7a6b2c57b0af257c20f3c1e71135358643f94df2585057e01d815e910b0a0c1c4888505f1357e26882969abb4d14a7794ac9ab7083c4d54d59a32246247be4937825e26ac49b8a42978f0b845e38f811f16128c7384bc7855e2f1c7354cfb894a3a7a496c92d17aa177c67d4d57a1620a8c8a04d55812624ac4da4d538056087c11080471295253e4a785d29aa3418477782af22f5353e16e8ebc9a9b) (ReplayFast.packedGroup 6 0x44fa86dc5e70bb62fd27b5ca2507f53d963b88da286a30d441a583531fe129a653491929ebf3cc47b58f5f02ba3d9271fcdbf1c7d435e5758a3e9d6301240608f171d420a8c75850b18cf2458a749ce9311613bbe7b8811b1ddd42b692a92b306113dd624086c90a552ece5d99264901320247ba4bb38bb6179c5d9506fa3d614b4364849482a31bf40a88f4c9caf395c8568c88a0d31dc44a94fb7a3ae4d62238c06508e1380e29794ef1c053d364af8f27926a47aa145d1af1ffa46cc7c5828b234d339686b8fb71e9a437414590da8b1f1ccc0c38ce50b1d00e67938039007e3cea793cfa500763c9a001c4fd00053bd68d98f0f055e421a576cef522f1112e576844a921f4694843910b236a243c7fd4f1d842608340ed4a1f943e15aa292d13d0a4a41bc319906c9dfb2fc455f4d5384ba354a74cc95f0a6129ae8478a6b2085395e2a4854b158532967638512949700b44af8a4a8a431984a3a43c98a420f225f6c63719411fee1ea87fa947738c451d4be99dfa129c2548f1c976b08448584ac7a37e10445da4a0394060472115c22b158d2bb60ff82011e4d273e29883e1139d2b0674c8357067e3f3a54dc07926052a3e12b8be92de62fda542c54f194a2d0403c922094032a14500811c950b1fb4542955d15da41a45474a8595822b0c72b8a8495033b643f68a81237e153c1298a9b17d946fe2a78b089a5b153ca1d8d2c976b153c5c54a8d9526153c5da4a0194022a328d1c57128712a6e03c93e095032a6c5408e57153d467e6ac934f16ed45e68bc8545237d466e82190630686425a8cacef927923a8a890c3492241464628e8d6ea2d70d84b5f4e459c8a131289cc6cd147d39d601b80411ce9340e68185452bb1380e296852b021e57aa3b8c7711c0502d605a94bca1c70e341c78eb787e25c2c12443599d6e0d62804c35b1f550d661ac8f1d0542438a75bc359055e0a8c75b4e93a2d644e41a18e9320120aa48214efd9dfa12b48cd434186823e92679ccff0a7633ca8c7c5a12565462e2d98571091a167a8c4c54f14dd2f8e5f884db17c52fc6574870715cd2f8e1668be30bd21c1c76c4be397c62fc42a78aeea30f2fc458651858fda1fa43f78d32a06f40dc21f4bf197f650ec5f8495f8216257a8bdc0690a6145e677a91c119cd45d64a98d411c0143fe87f905a9c7f2a5c5ec8bdd160238fc5ef517382921a3a5bbcb7706f514763e8851ca2e307ec7d54a998a762a6245ad2d7116945be245866aa2db0fbc1ac8762a2d722c489c8ea6a2d3254c1ac83572a7942b62a78aba9c033804ac94f258c7e3c9281bc4d10d9d36b676890ad054240da671d3591b5a14042798ce2a19f41ac86782a11ded458e3f5943114ed4556a6383869d7f0a8475f5153a3ae0a6451f4f7fa31613dc7bf514f8b7649fa8a5cc7d03fe080478f514587861efa88ed059223a0d1c8b751438df64fca1f8c24907e23c028a0c3c1074d44f6292863b0c6e466a6dccdb9248144e619f83591dae0abc89d5131a57e57da775c2af1dd5449e33c86d6a23f0954b7945d383ca174a313c62719d91b4e33c86d2a1a741bc77e82a121a5365e110928d1a81026e6cb809a9a4f0a5c5218d2709a1053e0a796269d4f3a9c84b82a920393a4e75383431d25445e063811e960f55c4583511391ee394287fd0751e6e36448135079a03a2f9483c50aba63a4c6a42ed0ff224e461c42e918e9b4f0dec2c08da71ab13ebe7d78b872156444a7d7cb8706ae3eba855c345054642aa889cfb305463e7a887cb871f553ebe19f82a31f5d380670095949b2f365c84a833f2271392e3eb87dd1445247634e891c8e6f4fb48eb8fc88c4f1a748f987370c4d37be3e48264995f443c6f74c7da0c23e7c0fe8f3292a7392c4a9440b976a32bc2058c7ca21f1514a814e4b9c96422c1ad8fa4a203396c87cc2b11e811a96352923ea1ef08444d84e659efe0ac47324985852e13443ca8297052a290c268801b003a2612783c2ab0562424a667c4070826333a1f7cf0723464614252919a80531a9c1f780290d1d048612b8120904702cc4114c29985204741d98c08a1db06f4874c609176d27be0a28672915b27bc94245c58eb218cc456424b8b2e3ed2010c021049617124f7c9ef2435260e0c28982a1cf47ac774810f092914f6548853d173130ae5ca840b185501ce0ce8072a19b095c3734edb8b46287c9b84073821e01ca010d14d00423b6a6a4c3a1073e1d14121869d1a91432e1218d48a18702d412450bf8192033455083bd150142ee6958b3b07722dca33fc7ed0cfd26564ca8888a16305ac10580090059429e2b8856f06fa088a84ec25704a22a02840c40719bd363e209840917892cd66c78b34a0d3056ca1d5067a0964084827900b1706413282ed14d1db60abc82447258e2a1c941325047a08e0d4c19e8e92a08f3b5c19c8ea6a0830dd4a48837ca06b00747d050318cf63152812c4d11af5123eb43848ea03f05241974f739ee6445a522c65d14893a7674e8e60859f0b3c1844e9d9ed20abc7984c2987720eac6144e919d3a2e0c748500f8d9a47bc0889664a01b41549c0914c943328644604fd3a82e2c827e8cc45077a2c6271cce3916460ecc5894fcd8e8a0e92247d507091e482433283a49f975304aac83089f931b3408883089b2b0bec55c818105a636541684d8d9b1a)) (q (ReplayFast.packedGroup 6 0x467c5a1816d034243a2500d5752acd275e6e6854f13ad27be3d4820103fe3c824ebca991b992536a2e854f150522d673582af1f152026b008e968fff487ca4b47d58d560992115c0cf004e56940bc85a10fa9033e11580cf18a655a493c8b43004e143c28885a1285226bcb2e8de9148e4d2c24b422b84560f4401380cf01be007c07383c10b421f542aa894d06191f5612e8511043a50a40ef8a1f135e0a22067c7d504560f44013801f0b42117428987ff019e1ab4aba88470fe61efc4f7928b1169033e9808155004e0ea46f48a4708da033c08e8a03150a387405196a526b1033e9808a4708da055428983a9019e2a0450089d71dde2f8c40449d79db210445638d2d27c9033e9808e01019e4d623ffc0272852154c22e85130d3a275c08e87ff157e0c3421d843909b60444366811693af0f442e38e79244e0e34a9785cd0872430a45ac3c324e20c323eac25d004e007c22e822102ee207478d8e651022120c7c645ff851e0c32115c027045617fc5a18c5324f255a428785110b4250a44d7965d1bd2291c75a8e03092d17feb7d8de904ba009c11585a10bfe334ca1445ff81be039c00f820b176a1f54523422b804e007c2d0845d1eba17fc289822b0d5a55d428e88470fe64a7c945843f061a08e41848bb10e6e0a441e1422b804e1174289811d2cba37a41448a8d00164c0469a84c5092e136c4eb88b5045635a475a8a712d4a295a4ebc9d7014652fc7574a8d88ba144ca1485530ffe2afc54684db0ad608ac28c916314e1295e52b8d2b059a352a2ffc02709e20d3419b9301028a26ec0178f5f1bd20a246a091a3098a3de471f834d02aa3ad41dc96a50bfe43727afd575108e1fcc3394f5d804e117411091c323924e9c12e96fb1ba205ac732965d1bd20a2418687d10fa60cc430783a306124a9c8eb84c49e37252c10f4ed9881a103c8c34d35802634d2732c1e1043d396e0bb816b005939366299568845746241154e3f9db24f94698840d06a244fa698c5e90bbe34c26f2cba118922adc62a8da9849e5bca6c8c69d2da934761978f1b06592ec655f80a31b51287e12e8a1e8fff112c5d887ff15f5112e2258de499a75bec12e8289143f08740ef81e50ad526beaba91910fe6287a45acc170a9e2a923d4cfd5227e07f47ae45ff8a4a35a482e8e9d08b608044529187102a1ea46c890f081e3051407845f9a09e4e048a440f1a932450c1954027804e1ad494a80f08b37211c30740f18b3615ec7bb8155004e1ad400f817b02f205b42d080ed2aea211c8c880f119da17fc7269493014636549ca860f0bf2006c51992328bff151c58c8c3f188a1fb41de822881e3009c35a859b2aea4644423817901da16842b8857b1eee055419a94930f461264b5a88b52516006c51980f101460c349ee8737077e35a42ff8e3f080e334c68e8b548bff26bc63f91a514ad03c619a854701e20efc2ff4e4d8ee2257c8f549af9ebe42fc72f82ab21f103c60768d6922f203c47af8e4d1cca4f2479e89af1cb63e1c7a14e4d8402176c5ce4a57935e295c16f910b20c9295e52b902e9b2f1a7cab693949a1b3fcc686459ba9261ad400f859b0c8e0f0c444c7f30f7d166e013837b1b2e524c3f086b51c9a1fcc1df8029861a10e417f82fd005245cc3a6859b111139360138d97077e393275bcfb7098939362d08da6805300a421f45f99c9a3f222a3c5f90a8e151455a4d9786fa009e6cb86b50d26072c0134d97804e3ddc6cb911f0d6a4c04005801f29261fcc75b85a12aea48cc8c8830d087204443ab80132d6a14ba88fcd97004e4c0400586b51eee524c3f0929f046e14744238d4107460a6c75a5069923a2814b5a40278b5a009a4ebc11d1e6a3872013c6b513ae0f4494f8239166a0c348348caf023a1fcc6cb80ed29261f8424c8e1d0b421d3438586b30c8e028c55c82ff232210fc3ca8029232a499401349d78d6a1fcca49801f13ae3ade323914493af275c834811d1b2e10e41d4830d195e1ad43f980ed0fc23adc70e80a305f60bfc17e93452322045c2c04e1d9622387460b4eb7995e0e341c7911f1b52028c17f82fd1d6d275e18686b50fe6524c00f929f047247048df86472ab2275c7e551c1a53e08dc28e83a2a37f1ad494f8237061a46fc17d851d074946fe11a86b5251e45669138580a0d31ad43f987e10b8e0d341e8838f071a41a41868439223f1b340888eb6a13b1a7c9ca93ad203e55b27aac25521390536197832d029a4a3a051d11f1eaa028a8aac0c5181d2a4e0648a92a1874d8c1244305860a4eb248ec91d21865ad26cbcd9722b2012ca1586b52aea0844a4994a72df626c48aa830ca2b3365ca5387e10d6a09743f992d322b226f40f0821ca2b316042d0856a95c33f748af904f15c245626cbc22102de1ad4b7d83d104ba0c3411087e1003e470c8e4851d1b2e087c1d381e105220a3c0bb89d4a34b352c689519586123f2c945864710913d5617082db1ea9447e79d902b05be417a6d4cb11182e447c60849c3a02e2e0c83949b3a32a29c21a8d06106a645f21a6c9c306a20d344d98f9e869b0d3c1a68fac9387270c6d4905706b63e72725c7d11c953de67bc96bd069e0d4c82f5195a0ba141474e4f5f9ebe141482e5179a32a3c1c5385165ab9a0cca8b1cf07257544f695e8eae9ef35af47bc904ea2171d6483150dda2ca) (q (ReplayFast.packedGroup 6 0x8fc4b2496d8fae1f3c71249658292259233ac5ad0b5e1a3492d81c10b4a000c12f961b047e040c0828a3b0866394c1e2829511624d642c2c96308d210343d240d98ec628b417080d88007000c2c280db01ca03840b78dcd04be16b4902812d1b9d161612f8dcd00061614043808302de007c4b6458582de473c6f140038b0a04b42c2808b000631aa145c5d726665952001c56d0af616140df85af0b4a119404580d7010e020c6e6857904be068c094824905160cd41be867506f235544988149005a375405c906f13f237946be965d06164904672846918be38741a08e27283a0a7c42c90d91f72000c7a74e278f5e07f47f04341868258f270ed64f2c8258f2672ca671cd2339444d96429bcb0de41be8d9b22e61eec144428b8252022c06b80830a1641bc6f28e1f12c60a2a6f2c129037e097c124808b010e020c6d1834d08d2317c00f83b91aaa259c2158275061610dc35587b70f4a19f486b958b1c4d16162c2825f1b9a56ac6f1c57b03a537366f1812d1bc6021c6e6808304be05bc21986489bc716146e68c9d82de29025dcc5e71771325664a8545193937360e58dcc9bab02dc7bd4dcd83a216b412f81b7078a0c2c2198d8b24b2060c5219359116244c42344da986b240247534d8f8d6a524c8a24325864a09926a6c9db1f95352e35a87e12982459269ec64729812b06b1c85451c6d24fe61f8c451862310c29c8c3c9137593c2fc456984e639e412f8569127e226a1a0d093053e43820f5cac1207a0d0482f41e783d6079a698d0db0b7d22de41588d726ba22dca204d2d818a2af2193c32704c92fee6c7908117f5302e6c282a117852fd631a8452951f393c88e4a19a9261d346de48bfa9261f84aac874d13f519fe5d98c11181e2ff460a88bf1815189e076804b21ed0e563858dee834316ac0d0420d841a05f20d0ca1903a22fd41e88a19146610e40d08d2d061a19143de8075003e12e454793ed1b7a530490e8771072a0e4c31380a30cfd2fd60d087291a5928666968bf51a5a06843dc87b5003e131418687c9098a1ee43da86450e2a168439296a1141236bc50c41a19a5a294c21d81a09a5b10cc4f34d13a0fe4064816895720e911362268ea09a07343428449af935e160233fcc3d155a19fc6224cf998362e4418c8c0a93bb0efc4ee4cd39ea241622e5c5cb0ad532ae1419522994b1a6c125870a8fab1f243ea4c25881a31f2601c6ab0e492eaeafb82c111623a4c1008bab172210245dc4bf59c1e37a2547c43b034219141e88a530d56444a0d0c3bf0e521914b2e82890341107e008801d083d13ee54784fa97c71c2c81b473ba7a22f8c68b468580321cec3424a279296289a4c8c9911926176c6554be3a7a2179c5fd4bb19fda44848be4b039cfe3fbc1578f9e95e71fbc1144ac7a18e398c8304aaf854e422254fc7d90bad2a6e3f587e717f52a661568c7c951f33e47bf49a79dbe269c78882ad1d3d269e15882ab21110d467838f19055a3a8a1a7c309134e0e1a1a5d0dd06a20d3c1a59094890312046e44a8d8b56279a48cc91913111d461dd8750950b4fa41a64a83ac6e340a540c0b71bc5295e08792e6944b037c9f54a0d88324e9a351c6c922dd0b3e08482ce860b1a8c18244ef817213ba4d6c273135928261388a08832b4eb40ca49d584de2752317c3b50c5d27ae12d8d3c93d312644f548ab893227a2221c4431155280e32e9610926f09bc49b40a1869202824a8c64512a1279e2d68028929b4e544238ace8ebb1b34372c41f14951b4e87982dd1ed917e66988bfb0bba2fd2242d4a114010e9651293f286470c8c3a283a50c6249ba20fc4831d310d7e7d1945c84573d54b2441a1941a297207ac7f313cd033e37296f3180500a6013845d061a08ac0678027003e2a0c01486ad0fe6211caba851d0f7e35bc1e185f918a649e4b3d80f50da6131207ac4850cd20e1c0258b768053068407a801f004e033c1868a830456275cb2e82891bd22ba4209841f1466146493c88110eba0efc01496bf0c1e17a450f4029887600a41af475d86fa4ae46ab441f898a22c46b480711c51068607a801f004e033c1868a8315ce08ac278945d129a19e41de841f0d5a1fcc42395750a3a1efc6b783c30bf2143c629967b03421b4e95e8309070e08e4025929f06f60efc96e41a1866a126480683bf087206822fcc51310224a2c009802314660e1c9398a56883f2b9c4a683bd28ba19e419a84991bd240341df8dd50e6a42c435e854f155d03d6186822b019e009c00f8a8301ea107c2fc8de914060ea4369850f24f23ad42d08e448bf3009c067822b003e0c3454180f50d5a1fcc3df88472aea1e4c1e185f918a649e4b3d8a81257a44f41c383bf00961d72540d35914af19a42624a038456007c01380cf061a2a0c07a841f1bd21b4c93c8eb7077e3b7a369c0a30a26112c2fc91a3251517e665280a2883f280c7aa87ed0c02107c58496f31605107e3f683bd0da62a7c20f8be681eb007c01380cf061a2a0c115833509e212646f28af3151a295c1de824d0bf20efc21d8a850f7e1e4c12687ed01ea2a02546ca9115ee2e7c5cc8f5515352a1624c83352cba37a43f68eb7254e3b4c07a8c2695074fb424196710a5e4d5c26f8a6d16ed2a062ef8c2494af2a0c58d8da91641287e8d28d4d1a25280e5478aa082a30544b5941a18b42) (ReplayFast.packedGroup 6 0x56ac023804b04c6496466081b702ed20b69f18d3a82ef3304219804700960c2c02780130022000c66585b302f605dc2be83c7052a0b0445895f7105a080461a916d1729332e6608433008e012c18580130022000c66583cd078e1db43bb82950b3e22c4111882d1d2630d2665c17b1aea0f42660c047009e131465cc0470096060c02780130efe200c2b8813d11f220443c996d4987729b41e84c35800630d225dcc3b09763c9264ec5ab1eed30ee2618ddf14f6000c06b812d1876130c34694dd193a19643778793102132762618f029933178cb6a4c8d8172204263bc4332df530ee2618c3a988337746604c3b825219642984c35962230345fe8721182d30b61798c829857012c00180e502f92066b9b8fe2823f206408f491d8a5614c4121891c985309947178df486d70dac8b5429da8f645ec14e4aab986e153c5554aa98a962aa260fc015003a0242600cea906f5030678a80c11cdd20261c9829689df397c40482e11a9d0fbe1c88393049213bc1f745998b3216ca24fc003093d2fae61d85dd18692f5659c8c8d190e332c6424ba58fda2e925e6cd1919d52f060158e5a97771a9c16a4a21a3924a34348497192e228846184bb98af613125d2c7ef18a92d863e589129693190c2354a7194e22e52572cf6f0d652a16323858094eb000c7554a718a922e7a50cca1920b128b60578af0890f121c6d34a2b9f4a3ff41578e849443151461b493b81ca0862291d65d159e148a243c4871275286686082a11dcd1b0e36190768433096c10c49718a8225c210cc183043127163dd87b70d56288a4d7c5371a3525c62a48c4282cf0e340b34965a68a067c0b3c167049124ee0cc958e91d7000c7e9418d99722d840c68b4890ff1eec35a4749873e1d2496a42d785ae0c22416d3e31a711e763e484948e574d14a168496864b02e4192970a8df3374c5e9867917a11bde8b983788d43553414f82c48ceb3b3c39b46578f6a1ee47da461ba962482a2c2c50f2aea47aa291c02b1ed513ae128851a87df1a8481b43ed817213aa1f1c70b04bd0d463b9868c86970d4453843258b9e13b212fc7bb0f6e27ec181903683f33d840f341df80560f0c6f341cf9ade20420e0c0a30896254c5c84171860628aa0b3c0b707da5364780408b9c96167a041c1490cad000e0018129010626d400f882c8007020c04580db01c205bc001801f1275000e041816f0116049c00181c1041e073c0ef85af01ca16941e286b50fc228644d7408b993a020e041812d011503be8bb8eeb20bd022e2d781f90116064c07786290c3609cc015843315c903be045825f064a059c0b887910326020c30486f902e6000c2d683c5067e01c472980ef087a1f4c74c8d690b0a269a077c0830006022c0c9825f0c120c9437c817302ce05c43c8887f067e01c4729857d0ae20f142d680ef1f42148c1f1892d07461f7474c8a71134e3c1c8238962867f0f1496193670fa21bdc6b0843c864b1394045c083025a022a13dc79d064906f63ca88e28117022c0158083037a05cc13d8a752562528c1b9837d0e56352a13dc3cb037b022c015833f02e2059c3c8857d037a072c2d785ad0006097c346827b04924a7c1a58c0d175a32342098d6886972a141a581ef12590cfe045802b0106097c19f8a751c2d0cfe19f81c1010616bc2d685a50116097c18589ab08760fbc70f811d18b631dc64287ed11d50fbe1f78a2d1a4e171a1f7c68d12e225941f78da90cea10340f349718d1a0fbcafb8675081a07fc0f3910e8ceb2f345d28bd317a22eec3f6867911d50fbe34688b0867f07042d785ad0006020c045825f0c121a34093830b1356394c8eb833f26b2258c5788d370a92305a19fd5d1139645a41ab833f12ca19d47e7408b810604b404543eb87d617945dc43eb94423262045c08b02ce05c40b984330106000c12f85ad0b5e15c40de86090d1a25c41858437135603bc0f8841b07d624b46af95f681df03bc1f749718d1a09ee72989cb23ae09ea33ac6751daa129c7684675895a12a4894408b810604b421985af0b5a29cc958825f0616290c75a40838cea022c01580830486040408186f902524b223b1cd97159d020eb0d808b0056072433a800301060df439480878d6a597438c4083ac36021c2d6808b0056020c6aa81bf039216bc2d2867504be1d8c21e929f06161f44b2e929a8ec71a3421e929f06161f4c529965d0d220d34a3a8e1f0a62258c3b149319262333c5ea8409178124c66158c3a86ef296c1bb4657a03e55c426043ad92e20eb2045c657011604a44da46578cea33c42d685af0d1a022c1ff817102ce271432b8790885f0d54a44408b830619d4045823d252a597435a889900061c6421745bf853e43422b4c2a7055a1d6480e41e79c5619f4818408b8cea0c2c0c1808b047e08f4001825f03ce106c2b494930fc24d846b085bf050e24c22dfcdeb047a247467685af1b8e0d042df8bb307722fac13a90548ec745748448f8b221a0b7461441e79132079a2b4c41b0f7a144c0a781c90b0110be0b985a5000610bc2b4858087df17443db94e2804300843b1835307dd19d60e88674970f2e1ca248e5c83cf079c2154beb9802310c5cb8c45183e30b462086bf0fde1cd42018d6285a70b44169801b17d5339623983091f9255aa51dd259150519d61e58674945b0a5c4c28e3c92cb)))) (q (q (ReplayFast.packedGroup 6 0x253650b8c6b0a1644bc2788647009244d425d913b000632c46c1830b129a44b48578db721c9285e89a84bb2276000c089912b0c6a129c09694dd086641147ad830b27c6449402182e10a02525c69790e4919b04a446641c3808a53241c2812b0bdd06ee54e8217038606ec87449f794461e724c1cc09181a306c55289831621273ea8394ef1ca9225e42d88968c93096c04480850c9126b67ed9115068a4132499d55f29a9247e4e7923e91fb33948f748f98cf6305a416c64302491f2e10f81e117811db63ee8dbd2ae91d8624794ac8e731e4c3f98bee8cff2c4412a8c170cfe1ce433c959c8e73153c2a2853b154a303c6088679020e1ccc12a87ed2406134c3b0807508da249c6ed95af11ea051c4c98c148cff1d3c79a4651887209221a0d63d2c820d022dcc41703e116a616e90ee8aff1af435f8c70858322c41608d3b2bee08040a344e9a13a059e0b38d9682eb000c0bb875680a305d402842d7847e078c16b4453a1c6407a175c0c505d5051e0a38af700062a442d68b950a962e7c2298ba1028e2bdc0018a9104ae5484479890d224d114e0a3845286d3061c03c83bd2a9d051e0a38b9514e209545cf90ab2a41051e0a385ab17420da45cd857f09d24cdcb05457f8b562e841de87ed04aa18044788921173e19e453b87cb26850da61de825506d2567433c8b9e86d30ef43f6814709d22e7c33c853b06d114f6371813713ed13a6548854f173d0f7e117932e86d3134c5cc846d2d5505ae0c39616828f2e7c0b584e91742051c5ca86bb2b7e244447a836929e22a421b4c36902d613a45d086bb028e2e54adf890b124219dc3f5800315ee54345c98855105601fc1de82b919b61ce40d9828117360d746a18b9086d305ac2748ba10d76051c5ca95bf1216248400187f715ed05ae538814782d60da40a380030a7a2e641ef8a90828f16a40a3436986d22bda274c36908a716bc57b436988a62e842d5836888a72e7c12a86bb2a362e5412a85ab173e2e8433c83bd0b42114a230c7ef0a764cac6d844539736051cb04959c828f2e6c35d85150d9a2e7c5c784310fde114c0a3854f172e2a44001810715ee16ac5d087330cf20ef4b3b813b09a6249c48f846d11b223f4ad7941f0b722e72229cb9f02d61ccc2298a9100062bdca6a88f1124219e41de8a7688a72e643668b8f173e1fac12b893312110f7e12b83df24ae16b403c8af687bf1ae4479890886d32e7c3f786bb172a29c4a67867b1aed05ae2d58ba0828f15145cf40f18d3a5a6206cc36902ee098c00180d90f8a285c3ab40d986d200ac0bb826300060f7c0a38f1b043e283440e816b19e215f42bd80d9036e16cc18583c71c0e520c61a80f12a8a026c5478ddb00ce380474c957517d63af4b16414787be000c0bb800b0126000c0bb89bb02fa050c1318757020a041c6eb83f5028e34d400583690876142c28f869d11f247e4b6a87d71c4a59749208baa87c315ec40843dfadc60da60bb826300060da41ef83e10eae0c2c2bd80d919da0d0a1f0c129000605dc0818101135a00ac3c881472386041467583df129e041c11f836902aa098c1d48a3b299a333c1fa867f15e638042bf8cec87bf00ac0bb83e1047e040408383de87c305dc015836907c2098c09943e184c6000c094963b29ba024c3ab855b00ce0f821efc791028e13a21b4c00302ee1f140be8147061626ec6758d3504c61d5c083800b005610ec09483690afe11821b4c369027a13121a1c00315150366219817704c600ac78d830b14422074506821f1cca33c421d8c3f0af615f40aa800307a24e942d5877f0eda20b41a182751a060194a7784ef1bb603641578c89185a2ce21a1c4f10a4a014c1d480030a26147c0c1851500ca019c28483df058a55d45ea8a8f2336114c328889d0ff241e423d905b068640e2416ce1929260a5c284882d1a1a019c162866f170130fe00183c70f8a16ca579c00318862c645798c3e99e305e468c812d086600ac0bb8cf11a37252ca1e4cf182d6346421d830b04c6076c03181e30b4633c268cc177086600ac0b582631a32036c4744d1982ee10cc015816b0f22098c0cc8d71049133c600183d10e9615c42d0918b1c763572675c5a31aba0f42667c0a3144234d49f14c3b8efe0f4250bc45d02ee00ac3c88147020e040411f8263102247e464c965d025216845278bb88d4f098c001816d0af61e444748513138e021405c8a6c88c311846c74369839e125a1acc25506d206c20e7c6650cc2524c0e7965c82ef10cc023804b0616004c008817729de0d6435384b710591cae2f189d88d4f0c2ca7784330d4e2eec7928d3a8d4f10ec1319259142d0d6618581770876005c009801106b21aa416a95870d4e10fc31286150c3a000c7ab8497297630ea1acc04700960c2c0bb94ef087610cc027802f02261cac2cb8359093211fc25b9359058222c413b8ac109e2521440a8813114a2134385930d087e389429294972bc2169c869435982ee333c2198047061653bc0db88b1009e4d643d283591395333e023804b1997098c92c4359808e05ec2be835918691cae023804b02ee0044131872b24b21242395c04700960c2c0bb94ef0866005c00a80130022098c92c81832b56293c309861f0b5629b400183d10e560cc4947852298771d2c61d4cc1913a22943fc8815244a43fa0bbc04b008e) (q (ReplayFast.packedGroup 6 0x7d459a8b51082e0a0c21e87cf0fa60fec15d86a905ea0bc49258b7b120e14ec4a241f5800604c4094801f17120c2c598812d16462e341908b59125609240bf86bf08621f9c1d484bb030204741e08275081e0e5c20c8b0b0eae1ad417282a70daa21ac7a08fab12220bbc0fb81f504650b961d982bb05ca219417a43b3a3a602f44bc8b7b098e2e1417c88750b210c863f3840917350ba600180ff025a0c2c1d481310252021404483b907660ba45c58b53168a060419083f908462c345ad87eb164a007c128933d08c22dd45758b7c87f32c945998b5b057a10f43e98b9316fa2b6c29d924b120e36c2174c003003e03fc096830b075204c4094808501120ba479a8e39161e2c840c0832108621afc58a85a10f122c7436d88eb0a8a2bac7e842e9800604c41d48445087a1f4c3e787e50766007c07f830b010a02241748b29169e1afc33c857f0daa2d1c483892b07f6492c15d86a915b60bc45a642e9888a0ba42098409000604c41dc801f01fe04b4094808501120fe4495818104922bec73283c087f3000c00f80ff025a0c2c098808501121cec6488afc85d3111400f80ff06160ea40988129010a022425d83970e762e5c1744397887a1f3c49583fb07f20e5c6ab44458fca0ee400180ff0616111420b8419164e2d0457d86bf0cf22102222c3ff0006007c07f812d06160ea40988129010a022439d842305d238e40a38b15161e2c84190842d0f121afc33c84451fa22bac2d08b1d11d61b6a222c7890bd61eb43a9844485d30ecc001801f025a0c2c1d48131025202140448755165e2c245ab8b4f057a508c4b9832111222de44338aeb05d22dc23aac7e500060c2c33c875516562bf435f88418daa244447a879a8eab000c185857f06322be239dc3b900063cd45938b41166e15fe3f586bf08121e243d68755111903fe1de8d2b0752581454d8a5507a60934096830b026204a40428089003e0ec443880ff198a316463a8321057a1afc4578d1715d6349456d853b10e623d4a9040ff811202140018129026204b41d4830b15362954b02801f076221c41e9824d0afe38e460383210d7e03fc4aa8fd081ff000c185812d180e38e452a83d315360ea4042808915d6312407f87e703ae10b41d488410a760c3c9849215189d15fe1d8801f049a0ea42bf8b9518c115fe39d83d3064215fa39dc7e703e61cec5ce8c9f019a31ba2bfc3d315d615fc5d48c71172b0af4a8b487187a631546398d331986101ca1182bd06422244433887105d22b6c68a8aeb1a41295652a8d2b07622e5252acd2b07620ea4b028a9b00060c2c04284bb173e295414a8e39196a104c20b8d5694ab0ea4b028a9b010a022435a812902620ea4185960503020c845cf812d14aa2e8435f824d15d633645d4c5e923392bae4948aea8643008c19081971bc21cb43e88db895d700b452584df21962baa5caccdd0302330a54dc131025a34ac1d8801f010a022454d8b95177d2a6e54d8d2b003e06045cb8bc4974331940c08c60973f337c0c08cc4953704b409880850112007c6958a9b172a051a54dc3a91a56581400f830b025a04c45ca8a9a973b1afc6534a9b87a6000c5fb8ba917f65b4454d8b9b857a1e2444682ad054e2e661728865107d2e5e0448085025a04c45cac94b08464fea5c9c4b90a6124be48386d48f5b1e243f5944b120e24bc36a87590f592e4612a851a971f4d8494f965c940b28144114af38fae1f44268880895c713246d992431b612a3e21387f304ba05e439488932dae3002545cf0505564542538c64513e6188214ec47327da0a724f9c69b13e517d681485f521fa2a2c88484bd1516442453890a10bea20b487e4a8b8bea43f453890a1151e1f7e0328049097e02422faca71214217d476187df15e644223efca8f0beb441c5458f530c7a2b8ca4b88a5109e29c4850826f000601940988129171e43ac21990f506160b842fa82951f860e441df81770fbd2e3e25d82ad22112b8e25484a71d8612ec8844a8b95c644245458ec314e24284579ca21055643aa571ca8b151f0abc7614a8b94e24284001858894e329c41508ec294e312ec1519108944309bc32f8a2106060f9a510c65f252e0f1c93f48138c8a5954ab3876714a51d2603384b5011d1cae323850b0d6506e682281b9215e0a7c88d82a110263b5a1f4c0650c050f9e31f872b24fd06e61f3913b0cbe06e4181927f0fb61bba1f3d04507ce2a2a0e2c1c514e10f9e8228813055a446a0dcc1b904de2a3c76b9361289a184c30e83c515c506e60dc8a21151e3b5ca2683e710163cd4409911a87cf2bcc7ad904505c20b745c7912521ca0f9c1f48435086e40920dccb93172a2e445478ed703721d24a264b95951e3b5c1df944c97270dec219837897232a3c76b806526c24ae414a86130c3a0efcb0286b0971f411416e939521c92a3e5108a8f22752bde24f8e4c95e7288489d9045152216245454a9d8e823852548c00306192a3e157904495170abc76b4a71800643b2510c65f052e49fc3ed875a93b309bc186830313b1024604880030125204e0e88a2110260252510c813129b12fc0d04813822612ec89d9135129a12640448085025204b40988433208a3d6c185843b0056449431b82e10076285c46d884d1026228ca4b912b0c8e1d8c872948509e2363a50bc02b00060cd42e38d1b0ead) (ReplayFast.packedGroup 6 0x10cc09680d5057219241888087097e10ec18581310252021404484bb093212e42d583d102ce028c07f805d0e2a02f42b7809901e2325453182750765026601587b51346287c28487a3022613c440880991a06334c62084551982452c22a88a111ce22743fc826901a217b479b8f3d08ea2f9207fc0030262016c094831101aa10cc18585ab07a2059c2d084b90572021c015843b010a022407f86ad14a228046b781f5822e50a207fc433025a028c21d813102521f840fa8a17192a55d429840d58622000c02d8087097e10cc015843b025a0c2c07f81310252021404484bb00ea0efc1e68729151e567c14a91910972168429882f904d60dec051850914da34346a382e9143e19bc69880d505650c462d0812d00b65974144843300561ad425f85132d420c2c3548085026204a404480d30b020ae41df86a685f3000c0a48311138e567c49582891ef9021e02d808705720dbc00183cd077e0224219802b010a04c40948141005a12fc096807505d21ad418e876d12de33b48c884e720d211fc48e42e98a2616846a342b980b610cc05cc12d01b1021e02d84330876021c05c82890f1e1efa05cc0870572016c219802b026204a4042808901720ba417c83bf1efa0dea17cc0870572000c096805b086619240a3843b026204a4042808903ea285c588824d05f2303c1858bfd2b86305a17cc05b086604a40988085010e022415c84bf0056168406985808173021c15c812d00b610cc324802b087604c40948085011202e40fa8a1719f224ac1fa41f580560524198828d12564e6a069c14b12f502e6043800300b610cc01581310252021404483bf06f605247be892b1a15021e096805b086612fc01580b9010e1ca405cc08500b6000c185812d087601742198649028e12fc01581310252022440987b5089602e4016814b1346034c05e8811158102f6322805b086600ac09480bd03ea03c2069c6ed0e22343c1e840bd897e016c219802b025a144c3f08f56817304b402d84330c92051c2258645097e02f405c85130d660f6456040bd813204b402d84330c92051c2258089010a04a409882b905f20c2c21d805d0e0212fc07f84bb00ea044c24c8249017a05fc07884f109be23ac1268ef118821ddc0da882f124e1154452881501a611040ad8faf1e3d110660b87f702390be6015836302923ae417488128573000c098805b06164f8c4118433097e04a4042808905720e342d0826a857304b418586a90866365c28986b481ab1fac33c80d4856731b46838cbf05060acc42982f881ab0ae442b892501aa32f429d8cbe876730946e1431d80062092188c1490d1e24ac4e342d38896051a146c5b708a509ae0158b69140a24ac4ca94cc82bf000c65880bb8bd6564202ec9db26c23894268405b80b603fc25d805d0972454202fc03b05ba521202ec05b01fe017425c904a80bb0a8c02d82d301fe12e485a405b85a603fc02f900b097642f431b90b91b8a04b47a3846d04d604c409480850112044c24c801f02be02ec85b84f7013e145c14690b32722205c44e889f0ff2229c463890309aa154402d805d0da2500a0afd0a92172402c85e8f4708da044c84d809d05ba062c32385eb1a92564485b84f70a2e057c61083111171062e805909b05ba027485e863708821404859405f85a603fc09684bb0f5e09ac07f84bb00be4464151903280bf11b416980ff025a04c40948085011212ec24c805f01760a342368849027e592c0c593911959062e44e87f90f4e0a8c8ab413fa09e412401e83b281771a7c13880bb0d524a2c01693ed0296534a02fc05f04d20b4c07f84bb093212041ff8559013a15fcb258b83088a0a8c6d5904d0d3a21e482b86330bd632b40c5831d027e3e742b890508bd71a74395444585a603fc25d81130932415422284bf229915fe07f800304d604b40988129010a022427894930d6a1edc63f86470d6618a434e8c771b1a284c4b787570a060eb45d9455981fe408425d87c2890303fc25d84810f864082240c2d30976355c04e82d301fe12ec089849905be0f54b2584bf195a140401e8a310c0a26a2220ca31195909ae25c826a87674154825900b209a18d430c426b825a12fc135808904e602140948131029200b405d85130fc25c8c35a428d8c8e1174a60426b85a603fc042808909320ecc25f84bb195a000c0948131097604b4b258113029209cc01687af0132110401e844520ce4154810904b201602e431a826b0c9e017ca4b818b113a229445187f910a2205491280d30b060b7c4e38d1f06fe0a3415f88430dbe1564a9a905112f61ad2222c03d2722229440a880f01a50fe6151909a876713c409881290fc21ad40a49722872f0c2c21b8e3a8643047433f8c1285a70b4c098830b171d0ba6495928e85a709bc094830b26c2184c30f848105a50b9614d861f1ef90b4e333861d04be59720fbc7f512b2202c37b41f59c92372207fc5ab00060ea40988129097603fc0fa9605253e3cd459a841b0616000c0fb83b9164e2d0459b86bf0fd619e415e82d3107e492c49742d387520a0414f9507211240bc354892905a61b0c59e41f787fe000c5c48b31023a2d6413a82bd03ee0a041539089205e1aa44948b7b0d86259416941f7857a09d45cc41f581fe000c18583a902620214044801f05d22e245988b23171a1afc1908b591256))) (q (ReplayFast.packedGroup 6 0x11161fa83c9200a11547d684451e560ab440c82e1155511167d6845509e24e4444e88a70ff201142878ff9088a595c7fb43f595da0f2480284551f5a04b4795850118620b847f8843307e9115625484a71d1a0f248024453898e114c7dd8fad07920a8c80244539ff211047d680651c0602444ae8013008a3fdca5f8f2b0a2e3f1c16e8c32888b145c3d394811f763f1c1c294be8883110425f8ff48883016c1e490051f5a11440d083f5855a3f8a074c065163e16249d982610492252c07443c99f5a0f2425d863f1c220c321e4c0d71fea18f40218fff28c23fdc24d83c91ff213cc28b8457113a1fe445387a729023eecb478fc68793035c25d869d07923eec1ec829f1fc50f6625d81a129e90f2631f865f13b249ca1bac0452d290ce619c81b88647412482a84a7209d0c46a0e9092847744447cb82dd212d08466d18a66838b1c7476d41bb9d8e02bc289415d8f0e177498240eb847e08e410d40b1a26e3ab2035c4731f9201ac672409781d62edc0e2857d01da15ec058831107fe0e9ca1081bb003e15c411d804b012e314c0be87a304220cd40f684f106462b341ba868d1dea0f2423e964f236e464c844815d235d0f261ff8d37139637e442e437586c21d847de4311803e15c42be80eb176e03b40e281bb0476012c629817d04220c8c2d0942106e908ee35680ab0b0a08ec1884375959a109407792731b090c8e07581bb0422012c62981c502fa15f42d98425005106ee1088de90422012c0758c53038a05f419a8571176e03b40f684f11686025c074857b06461684a1081bb07fe0dd477a892d14de17e44e58d370cee542a1bac3ff003e2b3452587d907f624c469b8aa8837703ac5db81c506461684a1080ed0af602c4108804b18a605f42b881ed015603a42be81bb159a5acc2cc824908720dd411d8d6886eb10d41ba41bb9dea24b4ae881bb134d0c8e10880eb01da012c62981c5003e16cc191875d06190c8eb2e8b43092e49e45dc421181d603b42bd8bb7016207142b881ed01562d0c2d585a3284241bc2488acd04223c0c18ece53125a3bd2108c0eb0b5607140258c5302fa0f34076801f13021ab4abb812501d603b40e2804b18a605f41e686ad0d56025c2be8425003e0dd447192dd06460c32075c57d0ae2007c025820b042e08440b793b901d6037c2ad8bb51cb61ec418e95750a3a1aac35683a71d320ecc56685b307921dfc75743b38332022a18ec2110416007c07580df1cb61ec40258bb5042e4ee42ad816f02f215f42bd85712d2e0a242e983a71e06394c1ec83b3063a14b21d9cacd076638047bc83c729310f662bd8e530afa16cc6ba8073065e2b3470083b3990e3bd21d3c5ab005103ae02580eb02de0e9ca1089890c4e090ca1581790422085c105857d0af602fc35a93bb2aea5a2c4dc86eb0fc2524c8ba83b30dea168c9668e5319122aec43d8c82876705bc2b894ad1b3e16ca1d3c16f0b56085c2be8028863b007c11c82430156043c72d90e886231bfcb4543059ba21f4c1c3830c85f300f43c542e9826e07fc020c04102c649dc22d42b98e121b7c47f426b8a560c14296420d8ef21da453e4167854e0ab48084143994632b2097c23d13f903560a1820c8113022405280d5025e054e3f98084825f00ac3f9884701b2363c9138a8481ab0224015960506c210ec42383bf1b1e191c6ac408988ba1ab40448513000a016c2f584c501aa388444440d580b61a7435985a1014a56acaba851d01aa39e4a1481450fe61efc2db879525ba2dfc6a040d5aaea464205ec05b0b4200143dd87b7014a02f406a86472ac502f602d80a52b5616842d589fb017a09bc097864708c611742bd856d117e0e640a9843511d104be05e805b000a131407fc30b29dd02f621980bc81ab13143e48263149d034677283471d990296068843301490346044845d014a1f8432386b30c522b9423194c3000a016c2d585a10fc2524c75a87bb07c61d341ce89aa81130294219800500b63ad42d0800500b6131405280890fc216ac3dd87b7256636bcacd94790a4e16044fd8fb50b9a0e741318e30811302943dd87b7000a016c35586ad098a02f41378088817b001402d8eb4814b04bc94f80998fe6016c09781272aea00ac00287bf0f26026422e86ad01ba038c07285a1098a0f0c08b8489285200b40b68174813351e4178802b00b6524c6c78647098a168424b81170022006cabd8bb50b0100163f98c9d013218fc3d1805b093213c422e86ab017a034406a850f096e16842d5914f0f1e1edc3ca8793185203fc19a8b77208215c41b08167014a36948678e811b5a267448a891b10ee213c0028ebf213d029613582b3006e115444e87f910ee229c46480a5205617d481387a7200d0296052903b21061fec83e40a5a9020ae481e9085014a421a15ccd130a2e21b483942b39d1e3a6c7488e9e84d74e049c882db113a17d43fc88c904d60a8476287a71d8109ae84c90a3014a42920b3cd8512022f0c50c815d1dda302c86240ff80060f4404240d580b6117431f84b70b56453caad87932d5620441318798817b02f4068c6230b5649fa05ec6ab0c7e016c2de8cd50e8a3f341d385ab08ba18fc001927f2ab6453c32e96ab0f26168473c858106c232e44dd40998b6216ac8a74089a31e53bc89c91d6810f0c2c579408584c610f202dc00300b6) (q (ReplayFast.packedGroup 6 0xc5ae8275076e331c219830b18ce4e5438741c5a9261ad40e2811504c6054c185812d027a22c46bd8809052e256c6de83bf0716171c6404115817e1ad467380ed159609746c0887b022a51e4670852f18cd07160e281cf95da028a0e2d4930d6a054c185813d2c66371c02983c7052e1422065c7e1246223fc17840b78c8e17ac7ab40938196334c253848880a72e041e38dc6800f014c02e81070976016c001811329ba024c5788047016e334c2448635094e001c8118f33013a31f440b400780ba041c001805b29ba2bc402980b719a612ec24484a70a2a044c0498635008e58ec1628f2f1f3207ec40b8007013e073c2fa962b09b6287c6a9892d0df21fcc0e242c589e2334c25d8489094e017428a800300b6024c017863508ae227445380472c76098c16f94811e3e3ce426d8a1f1aa607fc49686f90d5a4a7c3f9877714020712065c0cb1ea20b6c17084a71eb1032eb1984a70da502de25d80b729de340a05bc05d020e12ec29896291a05014e278805d020e145425d80530036019c0328af11a060b1466980b7039e0b7c82d80cb20c5073e813902f0197240c31a87fe816f3d0479b84411205017625d805b00062a0c27880cb0b0602dc0ca812d0866537418583970f4a4f8c02e806700ca14246818cd3039e0f8416f8f411e6e4894220c7f9113a2fd21f0c4f120c63ccc31a803d1982525a0e7c4f11e5e40bc01e86350882115a02ec003032a0c2c02d94dd150602dc0968433072e1e949f180cb0b0613c425d8093039e00bc02e8cd307c24d8422084570c6a12267a0902f05be58ca220c50909e233021f7c6990d9d0f8602e8003032a016c0498047016e04b421994dd06162a0c1cb87a5039e10ec0948131019612ecb2e822108d20f84335959f12c629d42068f9e87c351341f7851280bb000c0ca805b0126011c18594dd025a10cc1cb87a527c610ec25d8d0304ea0174a2695f112c50e5e02d812d0006065418594dd086602dc25d832327c60b1403381ce858b0b1424e8f5105b6129c24d9104839f073c24943238a92390a0d7c7f51df629843c041958196168c05b80cb00b62a0c0018195033e1d2c247954900b6000c09688cd191a29920cac05b18be02dc0658a8309e2000c5af84bb022604b409894dd061651340d7898d076a553449e832300ce124c30e819513ea017c6568311902a22943d941af8f4a0ef43d793e30316035433c8cbb050631a206ac5a920a902de02d80cb0092000c0d7805b019602dc0018cb10b46552a05bc0cb0e961d1c06a92a700b61cfc5418465009212ec00182632c7658d404894d7061604b42198e4b03b61aacad284e10af215ec2348c5f16be0dec1878a8106221e9405b96d313190c466818a1f2c9e0c4206ac05b01961cfc62f800316be0ef402d80cb0e8e504439f8c5f0e861d2c3ee87d11506119402484bb0006044c131843d061604b4094963b29ba58d40488d831c9606640ed87af09c227f436081f712c6035434e89c5290e3a0c4d68e8b1c5a19f433c88b283ef108c2dc41af833a024a0c6c0b719e5032e065805b00062d7c0c683b712c5063602d8003031a032c25d85b300062d7c0d783b1131906be391880a831b098c02d800316be0e5c234824d01960ea40c68187097601d41db83bd12c6317c094897f1df633cc20b81f7035e20ac478879a83ef055439181f6872f016c065800316be0edc1de89632cf2317a0d9ca7512c506362448bcc819704b402d839712c6000c1f08441008e055402d839712c60c2c131885f00062d7c25d8075025206ccb1d94dd2c6a02446c188271052156c03188d5248a16cc2bd857d03aa05e43a787f51df620f4aa6878108d20ffc097818d179a1e94397824d040632b4b89858d01965792220c05b072e258c13184bb0006110409485b30e463bec20b81f68883016c1cb896300060f861e685b2872f016c541849101ca0f840aa8397086608821cbc49100b62a0c07283e102aa1f8c4b5800329ba58ec19a830b10be13c425d96fb09aa1e94aa6844104420d741a283970af206e226ac2d10976597428f936104ea110483343e18006016c24894dd15060c2c072885f097613541f087e31fc23e747ec8f2105a212847df82dd0f490f86001805b2c6a5374b1d80e504c6156c0f283e089ab016c2488a8301ca0cd421980d90922016c54184332ac9124619a826300b6217c0018a75025221842d981290616016c25d849108663e747ec84d509423f8226ac2750f4912463fa833504c63bec1e380830eee171a244c549135d02de29b85491a4500fe96f94bf157202dc1c88650806b00d401f8e8489033f942538fee88eb16fc836446388c6422431a906a88c718dc31e919288a71b248f58239047e14ac1788f750bde5a6c022845288ab2aec0628bac88a71874309881a888b19143584441a0aa128482543f5808a04b4b4b43c9884a08361068de8854b0a947fa8fff079211041fa43c99f5a3a341e482ab1fc50f2674683c9055e40121e4ca2105423eea152c445097a11547f1844507923a3432182a508a511560db844488a704947dd4445888a3a342208455000611147468fff0bd63fe48028453094232c47fb4455888a3a347d69005054611c47dd4445a00a0abc7d643f588aa3eb41fa84f12722229440a8445022604b4795805f1f8e114c7fc830b0d51) (ReplayFast.packedGroup 6 0x2042041c433005610ec18582630006049c0ce80dd01ca038c04c817501ea178cb6a89b707ce383c28e828d0cbe45042e3808307a21a044b140f5833a03940938263013205d421d80e30a2203740968019086600ac1d4830b00060e5c17980f5029613140be8485051a171c458824b0fae45042d583d084971efc21f827107ee1cbc08e840b21621af435f8c5c82fb282c409896d0c8a1f520a5c46912c61e9420688b081eb1444096812729de2bcc49b84c517c608f44b1896d07e2171a04cc12701060efc21d819d01c6144407280dd025a049c00c843300560c2c131809906c20d8c0a48d27180200b464c82f3116203d423487a5082633ca07ac02b090d02661df83cd0876067428880e5025a0064219830b01320dec583896d0c8a29e46af83f713f20bcc458824b0f4a052c4984099877e0f3421d819d0a220394278945f025a049c00c843307520c2c131836f0282121404c8c990512597429282970bb257dc13b82f301ea16845dc824b0ae22774236836b0f4216d420088eb028e05f429d85e91895100613b8d4505b651ccb4995e086d70dbc19a83a900060f4c1b585f9059a2e8c53787ed05b619e475384d314d503d607a93db12610bce69b832281eb2e8c69b892c81330374219802b01c600b41df83cd01ca006421d830b04c61ab44c292c70132464434681f1001203d20cec4330d6a06741cb8f8505e50e5e0938082833b049c041801908661ad4131843b024e0c2cb0c828d258e04f4a2f812d05e632545608e3304ea2bcc49188b12bee100427a819c85e70264541424b887e092c2624083825a10cc015843b0616098c001808326b2178cb6a813d136e0f9c70780dd01c60bcc1e6839685e74d6432d828d228230ea041d45f025a10cc21d830b04c6000ca778af317c61c2c3ec87db12da03bc04187e129261574359829709d2191c1df83c713d2131459c8e1f19060bcc6444083861610ec5798be312da1f6c3ec94ef025a098c07285111156131404183bf0c3d020e131808302ea3bd451581ff1759061603f82b682fb311c6028c55184e061439a8884810710cc700808312a5033e21983a90616000c0be87ef019e089c12a825116362c3c0a386bd278e1b64589890b077e0f1c4908b11164619e4858875f0e661c0458e8cf112a505f61858003164205f41e683bf0c4e31520bec003164210cc1d48c170bda020c4a987770e020f4462a838b126619b40f3805b26b1020e219802b08760c2c1318003028a05dc3c8817d0c32175c04145ed886600ac1858263000607ac0bb8629025a2bdc10585d70bda1dfc52193588c5310cc06c4627980a32ac6134623a49622048e6461f852e2614b2e461981b20212302cdd917fd17d632385eb0ada2662003c007014517b619a800307a210cc015817701b2175e06d820b078226aa20ad281112e10522dfc0030b6504be11f812e8b73044447e433f84c20cfa2d8cbbb23bd16a602487488b1b01a458f458b897602522c3c4bb23fd0b3e36382ce8b0b44c4458457f8f46278a2acc5790e3114de49a90e682a309cc0a844f784de454a274c33522e90fc637d83f089cf191472841e983ca007c9c5938909b633fc3ec85d303d213a43f482850aa6158c2738ad319ea14cc12b846d09ee09642c58b6489ef007c9c1858701be15c410d44e983ca1384566938909b61f640f491d509cf08e49c1895e89c316f4094805d23aa1f649c444d98f2a108447144d5845a37da24ec78715a112462a28c8885ab208c16a445588aa30320e2c5450a6a2f9a0ceccd10a76335a0a5cd8b04ee3ad421988b105b6578409381c526b21fcc00f95f709fe045435586ad01c603742878d45092259340a588470b0a11a4203853b1991052e9ac80030fe63ad421c82770f6a052c0ce87c91ae6099437687170de60ace8a083d0833b13fc15984d91385052e378814b04ca00b42b587c9033a563a248c793298a175c3df8a110de208f46f7958e838b4d6475a8433116209dc22080e51b1625c40e282db2bc213fcafb4441a6b23ad421988b1087234e492c87a4858f0b1c2208bcf17b5110667d907087c30f848a884a31dc50f8625084ad1db900661858018872f001434642718dde1df475a424f8dde49ca0e7d67b2c5d006600c86b50d524f9c56786470a2506ee4f787a91ece07ec7ef40198032211c9ca40198032016c34a864500061a7c13894c125be2b3c38e87b50f72073c50487c91b9206ec17f8a230b6506ee16a93350af206ea0e7c9bf0de60bfc6cb40198d3e09c40e796d50f6a1ee42dd801924fd073e185869f039e1a543228acf0e3a1ee43da800304e21d8c16a86f306c6008c392832f0f92386c5f085b2839f1a543228acf0f7202120e3c681133d04563f086b5038a093c6f58115012a307c3498f6107960f140e38dc719020cbc5c34115838a04546f58aed26b1045661881c5049e045418682fb039d0b1615e840719510716131824f18621ad43f0949302a60c2c09e82c5190207149f1810109d1071612781c5081a10045e493bb198d0b16673830b18ce1afc0a983a900062d744bf83bf19d2371c65b8b81052e1cd40c2901b21920b6cad9424f849e0b14618424f8d6a2b2c3de8427083610945e480ed115a331c0eb824f190230c41ff82eb04ea21a47a188390866080c1aa8f30858b1ad42128c810836))))) (q (q (q (ReplayFast.packedGroup 6 0xa8e42c938082cf0d0cb25413f861a088c163849900a602ac23a803d0c6a115c44e88a7097211449f685ad146652f409f8167055a0a9c809851729022dac80383b1076e183c65e8181191d04fea5e813f054642d485b851729022b6461e909b018a0b8413a860f17ae355c20e8c8e858f014c11184f72c960b1c2538114858f014c27b964b070a02540558475007a088c85e850d058e22743fc832522a22f943d38515297a455a286c05309ee02541c284512a9a0c962d281c908a2217ca3a85210c3a199422984ed0a5226d419285cd0d5e160227bcaed068513d635090d48447014c278968d028602ac23a82230a020d0a23ac0990f5d050e0a18cac815704b40554143828611d21a1c343053e0ab486f4343955e405204cc099053e0ab47a74223ac9614043d74189ac0a1ad2055d21d015602b405cc9b5146502667a082a71e59014e0e884f501260efc0e8843b0866269402d812d0616020c08394dd289a2bc402980930616016c0e8808329ba10cc0838af1077e51341e683350172007c4d285bf013213c4096805b2aca001c0a381e71de237e47a0917120c5026602d94dd19620124b559591033215b4b53409383a210cc27b808301260264658857908ca2804b554099812613dc0e8843301725594278830b00b6020ca6e810715e20b04096801f134a001c04c81890b8e160491382230dd2211c1e38ba303ce14348494189934a1ddc28981890d3a204c35187248127074427b830b00b6020ca6e843b0866041c57882c1025a2694029cc6b0a760d0c2848d030126014c244453b99da03c4b5a92d30d6914365638ead06ae400a27bc1d109e913ae18196288173074421984eb017213d64a6809489d7011c9a681d1079a13ac04a809101065aac03187dd231513ae02d894c896b011c6c1805b2571121e71084f687c30f8450a4485986e03145e8448184a64e32220c71d079e3852200d425110e23644179375094a4d721fbd4ef2bd65aaa085c10b1cb50f9e126951e87b3303c60b8c15154a2b8c6084397aa3619dc2a48b6086e320bc611436b8a7e310a067c049019d09ae7248f2684b34fb4354826a83f31434b4a40e99556152455a403b81d200ec27883971cfe31ac7f281f907ea0daa0fcc03b09e20e5c73f8c6b03f23f92074c39701d239fa0fccf230a023faa01dc3971cfe00ec074cf9f01d23fbc15683711fa900ee1cb8e7f1f3e0964791803b01d23fbc31b82a31f6601940488013009252fc7f283d91f82115c16e88a5102a017c08981f901290dc625f837087b312047f542599fd60e5c73f83f51fd204b402280e91fde3e7c31b82590a223f94240804308ae227445383d907ce3f04a4085172cae3f9a1f3cf9f01d23fbc72082a31f650f6607482590a223fbc7cf8371055a3f5212cc3971cfe04b490e80ed015a087412c8a32872f3e7c07482af1fdd03a67f583e700560fdc7918f9f072e12ec02283d91faa0a7c7d9865f01d10fde1fb839787ce0e5c7ea84011cfd102e0a9830c88030aac7cf43f787ce18fc25d8f9f07b2572c1868fd527da0d7c14f82dd04ea3ecc7e08d95157d0f9e25e80d70c8e04946b34397836e0dc60d0805b1cfe3e7c1508fb316061dec3ed8c991c1e1efa1b5cfe909e63faa097c2fb149a10d421b812f20490d861de90b086230a1426d94d085e70eeca7341ad8c6a06b216fc00303150b2e1848fc92301062e096805b0976044c656964b0f5e00f428082f30c6a129c16388a51142227c40a8905118e00640c582a320420274a42881705be07cc6ab83110cf2259cb1d82cb06ca0dc419a9033289e415a188c5010226154428a805c85e712ec09687af0226006482a964b195a140401e90ef01aa0c44a4242c7a722115c31a9054804b00947d842c1a9de382a138cacd08ba1dc2125c95f0a5901f6b41807d00fe2a1a10cc1390c35067637192fc82fb07fc0fd8f94829736d456e410380b6023207ac43924b2020a067c067096a024201ac675061900ce01a8fa500663a7a049c0930145020e0be80828133001c61a4083849602640678083003210cc131813301ea59742c6814a81eb092c04c843304e2040c0ce80830432033c07a80ef03662c0a138c24b01060264067801908660c2ca77814a820709c412586ab04c6020c0998103030602640ce80cf003210cc015830b01ea052c1638a432bd20e2c5e384e70b8e30d2138c4330106067410c80cf04e2051c61b84eb186509c600c84330106060c9478263026603cc0ce8219019e0c2c001827115fe2f445c88bca84e310342038c7b18c6333466483bf0a761fbc9e38cb28497524c131808302fa04cc2c68433027a033c00c814a833b033c041819d027a05f4a498263026602d42c695890af6338c7298114833b020c219843b0495033e04184330876033c0ce824b81ea18620cec2630106016c0c1801908660c2ca49813d1af6092c9ac40cf80b6020c21982630306006418580cf033a092ea49813d158235ec69d419d810610cc04c830b00b608641258147033a1612125c01900b634ec0ced4ef148d03d604c80f482fb017406740f5877e020c00c84330616098c07a80cf00ba060c521814a819f020c00c84330146033a0a5c4411a760c8c9ac40f580b61f140c18a4305810266041843300560c2c13184bb0bc65b544db83e70266196c0808d6f28e2) (ReplayFast.packedGroup 6 0x1ff47ec4165803247a202fc165054a3e747f0863705be203444e805f08b6044c7eb84bf08e10b7e7ef8f9d05ba0274032826f10b6229c17c8fd705be3f5416486ad0d561eec3db8a2f06060d3a17cc50b019e3f747ed949d1fb10b2616e809d1bf20be419a80ab03e610ac1e983e5086e0b24176834e86eb13c428084f31e420dd47ed44f589723e74b528fbf1fba000c27a8f2105ba03a227ccf2105ba079a15cc4f30a023f6c1fa8f20806f16ec7eb803709e248c47ed84f91fbd00de2df82a51fae18f401b84571142241400f82a1041a3ec43d187b724e6093c3a782b88b7716ec7eb45cd855e3e722dfc773100621e22ddc4a91fb908be12e822e8b0b0a5c52196611abd0c8e19187a48abb19a403889d48aa3356c0cb8d788a7f096c9dc802b1af21f2c1104539822e00a217bc1d7057a0bda161c24d077654ea040c08114e10716161874f1b7e2f7429f855117b21ccc53b892711ea0714a788a96838b2f7429f82c30aa22f64399874f1b7e29dc49388d911ea1fac00182631602507ca20855308da14e402d825529aa52340e281552d56564492c86c9267213147c185808a732f7429f82c30aa22f64399874f1b7e29dc49388d900062c04a20846d179214e45eb96ab0d7642c229fc53f0aba16b4580455d877a0b0a29fc53f058515462d08bc90586157454b800317ba14fc2a88b008abb1684161853f0b422f241618257072e2f72161c2c3160215745d3830b0b0a2a5a2aecbdd17be1c842ae458597ba53c42a788f3121a1b5c6df867b0abb16ac5e4455184aa0e5a29fc3bd160214fc5e48bdd0cee1d3c2a88bc900062a5c1e2846f177915460018a9717922f742a6868d22b914fe1dc8baf252a1ad229ed63f22cd14a6153901c8a37095c28d41958d5a1aac0ca40778d8e1b2c17680770e2514861b687bd1025143612b867907064c0c05f80750a1a046c844843305c203ba286c075134e046c7b482ab1e810f761ee931d29e114263e987dd0e1629ea08fc11f1211141604b858089ef1e044e687411abd13d6022965683b7266c2f48aee825750840229599299204ac0ed4481962e30e4a918c1c88b718e422d43df8a9e0b563f68079077a0f7c9fc4273a01e0c320e2c1c51b8505360018439061605341c787f30de609cc32287b5010624d421f414d86c61ef4379941b029a0f446fd82d487df1e540c183fa860f0e6418343b38c8216ec344434f89a2490217ec2fd05a10ace1cc8667053600743474117869e1ed43dc81170f7a0acc110825b0c8a10fc4fc80d908790d3e18687b50f72045c21f87bd005623da159c7b50f72045c21f86452ab20394288856f069e13dc159434f8de613d418642b38f6a1ee408b843f0c8a556407380df069e1ef4015871d05661c5c24084f507650ace3da87b9022e10fc322955901ce037c072834f0f7a00ac38e830d04ba10f418182b2876710fc38583ef0f920ecc2d9434f8f6a1ee408b843f0f7a00ac47b8a90822f045c3de857d0441045e2be850528f21f743de87b9022e096c17880830879045e08b86450f7a27443dc898904ba10f46a6830c822f1ef44e885050dda1f7401586450f721aac528824101ca039c725811704ba181c7be8df5069e0c3208bc25d022d141637687dd0f7a00acb2991d92d421a7433285770442143c48f44f783425bea27ac2ed00ee18c2267c7b50f72453a240c7170e4e24d222fc795099d03a6074854b15550fc63d8829a87bb153c8934347939a379a1a2c28d0b8d0d0e32287b90fa903260648146864b0b841ab88da85bf141410082f8859702946c542c78fae0fc41d140018002050a151c6b51c66385214fc1530419094e30780a2845f078c20c821c836b01ec12988f111e620ac35c81b5045e12020d3c05b08bd065650d89c0831301fc1db8e0c827f100c6cc4131947e1302094c63b0a7902e67a181fd212902d684681fd1f4d02ae51e80ab054a0d140dc40ab868e25d204cc1d707b900f60d381ab0f05001e0ad803a8003014c0b380ab08a2000c02d82df025a04a400c963b0002129c24d84f5269a0b2c01e8099016a10dc00385992bfa38e205ac003010a16fc5309507166a0b9cb0282888133165c2df403d80b654e40d7400180a6114416f805b000600047a480b91e150006094813100a6059c055801f0002026401e824900b604a402981672c0a108cb2e94e1016a017205cc741035d02d6ad7892d068100f6001805b29ba58ec00f823d007a57f4b0281f7051259746cd94110c8a24d4142403d8006016ca6e963b025200f40b340998006016ca6e963b269a156c01ec1f72b5e0652000c12d00a6114416f8099007a006409481130156088c00f8d57016a149422b88a5102a0d04100800105c214241538488816b006432289f90612102cb2e85588157114411180530156016c16f8343022a129c24d84f500b6000c0c49493217651d439f81ae8157014c16384990972059c09f80ab113a1fe414f90bd22a22f943d3851522ae277c05a80b9297902ae02982c7093202ac23a822311bd0a7e0298167027e0b1c25c8499015611d411182a327da16b451984f7297a0a7c86c90d50a2e2b645b58c3d077a0edc0628d09191e59e45eb42a380a6059c09f82c7097212640558223064a28cc9f184f710b237f415144f7a03641dc5f28515297a1b0a192c5ad058d)) (q (ReplayFast.packedGroup 6 0x1c7c47c8c0c86eb44348d3913307aa10521a3c30d2bba5a1c3f9843305f60c0c1a386150d361a74355870b02e2276c9538011131211ac1ba434786061fcc219801f068e1ab41e18265087e26fc28e434786060bec21c94c70b1a0924aee968708661acc1f686450c8e0d1c3eb839313b64a9c4c483759ca6045433784fb055e13bc3be81e6868f1f8418182fb2bba1634b4387f3086635bc423834509d20d1c953829b1ca6006c4c4853b02290d1e1e383c5077e025408e8e1f01de39dc1ec4345959a2bb429886ab0d5a1fcc24342f98f6a0be217fc65f097a5772056c01f079a0efc131843b010603d42d9859923ae01cc71880ad0b26165c53685810e52297a0fcc70b25be208c30782ff07e60922072c0e50af60682072c6b503f22264072850f01ba127c5368a570105032606380c8864b153c67e431582a603b2134c1c51526051a112c2fb0e6d085635a87411c662a72107c71d068d07ce7658379023903460688e94835b52ac828419d9ada3da20b4c2550fda180447888d7288220ac399935d094a244a0b2c6ef0c99058e7598f4512cd02ee0b4821a809b005c02680ba823717acaff852a81773e343b8404d8062013425f84bd03f2098c0998eb529261632026c01701762a0a01bcfa9085e4252019c0db0782083a018c163006200cc2bd96de8067046c0b1804d04ba26c2018c433006212fc1eb4031806615e401b8163042e00c46d181f328ca15b40be84231322324cba08ae0806f15e46c585ab035a279a018c579006215ec1a6837d006e32ba036c32b22860cba01bc031002e00cc18a85790af600da018c04d02c600c41219465002e05940968eb500da06720b2c1650a5a09c20cec26f0616154414a417d9ff6456c8d68f0f236617148da416381da046e2bc81ac818310fc1f28672816b0cd41a2834c8067005c05a856d24ce174c3ec80330d4902d602695c52af64ce42b6894e80675aac0b240319ab608544d840178962362c258864708d6004400b8031139221fc3ce85970fc20e52018c0b50962191c23580130af65a3401883750ada15e406080330236058c31d96b10c16246c42785a71cb20abc7944163854a05f409c835702c62084425819d044a0c942da96b52355067673982af1f2d046e2bc84b10af60dd4b4680b50ada030401982210c8e11ac008803b023645fc1578ef282370dd4258835d1ad222c44ed91d729fa35941f58d6f176500ce110811b006631f468281c482370a9405c8f43038a140c84540338062046c7d58f1f0c6608040e285030065046e30581ff0c6607147a085032111030611084470c8e11ac00980310182046c79f90611f52425484993f703f604e43708633103e0714464920b0abe16d42c196b508e641fc80c809f099609a208dcd5102360a948de8f9502722fb208dc63b023604e465082af1f25046e1579002816b15b405a84b10af24234b46864708d603041ba82af237102d6b4683750ada02d479e8f8f055e39b205ad68d06ea15b405a8503235e42141578f0c816b12c4323846b00265a341ba857b0ada15e405a908f200246ec78b81fd06ba071411091af1482046c5568abd16c6107430740b5870215e42b6857b2d1a00c415782b121223e9c05a844d20a2475c929837f207e0d240ce43818962191c23580132d1a0dd42bd856d0af23a1c0fe81c50442272493396b512ba3ac2019c0331f4a182c82f426984d2322a1bac4b10c8619745a4868b0022168ca2c4339a30a180216fc96d0f7217cc1a142cb86a60ce2164c399203d0ae635a965d05122b220fcc05b01e906b616586b482cb01340fc40af8ada1bfa054d3770a5502761c088d080bf144435a82cb085100960128fdc8087478ca5b4037869a0df464a402580be17347f080251fae12f47ce8643024a06b2012c0251f3a39f405480251cfa3e7401b8f2100860a847df81651f6100de7ce80251cfa114404e80371faa0b6c7df80af297e06b61508fb081530abc7f0409d9f3a11440128e7d095202749c082af05423f847d8865f24fe00dc3b9834c813b13fc7ef405f804a39f2021c09d0c7a0b742b9402580be0094021805f1f6218fc95a95cb1fae53049188fd91f7e3f6c4ab8fdc8087017c7d88f9d09e2009431f84bb01ae572c7eb830d1fb218f40218fdd27da126c22b889d0ff21e9c7ed83f50d3a5b54b7d835f13ae09d40dd8425157d017e2df82df015213c402f40a98b7e3f84054849918d63f5c2538fdc81533f747ce81651f7e02a479082dd035a30c463582b91fad06b67ce81651f7e02a479082dd05be16fc7f0863700ca016cb468fd706ea06b49c0889d069a02ac42d85bb059102a60b28fbf00ca3e741fa86030b123f747ed849909ea02a434b8fd90a2e135c4cb8fd685bf13ac2df8fe102ca3efc0328f9d0b8613e416f8f2107ea180c2c48fdd1c063f6c24c84f501521a5c7ec851709ae09c47eb42df92da19147f0828104de02fc16e81e70bb2391c51b8a3f0d3a3f6c16f8bf909fa3f7a16fc241140e0b7c7eb45d989321ee421b8a0714a63f547eb83352e3113e602d812d09f1170e4b680650fea37fa2dfd31926ca49cc3ed83030fea170a2ddc7bb0f6e28dc1a78399060627ea22dc96d0d620be63dc843e85bf1144289405f9f3a01940b28fbf00be3c8428883f50c0616247eb8fdd1fb6126427a80a90d2e) (q (ReplayFast.packedGroup 6 0xc220cbc34d06fa3d8408e418bacba2b3c13d41858e361a120bfc2cb1ee505de3f88981087d05d6229849482d75aac02e4149a496222c17b41158eca1dbc52e40e38e822502020c0250c6a02d48198967008102d616e83f8808304dc02040738fd20edc189814700e602d4058825501c60f1c55b83971569038e0d18499275e1fa405880e32a0e0a040748ab5299e19ec51a88f081c7068c24c93af0fd22ac40749412816b068c24c8007016a0c8c4b8830b1bb612ec160818b2a0e15e440585b2816b1264003825d066a533c478882b10aa02d43fa87410f8e0c2c2e089cf01c620f41d0817f0486065c0cd938513d625a471d40e384aa0a0403f816b056e19ec62640b5a99e23c442a8499000e068c2d995070502079c0c240738fd201cc05a94cf11e220ac18592230c0902d61db849900e6001c18981470fd209542a4832312e2309c18581071bb6301405084bb12860a0c62a90bd0802168c6264073876e0c4c0a387e90162095455380b50a82152462180731566177491192f90dcd02d61db81a309324ebcaa840b18a9606d4a134073803e138455a402d83ae4ec2003c0b50d1a000c05683470106041c219802b0616001c016817501420f449ac85b312e201cc06e8a6c805b001c05a800303ce1a3405683470106041c219802b0616098c08a83bf01424d642d9897100e616f427880dd01c600b40cc81491bc20dec2bc8729174602c208ac00303ce0d1c083802b07a230d45c3838b071a0e3c9ac88b10b6625c46d4807301c6388a05ac083020e0c2c1e380a1079a02b40018347087610cc0038263036e1ddc05a8141185625c49ac40b5986a02d42e3901f2aea0a22056c05301e9001e00180070616020c3548107145a091ca6e80f4800f014c00380f50cb20692003c0f50616020c083800701421454219800302ee4d6413b8d8b05b634dcaf081a5035256446a284f3290204544538ddb113a02b41e88af70eee39d4292845683534d6413194790a1e1ba408a86b50fc203c47be959f1d2612420d2c083087610cc17894790a1e1ad407892d282ef0c2c0418107000e5cbc050d4ef2c3e14c2003c083020e0c2c2198003077e0f1c346826501ea362c69b81750142387c0bb86f9081a001c5b341779276036c43781e50d6a5ad43b682f082eb0efc219802b04c605dc2eb817481431a340508b87071622c41ab8fab06b6425c0a6945481431a3400183a9023a316c59c8a1d19121afc3f586d51216244448388551242492cb3b8c85033e26ac0ea81a504f20a84458803b21f60e2c15f82bd21621fdc8918731014106962188ea5205e3eac15a81a503520bbc11942a185b63b2415082f484cb0f1c34683bf01060c2c219812d06ea099470f82e1ac66122416d82e11eb1099609682652c6612241abc2db06ae3f12132c2c1025a088437c840d04c90dd61df80d8868f04b404a4345823a322459c83df15750be61a6837d1cad0a4e02e8acc84d734442d4426580a6355a081cd0117a64d2467e409182060242127c241253e08e434987f3003e08dc18686cd0b5600a432287b5137e093c2738a230cae4fb2127c69f0d3a380c4604241a53e08e434987f3003e18fc120824f00960c347e586ab04ca1a044a4868503bd09962678028849f090494f82390c7e007c18686cd23d648c434e93ed1cce029c1354241a53e08e412086591e4a14c2120cacd0c7e0494349858b1d5d08de0b8804b046e1ab43b88166846f0904025929f02e2007c11c830d1f961aac34987f3049e23dc3f98693253e08e41868fcb0d56093c00f82371f9a08d418489bf05be291c28c8a330c1e4a848e59651065d093e00f89f10051090602581710d26025475a41718096020c0b884bb00ba059a0b8c08305ca1edc185804b0fe6007c75a914f136e1bba025c7f304de012c185808304c60b94b7d87b707c62614268834f204a29449b096ae809709bc3f9830d0606090403281710d561ab4517804b078505c61208065061a16fc180830305f6524c95381712df60854076824f0f7a10944fd8435073a1d2c12489df04ca31ac0488ced008e371c0e2893f0ee23d946968f8a84cb03b42d6877100ca12d40468f6500920c8467690bb2c8d093eb7d80ed0d261dc425a80a305a505c63f9843302e20f1c1e287b50525090618682fb0fe60d1412086150d361aac385824f086604f40b889db04ca475c008801d131211ac3b8857b17c2088460081c0849f0d1412086ab0d360c34181824f05f10d16025830c8483090453d86b30c8e099417cc771134d09960d0834684830c34181826f0fe61ab41208487138209941e18687145e0be421987be85f31fcc18683030bee090418096fb108e1efc21a9035298a17ac2628345134d09062f9824085cb020c0a9404b8cc6199c3f984d11ade0be430e825f0cbe0c2ca49804b05ca0e141f4847110210b964f3894d13990a4e01480948097198c333861d04be0be4185804b151a2b32025c6670c3a097c33182f90616197c4d38439151a524c149830105f60a443318667159a1fcc26887951ade0be430e825f0cbe5a1c140801f087a0b9470080ef06ea394c1c0804b072a3222025c0ef07960dec24081410146012c01680df1dea11f4b278e76872b04746068c830a1a2aea1c0c4410e3e320c59c8b9119110dd670087a30a22142c051837503ce) (ReplayFast.packedGroup 6 0x18c21a87cd008e28cc25f84b90b0e01143079159084a09cc0b3847513ae2ba41af8a8915ce03141de857f0cf20352031c437084e59d42e086730662185cab34061867a0d547cd4041808e011401b843500b61f340328a33097e12e42c385ab0b420184020847480c30de43078259083601845f88da280c32afc0b3404186f2018459a80ab0642591c63c8501008101861cf83a104861f74184830c808f019401b805b0a3228cc00f8587008a12fc2928499008e12d4046806100c6024421a8f1d0ab615c498089ff03ee16ac19a83650b6a0e7c111814308ea0d04694889d1142232448280b51c7202742b482ad054e34fc80b40b581824e0405a81ba818306b48194091806e016c02283a680cb00dc0328587008a12d407e4065806e016c28c8a330b0e011425f85250972126407e80650b1213aca5f8091061a4fb4180804b05121ad4b2e92a7101600a421b8435032e168406083790846105c1cc855703e2074421f40c1826e06e416480c0826f0dfc278802f054a04dc1018249073a10fc2e581bf039a21f4582831b2362465c8d091a921223e443068b6e8407538c40841d18b9e144a0e6c8a3100a115c8c692992902440a0dfc51f2872086c2154197869a10d419a81ff0b6e537c19780c10736092201bc5ad006d053e7d282ad1ff903f629e80fd055a14a2040c02520aa0d748b34037810201dc11381bf039a07240018045029e00da03bca730cb23c0c3b489fa806f0c340e18c1f086e080c20c841b006e202c03b89cd098212cc7c083fc806f00dc0cb81d0844f1a7c96f8aa3136900de35a8da301d20a4c13a93570412414c01b909284070c341c2860f0406089c0cb8da305264fb408886cd0cea57d4163843e832f395c08e8e1f007227b48448197221a0b7431d827f0bd62a9460b884d14d236ec45196ac844f0c3440589cd0cea12cc56681668407307c1018e57236e457c156908a8407368c0ff82930d9a19ca0ffc2a503720cec05541d19cae387c8db414f80060c340408385086e0724022929506f20f2421184170c1e07440a7410382062b520e8cc1f0c8e01242389567070d065e176852f159a3e2c8448ffd221a58348d3414f8006307c14483330d6a0c340e181bf039a072402285130b4a16040a785cb0ad60c1c0fc8166810307240018045069a0df40cb8f610d2637a44f386b51c3e13c41c282f9211246dc7fe816708e20fa4a5f8a69014653fa022c57903a2020432281ff1132559c56782b9025a01142d685191c0a0c32022c12d008a180c60f81c3060a2d0a0ffc57903a21ee43da81ff09860eca0e8c1d10406016c0d04203800e02520ffc7bd010207fc2058203012a00647e482158526059a101c05b049d07fe3de8692813b21648218b63013a406a040c0810b5a0204001820307d207fa104c1db125a15345374081842a1ef40408208842b16240ffc26f0af20ae20ddd14d1ed203549c040818b1213ac02d8a33297e12d42bc81a125de08841138233038a06ec03e83bd01020b840ff8a98810309bc6228215010107fe50f82e103fe08041568f1e8467162427585790c8a144c34e88c508b5089e2c484eb00b628cc2bc864509e233b434e84ed0d6e23146b742158f7a093a104c7b500ca1ee41a7830b04071ef404a935f0d25010602080d483f3007c56684db158a07e430984650a26080c3ec93890ba22d0c4bb420389b64754b2c823f2d8907e62b38935118659743cb4149a3d61f649ad4121930a161207ecc9b212d03de8aa8abc819b03dc13440c981922adc0668aa081ef03240668aa481b304849ce822d041223ba065c79312dd02e63f4889480fb01f435a4093aafe0dea03ecb7100fa19e433d81f916e501f603e843901722dcc23b80928173024c5b887eb00fa0efc5a580b906162cb435f8623125d01f603e8425012501f6b7d81c504a22dc43f78153150e032c5b985ab16ba01f4b3780f7095e2cb4b3e8b6a8197054c05cca8707ba2dc2049cb3b163209d405c87f30126080c06581c5081a3ccc0628619150d032e12e96fb16320884946821f01b207846f982528127052405c8b3b012614744238d6f0fc251e42748df305e203f2049c0b901962cec58c8117038a10340494203844230940e2414981721db2065c7f31ba20c52049c0b90eda094404980cb16e61dfc2d580b72ba22d72065c09307522dc44c5867908c20e5c5b58b5d083e16845b6959d1be60c2cb5583f7096e22c205ccb3b163209d44c5841b084e10cc21a8b55038a02e405f80c5150e0c2c59682bd0292408485d83ab02e22d2c065821482930b44348801300360244ad540b9884e071420d843307fe2cec58c814906162a1c05c883710ce0baa05cc427038a106c219814906165a140768b5503ae0ffc59d8b1904ea080c79890bb06aa1c7405c414996aa075c1ff8b3b163209d459682bd05c621a443188392496222c0a495c107b6089c5b5820312520cec81041f98b562d720e0ca832d562bb20d4c44b0442028c0a341a58442070205bc1a50d6a007c3f080b702e1021e0438e32834b1ad42f5830d0a5e012c0d284330ee23abc06b8166834b191c18686b50bd614bc0258fcb04721acc16789bd1a7a4a7c2f181a51a764d64556836b1879069632386b5061a17ac297804b1f9608e4029929e83331fcc21381170a3a55d4b6f89d103f2)))) (q (q (ReplayFast.packedGroup 6 0x53a204cc07f0042002c6268b2100ba016462b87ed04aa03cc613811f0bd228e404c96d301660554617830f0e02105c1bd411f80fe1d3c010800b0b66016462b801f028e09740bc9675084659b4b6b95650fa62ad4372835f030903ce00f8181185e02640a3817908f259d4211966d2aca07843e889410bfe252a04cc0590632315a02ec07f00420ef4590405980fe008459083bd00b2314403f8021164209540058c4d00ba19b404c8c3702d212b425093e0813311743f987ed0e9e095445b88f11326051c21381170052029409b405d80b2314403f87ed0016313439980211642095400f84d3240604ecace80750946177c61b814708ba5bec2de81a080b301fc3f6800b189a00845908255030e007c4b080cb028e305c0ad83bb058608a4a46882700b219b446a941f2882154c23684a1298a0c4461b850b00ba131203fcc5501e6315c03f8c2f083606f203fc0f318ae315403f811f182d01fe62a807f028e002c6268021164209540c3815b013220ac1db81b08133315403f814708060084590815b02461f040798c57106a223cade802d01323144613830f0f261d6a091c0f318ae315403f814700422c8400f8123182e04b42ef8c510f2616ac3568177186e04d441588f1299e0c8c2b38934826b00840c48b20825b09542fe9247027d048e62a80f318ae047e4bf8425079a090410740f398aa01fc0a38319010b002c626802116421e6c478882b0fea061c61780f3182e0f3420b8181010a309c55a83b100f25002079c02116420edc189407facf2305c03f8c570163008459080730b5630da03fc07f2cf2305c3fa800b189a5d0438e96fb12c2117c1e38c51185e49a4613407facf2305c3fa800b189a0084590825507fe3bfc6cf83a9184e01fc62b871d08be55d4617876b2b0a1e14443815506e101fe2028c2f045e02d4506402182d602c460b929518ae0f2c130811f0042000c55a825701e623b4479888b0d7204d421e87d100fe309c0c984e503020e8c2d68075185e0c3c074812d024501fe001807f156904d660b8423032e051a079c003121216b407440b180062ad42d78c550162002c62685af18aa2e9419a802100062ad412b85ad186e03a4a1388f111e6215444189210d7204d461384e500ea048c079833f0502079c1dc82b6826b0ebc01296d926d1047e1ff8135182e4a5462b8f6118aa2e940018ab50b5a30dca13811f26e630bc0c0846f184d047e0018ab507fe3d8462a85ad01d204d460b83cb0042051cad292a3017e01d408f413587fe09840108135253e315c2088405028e08bc617413587fe3d8462a8003156a02c61e28c2700ff11bc2d68c36804305bc0b98147182e098401083ff0822315c0e5929e804309840b98c1702de051c0aa8003156a002c2d785ad039615c42bd81c90afa2e9461b80e9026a3144a1c8c2f03ae20cc6fb8c5718861e4ca6287f3253e136c53985f100410166074862d06bd002e00585a51641002e02c800b035901660058ab50b460b5462a400b8b46315400585a1186e001cb7d8c5700e6305c21181e70d1a0ef403f819d017e5692005c00b18ae051c3f480590b46315410388f11056220c49080b1077e068a058c00b18ae051c02c85a318aa081c476888b11e22484441882b0fd202c40d1d2d1184d02c60cd921480b3051c0058c57182e4e5c2d18c548017168c62a800b182e051c5d2824d0b0602c461381af1056068c47986b9077e06040659605185e314455a80590b4230dc074827d00f6048c0fd929281631ca405881af91e2068e11880cb18a102c61da882b11060f9ca928155061e10941bd400b828e056c19a81a3076e02c42d185a1000e30dc01281e70d1a002c03f929d1dc502c61db8ab50b462e9405885a1186d06b62d080e883370c3c18f93a9185d065e60b8319082e30ba0c2cb2106d2527a0bfd369282a59220b5c5af18a903de15882a90711033613480cd01ed057e7b9817f299502ae0af869d029e5b540a1406180c202aa0afc52b029e16ac3ec87d30002453c262406183fe0d4c030414f88ba046a0a1c001098904de0568084825b08b4a1740fd84ba079440e80b50439033e3f484d527b1030647f86ee811b0d9c52d40378986023401b837c817b00c426240b5812e05e410b820b02de50fc29f891903360f442d5800681674ffc9609648813b1fc40c2402d880600b2048c7d1056500fe34f803e811b130c1a8406581660bf2031c00729e5015634181c6808f1ef405e40458c4a3292020c02b074900de09681c28003014c02280370b0e010404a830b0002202c2d9950705824d84025965c800300dc02080950616161c022944d000206bc4ac95392d560852000c03700820254185944d0b0e011c000815f0c8e05c4ab34047808e00dc02080952c760d1c02280551b82057c2b680cf02e205ac144821105ce2cd202ac03700820254185944d0b0e0002023c03700820254185944d0b0e15ec00040418b56011401b804100b600a2020c04700ca00dc02d85191466161c02284bf097210d43e6804109d652fc03185a1101610dc24c830d27da012c046843f07320de402a408d85121ad42e5858080ab3bf46d181f314d20c84b238d2b029e1d6402a913280c710dc25995bb254d0106032805b097200dc2c385ab0082105c20d830d27da3bf40b340418b5600dc02d85190082) (q (ReplayFast.packedGroup 6 0x21400f8d8b0bd6028c701804b2cba15ec2fa857904420282057c001013a02149ac40ad80024d62052c22105a502763bf813d013a1a32042c085008e0134042809d88ba011a042c06f159a4d2c03780e9159a06dc04e850f0d3a136c9af80a50c26185c356830d087610cc21c811127da538412480ad0412021450f40ad8d9a283416b8a59072619d2052c50b0a1e1a7403786b1014a01bc3f98847039e10cc3df8d3b1c423e3204ec06f15d9021601f95f680c725b43b3405d80ba577432c873d13f6090202ec7f1061a017434f86ab0e161a7439f85b90096021202ec01f061a1fc4031878100021474212805d1f1a012c75a40638f6a027201ad6fb0e3a10e418680352bba178c32f80ac806b0c341e38035044a012a01ac063006a4d62056c4272aea066416b80b5043d00d638e87f12df60f1c566845f006902865d1890e80d30a5403480a0815323ec08e40a79e4a02a2052c01f1f1a149c16f409b864a2b5204cc587098609b201dcaf70075022612e822f016a4a32043c5dd2199020e2f480d880eb03b47c4406f800a001a02dc01100360a3c4a040558002394a023c005034101164d381251d5d00ae820832c800b001402d804508ba13142d0802b04c6011c527802b000a016c022845d098a16842878daf1d69011e332965d0cc227ec0a94045808e0154002805b098a1914015801912da1ad4a4987e1050e38cc07886b32ab218843dc81170f7a3d5c2ce8a0f0b2e01141cf84970e520074abd83ef066101562bc80478d6a00ac02381528057016c0158055014a03d202ac0ad0d6a143c01580e5034e11742c085a111320a2400c8263024e020c52b80d2805701543de802b0f6a1ee403784d11806021a037c0550f7a00ac322805b00de1f840788f5705c901be3bb87bd0056053432280030d561ca41e88cd514fd0156322800500b60224015881306c60dbc358965d0d6a0a240c5869d12763d5c5f085590b4215bc06e84972d46007403781f11355001603a80550a420012044c36d1025001603a85e3000a5b5202ac099005601d42f1820d00aa022204cc07501361dd404c8812813701d42f196d50c7e026434081de813300ac044c63f24fe029c32e8e0905c901d614f80750419011e02d80a5008d01fe015914480eb016c03a80478306011a03ac7bd0149017602e84210fe21edc3e485a3092a0c3400d860f00d5017600f87f10f6e1f2402e85a300ea11cc03f8195010b2bb40b3407f892a1bbc29385091686144a03ac7f10b4611cc3db87c9092a006c00880e3003e0174323846b032a05dc057958b086a291202ec05d0fe2280c59f405d80ba4604a08866513f601d202ec05d2d0e3ad203ac05d046d01ce282851280bb1974966405980062cd2010c003084a2cd2007d101055a0aac738400b80422c84005807300ba01640078ab500422c841268c430b5630dc03d8543222e1ae44798d86801f002c00785ab004201cc590400f80160084590800f00e70ef462a400f80b2310c02e85e700422c841268c3712e217ec476888b11e220ac00583a90fea3bec1858135182e0ec43918425184e315c0cd92e280170084590805d00b2310c0058c4d13ca27842f3807318ae1e6c3f488ef122e003c62a96e70109003e126879b11e220ac9ae88ef117623b446e892111ae28e40ab81590fd2179c39983170e061c14a0f94412cee015c252864f00ea158446988cb119e003c45488a10c22030c23d8459099a14d428340758b221784265844280e701cc60b805d00b2310c2f3800b189a0084590824d030e27944f087a3019631440ec807518aa2e9439980b32c920d640d7813b11da05640ab882b11ae18cc45e935d288205843868057094a200448a84c90a6a172407c820480eb01cc60b805d00b2310c2f38021164209344bf8ab50a8e17ec2d581b5186d01ce02e80591886179c0058c4d00422c840c3815b06b24bec62a85ab12e1017602c8c43028e017462a825d2cf2305c0398c570e3a1ce4b7d842718a20f1c2ed84d927720cac04d4073828e017462a96790162305a02ec14700163134399874f00b2310c0108b21030e09543f6805d18ae5d040398c270fe62584213889318a2305c2ed8359027602cc0aa835b03ce1c0429c8089176101ce010805d18ae5d043f68b2104aa0164621800b189a061c4b0842718a2176c1ac80b302fe0554380830f06920dec60b405d8fda008459082550016313402c8c43030e55e42f288f112420bcc60b842300ba309c1da817f06b218ac059405d80422c8402c8c432af2002c62687ed11e224841798c1711ae510423688ed11ba179412a81870302224c61787d3085a0174628883b26d6077462384c7089e201a02ec00b189a008459087ed00b2310cabc88f112420bcc60b88930f9e235ca0f855324cd016602c8c570016313403f873300422c840c3805d013201cc1df8c2700ea051c10385e911e204ec415888301ee543a03ac09900e60efc613805918ae01fc3f680211642095423c842303ca18bc62888f10bba5922039c05d00b2315c03f87ed001631343a780211642095460b93970e0e01cc1798147291e02cc2c7950900ea30da04cc05d00b2315c03f87ed001631343a78021164209542d98099182e4e5c38382f3028e523c059858f2a1201d649381550bba11b403a88d918a2291ca0f955725fe) (ReplayFast.packedGroup 6 0x460c1b48cf48113044c0448acc80cb2b4c0548065000203ac0ea81ef030624c405f800c81d7019405486b519fe2f442f48001061631a4003826301d633bc0778133020230dc2d88973199a1e7c1fd9439086e15c4812816281df03ac6778bd1061631a461b8973199a517c9a740eb89b62a7c14240a980ca000400f85bd0d6901960018b650616098c00396fb019631a403780a9186e32246668065127102a65e8800316ca00041318007019604cc6448af7015102260898e7b0ace136c8fa81f9158a53143c987c90ac60222072c5ab13a5038e022832308d2038c20981530319038e0008d68808f011c26240dd808a000405e8a82801b2f440068cfe81b306cc022c0350089035e3de898e81a7114402b40458002011205bcf6900320352022c005008a269a05aca950a9e2f42058c001006a35a2053c0051b15028e0bc837d06f21074046405381463cec029877f1ec60aac73585af0b0d014e0298f3a8147028c79d80a71e7612dc25c88b481473cec05880b50986028c73540b580ae11440a140b19e76029e3468052814700d41558f6280a73e2c45a82ad00a63d8a004c1e527e24ca405a84e3014e47e400492670f9e1f5c05180b1239208842cf857d0b6600d4b6a87808163079405391f927e24ca405a84e30012499c3e787d7006a21e4b6a87810161028e0f293f1265202d427180a723f20024051965d04ba0912004c45d0b5600142228029003e3644a1482131cb600240a140a783ca15c405340b58ba615b428940b1a65216cc12e856303da460c3eb81e5003e192c42280090b3d029e12e821a8147136c2e981490a2615d407540898d5a14da025c49d15ad00be32380b1159a2bb428580a7009e02c45668aed0a161aac2338035003e191c2bc8ded0ada5314025802f01622b34576850b006a380c75a404b8ada191c2bd8d8b003e00d4774824b0a5a096419482390096028c04440b188ba09c400b811a815f1f643e987dd006a3ad41818be2809f15e4323844905121ad401c804f2cba1ac4ab3803508ba119c138965905f205442cb84370e15013e00f804f028a3d34138403f815e003c06a82af204228a4826803f209502be7308ebb05ba3a5201cc57b013202c401a80b70af20de405786470d5600e408e8059803e37b201cc035016a15e41bc80af0e9e387c2858035007202d405b8d8b0af20de4057864708a2016402b896301a6002c06b8c0c81a7006401a80d280b300d47b489ed00b2258a06bc4510a92015a069c05901a900e605880b5016e362c3d180350af20de40578647003e034c04c86ab1cae37b401c811d13da115406b8677211246cc8db91331ffa07f409440d79586292400540d38162030e01a96fa816f02c405a80b700ee00d412040b7816202d46c584bb199605c205ac57908ba004a059c0351d6902c622480350af20de4057864708a222641448a0701623d5c4b180568163281c01a857906f202bc2288e5700ad02be2bc80350af6018202cc0352b2214bc17894ef0fba27e44ac83a100b102960528a8300aa0a4c07d8acd0b7a11a2052c5af014a1ddc391857d12c62d7c054c15b076e0092052c293159a0c2c3fa800709ee3ad2034d3ed00d1011601a863f008902662bc8012811f001401a824e810315ec0184067934e0214033405780ae00c401a8eaf05fe269a033d08b1e260aac8af4057806200d406b87df02cd00c601a914920d600c401a914920d602641558ef6809300144f34031855a464a017c067097e0124047826b0b4a05d2009c04d00265a3405b80310c8e3c3c73584fd245e3c22009c01300ae15ec01a804d0ada42248459085209e17147d2401380ae15ec05b8031006a12f42b68b49009a004c017908b210a413c79d8fa5210e368c0d584fd043241ec2da96b480af5a34323803500ae12f4026804480af15ec01a82ab004a0abcb4680170062191c75a800f151602048b380570c7615b48b08139194235a4097922f01aa099c8ab400f801e3a72051cc1f0bde0e140f840a18b563c0c01a8efb0481027e26e8532813b02d4ab4408b95ce2afc4eb8a8902b60eec01240898486238404585b2810b1dcc267820c80df106c01a929e80db0af499e933f03ae101c3e08e3480c7143c076404b821e042c075404788ba0132021cacd279e2bb201fc09f0d2e010a01ac085015e00d402385eb1c0610cc025803f0d6a039428881a8806b000405080af00de0c341808433087200fc04e8085006a02fc0318d3700da02241df839107160f1c304855503d60d12044c085013a02bc01f806f0866018c05180a1006a118c1868303060210e421d873700961ad4b2e828909e2531c14d83f10c1215545a18a59011202440f580ef014a41ac843903d05d23e92052c2db055e3b12051d089221a0b6c8bb406d815e01bc1868303060210cc21c843b007e02141e783c50796072c39b828d03d6387c6448abb0706320a031c0af00de0c341818301086610e421d809d00c60f3c1e283cb0396079c054828d170d018e057806f061a0c0c1808433087210ec01f809d010a0ea49d78f1103ce0f341e38063051a1cdc700804b130500d6057806f061a0c0c1808433087200fc04e80850752028c07780a50282072c9d78f110162079c0a383cd078e018c03680351c02260a058ce6b04023c3a050c06f061a0bb421980af007e))) (q (ReplayFast.packedGroup 6 0xb401a8025108e10940078017018e0ee475a89b301220bec06885ad00fa001403c80a701a9003e0168035001d031601a82a31c6627ec0134087806a142401283031d6900b601686b480bb021c35a803500ba1a344d340178192071462280c5002d00b601a96fb0059036e3de808e816f16b42d589a1005102d6358956715e900f601a8531007a19144ac409f8e221ed405b80c2807b1eac01e809e800b01f403c80048007000c05a402f800600ba025c0030095013e001804e803f007c513409b8006026a06cc0030205022e001808a8087000c021405d8006017206bc0030411030600f80c0819f000c22a40cd800607e2039c00300e5032e00f81768193000c06440bb803e02ea063c0030199030e0018f8c817f000c12040bd8006076a05cc01f026102de00f83428163000c07440a9803e17d2053c0030295025e0018096814b000c18240a1803e27da04ec01f13e5026600f8e5a812b007c3724093800608aa014c0030051009e00180268113000c72b408780062bb2041c01f12bd01de0018a8880eb000c5f840718006314a037c01f1c9101b600f872480d3000c5a1406580062afa031c01f147d017e00f8a22809b000c1af4047803e2542022c01f0ac900fe00f8946807b007c49a403b80062b3201bc00315cd00ce00f83c2805b000c076402580060c32010c003157500660018ad6802f000c56f4005955a000e01a8003000a002603b80a10d19000e0008eb50006096c004823f020a35ecb7d965c801309bc004800304b600046b5813301c2036c019855d017a005a004c00304b60004004802500d200646b580dd0265006611f81051485005e12d8045000235ac0e087d30879002600091d71d69000e0128009002e02c400c8005061653bc001829700425972001c263000616cc0008d932a92067ca5692150e960d2caa586fd00aa5c8c4964019802e02c4012801904c60c2c21b81210e4613da00cc741002e02c421b8a611015005e1ff802500020114131830b087a53bc3e996ab008e038a004c0011d6a00640028001008a002405380990bd613c4701895d007e0c8a004c26f000a005c02280e5014a0024b554017802e00960008eb4802f001407f8001004a417400185b3002e041cb5596bb27da01a43ee87d32bd65524ab78d9304c610f400d89870f61005e00185b30b06005c0038001008a15145af8c5f0cf23b8c8a89055272222743fc945b0caa194c1b04025800616cc00b8007008a15ec2b68579004a00b4a5680690646317c06c867901c6017c05b402d808a0134285895c802f0004022800309322fcc1f085b30b32005c2cb846708ca3ad400f91d700e219a414c895d2d0e0e8c52584dd064d003614d874b0e59002636286c90e25001e01a8c37000e00dc5e8800919ee00b40a98ad3090a00ec0068241199a083c2038c9719f900ee01b8007005a054c56984850d262d9461b80092c9a2f44644840d02b600ec7b8402d986e00dc5e88cff08260944004815d19ed00363948846800f00dc0038ad3090a002c0068c89000e2b4c0048cf7006e2f441ff8da1106e1ae49e58cef10622374445803d04c259340318cff00de33343c68ca9058a00b4915936b057631a465d830f098e0f1490a85b880c7002467b803717a20ffc12887e9228d00361ff800919ee00dc5e881d9001900f61ff800919ee00dc5e881d900c602fc01e800d884a003201ec063000e04ac0048cf7006e2f441ff80bf1b4249144778b6515a60764128964d191251a40ad8d9d1d1210cc012803d023217ea031c063000e0252031cb65000e2b4c1ff800919ee00dc5e881d904a2593421984851f123d9c6bf8e6f023200f2003c063001200dcb268bd10002098c003806524b204cc0808811069615ec416816280cb0c2c634826307fe002467b803717a2076405f800d186e01bc1628ccc80c70ffc0048cf7006e2f440ec8ce700ca00040228263147602fc031800c80cb339c00480372c9a2f445698aed018e01d201bc0c30d6a00dc0618cfe806f007c0368ad304ae30dc12e806502de063c1178ccd0812020c0438c89084656941e580370161021e0048cf70bba1e1c2d794ed262d020e0048cf70b4a074c27293ef19ea0ea465d92e1191101b600085bc80cb2d9412a800919ee17743c3825d15a601946448179084606446668087081223b498b888b0e02024a032cb65001233dc2ee825d066a103c3a88cfd0fea01946668419141a08bc2e093b9013901965b2800919ee1774207875119fa2b4c0328433012a01e41db8ee080cb0f4c19a825d2772367c9b68cba80c70c2c0038c6902a630dc20d806d19990026004806319fe1fa4075801f00ca022412b8ce70172179406788ef17a2245c0548419264a3332004c06319fe1fa400f80650112095c0658cef0dba019400f808900c633fc0418bd1017e0022065c06319fe007c032808903d24d445e896ef1999018e00f80650112044c4b080cb191203bc242806301e208f411a80530ce2035c8278e1329be0eb2078c43301dd018e999806512c2121400f80890226018c02940ef819632244b08bd10fe61e4c47187bf006a33f494f8693046a2d948fc815b077615dc01240eb81d633fc4b080cb17a23224206800a81d70ffc00f8065011202a45e880838106002a054c01f00ca022447280fd1ba22d9477f87cf19fa) (q (ReplayFast.packedGroup 6 0xe00785a50b460034009800701b2024c47789170cf2001c00680132a3a36ec001801500960b6200cc0010032006c2548d88803700648cc84ad095600c200cc0011df2000400c84a71e1d00660008f188023003c2d285a30002003400980d7059a226c49680bd00f63c42005c00f0b42003c2d1800d028e0944058800b00260ce4479890d03ce1b5a006c0130022003c01a800d083a078caa085230c8e1914051400d804a003400bc5a1001d003600280130032005c180830300025974008800f006a007400f863f00360084298848d144a0032010c001006a00aa00fc001002600d409280b5005500762288511009e0204211822080332b3c32381ce802f004401a80170fa659d200bc00f006a541c0088005061208fc11c810d021200fc05d89d10a22039c01f8109021a090c022808d003d004e0088729006a0044212929f047200143f986ad001e01fcb5d801880230014007801100261aac2d086ad002e122c019848d0fe600a405040178186004a008c013002e11fc055400f8022003c00b8289000a004c01080ab00de2b3cab3965d00390086008800f0c8a008200ec0250a5e42b2008c01d004e00d401680110046025c002845d001e00142898d9102850076011817b02da00d4013802d0022025c002845d097212dc289801d0a4e0252016c4232b6100ae01d89a680230004013802f001e008c0b6817b02e615ec2d987f51e06004423980b2802300040078011000a00d43c0802b0e7a020c01e4023804e003c00880231cf21604228804f00ad009e0008645001e559cb2e8acf0af215f4391802f000a00d40128027005a108c12e8dd12b4a006c4e8804106e61f4406f830913aa016c7be402d801e00440164027810a009a017c00f051100ae01d831c8037039c028400f801e00643de801b005600143dd86ad0d56211c0e7802527da121c7e4402b8962053a00dc01900360444012401b8032006c014c6cd0049006e00787b70f761ef400c80050d5a1aac29880a1003600942cd806a801f00640148005001e1ab43558035013e01640ef95752d5100a601a80290d2616ca014c0050032003c35580492d6e01b200cc013006a0062008c005006a009400893570026006621280bf046d0046012800500224d5c009401180321ac4b518011086e2974ab38417159e009434e828b047e0c2404885710ade008a00cc0050032117401293570c7e00ba00ec03502864acc75a4019800a033400c4011806a0044b5f94390302429a008d65d006a004400080a92bba0a2401485b32b9e00aa008c025000a4d5c22e8037269e117401293572cba00041068025006a144c0a181cf1c8a125c008801d014a01a201bcd91005f050c00092b3016500ae023817309ca0dda014c0350fea10f411a80471016273405483770ae21752011c03506f20086010801700261ad4055847f004601240128435086e04449ab86cd03e9008e2d580168043005c2d58013002e1ad40558571096212e424184b714a601cc26f84db0132017200bc01700333c0c0334017802e000400980352cba3c0c00c87f510162564aa1829d1d6900660588f030032001c00a80010112004c01a809b0e0e00949f680431d6a19e4b52823a803300bc0448001002e00d47818c1917d20d4c4e540178c8a045452940158a9e0062009c0130076005c00a86b5002600bc01a85ad0b56022c5298029012e34d42b88dcb0855005e00b80150d6a004c01780350b4216b42d5804d00ea01dc01b8a5300520eec20c81cf2e26517c10b807312fa018200bc065002500560098065002600ec06d8015002600ec0108017016e004c01d802f0285005e3db803b002e001435586ad006a12dc25c87c9015e009475a805f05f642b2010c035066d005e3dc87bb0fe2012200ac0130076023c00980050d561ab401d802f00421eec3db8015016e050a00ac013007612dc3e484b90f5602bc2db4013804600e400a80050d56005c03c87b70f76034c00986ab093216dc02f80cb00c63ed40b28054802f00540118427004600e400a80050d5601e43db87bb002e01c405c80138fba097c00940178056014c00b80ce805700e400a8021004600d46d1814500f21edc3dd80050d5602e43ee825f005501e601186ad0009008e011863f00cd008e358869d0d6a008c2bd80970a2500ae0008eae8047005401c843714ba1ac434e80230b2a25f2011c039002a0084069858080431ef403e4015800a01e400a85ab0091005600a80230c8e18fc144965d006a01e47bc803900560cbc00e8493004100ae01186470c7e00d403c8f79091e0082011c28900f200e43589655159e347401580230af6362c0d2402b80921fd46f84023851200e4b2a8acf1a3a00d403c8f79091e3c0c010c0550041005601a807900721ab428e80870f1e00cc3ca802b06620054011894105220092043c079111101f64b686452ace1884a2a4079810a019e01a8001134d00e601a800100721c0403340398072004e00080128073005c01a968702be00e40108f4b00a9008600380210a36320a00bc0170b4216ac00292b308ba49cc0a1405d804e00b653785f907ba02f2013c0350695005e00984c30159004e01a8eae801f00d411c929e800b00043f09493000a18fc04e80c11eed001602e86b501b601742d586b500ba009c213805d004e004c35a8087018a) (ReplayFast.packedGroup 1 0x2e002400b8013000a00040668066800300040058013006a00440018019009e15ec2b6857902f9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39247 : (runProg 6 (evenMask 217) (s39247,get4 s39247 0) p39247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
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
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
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
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h48 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s39247 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,Z7160,(R u1 Z4 1)⟩,⟨Z691,Z4340,Z691,Z691⟩,⟨Z1505,(R Z5318 u86 86),Z1505,Z1505⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),Z6452,(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩⟩,⟨⟨Z163,Z3572,(R Z7269 u82 82),Z163⟩,⟨Z917,Z4733,Z917,Z917⟩,⟨Z1797,Z5542,Z1797,Z1797⟩,⟨Z2681,Z6739,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z328 79),Z3774,Z7450,(R u79 Z328 79)⟩,⟨(R u88 Z1161 88),Z4912,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1937,Z5788,Z1937,Z1937⟩,⟨Z2965,(R Z6849 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z513 15),Z4070,(R Z7734 u104 104),(R u15 Z513 15)⟩,⟨Z1343,(R Z5044 u120 120),Z1343,Z1343⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6088 u110 110),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3119,Z7006,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,(R Z7190 u82 82),(R u65 Z27 65)⟩,⟨(R Z722 u110 110),Z4388,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1536,(R Z5344 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6536,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3637,Z7299,(R u1 Z206 1)⟩,⟨(R u20 Z973 20),Z4766,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1824,Z5565,Z1824,Z1824⟩,⟨(R u113 Z2738 113),(R Z6758 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3860,(R Z7584 u110 110),(R Z377 u24 24)⟩,⟨Z1264,(R (R Z4949 u86 86) u120 120),Z1264,Z1264⟩,⟨Z1996,(R Z5835 u120 120),Z1996,Z1996⟩,⟨(R u106 Z3005 106),Z6889,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z562,(R Z4128 u86 86),Z7786,Z562⟩,⟨(R Z1389 u95 95),(R Z5086 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6160,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3175,(R Z7043 u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R (R Z7223 u82 82) u110 110),(R u1 Z44 1)⟩,⟨(R u79 Z750 79),Z4452,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5385 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),Z6620,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z255,Z3683,Z7343,Z255⟩,⟨Z1031,Z4820,Z1031,Z1031⟩,⟨Z1860,(R Z5629 u120 120),Z1860,Z1860⟩,⟨(R u63 Z2820 63),Z6784,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3883,Z7640,(R u65 Z434 65)⟩,⟨Z1294,(R Z4976 u120 120),Z1294,Z1294⟩,⟨(R u48 Z2041 48),(R Z5938 u110 110),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u127 Z3051 127),(R Z6914 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4180 u120 120),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1423,Z5128,Z1423,Z1423⟩,⟨Z2312,Z6236,Z2312,Z2312⟩,⟨(R u63 Z3232 63),Z7071,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,(R (R Z7244 u82 82) u110 110),(R u65 Z115 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4572,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u106 Z1752 106),Z5441,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2632 113),Z6719,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z284,Z3737,(R Z7392 u110 110),Z284⟩,⟨Z1093,Z4877,Z1093,Z1093⟩,⟨Z1905,Z5753,Z1905,Z1905⟩,⟨(R u49 Z2920 49),(R Z6825 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z483 u42 42),Z4012,Z7675,(R Z483 u42 42)⟩,⟨Z1317,Z5015,Z1317,Z1317⟩,⟨(R Z2108 u42 42),Z6020,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3096 u44 44),Z6974,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4301 u86 86) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1478,Z5164,Z1478,Z1478⟩,⟨Z2356,Z6316,Z2356,Z2356⟩,⟨(R u127 Z3260 127),Z7115,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3335,(R Z7175 u82 82),(R u1 Z9 1)⟩,⟨Z695,Z4352,Z695,Z695⟩,⟨Z1509,(R Z5327 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2514 49),(R Z6468 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z180,Z3579,(R (R Z7275 u82 82) u104 104),Z180⟩,⟨(R u20 Z926 20),Z4743,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1801,(R Z5548 u120 120),Z1801,Z1801⟩,⟨(R (R Z2696 u84 84) u120 120),(R Z6744 u110 110),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3827,Z7465,(R u79 Z340 79)⟩,⟨(R Z1181 u95 95),(R Z4918 u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z1948 u54 54),Z5794,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2986 u42 42),(R Z6856 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z525 15),Z4084,(R Z7744 u110 110),(R u15 Z525 15)⟩,⟨Z1366,(R Z5054 u120 120),Z1366,Z1366⟩,⟨(R (R Z2210 u44 44) u47 47),Z6108,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u63 Z3128 63),(R (R Z7018 u104 104) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,(R Z7194 u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z729 15),Z4404,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1545,(R Z5350 u86 86),Z1545,Z1545⟩,⟨(R u113 Z2536 113),(R Z6556 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3644,Z7320,(R u1 Z213 1)⟩,⟨(R u20 Z980 20),(R Z4787 u86 86),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1831,Z5579,Z1831,Z1831⟩,⟨(R u113 Z2745 113),Z6764,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3864,Z7594,(R u88 Z385 88)⟩,⟨Z1280,Z4953,Z1280,Z1280⟩,⟨Z2016,Z5855,Z2016,Z2016⟩,⟨(R u106 Z3010 106),Z6898,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z576,Z4136,Z7807,Z576⟩,⟨Z1394,Z5100,Z1394,Z1394⟩,⟨(R u108 Z2277 108),(R Z6184 u82 82),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3196,(R (R Z7049 u82 82) u110 110),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R Z7228 u82 82),(R u65 Z65 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4464,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5395 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R Z6644 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z263,Z3697,Z7350,Z263⟩,⟨Z1044,(R Z4846 u120 120),Z1044,Z1044⟩,⟨Z1873,Z5664,Z1873,Z1873⟩,⟨(R u127 Z2849 127),Z6790,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3915,(R Z7645 u104 104),(R u65 Z446 65)⟩,⟨Z1298,Z4981,Z1298,Z1298⟩,⟨(R u48 Z2047 48),(R Z5964 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u127 Z3062 127),Z6921,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4254 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1430,Z5148,Z1430,Z1430⟩,⟨(R Z2319 u47 47),Z6252,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3238 63),Z7095,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,(R Z7249 u82 82),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4628,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z1758 106),(R Z5470 u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2636 113),Z6723,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3747,Z7424,(R Z294 u86 86)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4882,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1919,Z5759,Z1919,Z1919⟩,⟨(R u49 Z2930 49),Z6830,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z491,Z4032,Z7688,Z491⟩,⟨Z1324,Z5020,Z1324,Z1324⟩,⟨(R u106 Z2116 106),(R Z6036 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u108 Z3105 108),Z6979,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4306 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1482,Z5170,Z1482,Z1482⟩,⟨(R u48 Z2364 48),(R Z6336 u110 110),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7120,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3376,(R Z7179 u82 82),(R u65 Z19 65)⟩,⟨Z708,Z4364,Z708,Z708⟩,⟨Z1519,(R Z5332 u86 86),Z1519,Z1519⟩,⟨(R u49 Z2524 49),Z6492,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3594,(R Z7282 u82 82),(R Z190 u84 84)⟩,⟨Z961,(R Z4752 u86 86),Z961,Z961⟩,⟨Z1813,Z5553,Z1813,Z1813⟩,⟨Z2700,(R Z6749 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z346 79),Z3831,Z7487,(R u79 Z346 79)⟩,⟨Z1236,(R Z4938 u86 86),Z1236,Z1236⟩,⟨(R u118 Z1969 118),Z5809,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2992,(R Z6866 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z543 79),Z4098,(R (R Z7750 u104 104) u110 110),(R u79 Z543 79)⟩,⟨Z1375,(R Z5074 u86 86),Z1375,Z1375⟩,⟨(R Z2215 u47 47),Z6128,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3152 127),Z7026,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R Z7201 u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z738 15),Z4414,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5373 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6576 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3661,Z7332,(R u65 Z227 65)⟩,⟨(R u20 Z990 20),(R Z4793 u86 86),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u108 Z1846 108),Z5586,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),Z6773,(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩⟩,⟨⟨(R u88 Z396 88),Z3874,(R (R Z7614 u104 104) u110 110),(R u88 Z396 88)⟩,⟨Z1286,Z4964,Z1286,Z1286⟩,⟨(R Z2028 u104 104),Z5868,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3023 63),(R Z6905 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4144,(R Z7822 u104 104),(R Z588 u44 44)⟩,⟨(R u20 Z1402 20),Z5109,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u108 Z2288 108),(R Z6196 u82 82),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R Z3201 u54 54),Z7056,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3498,(R Z7232 u82 82),(R Z87 u82 82)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4496,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1712,(R (R Z5409 u86 86) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2598 49),Z6672,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z269,Z3704,Z7359,Z269⟩,⟨(R Z1070 u86 86),Z4863,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1887,Z5672,Z1887,Z1887⟩,⟨Z2876,Z6808,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z452 65),(R Z3986 u86 86),Z7657,(R u65 Z452 65)⟩,⟨Z1302,Z4989,Z1302,Z1302⟩,⟨Z2053,Z5984,Z2053,Z2053⟩,⟨Z3073,Z6936,Z3073,Z3073⟩⟩,⟨⟨(R u108 Z611 108),(R Z4266 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1444 u84 84),(R Z5154 u120 120),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2342 u110 110),(R Z6268 u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3249 127),Z7104,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R (R Z7258 u82 82) u104 104),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4644,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1773,Z5486,Z1773,Z1773⟩,⟨(R u20 Z2656 20),Z6728,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R Z299 u86 86),Z3760,Z7433,(R Z299 u86 86)⟩,⟨Z1142,(R Z4901 u120 120),Z1142,Z1142⟩,⟨Z1924,Z5766,Z1924,Z1924⟩,⟨(R u113 Z2946 113),Z6836,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4050,(R Z7698 u104 104),(R u106 Z500 106)⟩,⟨Z1333,(R Z5026 u120 120),Z1333,Z1333⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6056,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3110,(R Z6988 u110 110),Z3110,Z3110⟩⟩,⟨⟨Z669,Z4316,Z669,Z669⟩,⟨Z1492,Z5182,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6408,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),Z7127,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R (R Z7184 u82 82) u110 110),(R u65 Z23 65)⟩,⟨Z718,Z4374,Z718,Z718⟩,⟨(R u96 Z1529 96),(R Z5338 u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2528 113),(R Z6508 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z194,Z3613,Z7294,Z194⟩,⟨(R Z966 u84 84),Z4760,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1818,Z5558,Z1818,Z1818⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6754 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z360,Z3848,Z7575,Z360⟩,⟨Z1248,(R Z4943 u86 86),Z1248,Z1248⟩,⟨Z1980,Z5823,Z1980,Z1980⟩,⟨(R u106 Z3001 106),(R Z6878 u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4114,(R Z7763 u110 110),(R u79 Z551 79)⟩,⟨Z1382,(R Z5080 u86 86),Z1382,Z1382⟩,⟨(R u108 Z2224 108),(R Z6144 u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3163 127),(R Z7038 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R Z7218 u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z744 79),Z4422,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5380 u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2549 49),Z6600,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3668,(R Z7336 u104 104),(R u65 Z238 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4798 u86 86),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R u108 Z1853 108),Z5611,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u120 120),Z6780,(R (R u118 (R Z2805 u86 86) 118) u120 120),(R (R u118 (R Z2805 u86 86) 118) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R Z7629 u110 110),(R u1 Z415 1)⟩,⟨Z1290,Z4969,Z1290,Z1290⟩,⟨Z2036,Z5890,Z2036,Z2036⟩,⟨(R u63 Z3037 63),(R Z6909 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z593,Z4168,(R Z7837 u110 110),Z593⟩,⟨(R u20 Z1409 20),Z5114,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2301,(R Z6212 u82 82),Z2301,Z2301⟩,⟨(R u118 Z3214 118),Z7065,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3515,(R Z7238 u82 82),(R u1 Z100 1)⟩,⟨(R u79 Z785 79),Z4556,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1736 u42 42),(R Z5417 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2621 113),Z6713,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z273,Z3722,Z7374,Z273⟩,⟨Z1075,Z4868,Z1075,Z1075⟩,⟨Z1896,Z5685,Z1896,Z1896⟩,⟨(R (R Z2883 u24 24) u54 54),Z6818,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z470,Z3996,(R Z7667 u104 104),Z470⟩,⟨Z1306,Z5000,Z1306,Z1306⟩,⟨Z2099,Z6000,Z2099,Z2099⟩,⟨Z3086,Z6943,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),(R Z4282 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1465,Z5159,Z1465,Z1465⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,⟨(R u127 Z3254 127),Z7109,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3557,(R Z7264 u82 82),(R u20 Z158 20)⟩,⟨(R u20 Z877 20),Z4704,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1786,Z5519,Z1786,Z1786⟩,⟨(R u20 Z2665 20),Z6733,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u15 Z315 15),Z3764,(R Z7440 u110 110),(R u15 Z315 15)⟩,⟨(R Z1154 u24 24),Z4906,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1929,Z5781,Z1929,Z1929⟩,⟨(R u113 Z2955 113),(R Z6844 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4062,(R Z7717 u104 104),(R u106 Z504 106)⟩,⟨(R Z1338 u82 82),(R Z5033 u120 120),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6072,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3114 108),Z6993,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z684,Z4324,Z684,Z684⟩,⟨(R Z1496 u95 95),(R Z5191 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),Z6428,(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨Z3318,Z7151,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R Z7167 u110 110),(R u1 Z5 1)⟩,⟨Z692,Z4346,Z692,Z692⟩,⟨Z1506,(R Z5319 u86 86),Z1506,Z1506⟩,⟨(R u49 Z2509 49),Z6456,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z172,Z3575,(R Z7271 u82 82),Z172⟩,⟨(R u20 Z922 20),(R Z4735 u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1798,Z5543,Z1798,Z1798⟩,⟨Z2687,Z6740,Z2687,Z2687⟩⟩,⟨⟨(R u79 Z331 79),Z3794,Z7452,(R u79 Z331 79)⟩,⟨(R u88 Z1162 88),Z4913,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1939,Z5790,Z1939,Z1939⟩,⟨Z2966,(R Z6852 u110 110),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z517 15),Z4072,Z7738,(R u15 Z517 15)⟩,⟨Z1355,Z5046,Z1355,Z1355⟩,⟨Z2189,Z6092,Z2189,Z2189⟩,⟨Z3124,(R Z7009 u104 104),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3418,(R Z7191 u82 82),(R u65 Z28 65)⟩,⟨(R Z723 u110 110),Z4390,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u96 Z1538 96),(R Z5346 u86 86),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2533 113),Z6540,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3639,Z7301,(R u1 Z207 1)⟩,⟨(R u20 Z974 20),Z4767,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1825,Z5572,Z1825,Z1825⟩,⟨(R u113 Z2739 113),(R (R Z6760 u82 82) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3861,Z7585,(R Z378 u24 24)⟩,⟨Z1265,(R Z4950 u86 86),Z1265,Z1265⟩,⟨(R Z2001 u47 47),(R Z5836 u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u106 Z3007 106),Z6890,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z565,Z4130,Z7795,Z565⟩,⟨(R Z1390 u95 95),(R Z5087 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6168,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3177,(R Z7044 u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R Z7224 u82 82),(R u1 Z45 1)⟩,⟨(R u79 Z751 79),(R Z4458 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5387 u86 86) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6628,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z256,Z3684,(R Z7346 u104 104),Z256⟩,⟨Z1032,(R Z4823 u120 120),Z1032,Z1032⟩,⟨(R u108 Z1864 108),(R Z5650 u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u63 Z2826 63),Z6785,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,Z7642,(R u65 Z437 65)⟩,⟨Z1295,Z4977,Z1295,Z1295⟩,⟨Z2043,Z5942,Z2043,Z2043⟩,⟨(R u127 Z3056 127),(R Z6916 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z603,Z4182,Z603,Z603⟩,⟨Z1424,Z5129,Z1424,Z1424⟩,⟨Z2313,Z6244,Z2313,Z2313⟩,⟨(R u63 Z3233 63),Z7074,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3527,(R Z7245 u82 82),(R u65 Z116 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4578 u120 120),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u106 Z1753 106),Z5444,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2633 113),Z6720,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z286,Z3739,Z7396,Z286⟩,⟨(R Z1097 u24 24),Z4878,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z1906,Z5755,Z1906,Z1906⟩,⟨(R u49 Z2921 49),Z6826,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z484 u42 42),Z4018,(R Z7682 u110 110),(R Z484 u42 42)⟩,⟨Z1318,Z5016,Z1318,Z1318⟩,⟨(R u106 Z2110 106),Z6025,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3097 u44 44),(R Z6975 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4302 u86 86) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1479,Z5166,Z1479,Z1479⟩,⟨Z2358,Z6320,Z2358,Z2358⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7117,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R Z7176 u82 82),(R u1 Z12 1)⟩,⟨Z702,(R Z4358 u120 120),Z702,Z702⟩,⟨Z1510,(R Z5328 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6472,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z185,Z3589,(R (R Z7277 u82 82) u104 104),Z185⟩,⟨(R u20 Z927 20),(R Z4748 u120 120),(R u20 Z927 20),(R u20 Z927 20)⟩,⟨Z1808,Z5549,Z1808,Z1808⟩,⟨(R Z2697 u84 84),Z6745,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u79 Z341 79),Z3828,(R (R Z7470 u104 104) u110 110),(R u79 Z341 79)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4919,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u118 Z1956 118),Z5802,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2989 u42 42),Z6862,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z530 15),Z4086,Z7745,(R u15 Z530 15)⟩,⟨Z1369,(R Z5055 u120 120),Z1369,Z1369⟩,⟨(R (R Z2211 u44 44) u47 47),Z6112,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u63 Z3138 63),(R Z7019 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R (R Z7195 u82 82) u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z731 15),(R Z4410 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1551 u86 86),(R Z5353 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2537 113),Z6560,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3647,Z7321,(R u65 Z221 65)⟩,⟨(R u20 Z984 20),(R Z4789 u86 86),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1834,Z5580,Z1834,Z1834⟩,⟨(R u118 Z2787 118),Z6767,(R u118 Z2787 118),(R u118 Z2787 118)⟩⟩,⟨⟨Z390,Z3866,Z7596,Z390⟩,⟨Z1282,Z4954,Z1282,Z1282⟩,⟨(R Z2024 u104 104),Z5856,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3011 106),Z6900,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z579,Z4138,Z7816,Z579⟩,⟨(R u20 Z1396 20),Z5103,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6185 u82 82),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R Z3198 u54 54),(R Z7050 u82 82),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R Z7229 u82 82),(R u65 Z66 65)⟩,⟨Z758,Z4468,Z758,Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5396 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6652 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z264,Z3699,Z7352,Z264⟩,⟨Z1046,Z4859,Z1046,Z1046⟩,⟨Z1879,Z5667,Z1879,Z1879⟩,⟨(R u127 Z2850 127),Z6792,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3954,(R Z7648 u110 110),(R u65 Z447 65)⟩,⟨Z1299,Z4982,Z1299,Z1299⟩,⟨(R u48 Z2048 48),Z5968,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 Z3063 127),Z6922,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4258 u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u96 Z1432 96),Z5149,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2338,Z6256,Z2338,Z2338⟩,⟨(R u63 Z3241 63),Z7096,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3534,(R (R Z7250 u82 82) u104 104),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4632,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1761,Z5476,Z1761,Z1761⟩,⟨Z2645,(R Z6724 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R Z296 u86 86),Z3756,Z7426,(R Z296 u86 86)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z4891 u120 120),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1920,Z5762,Z1920,Z1920⟩,⟨(R u49 Z2932 49),(R Z6832 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4038 u120 120),(R Z7690 u104 104),(R u106 Z492 106)⟩,⟨Z1326,Z5021,Z1326,Z1326⟩,⟨Z2135,Z6040,Z2135,Z2135⟩,⟨Z3106,Z6981,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z658 79),(R Z4308 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1483,Z5178,Z1483,Z1483⟩,⟨Z2368,Z6340,Z2368,Z2368⟩,⟨(R u63 Z3269 63),(R Z7121 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R Z7180 u82 82),(R u65 Z20 65)⟩,⟨Z709,Z4366,Z709,Z709⟩,⟨Z1520,(R Z5334 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2525 113),Z6496,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3595,(R (R Z7287 u82 82) u110 110),(R Z191 u84 84)⟩,⟨Z962,Z4754,Z962,Z962⟩,⟨Z1814,Z5554,Z1814,Z1814⟩,⟨(R u49 Z2712 49),(R Z6751 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z353,Z3832,Z7567,Z353⟩,⟨Z1241,(R Z4939 u86 86),Z1241,Z1241⟩,⟨(R (R Z1972 u104 104) u110 110),Z5810,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u106 Z2994 106),(R Z6868 u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z544 79),Z4100,(R Z7751 u104 104),(R u79 Z544 79)⟩,⟨Z1376,(R Z5075 u86 86),Z1376,Z1376⟩,⟨(R u108 Z2217 108),Z6132,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3153 127),(R Z7031 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R Z7215 u82 82),(R u1 Z37 1)⟩,⟨(R (R u15 Z741 15) u47 47),Z4415,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5374 u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2543 49),Z6580,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3663,Z7333,(R u65 Z232 65)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z4794 u86 86),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1847,Z5588,Z1847,Z1847⟩,⟨(R (R u118 (R Z2802 u86 86) 118) u120 120),(R Z6775 u110 110),(R (R u118 (R Z2802 u86 86) 118) u120 120),(R (R u118 (R Z2802 u86 86) 118) u120 120)⟩⟩,⟨⟨(R Z401 u104 104),Z3875,(R Z7615 u104 104),(R Z401 u104 104)⟩,⟨Z1287,Z4965,Z1287,Z1287⟩,⟨Z2029,(R Z5872 u120 120),Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R Z6906 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4152,(R (R Z7827 u104 104) u110 110),(R Z589 u44 44)⟩,⟨(R u20 Z1403 20),Z5110,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z6200 u82 82),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R Z3203 u54 54),Z7057,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨Z88,Z3508,(R (R Z7234 u82 82) u110 110),Z88⟩,⟨(R u15 Z763 15),(R Z4502 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1733 u42 42),(R Z5411 u86 86),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2606 49),(R Z6692 u110 110),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z270,Z3706,Z7361,Z270⟩,⟨(R Z1071 u86 86),(R Z4865 u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1892,Z5674,Z1892,Z1892⟩,⟨(R Z2880 u54 54),(R Z6811 u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z455,(R Z3988 u86 86),(R Z7660 u104 104),Z455⟩,⟨Z1303,Z4990,Z1303,Z1303⟩,⟨Z2083,Z5988,Z2083,Z2083⟩,⟨Z3075,Z6938,Z3075,Z3075⟩⟩,⟨⟨Z612,(R Z4274 u86 86),Z612,Z612⟩,⟨Z1447,Z5155,Z1447,Z1447⟩,⟨(R Z2343 u110 110),Z6272,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3250 127),Z7106,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z139,Z3542,(R Z7259 u82 82),Z139⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4684 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1782,(R Z5506 u120 120),Z1782,Z1782⟩,⟨(R u20 Z2657 20),Z6730,(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨Z300,Z3761,Z7434,Z300⟩,⟨Z1145,(R Z4902 u120 120),Z1145,Z1145⟩,⟨Z1925,Z5767,Z1925,Z1925⟩,⟨(R u113 Z2947 113),Z6838,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4052,Z7702,(R u106 Z501 106)⟩,⟨(R Z1335 u82 82),Z5027,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u106 Z2170 106),Z6060,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u108 Z3111 108),Z6989,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z671,Z4318,Z671,Z671⟩,⟨Z1493,(R Z5184 u120 120),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6412,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7134,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R Z7185 u82 82),(R u65 Z24 65)⟩,⟨(R Z719 u110 110),Z4376,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u96 Z1530 96),(R Z5339 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2529 113),Z6512,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,Z7295,(R u1 Z195 1)⟩,⟨(R Z967 u84 84),Z4762,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1819,Z5560,Z1819,Z1819⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6755 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z366,Z3849,Z7577,Z366⟩,⟨Z1259,(R Z4944 u86 86),Z1259,Z1259⟩,⟨Z1984,(R Z5825 u120 120),Z1984,Z1984⟩,⟨Z3002,(R Z6880 u110 110),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),Z4116,Z7767,(R u79 Z555 79)⟩,⟨Z1383,(R Z5082 u86 86),Z1383,Z1383⟩,⟨(R u108 Z2225 108),Z6148,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3164 127),(R Z7040 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R Z7219 u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z746 79),Z4432,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5381 u86 86),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2550 49),(R Z6604 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3672,(R Z7339 u110 110),(R u65 Z239 65)⟩,⟨Z1023,Z4816,Z1023,Z1023⟩,⟨Z1854,(R Z5614 u120 120),Z1854,Z1854⟩,⟨Z2806,Z6781,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z421 1),Z3880,Z7631,(R u1 Z421 1)⟩,⟨Z1291,Z4970,Z1291,Z1291⟩,⟨(R u48 Z2038 48),Z5914,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z3045 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z594,Z4169,Z7841,Z594⟩,⟨Z1410,Z5117,Z1410,Z1410⟩,⟨Z2302,(R (R Z6220 u82 82) u110 110),Z2302,Z2302⟩,⟨(R u118 Z3218 118),Z7067,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,(R Z7239 u82 82),(R u1 Z101 1)⟩,⟨(R u79 Z786 79),Z4558,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1737 u42 42),Z5421,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2622 113),(R Z6714 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z275,Z3724,(R Z7377 u104 104),Z275⟩,⟨Z1081,Z4870,Z1081,Z1081⟩,⟨Z1899,Z5701,Z1899,Z1899⟩,⟨(R Z2884 u24 24),Z6819,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z471,Z4000,(R (R Z7669 u104 104) u110 110),Z471⟩,⟨Z1307,Z5001,Z1307,Z1307⟩,⟨(R Z2104 u42 42),(R Z6004 u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3093,Z6970,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z630 15),(R Z4290 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1468,Z5160,Z1468,Z1468⟩,⟨(R u48 Z2350 48),Z6304,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3255 127),Z7110,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z159,Z3559,(R (R Z7265 u82 82) u104 104),Z159⟩,⟨(R u20 Z878 20),Z4708,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1788,Z5522,Z1788,Z1788⟩,⟨(R u20 Z2666 20),Z6735,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u15 Z317 15),Z3765,Z7441,(R u15 Z317 15)⟩,⟨(R u88 Z1156 88),Z4907,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1931,Z5782,Z1931,Z1931⟩,⟨(R u113 Z2956 113),Z6845,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4064,(R Z7727 u110 110),(R u106 Z505 106)⟩,⟨(R Z1339 u82 82),Z5034,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6076 u104 104),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3115,(R Z6994 u104 104),Z3115,Z3115⟩⟩,⟨⟨Z688,Z4332,Z688,Z688⟩,⟨(R Z1497 u95 95),Z5192,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R Z6436 u110 110),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨Z3320,(R (R Z7154 u104 104) u110 110),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,Z7171,(R u1 Z6 1)⟩,⟨Z693,Z4348,Z693,Z693⟩,⟨Z1507,(R (R Z5324 u86 86) u120 120),Z1507,Z1507⟩,⟨(R u49 Z2510 49),Z6460,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z174,Z3577,(R (R Z7272 u82 82) u104 104),Z174⟩,⟨(R u20 Z924 20),Z4737,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1799,Z5545,Z1799,Z1799⟩,⟨(R Z2694 u120 120),(R Z6741 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u79 Z334 79),Z3823,Z7458,(R u79 Z334 79)⟩,⟨Z1171,Z4915,Z1171,Z1171⟩,⟨Z1942,Z5791,Z1942,Z1942⟩,⟨Z2976,Z6853,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z518 15),Z4074,Z7740,(R u15 Z518 15)⟩,⟨Z1356,Z5049,Z1356,Z1356⟩,⟨Z2203,Z6100,Z2203,Z2203⟩,⟨(R u63 Z3125 63),(R Z7012 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,(R Z7192 u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z727 15),Z4392,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 Z1539 96),(R Z5347 u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2534 113),(R Z6544 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3641,(R Z7303 u110 110),(R u1 Z211 1)⟩,⟨(R u20 Z978 20),(R Z4785 u86 86),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1828,(R Z5574 u120 120),Z1828,Z1828⟩,⟨(R u113 Z2743 113),(R Z6761 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3862,Z7587,(R Z379 u24 24)⟩,⟨Z1268,(R Z4951 u86 86),Z1268,Z1268⟩,⟨(R Z2002 u47 47),Z5837,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u106 Z3008 106),Z6891,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z567,Z4132,(R (R Z7799 u104 104) u110 110),Z567⟩,⟨(R Z1392 u95 95),Z5092,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6172 u82 82),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3183,(R (R Z7046 u82 82) u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R Z7226 u82 82),(R u65 Z62 65)⟩,⟨(R u79 Z753 79),(R Z4460 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5388 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6632 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z261,Z3686,Z7347,Z261⟩,⟨Z1037,Z4824,Z1037,Z1037⟩,⟨(R Z1867 u104 104),Z5652,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6786 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,Z7643,(R u65 Z440 65)⟩,⟨Z1296,Z4978,Z1296,Z1296⟩,⟨(R u48 Z2044 48),Z5956,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z3057 127),Z6917,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4184,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u96 Z1426 96),Z5136,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2315,Z6245,Z2315,Z2315⟩,⟨(R u63 Z3234 63),Z7079,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,(R Z7247 u82 82),(R u65 Z117 65)⟩,⟨Z811,(R Z4580 u120 120),Z811,Z811⟩,⟨(R u106 Z1755 106),Z5452,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2634 113),Z6721,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z288,Z3741,Z7422,Z288⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z4880 u120 120),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1913,Z5756,Z1913,Z1913⟩,⟨(R u49 Z2926 49),Z6828,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z485 u42 42),Z4020,(R Z7684 u110 110),(R Z485 u42 42)⟩,⟨Z1320,(R Z5018 u120 120),Z1320,Z1320⟩,⟨(R u106 Z2113 106),Z6028,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u108 Z3100 108),Z6976,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4303 u86 86) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1480,Z5167,Z1480,Z1480⟩,⟨(R u48 Z2362 48),(R Z6324 u104 104),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3265 63),Z7118,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R Z7177 u82 82),(R u1 Z15 1)⟩,⟨Z703,(R Z4360 u120 120),Z703,Z703⟩,⟨Z1517,(R Z5330 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2518 49),(R Z6480 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3591,(R (R Z7279 u82 82) u110 110),(R Z188 u84 84)⟩,⟨Z943,Z4749,Z943,Z943⟩,⟨Z1809,Z5550,Z1809,Z1809⟩,⟨(R (R Z2698 u84 84) u120 120),Z6747,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,(R Z7471 u104 104),(R u79 Z343 79)⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),Z4920,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨Z1957,Z5806,Z1957,Z1957⟩,⟨(R Z2990 u42 42),(R Z6863 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),Z4088,Z7747,(R u15 Z531 15)⟩,⟨Z1370,Z5056,Z1370,Z1370⟩,⟨(R (R Z2212 u44 44) u47 47),Z6120,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3140 63),(R Z7021 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3436,(R (R Z7198 u82 82) u110 110),(R u65 Z34 65)⟩,⟨(R u15 Z732 15),(R Z4412 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5354 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6568,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3649,Z7322,(R u65 Z225 65)⟩,⟨(R u20 Z985 20),(R Z4790 u86 86),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1837,(R Z5584 u120 120),Z1837,Z1837⟩,⟨(R u118 Z2796 118),Z6768,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R u88 Z391 88),Z3868,Z7604,(R u88 Z391 88)⟩,⟨Z1283,Z4957,Z1283,Z1283⟩,⟨(R Z2025 u104 104),(R Z5861 u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3013,(R Z6901 u82 82),Z3013,Z3013⟩⟩,⟨⟨Z586,Z4140,(R (R Z7819 u104 104) u110 110),Z586⟩,⟨Z1397,Z5105,Z1397,Z1397⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6188 u82 82),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R Z3199 u54 54),(R Z7052 u82 82),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R Z7230 u82 82),(R u65 Z68 65)⟩,⟨(R u15 Z759 15),Z4476,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5405 u86 86) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6660 u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z267,Z3701,Z7354,Z267⟩,⟨Z1048,Z4860,Z1048,Z1048⟩,⟨Z1881,(R Z5669 u120 120),Z1881,Z1881⟩,⟨(R u127 Z2852 127),Z6806,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3976,Z7649,(R u65 Z449 65)⟩,⟨Z1300,Z4983,Z1300,Z1300⟩,⟨Z2049,Z5972,Z2049,Z2049⟩,⟨Z3068,(R Z6925 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z609 108),(R Z4260 u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u96 Z1433 96),Z5151,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2339,Z6260,Z2339,Z2339⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7098,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R Z7254 u82 82),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4638 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,(R Z5478 u120 120),Z1765,Z1765⟩,⟨Z2647,Z6725,Z2647,Z2647⟩⟩,⟨⟨(R Z297 u86 86),Z3758,(R Z7427 u104 104),(R Z297 u86 86)⟩,⟨Z1129,Z4893,Z1129,Z1129⟩,⟨Z1922,Z5763,Z1922,Z1922⟩,⟨(R u113 Z2940 113),Z6833,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4040 u120 120),Z7694,(R u106 Z495 106)⟩,⟨Z1327,Z5023,Z1327,Z1327⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6044,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3107 108),Z6982,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4310 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1490,(R Z5180 u120 120),Z1490,Z1490⟩,⟨(R Z2373 u42 42),Z6348,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7124 u110 110),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R (R Z7181 u82 82) u104 104),(R u65 Z21 65)⟩,⟨Z711,Z4370,Z711,Z711⟩,⟨(R Z1522 u32 32),(R Z5335 u86 86),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2526 113),Z6500,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3596,(R (R Z7289 u82 82) u110 110),(R Z192 u84 84)⟩,⟨(R Z964 u84 84),Z4758,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1815,(R Z5556 u120 120),Z1815,Z1815⟩,⟨(R u49 Z2717 49),(R Z6752 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z354,Z3842,Z7570,Z354⟩,⟨Z1242,(R Z4940 u86 86),Z1242,Z1242⟩,⟨Z1977,(R Z5814 u120 120),Z1977,Z1977⟩,⟨(R u106 Z2997 106),(R Z6870 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z545 79),Z4104,(R Z7753 u104 104),(R u79 Z545 79)⟩,⟨Z1377,(R Z5078 u86 86),Z1377,Z1377⟩,⟨(R u108 Z2218 108),Z6136,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3154 127),(R Z7033 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R Z7216 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z742 79),Z4416,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5377 u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2544 49),(R Z6588 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3665,Z7334,(R u65 Z233 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R Z4796 u86 86) u120 120),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1848,Z5596,Z1848,Z1848⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u120 120),Z6776,(R (R u118 (R Z2803 u86 86) 118) u120 120),(R (R u118 (R Z2803 u86 86) 118) u120 120)⟩⟩,⟨⟨Z406,Z3876,(R Z7617 u104 104),Z406⟩,⟨Z1288,Z4966,Z1288,Z1288⟩,⟨(R u48 Z2032 48),Z5882,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u63 Z3025 63),(R Z6907 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4156,(R (R Z7829 u104 104) u110 110),(R Z590 u44 44)⟩,⟨Z1404,(R Z5112 u120 120),Z1404,Z1404⟩,⟨Z2295,(R Z6204 u82 82),Z2295,Z2295⟩,⟨(R u118 Z3208 118),Z7058,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,(R Z7235 u82 82),(R u1 Z91 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4506,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1734 u42 42),(R (R Z5415 u86 86) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2608 49),(R Z6700 u110 110),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z271,Z3716,Z7367,Z271⟩,⟨(R Z1072 u86 86),Z4866,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1893,Z5675,Z1893,Z1893⟩,⟨(R (R Z2881 u24 24) u54 54),Z6815,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z459,Z3990,(R Z7663 u110 110),Z459⟩,⟨Z1304,Z4993,Z1304,Z1304⟩,⟨Z2095,Z5992,Z2095,Z2095⟩,⟨Z3080,(R Z6939 u104 104),Z3080,Z3080⟩⟩,⟨⟨Z618,(R Z4276 u86 86),Z618,Z618⟩,⟨Z1452,Z5156,Z1452,Z1452⟩,⟨(R Z2344 u110 110),(R Z6280 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3251 127),Z7107,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z141,Z3543,(R (R Z7261 u82 82) u110 110),Z141⟩,⟨(R u20 Z875 20),Z4688,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1783,Z5508,Z1783,Z1783⟩,⟨(R u20 Z2662 20),(R Z6731 u82 82),(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u15 Z308 15),Z3762,Z7436,(R u15 Z308 15)⟩,⟨(R Z1151 u24 24),Z4903,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1926,(R Z5776 u120 120),Z1926,Z1926⟩,⟨(R u113 Z2952 113),Z6839,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z502,(R Z4058 u86 86),(R (R Z7714 u104 104) u110 110),Z502⟩,⟨(R Z1336 u82 82),Z5028,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u106 Z2171 106),Z6064,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3112,Z6991,Z3112,Z3112⟩⟩,⟨⟨Z676,Z4320,Z676,Z676⟩,⟨(R Z1494 u95 95),Z5185,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u48 Z2468 48),Z6416,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7136,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R Z7187 u82 82),(R u65 Z25 65)⟩,⟨(R Z720 u110 110),Z4383,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1532,(R Z5342 u86 86),Z1532,Z1532⟩,⟨(R u113 Z2530 113),(R Z6520 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3632,Z7296,(R u1 Z200 1)⟩,⟨Z969,Z4763,Z969,Z969⟩,⟨Z1821,(R Z5563 u120 120),Z1821,Z1821⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6756 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z374 u24 24),Z3854,Z7578,(R Z374 u24 24)⟩,⟨Z1260,(R Z4946 u86 86),Z1260,Z1260⟩,⟨Z1989,Z5830,Z1989,Z1989⟩,⟨(R u106 Z3003 106),Z6882,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4120,(R Z7779 u104 104),(R u79 Z556 79)⟩,⟨Z1387,(R Z5083 u86 86),Z1387,Z1387⟩,⟨Z2235,(R Z6153 u110 110),Z2235,Z2235⟩,⟨(R u127 Z3165 127),(R Z7041 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R (R Z7220 u82 82) u104 104),(R u1 Z42 1)⟩,⟨(R u79 Z747 79),Z4440,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5382 u86 86),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2551 49),Z6608,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z244,Z3680,Z7340,Z244⟩,⟨Z1025,Z4817,Z1025,Z1025⟩,⟨(R u108 Z1858 108),Z5617,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u63 Z2814 63),Z6782,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3881,(R Z7636 u104 104),(R u1 Z424 1)⟩,⟨Z1292,Z4971,Z1292,Z1292⟩,⟨(R u48 Z2039 48),Z5922,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3049 127),(R Z6911 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4172,(R Z7850 u110 110),(R u108 Z595 108)⟩,⟨(R u20 Z1414 20),Z5118,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2303,(R Z6224 u82 82),Z2303,Z2303⟩,⟨(R u118 Z3221 118),Z7069,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3521,(R Z7240 u82 82),(R u1 Z103 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4560,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u106 Z1749 106),Z5423,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2623 113),Z6715,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z277,Z3733,(R (R Z7379 u104 104) u110 110),Z277⟩,⟨Z1082,(R Z4873 u120 120),Z1082,Z1082⟩,⟨Z1900,(R Z5705 u120 120),Z1900,Z1900⟩,⟨(R (R Z2885 u24 24) u54 54),Z6820,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R Z481 u42 42),Z4002,(R Z7670 u104 104),(R Z481 u42 42)⟩,⟨Z1308,Z5012,Z1308,Z1308⟩,⟨(R Z2105 u42 42),Z6008,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3094 u44 44),Z6971,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4292 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,(R Z5162 u120 120),Z1470,Z1470⟩,⟨(R u48 Z2351 48),Z6308,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3257 127),(R Z7111 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3560,(R Z7266 u82 82),(R u20 Z160 20)⟩,⟨(R u20 Z879 20),(R Z4724 u120 120),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1789,(R Z5529 u120 120),Z1789,Z1789⟩,⟨(R u20 Z2667 20),Z6736,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u15 Z318 15),Z3771,Z7445,(R u15 Z318 15)⟩,⟨(R u88 Z1158 88),Z4909,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1933,(R Z5786 u120 120),Z1933,Z1933⟩,⟨(R u113 Z2958 113),Z6847,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z506,Z4066,(R Z7729 u110 110),Z506⟩,⟨(R Z1340 u82 82),Z5035,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6080,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3116 108),(R Z6997 u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z689,Z4336,Z689,Z689⟩,⟨(R Z1499 u95 95),(R Z5313 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6440,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3321,(R Z7155 u104 104),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3327,(R Z7173 u82 82),(R u1 Z8 1)⟩,⟨Z694,Z4350,Z694,Z694⟩,⟨Z1508,(R Z5325 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2511 49),Z6464,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z178,Z3578,(R (R (R Z7274 u82 82) u104 104) u110 110),Z178⟩,⟨(R u20 Z925 20),Z4742,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1800,Z5546,Z1800,Z1800⟩,⟨(R (R Z2695 u84 84) u120 120),Z6742,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨(R u79 Z335 79),Z3826,(R Z7461 u104 104),(R u79 Z335 79)⟩,⟨Z1174,Z4916,Z1174,Z1174⟩,⟨Z1946,(R Z5793 u120 120),Z1946,Z1946⟩,⟨Z2978,Z6855,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z519 15),Z4076,(R Z7741 u104 104),(R u15 Z519 15)⟩,⟨Z1364,Z5050,Z1364,Z1364⟩,⟨Z2204,(R Z6104 u82 82),Z2204,Z2204⟩,⟨(R u63 Z3127 63),Z7013,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,(R Z7193 u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z728 15),Z4400,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1542 96),(R (R Z5349 u86 86) u120 120),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2535 113),Z6548,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3642,Z7304,(R u1 Z212 1)⟩,⟨(R u20 Z979 20),(R Z4786 u86 86),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1830,Z5575,Z1830,Z1830⟩,⟨(R u113 Z2744 113),(R Z6763 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3863,(R Z7590 u104 104),(R u88 Z382 88)⟩,⟨Z1277,Z4952,Z1277,Z1277⟩,⟨Z2015,(R Z5854 u120 120),Z2015,Z2015⟩,⟨Z3009,(R Z6894 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z573,Z4134,(R Z7800 u104 104),Z573⟩,⟨(R Z1393 u95 95),Z5093,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u108 Z2276 108),(R Z6176 u82 82),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3189,(R Z7047 u82 82),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R Z7227 u82 82),(R u65 Z63 65)⟩,⟨(R u79 Z755 79),Z4462,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5394 u86 86) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z6640 u104 104) u110 110),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z262,Z3690,(R Z7349 u110 110),Z262⟩,⟨Z1038,Z4825,Z1038,Z1038⟩,⟨Z1871,Z5663,Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z6789 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3911 u86 86),Z7644,(R u65 Z441 65)⟩,⟨Z1297,Z4979,Z1297,Z1297⟩,⟨(R u48 Z2045 48),Z5960,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 Z3061 127),Z6920,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z605,Z4188,Z605,Z605⟩,⟨(R u96 Z1427 96),Z5137,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2318 u47 47),Z6248,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3237 63),Z7081,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3531,(R Z7248 u82 82),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4584,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z1756 106),Z5464,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2635 113),Z6722,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z291,Z3746,Z7423,Z291⟩,⟨(R (R Z1099 u24 24) u54 54),Z4881,(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z1918,(R Z5758 u120 120),Z1918,Z1918⟩,⟨(R u49 Z2929 49),Z6829,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4028,Z7686,(R u106 Z489 106)⟩,⟨Z1321,Z5019,Z1321,Z1321⟩,⟨(R u106 Z2115 106),Z6032,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3101,(R Z6978 u110 110),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4304 u86 86) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1481,(R Z5169 u120 120),Z1481,Z1481⟩,⟨(R u48 Z2363 48),Z6328,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3266 63),Z7119,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R Z7178 u82 82),(R u1 Z18 1)⟩,⟨Z705,Z4362,Z705,Z705⟩,⟨Z1518,(R Z5331 u86 86),Z1518,Z1518⟩,⟨(R u49 Z2520 49),Z6484,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨Z189,Z3593,(R Z7280 u82 82),Z189⟩,⟨Z960,Z4750,Z960,Z960⟩,⟨Z1812,Z5551,Z1812,Z1812⟩,⟨(R (R Z2699 u84 84) u120 120),(R Z6748 u82 82),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,Z7476,(R u79 Z344 79)⟩,⟨Z1235,(R Z4937 u86 86),Z1235,Z1235⟩,⟨(R u118 Z1960 118),(R Z5808 u120 120),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2991 u42 42),(R (R Z6865 u104 104) u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z539 79),Z4092,(R Z7748 u104 104),(R u79 Z539 79)⟩,⟨Z1371,(R Z5073 u86 86),Z1371,Z1371⟩,⟨(R (R Z2214 u44 44) u47 47),Z6124,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3151 127),Z7024,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z35,Z3437,(R Z7199 u82 82),Z35⟩,⟨(R u15 Z735 15),Z4413,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5360 u86 86) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),Z6572,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,Z7331,(R u65 Z226 65)⟩,⟨(R u20 Z986 20),(R Z4791 u86 86),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1843 u44 44),(R Z5585 u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R u118 Z2800 118) u120 120),(R Z6772 u104 104),(R (R u118 Z2800 118) u120 120),(R (R u118 Z2800 118) u120 120)⟩⟩,⟨⟨(R u88 Z393 88),Z3873,Z7611,(R u88 Z393 88)⟩,⟨Z1285,(R Z4963 u120 120),Z1285,Z1285⟩,⟨(R Z2027 u104 104),(R Z5867 u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3018,(R Z6902 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z587 u44 44),Z4142,(R Z7820 u104 104),(R Z587 u44 44)⟩,⟨Z1398,Z5106,Z1398,Z1398⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6192 u82 82),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3200,Z7055,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R (R Z7231 u82 82) u104 104),(R u65 Z70 65)⟩,⟨(R u15 Z760 15),Z4484,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5406 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6664,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z268,Z3703,(R Z7355 u104 104),Z268⟩,⟨Z1065,Z4862,Z1065,Z1065⟩,⟨Z1885,Z5671,Z1885,Z1885⟩,⟨(R Z2855 u120 120),Z6807,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3980,(R Z7653 u104 104),(R u65 Z450 65)⟩,⟨Z1301,(R Z4988 u120 120),Z1301,Z1301⟩,⟨(R u48 Z2050 48),Z5980,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3071,Z6929,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z610 108),(R Z4262 u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u96 Z1439 96),Z5152,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2341,Z6264,Z2341,Z2341⟩,⟨(R u127 Z3248 127),(R Z7100 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3538,(R Z7256 u82 82),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4640 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1770,Z5479,Z1770,Z1770⟩,⟨(R u20 Z2654 20),(R Z6727 u110 110),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R Z298 u86 86),Z3759,Z7431,(R Z298 u86 86)⟩,⟨Z1141,Z4897,Z1141,Z1141⟩,⟨Z1923,(R Z5765 u120 120),Z1923,Z1923⟩,⟨(R u113 Z2943 113),(R Z6835 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4044,Z7696,(R u106 Z498 106)⟩,⟨Z1330,Z5024,Z1330,Z1330⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6052,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u108 Z3109 108),(R Z6985 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4314,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1491,Z5181,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6404,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7125,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,(R Z7182 u82 82),(R u65 Z22 65)⟩,⟨Z714,Z4372,Z714,Z714⟩,⟨(R u96 Z1527 96),(R (R Z5337 u86 86) u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2527 113),Z6504,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3598,(R Z7291 u82 82),(R Z193 u84 84)⟩,⟨(R Z965 u84 84),Z4759,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1817,Z5557,Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z6753 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z357,Z3847,(R Z7571 u104 104),Z357⟩,⟨Z1247,(R Z4942 u86 86),Z1247,Z1247⟩,⟨Z1978,Z5816,Z1978,Z1978⟩,⟨Z2998,Z6871,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z550 79),(R Z4112 u120 120),Z7758,(R u79 Z550 79)⟩,⟨Z1381,(R Z5079 u86 86),Z1381,Z1381⟩,⟨(R u108 Z2223 108),Z6140,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3162 127),Z7035,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,(R Z7217 u82 82),(R u1 Z39 1)⟩,⟨(R u79 Z743 79),Z4420,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z5379 u86 86) u120 120),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2545 49),Z6592,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3666,Z7335,(R u65 Z237 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4797 u86 86),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u108 Z1852 108),Z5608,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u118 (R Z2804 u86 86) 118),Z6778,(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3878,(R Z7627 u110 110),(R u1 Z414 1)⟩,⟨Z1289,Z4967,Z1289,Z1289⟩,⟨(R u48 Z2035 48),(R Z5886 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u63 Z3030 63),(R Z6908 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4160,(R Z7831 u104 104),(R Z591 u44 44)⟩,⟨(R u20 Z1408 20),Z5113,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2300,(R (R Z6208 u82 82) u104 104),Z2300,Z2300⟩,⟨(R u118 Z3212 118),(R Z7061 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,(R Z7237 u82 82),(R u1 Z92 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4508,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1735,(R (R Z5416 u86 86) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2610 49),Z6708,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z272,Z3719,(R Z7370 u104 104),Z272⟩,⟨(R Z1074 u86 86),Z4867,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1894,(R Z5677 u120 120),Z1894,Z1894⟩,⟨(R (R Z2882 u24 24) u54 54),Z6817,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z460,Z3994,Z7664,Z460⟩,⟨Z1305,(R Z4999 u120 120),Z1305,Z1305⟩,⟨Z2096,Z5996,Z2096,Z2096⟩,⟨Z3082,(R Z6942 u110 110),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z621 15),(R Z4278 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1456,Z5157,Z1456,Z1456⟩,⟨(R Z2345 u110 110),Z6284,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3253 127),Z7108,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3553,(R Z7262 u82 82),(R u20 Z155 20)⟩,⟨(R u20 Z876 20),(R Z4700 u120 120),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1785,Z5511,Z1785,Z1785⟩,⟨Z2664,Z6732,Z2664,Z2664⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R Z7437 u104 104),(R u15 Z309 15)⟩,⟨(R Z1153 u24 24),(R Z4905 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1928,(R Z5780 u120 120),Z1928,Z1928⟩,⟨(R u113 Z2953 113),(R Z6841 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4060 u86 86),(R Z7715 u104 104),(R u106 Z503 106)⟩,⟨Z1337,Z5030,Z1337,Z1337⟩,⟨(R u106 Z2172 106),Z6068,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u108 Z3113 108),Z6992,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z682,Z4322,Z682,Z682⟩,⟨(R Z1495 u95 95),(R Z5190 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u48 Z2469 48),Z6420,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3317,Z7144,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,(R Z7189 u82 82),(R u65 Z26 65)⟩,⟨(R Z721 u110 110),Z4384,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1533,(R Z5343 u86 86),Z1533,Z1533⟩,⟨(R u113 Z2531 113),Z6524,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3633,Z7297,(R u1 Z201 1)⟩,⟨(R u20 Z972 20),(R Z4765 u120 120),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1822,Z5564,Z1822,Z1822⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z6757 u82 82) u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z376 u24 24),Z3858,(R Z7581 u104 104),(R Z376 u24 24)⟩,⟨Z1262,(R Z4947 u86 86),Z1262,Z1262⟩,⟨Z1990,Z5831,Z1990,Z1990⟩,⟨Z3004,(R Z6884 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z557 79),(R Z4126 u86 86),(R Z7781 u104 104),(R u79 Z557 79)⟩,⟨(R Z1388 u95 95),(R (R Z5085 u86 86) u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2241,(R Z6156 u110 110),Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R Z7042 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R Z7221 u82 82),(R u1 Z43 1)⟩,⟨(R u79 Z748 79),Z4448,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1659,(R Z5384 u86 86),Z1659,Z1659⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6616 u110 110),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨Z247,Z3682,Z7342,Z247⟩,⟨Z1027,Z4818,Z1027,Z1027⟩,⟨(R u108 Z1859 108),(R Z5622 u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u63 Z2815 63),Z6783,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3882,(R Z7639 u110 110),(R u1 Z426 1)⟩,⟨Z1293,Z4974,Z1293,Z1293⟩,⟨Z2040,Z5930,Z2040,Z2040⟩,⟨(R u127 Z3050 127),(R (R Z6913 u82 82) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4178 u120 120),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u96 Z1421 96),Z5125,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2304,(R Z6232 u82 82),Z2304,Z2304⟩,⟨(R Z3226 u110 110),Z7070,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,(R (R Z7241 u82 82) u104 104),(R u1 Z104 1)⟩,⟨(R u79 Z789 79),Z4568,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1751,Z5429,Z1751,Z1751⟩,⟨(R u113 Z2624 113),Z6716,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z282,Z3735,(R Z7380 u104 104),Z282⟩,⟨Z1084,Z4874,Z1084,Z1084⟩,⟨Z1901,Z5707,Z1901,Z1901⟩,⟨Z2912,(R Z6822 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z482 u42 42),Z4004,(R Z7672 u104 104),(R Z482 u42 42)⟩,⟨Z1315,Z5013,Z1315,Z1315⟩,⟨(R Z2107 u42 42),(R Z6016 u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3095 u44 44),Z6972,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4294 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,Z5163,Z1471,Z1471⟩,⟨(R u48 Z2352 48),Z6312,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3258 127),(R Z7114 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3561,(R (R Z7268 u82 82) u110 110),(R u20 Z161 20)⟩,⟨Z889,(R Z4726 u120 120),Z889,Z889⟩,⟨Z1796,Z5530,Z1796,Z1796⟩,⟨Z2668,Z6737,Z2668,Z2668⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R Z7446 u104 104),(R u15 Z320 15)⟩,⟨(R u88 Z1159 88),Z4911,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1935,(R Z5787 u120 120),Z1935,Z1935⟩,⟨Z2961,Z6848,Z2961,Z2961⟩⟩,⟨⟨Z512,Z4068,Z7731,Z512⟩,⟨Z1341,Z5042,Z1341,Z1341⟩,⟨(R u106 Z2182 106),(R Z6085 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u108 Z3117 108),Z6998,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z690,Z4338,Z690,Z690⟩,⟨Z1500,(R Z5314 u86 86),Z1500,Z1500⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6448,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3323,(R Z7157 u104 104),Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39247 ok39247)
