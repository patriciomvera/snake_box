import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s34507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 8560181054193896308774) (lf 57349)) (node (lf 10537361549) (lf 7600842263873569800208) (lf 10537361549) (lf 10537361549)) (node (lf 1026937276495052932) (lf 8265123225404600696878) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726091) (lf 7231889363602151653384) (lf 15906726091) (lf 15906726091))) (node (node (lf 13745036271621) (lf 89619861930000) (lf 9002893911361545863218) (lf 13745036271621)) (node (lf 819750800901554310) (lf 1134990677303164952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102158438002440724053245970) (lf 1062924286098661384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980628) (lf 7748371178268217606156) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745239183) (lf 119859854393384) (lf 11745239183) (lf 11745239183)) (node (lf 26941189349415) (lf 954857684640038952) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794139) (lf 1004403883113906214) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 6567788569145960087572) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 963883583041880142) (lf 3691192343) (lf 3691192343)) (node (lf 1107986675685179542) (lf 9150368781461153497132) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1892515) (lf 1098987168514957382) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 6789167521225479897124) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3195235) (lf 7748434245155675324458) (lf 1335435)) (node (lf 1269911) (lf 1134986279256653840) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 954876376337989704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 7231925392399170682888) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 89620398800920) (lf 9002902928456405270596) (lf 79174032212100)) (node (lf 26940786647049) (lf 1116978477548240924) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 891789698409218060) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 8707628891700623392780) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035244966473436872712) (lf 954870334929666092) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 26941189365801) (lf 100060390408232) (lf 26941189365801) (lf 26941189365801)) (node (lf 794715) (lf 1044928579018416170) (lf 794715) (lf 794715)) (node (lf 3219847) (lf 882786895388868628) (lf 3219847) (lf 3219847))) (node (node (lf 13745439023113) (lf 5756068777307456864272) (lf 13745439023113) (lf 13745439023113)) (node (lf 136351858475160) (lf 963864884029227052) (lf 136351858475160) (lf 136351858475160)) (node (lf 7852564517) (lf 5460866824533992112136) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 6789203550022498926628) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 882803388063301680) (lf 9463472261)) (node (lf 15100813469) (lf 7822122132363240767512) (lf 15100813469) (lf 15100813469)) (node (lf 981897982089117834) (lf 9298140911126400680014) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679219) (lf 9002893888271801679880) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 878304192388087836) (lf 9003074072938827055186) (lf 11476885643)) (node (lf 90068884478223274941366282) (lf 7600842270470639566876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16443416773) (lf 882786897200971796) (lf 16443416773) (lf 16443416773)) (node (lf 16712114409) (lf 7453313345080875483148) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013707411) (lf 927848737299611694) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 117653516124200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389304349) (lf 1004411580500721714) (lf 8389304349) (lf 8389304349)) (node (lf 3457297) (lf 7453313349478921994260) (lf 3457297) (lf 3457297))) (node (node (lf 101715631349909) (lf 7600761199080276983824) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126002723126591642) (lf 8265105209906579554348) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047274567) (lf 666607514862911496) (lf 7047274567) (lf 7047274567)) (node (lf 3195205) (lf 9002893903664964468772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617434119) (lf 3408255) (lf 1044943972181000240) (lf 2617434119)) (node (lf 88255274378863047984037892) (lf 8264916047727113371672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12322920488879339913230) (lf 747672311309844488) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389599349) (lf 6789068428839538032652) (lf 8389599349) (lf 8389599349))) (node (node (lf 86321394720901) (lf 95668450738216) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055082509) (lf 7822347314543632957468) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101255893) (lf 882795693293994020) (lf 15101255893) (lf 15101255893)) (node (lf 16846315739) (lf 8707908114877520871436) (lf 16846315739) (lf 16846315739))) (node (node (lf 5704491029) (lf 1008906383028650038) (lf 5704491029) (lf 5704491029)) (node (lf 65424633258023) (lf 981902372551442472) (lf 65424633258023) (lf 65424633258023)) (node (lf 876645) (lf 909834883244310596) (lf 876645) (lf 876645)) (node (lf 3440925) (lf 9002920916466635718676) (lf 3440925) (lf 3440925))) (node (node (lf 10537361555) (lf 1116971880478474256) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 9297996778346138517550) (lf 1597507) (lf 1597507)) (node (lf 66527500509225) (lf 7305649318299359805448) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162443) (lf 882796790993518630) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3539287) (lf 9002956955159259398182) (lf 155659)) (node (lf 10537312397) (lf 9297942718657935556624) (lf 10537312397) (lf 10537312397)) (node (lf 56630687883271) (lf 9298167915131978907694) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250187) (lf 8707628889501600137224) (lf 16846250187) (lf 16846250187))) (node (node (lf 40133852274697) (lf 981891930814890000) (lf 9002956961756329164850) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 9298113859841822457880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605092925651) (lf 1004384090159480844) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147495) (lf 747674507178983436) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745222791) (lf 136352529055784) (lf 11745222791) (lf 11745222791)) (node (lf 91277957943850287122169894) (lf 1116987273641295912) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 67626072694811) (lf 1004413778718703654) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056439) (lf 8560036929110215540756) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546404981246148614) (lf 1008922877850550356) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 7822239236948668891180) (lf 3825655833) (lf 3825655833)) (node (lf 1990851) (lf 1044957722653294666) (lf 1990851) (lf 1990851)) (node (lf 3326251) (lf 7748398213060121411620) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7305793452179133595690) (lf 7158066364012550996100)) (node (lf 1826967) (lf 9298086833846011674640) (lf 1826967) (lf 1826967)) (node (lf 57729259970569) (lf 981901273039798344) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958095) (lf 9002812823478508863496) (lf 1958095) (lf 1958095))) (node (node (lf 1006739467) (lf 963859940656201752) (lf 8560235113882099269700) (lf 1006739467)) (node (lf 57727112224777) (lf 6862963500321660567580) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158341) (lf 945832893937762316) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 882782497342357516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731940489) (lf 1008900885470511148) (lf 9731940489) (lf 9731940489)) (node (lf 1369121227842879528) (lf 1116992771199516712) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6107602973) (lf 107758515421232) (lf 6107602973) (lf 6107602973)) (node (lf 3293443) (lf 1044916484390125588) (lf 3293443) (lf 3293443))) (node (node (lf 10330320810210796666888) (lf 6715299469142098378768) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11585104751532957909018) (lf 1135001672419442732) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638241477) (lf 630578717843881992) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 8560090981101837107236) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 882806686598234160) (lf 10000375941)) (node (lf 1319057) (lf 83567715876888) (lf 1319057) (lf 1319057)) (node (lf 614469) (lf 9298140915524447191126) (lf 614469) (lf 614469)) (node (lf 16443662547) (lf 8560199052099731406856) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559947) (lf 954870333855924252) (lf 15944059559947) (lf 15944059559947)) (node (lf 6862972516324592599178) (lf 8264925057125391384604) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1098995421161226388) (lf 909808494965243924) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1121531563521933496) (lf 7305793435686459179020) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013756563) (lf 981891932828155950) (lf 12013756563) (lf 12013756563)) (node (lf 3422855189) (lf 138546787188776) (lf 3422855189) (lf 3422855189)) (node (lf 794719) (lf 882806688410271800) (lf 794719) (lf 794719)) (node (lf 3293461) (lf 9002839851673342902292) (lf 3293461) (lf 3293461))) (node (node (lf 12416393365) (lf 9150287701274697891856) (lf 12416393365) (lf 12416393365)) (node (lf 12550774941) (lf 9298140892434703007788) (lf 12550774941) (lf 12550774941)) (node (lf 16577798375) (lf 7305577260705321746440) (lf 16577798375) (lf 16577798375)) (node (lf 3342661) (lf 9002902910864219226148) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 107214597963811) (lf 1062960569982206000) (lf 10134560903)) (node (lf 125355399856260) (lf 7822203197156533583896) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714439) (lf 801715506838388744) (lf 16040714439) (lf 16040714439)) (node (lf 112434676557187077582389332) (lf 7748299120674179547148) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 702640716170477700) (lf 100060054863912) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11611234469) (lf 8265096193911231774748) (lf 11611234469) (lf 11611234469)) (node (lf 15101255833) (lf 909817291058266148) (lf 15101255833) (lf 15101255833)) (node (lf 16846119099) (lf 6272631656766815633428) (lf 16846119099) (lf 16846119099))) (node (node (lf 117108525670547) (lf 954870335869190202) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 1008926169741606952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843843) (lf 1044942872669577284) (lf 843843) (lf 843843)) (node (lf 3522847) (lf 9003074038853966594068) (lf 3522847) (lf 3522847))) (node (node (lf 12550627475) (lf 6862963493724590800912) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 1008901980485648430) (lf 680003) (lf 680003)) (node (lf 13282196222757367775272) (lf 8707601867903835865096) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3359055) (lf 1098969576328527910) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 828755793683021866) (lf 1204357)) (node (lf 221207) (lf 7822257235954015617040) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 1008906378532159542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389500973) (lf 882780298319101960) (lf 8389500973) (lf 8389500973))) (node (node (lf 79791760605864921497911300) (lf 1135014318145765392) (lf 7453367412465659838520) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 819740897712603164) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361377491) (lf 1004393985764278284) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 8707610877302113878028) (lf 16712130803) (lf 16712130803))) (node (node (lf 26939175854093) (lf 878297596391964716) (lf 26939175854093) (lf 26939175854093)) (node (lf 96218744414351) (lf 95662343831592) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407855771) (lf 1062972118746890278) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958111) (lf 6789167512429386874900) (lf 1958111) (lf 1958111))) (node (node (lf 14429659287) (lf 1135024766928781398) (lf 14429659287) (lf 14429659287)) (node (lf 66524279136281) (lf 9150404810258172526636) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315726437) (lf 1044950569250971730) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 801730896981262372) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 8707755008982864412714) (lf 2483101701)) (node (lf 2214830097) (lf 9298122862643030704144) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 1008923970718318664) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 7748461248061741924360) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033385995) (lf 89620666974236) (lf 8707908146763358076998) (lf 5033385995)) (node (lf 57728185999369) (lf 7895981168451274506268) (lf 57728185999369) (lf 57728185999369)) (node (lf 5704818709) (lf 1062926485121916940) (lf 5704818709) (lf 5704818709)) (node (lf 13872528070710259417144) (lf 1098955282677366796) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1204243) (lf 1135001675037114412) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 954865381221548072) (lf 1466419) (lf 1466419)) (node (lf 794709) (lf 122609103093808) (lf 794709) (lf 794709)) (node (lf 3211529) (lf 7231925398996240449556) (lf 3211529) (lf 3211529))) (node (node (lf 10330428900450345582600) (lf 9150269686876188377104) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12550824091) (lf 8265069181109560524844) (lf 12550824091) (lf 12550824091)) (node (lf 15906676901) (lf 7305541231908302716936) (lf 15906676901) (lf 15906676901)) (node (lf 3522871) (lf 8560118002699601379364) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 1062950674377408560) (lf 13221666949)) (node (lf 352291) (lf 1116976278524985368) (lf 352291) (lf 352291)) (node (lf 614413) (lf 122606687084582) (lf 614413) (lf 614413)) (node (lf 16846315731) (lf 9002956938666584981512) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140957189) (lf 1008913529384468508) (lf 1140957189) (lf 1140957189)) (node (lf 8633913991695749628042) (lf 8264961085922410414108) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248573974) (lf 1062930883168428052) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 9002893890470824935436) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 1116999921649516590) (lf 1220629) (lf 1220629)) (node (lf 7852204069) (lf 1008919572671741992) (lf 7852204069) (lf 7852204069)) (node (lf 1843423) (lf 909828286174543928) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 8707745989688981749780) (lf 3408153) (lf 3408153))) (node (node (lf 12416393353) (lf 819734300642836496) (lf 12416393353) (lf 12416393353)) (node (lf 2072749) (lf 819750794525327406) (lf 2072749) (lf 2072749)) (node (lf 16040911015) (lf 8707529810309797806088) (lf 16040911015) (lf 16040911015)) (node (lf 3260743) (lf 9002920925262728740900) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 1099005860212703280) (lf 13355835527)) (node (lf 30239321546759) (lf 7822239225953552613400) (lf 30239321546759) (lf 30239321546759)) (node (lf 15101190289) (lf 1004410478170505224) (lf 15101190289) (lf 15101190289)) (node (lf 139104933028069) (lf 6125057699778824273932) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 774704907479523460) (lf 10939334696) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906218155) (lf 9298140883638609985564) (lf 15906218155) (lf 15906218155)) (node (lf 16711852185) (lf 1044925280483532836) (lf 16711852185) (lf 16711852185)) (node (lf 14020102025499227619436) (lf 7231862348601457147924) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 117108525670533) (lf 1135014320964337722) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 1135043453861691432) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 1098986069003329604) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 6789149506826970382372) (lf 3260709) (lf 3260709))) (node (node (lf 14698373275) (lf 7895981161854204739600) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 8265069182209072152622) (lf 1728707) (lf 1728707)) (node (lf 136355080093924) (lf 6567788562548890320904) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539279) (lf 7231952430489609371686) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1062942977795948586) (lf 1204359)) (node (lf 1319067) (lf 954842291477479440) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442498) (lf 954865381221662778) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980484325) (lf 1044909887320358920) (lf 16980484325) (lf 16980484325))) (node (node (lf 84122371432583) (lf 783715955561054232) (lf 8707773031077955321912) (lf 84122371432583)) (node (lf 31338833174537) (lf 954848888546983964) (lf 31338833174537) (lf 31338833174537)) (node (lf 8043744303020015894674) (lf 828739303625916428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 6789167508031340363788) (lf 16577880279) (lf 16577880279))) (node (node (lf 82208726765350394861289480) (lf 94568939323436) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 96218677297294) (lf 1008901980485435432) (lf 96218677297294) (lf 96218677297294)) (node (lf 1126021967331868826) (lf 1004410480452206634) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658034785) (lf 8707628896098669903892) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642887) (lf 1135026965952036954) (lf 14429642887) (lf 14429642887)) (node (lf 66524279021593) (lf 9150422824656682041388) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852630117) (lf 1062977062656868447) (lf 7852630117) (lf 7852630117)) (node (lf 3244337) (lf 909817289648767012) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 8707908131370195288106) (lf 4630618117)) (node (lf 6509830161) (lf 702645107438092312) (lf 6509830161) (lf 6509830161)) (node (lf 7181393995) (lf 1135030259721961544) (lf 7181393995) (lf 7181393995)) (node (lf 1941737) (lf 7453367386077380771848) (lf 1941737) (lf 1941737))) (node (node (lf 11476770955) (lf 783715955829489692) (lf 8707908148962381332554) (lf 11476770955)) (node (lf 32438747504683) (lf 9297933718055750565916) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916741) (lf 747678908379611156) (lf 14295916741) (lf 14295916741)) (node (lf 136905775554745) (lf 8707664920497642422284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570256915) (lf 837765199141748782) (lf 5570256915) (lf 5570256915)) (node (lf 837769598262853778) (lf 1116994970222805032) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 794653) (lf 129757338239024) (lf 794653) (lf 794653)) (node (lf 3293453) (lf 8707664924895688933396) (lf 3293453) (lf 3293453))) (node (node (lf 101715094462601) (lf 6420169578360718196752) (lf 101715094462601) (lf 101715094462601)) (node (lf 16845856923) (lf 8043735273822407524396) (lf 16845856923) (lf 16845856923)) (node (lf 9003074085041038983332) (lf 9002641686692668473352) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473723) (lf 7453367401470543560740) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 945863679390810160) (lf 1006706695)) (node (lf 1400995) (lf 774702703623634968) (lf 1400995) (lf 1400995)) (node (lf 7315431437) (lf 666607518017028104) (lf 7315431437) (lf 7315431437)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 3020136461) (lf 94560953106467) (lf 3020136461) (lf 3020136461)) (node (lf 59926672416811) (lf 954848888547246108) (lf 59926672416811) (lf 59926672416811)) (node (lf 16577650887) (lf 90166329212964) (lf 16577650887) (lf 16577650887)) (node (lf 16980599027) (lf 8560199054298754662412) (lf 16980599027) (lf 16980599027))) (node (node (lf 46731190542357) (lf 107214598111286) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387172460663029796) (lf 981901273039798312) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1843297) (lf 1062972119954849848) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 9002902902068126203924) (lf 3522841) (lf 3522841))) (node (node (lf 6107144219) (lf 954842291477217296) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 837765193034842158) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 738665108900970504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424585) (lf 9003056033251550101540) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7305658333200028598407) (lf 774708755769425936) (lf 9002839868166017318962) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 927825091357114392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 1004413776705437704) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513108) (lf 6789140486433576091660) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5301739535) (lf 113262784528424) (lf 5301739535) (lf 5301739535)) (node (lf 130303739076749) (lf 819749693805658152) (lf 130303739076749) (lf 130303739076749)) (node (lf 1117015867253227672) (lf 1099000915631702052) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980549869) (lf 8560027921910960783380) (lf 16980549869) (lf 16980549869))) (node (node (lf 954846693886673028) (lf 119859854393416) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135801968320663) (lf 7600842279266732589100) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876131) (lf 1004418178912763974) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 8707610890496253411364) (lf 3211559) (lf 3211559))) (node (node (lf 1946329101) (lf 9297933711458680799248) (lf 1946329101) (lf 1946329101)) (node (lf 125358554259650) (lf 8265096203806836424750) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449960491) (lf 8560036922513145774088) (lf 7449960491) (lf 7449960491)) (node (lf 3277139) (lf 7453367402570055188518) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 8707755006783841157158) (lf 155653)) (node (lf 88521223348365) (lf 7822203192758487072784) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 9150566940944269787182) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 7305676339897124077576) (lf 15906726059) (lf 15906726059))) (node (node (lf 40133315338245) (lf 107212047974416) (lf 8560181060790966075442) (lf 40133315338245)) (node (lf 1035927981531652258) (lf 7896161310237346398232) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102158438020455122562727954) (lf 1098953083654496264) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982748884) (lf 8560027917512914272268) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 13892722831) (lf 123156241842216) (lf 13892722831) (lf 13892722831)) (node (lf 61026184060971) (lf 963864884028997672) (lf 61026184060971) (lf 61026184060971)) (node (lf 6107586635) (lf 882796792805621798) (lf 6107586635) (lf 6107586635)) (node (lf 1007727) (lf 7231871355800711905300) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 1008919577168183374) (lf 5838675991) (lf 5838675991)) (node (lf 1107986125593821334) (lf 9297942734051098345516) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990891) (lf 1099000917913403462) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 7231889378995314442276) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3228003) (lf 8707664936990316838954) (lf 1597579)) (node (lf 1269903) (lf 7822347307946563190800) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 963883575726948424) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449731119) (lf 7305712368694143107080) (lf 7449731119) (lf 7449731119))) (node (node (lf 83572078723204) (lf 107212584845336) (lf 8560199085085080240196) (lf 83572078723204)) (node (lf 57727649128485) (lf 1134992876326158364) (lf 57727649128485) (lf 57727649128485)) (node (lf 5704933445) (lf 1004411577950584844) (lf 5704933445) (lf 5704933445)) (node (lf 9150697582724241866934) (lf 9002776796880513089548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035244966473436856328) (lf 963877534184423468) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 26941189365777) (lf 927841584031383592) (lf 26941189365777) (lf 26941189365777)) (node (lf 8389402715) (lf 1098971775352168490) (lf 8389402715) (lf 8389402715)) (node (lf 3227907) (lf 891794094777827348) (lf 3227907) (lf 3227907))) (node (node (lf 18143619751945) (lf 684626310882066448) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 981879282807144492) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 6051162634893771505672) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 7231925407792333471780) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 1044932977064558640) (lf 10000343173)) (node (lf 10805780625) (lf 774702701744554008) (lf 10805780625) (lf 10805780625)) (node (lf 1053955576127045770) (lf 9298276019115222040654) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 8560181037701221892104) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 89620667236380) (lf 9003074085033454960744) (lf 13624369291)) (node (lf 90068884532266470469812234) (lf 7822203199355556839452) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14295802005) (lf 1004410478975811604) (lf 14295802005) (lf 14295802005)) (node (lf 136905641238713) (lf 8560117989505461846028) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161191059) (lf 954858789453594670) (lf 14161191059) (lf 14161191059)) (node (lf 3825623077) (lf 119852807815208) (lf 3825623077) (lf 3825623077)) (node (lf 1024029) (lf 1004418177570586674) (lf 1024029) (lf 1024029)) (node (lf 3490065) (lf 7748461254658811691028) (lf 3490065) (lf 3490065))) (node (node (lf 10805780629) (lf 7822122127965194256400) (lf 10805780629) (lf 10805780629)) (node (lf 1532077) (lf 9150548925446248644652) (lf 1532077) (lf 1532077)) (node (lf 7047274535) (lf 6567707497755597504520) (lf 7047274535) (lf 7047274535)) (node (lf 3227973) (lf 7453376408669798318116) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764917767) (lf 3441023) (lf 1062958370958917680) (lf 4764917767)) (node (lf 125905692565637) (lf 9150359763266782461976) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198023) (lf 1004393985495842824) (lf 13893198023) (lf 13893198023)) (node (lf 8121131109) (lf 7231790286609372577804) (lf 8121131109) (lf 8121131109))) (node (node (lf 95117487743109) (lf 107214061027368) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926672416805) (lf 8265069172313467502620) (lf 59926672416805) (lf 59926672416805)) (node (lf 16711868629) (lf 1004410480049553444) (lf 16711868629) (lf 16711868629)) (node (lf 16846315707) (lf 9003056020057410568204) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980732527781374738436) (lf 1008913531129298998) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93694038668630720082395158) (lf 1008923970718318632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942181) (lf 1004413780731969604) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 8707809040083765051412) (lf 3359007) (lf 3359007))) (node (node (lf 10537361547) (lf 1134986279256391696) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 927837185985019950) (lf 565315) (lf 565315)) (node (lf 13282196222757368004680) (lf 7453223270889304653832) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195211) (lf 891803990382477350) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 8707908129171172032550) (lf 77978150488493595035746308)) (node (lf 720662262378037388) (lf 7822239221555506102288) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768226848834) (lf 9298276001523035996206) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846250155) (lf 9002776794681489833992) (lf 16846250155) (lf 16846250155))) (node (node (lf 40134926016521) (lf 1008895936393117712) (lf 9003056040948131495986) (lf 40134926016521)) (node (lf 26940786663461) (lf 9150593950447406153752) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211795902611) (lf 738667311078342668) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147479) (lf 6567788564747913576460) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 138549404860456) (lf 13892968591) (lf 13892968591)) (node (lf 91277957943850287122169870) (lf 1135001672419213352) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104576584825607806998102042) (lf 1004418176765280294) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056431) (lf 8707610881700160389140) (lf 2056431) (lf 2056431))) (node (node (lf 10268893331) (lf 1135023667417153620) (lf 10268893331) (lf 10268893331)) (node (lf 8120639543) (lf 7896026213243641315372) (lf 8120639543) (lf 8120639543)) (node (lf 1990819) (lf 1062960569982378058) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 8560054952304818077732) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3211625) (lf 8560172049193664806954) (lf 1089541)) (node (lf 1826959) (lf 9150539902853831098384) (lf 1826959) (lf 1826959)) (node (lf 1477220814650114056) (lf 1008922871206674504) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1958063) (lf 7231952413996934955016) (lf 1958063) (lf 1958063))) (node (node (lf 2885787659) (lf 963877532842246168) (lf 8707908145663846449220) (lf 2885787659)) (node (lf 31339370061833) (lf 774704902646890524) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734814781461) (lf 1004418175020449804) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950943288) (lf 909804095509233676) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805715085) (lf 1008913530458210348) (lf 10805715085) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 1135007169977434152) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1024091) (lf 122608700391472) (lf 1024091) (lf 1024091)) (node (lf 3326211) (lf 1062930883168043028) (lf 3326211) (lf 3326211))) (node (node (lf 10330428900450345598996) (lf 6862873421732043227152) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11585104751532957843482) (lf 7822347323339725979692) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638241445) (lf 6567671468958578475016) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 8707664933691781955620) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 891813885987192880) (lf 11074117765)) (node (lf 1843361) (lf 954846689523728408) (lf 1843361) (lf 1843361)) (node (lf 7315480645) (lf 9298167939321234718810) (lf 7315480645) (lf 7315480645)) (node (lf 16443662515) (lf 8707773004689676255240) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957195) (lf 981874339434151964) (lf 1140957195) (lf 1140957195)) (node (lf 8633913991695816810658) (lf 9150368772665060474908) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1761367) (lf 1004413777510744084) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 7453367388276404027404) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 1008901984982138926) (lf 14161240211) (lf 14161240211)) (node (lf 7852154917) (lf 954876376337989672) (lf 7852154917) (lf 7852154917)) (node (lf 778331) (lf 1004410481391730744) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 7305793440084505690132) (lf 3326229) (lf 3326229))) (node (node (lf 101715631349897) (lf 9297861653864642740240) (lf 101715631349897) (lf 101715631349897)) (node (lf 16980074669) (lf 9150593961442522431532) (lf 16980074669) (lf 16980074669)) (node (lf 15638257863) (lf 7453151213295266594824) (lf 15638257863) (lf 15638257863)) (node (lf 3162439) (lf 7748542328248197529636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 13086818339) (lf 1098989367538040880) (lf 11208302727)) (node (lf 1026915284114751620) (lf 8264925054926368129048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165199) (lf 828737104602660872) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028083) (lf 8559955859918876213260) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 774698310208405636) (lf 107214597963816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 9298113862040845713436) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711868569) (lf 1004413778584485924) (lf 16711868569) (lf 16711868569)) (node (lf 9298289549712696230074) (lf 738671705970737172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86321931657349) (lf 981891933633462330) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 1135026961187029032) (lf 101717107957927) (lf 101717107957927)) (node (lf 843811) (lf 1044957722250641476) (lf 843811) (lf 843811)) (node (lf 3178789) (lf 6272640672762163413028) (lf 3178789) (lf 3178789))) (node (node (lf 14698111123) (lf 774698305577123856) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 1116988373153153070) (lf 1614019) (lf 1614019)) (node (lf 13282196222757233557544) (lf 9002749773083725561864) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3440975) (lf 8560090982201348735014) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 882798990016774186) (lf 1335429)) (node (lf 221199) (lf 8264979093723850162192) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 1116992771199664182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590572) (lf 891787497708060680) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 79791760605869319544422404) (lf 89620398538776) (lf 8560172056890246201400) (lf 79791760605869319544422404)) (node (lf 31339370061863) (lf 837755296490520604) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605092909203) (lf 1004396184787566604) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 9002758782482003574796) (lf 16712130791) (lf 16712130791))) (node (node (lf 26939175854089) (lf 819749701120606252) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403384971431) (lf 927837185984806952) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407790235) (lf 1098969576328912934) (lf 138003407790235) (lf 138003407790235)) (node (lf 137455464202462) (lf 7231889370199221420052) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 12282159251) (lf 1008926174237950042) (lf 12282159251) (lf 12282159251)) (node (lf 3825541145) (lf 9297978762848117375020) (lf 3825541145) (lf 3825541145)) (node (lf 7852597349) (lf 1062964968028889170) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 828752495148138532) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 8707773023381373927466) (lf 4630585349)) (node (lf 6509830173) (lf 9150593946049359642640) (lf 6509830173) (lf 6509830173)) (node (lf 6107553867) (lf 1008926169741606984) (lf 6107553867) (lf 6107553867)) (node (lf 16040960233) (lf 8560117987306438590472) (lf 16040960233) (lf 16040960233))) (node (node (lf 5033517067) (lf 107212853018652) (lf 9003056051943247773766) (lf 5033517067)) (node (lf 89462576903014139050622984) (lf 8043555121041219354652) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7852433429) (lf 1062972117002059788) (lf 7852433429) (lf 7852433429)) (node (lf 13872528070710125199416) (lf 7231925394598193938444) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1812111379) (lf 1135014320024813612) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 963872580610506792) (lf 3959873587) (lf 3959873587)) (node (lf 8389402709) (lf 115455096930352) (lf 8389402709) (lf 8389402709)) (node (lf 3260681) (lf 7305712375291212873748) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 9297843639466133225488) (lf 84122774184073) (lf 84122774184073)) (node (lf 16845856947) (lf 9150512896649229615148) (lf 16845856947) (lf 16845856947)) (node (lf 16443547845) (lf 7453115184498247565320) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 8707691955289546227748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 1098979471933243440) (lf 13221798021)) (node (lf 417827) (lf 1134990677302902808) (lf 417827) (lf 417827)) (node (lf 7315480589) (lf 122608834625599) (lf 7315480589) (lf 7315480589)) (node (lf 16846315699) (lf 8707908112678497615880) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957921293) (lf 1116999920441557020) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 837755297430192156) (lf 1417261) (lf 1417261)) (node (lf 14430134471) (lf 1062972117538930708) (lf 14430134471) (lf 14430134471)) (node (lf 8255332411) (lf 7453376395475658784780) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677893651) (lf 1135002774548742190) (lf 1677893651) (lf 1677893651)) (node (lf 7852204053) (lf 1117005965339246632) (lf 7852204053) (lf 7852204053)) (node (lf 1827035) (lf 1004418177973239864) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 9002893894868871446548) (lf 3424537) (lf 3424537))) (node (node (lf 6789122479188201341064) (lf 837748699420753936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2072733) (lf 7822239238048180518958) (lf 2072733) (lf 2072733)) (node (lf 16577781959) (lf 9002677715489687502856) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 8707809048879858073636) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 878287698908119056) (lf 1099008059235991600) (lf 11208417415)) (node (lf 56628540153895) (lf 9150404799263056248856) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695889) (lf 891787499385962504) (lf 1695889) (lf 1695889)) (node (lf 139104933028053) (lf 6272631652368769122316) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1171471) (lf 4832387112) (lf 1171471) (lf 1171471)) (node (lf 130303739125901) (lf 9150593952646429409308) (lf 130303739125901) (lf 130303739125901)) (node (lf 16711950489) (lf 1062939679261450276) (lf 16711950489) (lf 16711950489)) (node (lf 139105067245805) (lf 7305649324896429572116) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 702645114753925252) (lf 113262784528456) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135802102669479) (lf 6715398563727063498796) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 1099000917779185732) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 7231871364596804927524) (lf 3309861) (lf 3309861))) (node (node (lf 8043618171440365453450) (lf 8043555114444149587984) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 9150512897748741242926) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 6789149491433807593480) (lf 1925227) (lf 1925227)) (node (lf 3162451) (lf 8560118003799113007142) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1098971775351783466) (lf 1335431)) (node (lf 1319063) (lf 963849490866438160) (lf 1319063) (lf 1319063)) (node (lf 963883583311200390) (lf 1008908577555415098) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676909) (lf 1062924286098276360) (lf 15906676909) (lf 15906676909))) (node (node (lf 84122371432581) (lf 878297595049787416) (lf 9003056044246666379320) (lf 84122371432581)) (node (lf 57728185999399) (lf 963856087935942684) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929188018558074372242) (lf 1004403881369075724) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 7231889365801174908940) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 107213927022636) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 130853629149350) (lf 1116988373152940072) (lf 130853629149350) (lf 130853629149350)) (node (lf 1126021967331803290) (lf 1004411579963850794) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162371) (lf 9002776801278559600660) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 1117015865977405536) (lf 14429905047) (lf 14429905047)) (node (lf 12416639129) (lf 9297996777246626889772) (lf 12416639129) (lf 12416639129)) (node (lf 7315693637) (lf 1062977070374420584) (lf 7315693637) (lf 7315693637)) (node (lf 3309873) (lf 1044925280483147812) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 9003056036550084984874) (lf 2483200005)) (node (lf 10805813401) (lf 6346382606463792283672) (lf 10805813401) (lf 10805813401)) (node (lf 99740291233317385788735498) (lf 1135043453861691464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15973843176) (lf 7748515291257270468616) (lf 15973843176) (lf 15973843176))) (node (node (lf 13624254603) (lf 878297595318222876) (lf 9003056054142271029322) (lf 13624254603)) (node (lf 32438613270539) (lf 6715398554930970476572) (lf 32438613270539) (lf 32438613270539)) (node (lf 16443416787) (lf 1004393986301149204) (lf 16443416787) (lf 16443416787)) (node (lf 16712130793) (lf 9002812825677532119052) (lf 16712130793) (lf 16712130793))) (node (node (lf 5570453523) (lf 878304193596047406) (lf 5570453523) (lf 5570453523)) (node (lf 1089973376620322978) (lf 1135009369000722472) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8389402653) (lf 134148203995184) (lf 8389402653) (lf 8389402653)) (node (lf 3375377) (lf 9002812830075578630164) (lf 3375377) (lf 3375377))) (node (node (lf 10268893321) (lf 6715317483540607893520) (lf 10268893321) (lf 10268893321)) (node (lf 138001260109995) (lf 8265096202707324796972) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 6051198663690790535176) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 7748515306650433257508) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3506557) (lf 1044942872669356080) (lf 1543577607)) (node (lf 1466531) (lf 7600833261072361553944) (lf 1466531) (lf 1466531)) (node (lf 892941) (lf 1004384089891045384) (lf 892941) (lf 892941)) (node (lf 68727597867123) (lf 6272559594774731063308) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 80999653353768227677749252) (lf 94568939094056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1008892084880998428) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430036119) (lf 122606552743972) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 8707773006888699510796) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677893637) (lf 927848737836482614) (lf 1677893637) (lf 1677893637)) (node (lf 1387172460663029780) (lf 1008922871206674472) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1585337444088922144) (lf 1099000916973879352) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3244315) (lf 7748542319452104507412) (lf 3244315) (lf 3244315))) (node (node (lf 6107127819) (lf 963849490866176016) (lf 6107127819) (lf 6107127819)) (node (lf 516143) (lf 7822257252446690033710) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 6567779555349635563528) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 9003074047650059616292) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 878296495001272336) (lf 7305793456577180106802) (lf 1122313)) (node (lf 100617059360903) (lf 954846689523990552) (lf 100617059360903) (lf 100617059360903)) (node (lf 63227757748243) (lf 945830694914506760) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135043461982863588) (lf 7231862344203410636812) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301985295) (lf 116561319460904) (lf 5301985295) (lf 5301985295)) (node (lf 15906218125) (lf 837764092583575592) (lf 15906218125) (lf 15906218125)) (node (lf 136353804877976) (lf 1004396186532397094) (lf 136353804877976) (lf 136353804877976)) (node (lf 139105000128748) (lf 8707601874500905631764) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 954848892909928580) (lf 123158389325896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 828762948696850582) (lf 7822203208151649861676) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1925351) (lf 1044943972181205062) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 9002758795676143108132) (lf 3309863) (lf 3309863))) (node (node (lf 10477894764999764770828) (lf 6715398548333900709904) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 116561454579844) (lf 9150539919346505515054) (lf 116561454579844) (lf 116561454579844)) (node (lf 7181262891) (lf 8707610875103090622472) (lf 7181262891) (lf 7181262891)) (node (lf 3293523) (lf 7748515307749944885286) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 90119) (lf 3473751) (lf 8560199068592405823526) (lf 90119)) (node (lf 10805813397) (lf 8043564121643404345360) (lf 10805813397) (lf 10805813397)) (node (lf 47834058006599) (lf 9298140893534214635566) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943819) (lf 7453250292487068925960) (lf 16040943819) (lf 16040943819))) (node (node (lf 22541666164741) (lf 927831143100301328) (lf 9002902918560800620594) (lf 22541666164741)) (node (lf 1035923583015338118) (lf 8265096191712208519192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438020456222074355730) (lf 1099000913752653832) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 8707601870102859120652) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 123158389325864) (lf 11745222795) (lf 11745222795)) (node (lf 61026049810471) (lf 981879282806915112) (lf 61026049810471) (lf 61026049810471)) (node (lf 6107586587) (lf 1004410480183771174) (lf 6107586587) (lf 6107586587)) (node (lf 974959) (lf 7453232284685629177876) (lf 974959) (lf 974959))) (node (node (lf 3691175943) (lf 1008919579315667022) (lf 3691175943) (lf 3691175943)) (node (lf 1515577) (lf 819749695013699628) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 945866978798223434) (lf 1925315) (lf 1925315)) (node (lf 3244331) (lf 7305676355290286866468) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3309923) (lf 9002812842170206535722) (lf 1335443)) (node (lf 1826971) (lf 8265069165716397735952) (lf 1826971) (lf 1826971)) (node (lf 40136939708425) (lf 1117005965339246664) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958123) (lf 8560090965708674318344) (lf 1958123) (lf 1958123))) (node (node (lf 83572548509830) (lf 954852741401444376) (lf 8707773037675025088580) (lf 83572548509830)) (node (lf 31338833158153) (lf 6420241642551826022428) (lf 31338833158153) (lf 31338833158153)) (node (lf 7852433491) (lf 909804096918732812) (lf 7852433491) (lf 7852433491)) (node (lf 2039929) (lf 801717702841729036) (lf 2039929) (lf 2039929))) (node (node (lf 9731956877) (lf 981891932693938220) (lf 9731956877) (lf 9731956877)) (node (lf 26941189333009) (lf 954863182198259752) (lf 26941189333009) (lf 26941189333009)) (node (lf 6510305309) (lf 122607492284464) (lf 6510305309) (lf 6510305309)) (node (lf 3260675) (lf 909808493555744788) (lf 3260675) (lf 3260675))) (node (node (lf 31337759285257) (lf 6346364587667236257808) (lf 31337759285257) (lf 31337759285257)) (node (lf 11584834533905444192282) (lf 1008900880974020652) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15906709733) (lf 6124949611188743929864) (lf 15906709733) (lf 15906709733)) (node (lf 3522869) (lf 7305712384087305895972) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 1062947375842476080) (lf 11074084997)) (node (lf 1319065) (lf 783709901133512728) (lf 1319065) (lf 1319065)) (node (lf 1053962173196812426) (lf 9298140914424935563348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 8707754990291166740488) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 927831143905607708) (lf 13624500363) (lf 13624500363)) (node (lf 102816082665643) (lf 7895990175650529263644) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443416725) (lf 891794096455729172) (lf 16443416725) (lf 16443416725)) (node (lf 16712114361) (lf 8707691942095406694412) (lf 16712114361) (lf 16712114361))) (node (node (lf 12013723795) (lf 963865988708352046) (lf 12013723795) (lf 12013723795)) (node (lf 3825623061) (lf 123151745351720) (lf 3825623061) (lf 3825623061)) (node (lf 12839492374438240485404) (lf 1062972119552196658) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 3522833) (lf 8560117993903508357140) (lf 3522833) (lf 3522833))) (node (node (lf 101715094446217) (lf 7895909104260166680592) (lf 101715094446217) (lf 101715094446217)) (node (lf 1532061) (lf 9298122878036193493036) (lf 1532061) (lf 1532061)) (node (lf 6912794663) (lf 6789068426640514777096) (lf 6912794663) (lf 6912794663)) (node (lf 3260741) (lf 8560181053094384680996) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 1098987168514752560) (lf 4765048839)) (node (lf 94569074278532) (lf 9297933715856727310360) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 74773166424072) (lf 16040714443) (lf 16040714443)) (node (lf 8121131093) (lf 7305577262904345001996) (lf 8121131093) (lf 8121131093))) (node (node (lf 95118293082253) (lf 100059182333987) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416781) (lf 9150512887853136592924) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430150809) (lf 891802892548751396) (lf 14430150809) (lf 14430150809)) (node (lf 16846250203) (lf 9003074034455920082956) (lf 16846250203) (lf 16846250203))) (node (node (lf 86321931657363) (lf 1135014320695902262) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855654) (lf 1117010363385823272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 876647) (lf 945863680263340100) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 8707908119275567382548) (lf 3440927) (lf 3440927))) (node (node (lf 12550643867) (lf 6420241635954756255760) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 954858784151896110) (lf 581699) (lf 581699)) (node (lf 13282128667113555558440) (lf 7748371176069194350600) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244363) (lf 1044926379994775590) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 9003056034351061729318) (lf 1106053)) (node (lf 270359) (lf 8264961079325340647440) (lf 270359) (lf 270359)) (node (lf 98530627489893313900199942) (lf 8264979114614571089974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772246187) (lf 801715503818473480) (lf 15772246187) (lf 15772246187))) (node (node (lf 40134926082057) (lf 1008913528579162128) (lf 9003074055346641010738) (lf 40134926082057)) (node (lf 31338833174565) (lf 774704900767809564) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361361107) (lf 1004392886252634124) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 6789149493632830849036) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842263877932630150) (lf 138551552344104) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943850287122137102) (lf 819750793317302312) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 138003407855819) (lf 1044926379995160614) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 9002758786880050085908) (lf 2023663) (lf 2023663))) (node (node (lf 10268893319) (lf 981902379597906006) (lf 10268893319) (lf 10268893319)) (node (lf 31339772715033) (lf 8043600165833586163756) (lf 31339772715033) (lf 31339772715033)) (node (lf 8929278100447367282850) (lf 1062972121162809418) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408175) (lf 8707628904894762926116) (lf 3408175) (lf 3408175)))) (node (node (node (lf 872488965) (lf 3309929) (lf 8707746001783609655338) (lf 872488965)) (node (lf 999887088542466190) (lf 9298113855443775946768) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1477237857281687560) (lf 1117009263874179144) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943791) (lf 7305739390291907379208) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 981891931351760920) (lf 9003056050843736145988) (lf 5033271307)) (node (lf 57728186064937) (lf 7600833263271384809500) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327135158293) (lf 1044912086343999500) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515448) (lf 1044912086343614476) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805715081) (lf 1116987276527599660) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842846736) (lf 102259413696552) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 745501) (lf 108858027065392) (lf 745501) (lf 745501)) (node (lf 3350935) (lf 1098959680723877908) (lf 3350935) (lf 3350935))) (node (node (lf 10330428896601853558792) (lf 684626313029550096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124557991190806554) (lf 7896134299634698403884) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16443613413) (lf 6789032397843495747592) (lf 16443613413) (lf 16443613413)) (node (lf 3473719) (lf 9002812838871671652388) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 909828284765110320) (lf 13221601413)) (node (lf 303139) (lf 981868287690604568) (lf 303139) (lf 303139)) (node (lf 5033730061) (lf 9298276025712291807322) (lf 5033730061) (lf 5033730061)) (node (lf 16577880275) (lf 9002920909869565952008) (lf 16577880275) (lf 16577880275))) (node (node (lf 3020005387) (lf 981891931620196380) (lf 3020005387) (lf 3020005387)) (node (lf 8633859947400709554314) (lf 9297942725255005323292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12617996332616565440534) (lf 945837291984273428) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615731) (lf 8560172032700990390284) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 1008913530592428078) (lf 14161436819) (lf 14161436819)) (node (lf 7852154901) (lf 963883575726948392) (lf 7852154901) (lf 7852154901)) (node (lf 778327) (lf 891813887665029176) (lf 778327) (lf 778327)) (node (lf 3211543) (lf 7453367392674450538516) (lf 3211543) (lf 3211543))) (node (node (lf 10805780617) (lf 774698303698042896) (lf 10805780617) (lf 10805780617)) (node (lf 16980074653) (lf 9298167914032467279916) (lf 16980074653) (lf 16980074653)) (node (lf 15638257831) (lf 7748299118475156291592) (lf 15638257831) (lf 15638257831)) (node (lf 3211591) (lf 8560199067492894195748) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 734170311808974864) (lf 1098993765584617520) (lf 13355786375)) (node (lf 1368103) (lf 9297942723055982067736) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 1004403881100640264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320661) (lf 8707529812508821061644) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 774704907479523466) (lf 102265520603176) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130303739125925) (lf 8265105201110486532124) (lf 130303739125925) (lf 130303739125925)) (node (lf 16711950549) (lf 945846088077295652) (lf 16711950549) (lf 16711950549)) (node (lf 2072701) (lf 6567779561946705330196) (lf 2072701) (lf 2072701))) (node (node (lf 117108525703317) (lf 1008908582051905594) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957911) (lf 1117015860944044072) (lf 101717107957911) (lf 101717107957911)) (node (lf 942187) (lf 1062957271447494724) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 747687701318516772) (lf 3195173) (lf 3195173))) (node (node (lf 12550627467) (lf 7600833256674315042832) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 1135002771931070510) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 6272640657369000624136) (lf 16712016103) (lf 16712016103)) (node (lf 3457359) (lf 8707664934791293583398) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 891806189405732906) (lf 1597573)) (node (lf 188431) (lf 9297996761853464100880) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 8265069186607118663734) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484331) (lf 909801896485978120) (lf 16980484331) (lf 16980484331))) (node (node (lf 79791760605869320014209030) (lf 107212584583192) (lf 8707746009480191049784) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 85766739132444) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605361344659) (lf 76972189679628) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130775) (lf 765688905688498188) (lf 16712130775) (lf 16712130775))) (node (node (lf 26939175837705) (lf 878301994438541356) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403384971407) (lf 954858784151683112) (lf 131403384971407) (lf 131403384971407)) (node (lf 1126021967331868874) (lf 1099000915765919782) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658067577) (lf 7453250299084138692628) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429642899) (lf 1008926176385433690) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 7822257251347178405932) (lf 8120639529) (lf 8120639529)) (node (lf 7047258181) (lf 1098993765584724050) (lf 7047258181) (lf 7047258181)) (node (lf 3178801) (lf 882795691481890852) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 9002920928561263624234) (lf 1409392645)) (node (lf 2214797329) (lf 9298167898639304491024) (lf 2214797329) (lf 2214797329)) (node (lf 7181295691) (lf 1135026961187029064) (lf 7181295691) (lf 7181295691)) (node (lf 1958125) (lf 8707691939896383438856) (lf 1958125) (lf 1958125))) (node (node (lf 9597722763) (lf 774708756574732316) (lf 9003074066341757288518) (lf 9597722763)) (node (lf 89464347826477860678565896) (lf 8264916049926136627228) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 64327135043605) (lf 1098955282677751820) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554793) (lf 7453286323483111211020) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422724115) (lf 819750800632234030) (lf 3422724115) (lf 3422724115)) (node (lf 3959840787) (lf 981886979388424232) (lf 3959840787) (lf 3959840787)) (node (lf 6510256157) (lf 122609640030256) (lf 6510256157) (lf 6510256157)) (node (lf 3293449) (lf 7748434233061047418900) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462613) (lf 702640709391581200) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550758555) (lf 9298086849239174463532) (lf 12550758555) (lf 12550758555)) (node (lf 16443547813) (lf 8559919828922833928200) (lf 16443547813) (lf 16443547813)) (node (lf 3391803) (lf 9002839860469435924516) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 891820483057057840) (lf 7231862348606289805445)) (node (lf 1351843) (lf 6420241640352802766872) (lf 1351843) (lf 1351843)) (node (lf 892997) (lf 630578720997998600) (lf 892997) (lf 892997)) (node (lf 16309182643) (lf 9003056017858387312648) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946296333) (lf 1134996726765027356) (lf 1946296333) (lf 1946296333)) (node (lf 26941055131685) (lf 8264979100320919928860) (lf 26941055131685) (lf 26941055131685)) (node (lf 16577650899) (lf 1099000914557960212) (lf 16577650899) (lf 16577650899)) (node (lf 8255266875) (lf 8560181039900245147660) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946329107) (lf 1135014320159031342) (lf 1946329107) (lf 1946329107)) (node (lf 7852040213) (lf 1135020364117164072) (lf 7852040213) (lf 7852040213)) (node (lf 1827031) (lf 1044936275599810616) (lf 1827031) (lf 1827031)) (node (lf 3473689) (lf 8560181044298291658772) (lf 3473689) (lf 3473689))) (node (node (lf 1269787) (lf 79169669365776) (lf 1269787) (lf 1269787)) (node (lf 138550948757660) (lf 8264961095818015064110) (lf 138550948757660) (lf 138550948757660)) (node (lf 16577781927) (lf 6125057697579801018376) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 9002956954059747770404) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 89619861667856) (lf 8560118010396182773810) (lf 13355901063)) (node (lf 56627600613383) (lf 837753098406936600) (lf 56627600613383) (lf 56627600613383)) (node (lf 1843345) (lf 1004411577682149384) (lf 1843345) (lf 1843345)) (node (lf 136905641205973) (lf 738667307924226060) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1140973575) (lf 13086818344) (lf 1140973575) (lf 1140973575)) (node (lf 11611185293) (lf 9298167905236374257692) (lf 11611185293) (lf 11611185293)) (node (lf 136354475983060) (lf 1062972118612672548) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980599029) (lf 7453223277486374420500) (lf 16980599029) (lf 16980599029))) (node (node (lf 7822122132367603810436) (lf 116559171977288) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669463) (lf 6862972516317008347180) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990885) (lf 1004413780866187334) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 7453232293481722200100) (lf 3326245) (lf 3326245))) (node (node (lf 1286173) (lf 8264916043329066860560) (lf 1286173) (lf 1286173)) (node (lf 5704851525) (lf 9298086850338686091310) (lf 5704851525) (lf 5704851525)) (node (lf 7315742795) (lf 7231871349203642138632) (lf 7315742795) (lf 7315742795)) (node (lf 3195219) (lf 8707691956389057855526) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 6789203553321033809962) (lf 1597575)) (node (lf 1319055) (lf 1008885487811231760) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 8265069188806141919290) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980484269) (lf 1098953083654111240) (lf 16980484269) (lf 16980484269))) (node (node (lf 684626317392527492) (lf 819744752580083736) (lf 9003074058645175894072) (lf 684626317392527492)) (node (lf 57727112241161) (lf 981870486713860124) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206032956583854226) (lf 882782499154460684) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 7305676342096147333132) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035244958226898321416) (lf 927836092177694764) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 130853629149326) (lf 1135002771930857512) (lf 130853629149326) (lf 130853629149326)) (node (lf 9224371956382669815962) (lf 1004413778987139114) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 801722100888240148) (lf 3187075) (lf 3187075))) (node (node (lf 7896026202252887867526) (lf 1135030262339436640) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 927836086473392172) (lf 16711622839) (lf 16711622839)) (node (lf 7315693605) (lf 1099005860212703327) (lf 7315693605) (lf 7315693605)) (node (lf 3326257) (lf 1062939679261065252) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 9003074050948594499626) (lf 4630683653)) (node (lf 10805813393) (lf 6420169582758764707864) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 8265096221399022469198) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 8560172030501967134728) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 878301993364799516) (lf 9003074068540780544074) (lf 11476787339)) (node (lf 58827831877675) (lf 6862972507520915324956) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916693) (lf 81370236190740) (lf 14295916693) (lf 14295916693)) (node (lf 136905775456441) (lf 7231952416195958210572) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10134659219) (lf 95662343831587) (lf 10134659219) (lf 10134659219)) (node (lf 1089971177395601554) (lf 113254932742184) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1024085) (lf 882803389875388466) (lf 1024085) (lf 1024085)) (node (lf 3408145) (lf 7231952420594004721684) (lf 3408145) (lf 3408145))) (node (node (lf 12416393367) (lf 6862891436130552741904) (lf 12416393367) (lf 12416393367)) (node (lf 138001260109979) (lf 9150539918246993887276) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449944167) (lf 6124985639985762959368) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 8560172045895129923620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 1062957271447273520) (lf 2617319431)) (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 738665112055087112) (lf 1695823) (lf 1695823)) (node (lf 8121131123) (lf 666609713886167052) (lf 8121131123) (lf 8121131123))) (node (node (lf 86321394720907) (lf 94562496643112) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403964965) (lf 1116978477548503068) (lf 59926403964965) (lf 59926403964965)) (node (lf 16577650839) (lf 828752497765449764) (lf 16577650839) (lf 16577650839)) (node (lf 16980599003) (lf 9002920912068589207564) (lf 16980599003) (lf 16980599003))) (node (node (lf 5704458261) (lf 963877534855512118) (lf 5704458261) (lf 5704458261)) (node (lf 1387172460662915092) (lf 1117009263874179112) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1843361) (lf 891820484734795844) (lf 1843361) (lf 1843361)) (node (lf 3375389) (lf 8560199058696801173524) (lf 3375389) (lf 3375389))) (node (node (lf 6107389979) (lf 981863889644093456) (lf 6107389979) (lf 6107389979)) (node (lf 1515681) (lf 8264979110216524578862) (lf 1515681) (lf 1515681)) (node (lf 66527500754985) (lf 6789140484234552836104) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490121) (lf 765703199339659302) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13745036271623) (lf 878297594512916496) (lf 7453367409167124955186) (lf 13745036271623)) (node (lf 127005875364007) (lf 1008889885857742872) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222141603906) (lf 1004418174752014344) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863572) (lf 7305649320498383061004) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9731956875) (lf 117658683621416) (lf 9731956875) (lf 9731956875)) (node (lf 1062944631225090188) (lf 94562832187432) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136354475983000) (lf 122606686961702) (lf 136354475983000) (lf 136354475983000)) (node (lf 1056891) (lf 9002749779680795328532) (lf 1056891) (lf 1056891))) (node (node (lf 954848893111279748) (lf 136352529055816) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1107986675685277862) (lf 7895990184446622285868) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1990887) (lf 1062958370959122502) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 765702099828031524) (lf 3326247) (lf 3326247))) (node (node (lf 86322065875085) (lf 6862972500923845558288) (lf 86322065875085) (lf 86322065875085)) (node (lf 125357547602052) (lf 9298113871936450363438) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040960235) (lf 9002758780282980319240) (lf 16040960235) (lf 16040960235)) (node (lf 3342675) (lf 8560172046994641551398) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155655) (lf 3490135) (lf 9002920926362240368678) (lf 155655)) (node (lf 10805813389) (lf 9150368766067990708240) (lf 10805813389) (lf 10805813389)) (node (lf 56630151028807) (lf 9150593962542034059310) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040943787) (lf 8560054936911655288840) (lf 16040943787) (lf 16040943787))) (node (node (lf 22541666230281) (lf 963877532305375248) (lf 9002920932959310135346) (lf 22541666230281)) (node (lf 1035927981061849222) (lf 9150539907251877609496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410953392339) (lf 666609717040283660) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147507) (lf 9002749775282748817420) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892706443) (lf 136350381572136) (lf 13892706443) (lf 13892706443)) (node (lf 91276186993368266130636814) (lf 1008900880973791272) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6107521051) (lf 1004411579695415334) (lf 6107521051) (lf 6107521051)) (node (lf 115457138689183988937637950) (lf 7748380189865518874644) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838921751) (lf 981901280086278228) (lf 5838921751) (lf 5838921751)) (node (lf 3825655849) (lf 7600878308063751618604) (lf 3825655849) (lf 3825655849)) (node (lf 1925283) (lf 1044946171204460618) (lf 1925283) (lf 1925283)) (node (lf 3309867) (lf 7453250307880231714852) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3342691) (lf 8707691958588081111082) (lf 1597587)) (node (lf 1237135) (lf 9150512881256066826256) (lf 1237135) (lf 1237135)) (node (lf 57729259986953) (lf 963886874261880904) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958119) (lf 8707664918298619166728) (lf 1958119) (lf 1958119))) (node (node (lf 83572548509828) (lf 954870333587488792) (lf 9002920942854914785348) (lf 83572548509828)) (node (lf 57728185999397) (lf 6715389547731715719196) (lf 57728185999397) (lf 57728185999397)) (node (lf 5704933397) (lf 1004413776973873164) (lf 5704933397) (lf 5704933397)) (node (lf 70926621122665) (lf 828739301008605196) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731956873) (lf 1008900880973791267) (lf 9731956873) (lf 9731956873)) (node (lf 26941055115281) (lf 1008906378532012072) (lf 26941055115281) (lf 26941055115281)) (node (lf 745557) (lf 122607894986800) (lf 745557) (lf 745557)) (node (lf 3285391) (lf 945837291111579668) (lf 3285391) (lf 3285391))) (node (node (lf 84626873552489231146975240) (lf 6420151563962208682000) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11585104751532957909034) (lf 1116987273641525292) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16443580645) (lf 6272523563778688778248) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 7453286336677250744356) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 1098976173398310960) (lf 13221568645)) (node (lf 15100813465) (lf 819738698689347608) (lf 15100813465) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 9298167936022699835476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 9002902895471056437256) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155085) (lf 927848736091652124) (lf 1155085) (lf 1155085)) (node (lf 102816082649227) (lf 8043564128240474112028) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704470204565) (lf 1004411578487455764) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712016057) (lf 9002839847275296391180) (lf 16712016057) (lf 16712016057))) (node (node (lf 14161207443) (lf 963877534318641198) (lf 14161207443) (lf 14161207443)) (node (lf 7852204083) (lf 136347495497768) (lf 7852204083) (lf 7852204083)) (node (lf 1826911) (lf 1099000916571226162) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 8707691946493453205524) (lf 3277077) (lf 3277077))) (node (node (lf 10268876937) (lf 8264843985735028801552) (lf 10268876937) (lf 10268876937)) (node (lf 2072763) (lf 8265123224305089069100) (lf 2072763) (lf 2072763)) (node (lf 16040927463) (lf 7231790284410349322248) (lf 16040927463) (lf 16040927463)) (node (lf 3293509) (lf 8707755005684329529380) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 95668450910254) (lf 1044946171204288560) (lf 9597689991)) (node (lf 125355869642914) (lf 783709902878392344) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893197967) (lf 122604673695752) (lf 13893197967) (lf 13893197967)) (node (lf 8389566549) (lf 7453151215494289850380) (lf 8389566549) (lf 8389566549))) (node (node (lf 6346382602072256233604) (lf 100066497314856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 8043735265026314502172) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711950551) (lf 1004411579561197604) (lf 16711950551) (lf 16711950551)) (node (lf 16846250171) (lf 6125057704176870785044) (lf 16846250171) (lf 16846250171))) (node (node (lf 117108257235091) (lf 107214866546746) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 1135024762163740712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 1004418178778546244) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 9003056024455457079316) (lf 3490079) (lf 3490079))) (node (node (lf 14698127515) (lf 6715389541134645952528) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 963865983540854830) (lf 614467) (lf 614467)) (node (lf 108807751456828358694338600) (lf 8560027915313891016712) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342667) (lf 1062940778772693030) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3244381) (lf 9003074048749571244070) (lf 1138821)) (node (lf 270351) (lf 9297978747454954586128) (lf 270351) (lf 270351)) (node (lf 98531217785703672605851654) (lf 954863182198407222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 828737101985349640) (lf 1941613) (lf 1941613))) (node (node (lf 79790579942186610048679940) (lf 1134996725959720976) (lf 7305793459875714990136) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 783712100156768284) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410819158163) (lf 747674510333100044) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 8560036924712169029644) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 783720904101576748) (lf 1187857) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 837765192095219752) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410684874907) (lf 1062940778773078054) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023647) (lf 6567806583544469602324) (lf 2023647) (lf 2023647))) (node (node (lf 12282175639) (lf 1008923977362178134) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136297) (lf 8264961094718503436332) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876069) (lf 1098989367538212938) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 9002776810074652622884) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 8560181056392919564330) (lf 1409359877)) (node (lf 2214830105) (lf 8265105194513416765456) (lf 2214830105) (lf 2214830105)) (node (lf 1477237857281671176) (lf 1135023662652096584) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040911023) (lf 7453313342881852227592) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885804043) (lf 1008913529116033048) (lf 9003074065242245660740) (lf 2885804043)) (node (lf 57727649128457) (lf 7822194192156302082076) (lf 57727649128457) (lf 57727649128457)) (node (lf 7852433477) (lf 1044957718492545036) (lf 7852433477) (lf 7852433477)) (node (lf 13872496543863466164280) (lf 1062926485121531916) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 720655664502898824) (lf 1116999921515298860) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1369121227708629008) (lf 927843783054671912) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8389353501) (lf 122608834625584) (lf 8389353501) (lf 8389353501)) (node (lf 3178761) (lf 6789203541226405904404) (lf 3178761) (lf 3178761))) (node (node (lf 10330428900450345598984) (lf 7822104113566684741648) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12550824107) (lf 8043708252224643252268) (lf 12550824107) (lf 12550824107)) (node (lf 15906676933) (lf 7231754255613330292744) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 7453313358275015016484) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 1044936275599491120) (lf 11074183301)) (node (lf 319523) (lf 1008889885857480728) (lf 319523) (lf 319523)) (node (lf 893003) (lf 9298276029010826690656) (lf 893003) (lf 893003)) (node (lf 16577880243) (lf 8560235080896750436360) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 1008895937198424092) (lf 15944059559941) (lf 15944059559941)) (node (lf 8633913990596238000266) (lf 819740898920677404) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12618104422856248672278) (lf 1044916484390510612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 8707745985290935238668) (lf 8389615707) (lf 8389615707))) (node (node (lf 7748434236364146507923) (lf 1116988376039227438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825508373) (lf 981897974504865832) (lf 3825508373) (lf 3825508373)) (node (lf 778319) (lf 1004411580903374904) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 8560172037099036901396) (lf 3375385) (lf 3375385))) (node (node (lf 12416458905) (lf 783705503087001616) (lf 12416458905) (lf 12416458905)) (node (lf 1417373) (lf 9298276000423524368428) (lf 1417373) (lf 1417373)) (node (lf 16040911047) (lf 8559955857719852957704) (lf 16040911047) (lf 16040911047)) (node (lf 3227975) (lf 8707773020082839044132) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 878285499884830736) (lf 1062977062656868400) (lf 11208351879)) (node (lf 30239724216359) (lf 819738699897421848) (lf 30239724216359) (lf 30239724216359)) (node (lf 1843407) (lf 882780300131205128) (lf 1843407) (lf 1843407)) (node (lf 139104664576213) (lf 9002677717688710758412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 774704907278172292) (lf 4832165923) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11611234445) (lf 8265123215508996046876) (lf 11611234445) (lf 11611234445)) (node (lf 15101239449) (lf 1004418176631062564) (lf 15101239449) (lf 15101239449)) (node (lf 8389566573) (lf 6789140490831622602772) (lf 8389566573) (lf 8389566573))) (node (node (lf 117108257235077) (lf 1008913531397734458) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669491) (lf 1135030259721961512) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 1062972120760156228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 6567788577942053109796) (lf 3227941) (lf 3227941))) (node (node (lf 14698111115) (lf 7822194185559232315408) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 7822347324439237607470) (lf 1663171) (lf 1663171)) (node (lf 16712016101) (lf 747672308155727880) (lf 16712016101) (lf 16712016101)) (node (lf 3490127) (lf 9002812839971183280166) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1044928579018031146) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 927820693310603280) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 8265105215404137693238) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726061) (lf 945830694041813000) (lf 15906726061) (lf 15906726061))) (node (node (lf 79791760605869320014209028) (lf 774708756306296856) (lf 8560181064089500958776) (lf 79791760605869320014209028)) (node (lf 57727649128487) (lf 927827290380107804) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929206034056162730178) (lf 1004400582834143244) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 6567806579146423091212) (lf 16712130743) (lf 16712130743))) (node (node (lf 26940249612297) (lf 878304193461829676) (lf 26940249612297) (lf 26940249612297)) (node (lf 131403384938639) (lf 981880382318559272) (lf 131403384938639) (lf 131403384938639)) (node (lf 999919527894007962) (lf 882798991828877354) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8658067553) (lf 8560054943508725055508) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159239) (lf 1117012567442522202) (lf 12282159239) (lf 12282159239)) (node (lf 8120639513) (lf 8264979109117012951084) (lf 8120639513) (lf 8120639513)) (node (lf 7047258149) (lf 1099000918718709842) (lf 7047258149) (lf 7047258149)) (node (lf 3211569) (lf 891802890870849572) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 9002956957358282653738) (lf 2483134469)) (node (lf 6509830169) (lf 9298275985030361579536) (lf 6509830169) (lf 6509830169)) (node (lf 5302214667) (lf 1117015860944044104) (lf 5302214667) (lf 5302214667)) (node (lf 1958121) (lf 9002839845076273135624) (lf 1958121) (lf 1958121))) (node (node (lf 10403029131) (lf 878296495806578716) (lf 9002956974950468698186) (lf 10403029131)) (node (lf 1400875) (lf 9150359765465805717532) (lf 1400875) (lf 1400875)) (node (lf 12544308434414017740820) (lf 738671709124853780) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130805) (lf 8560090967907697573900) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570207763) (lf 878301994572759086) (lf 5570207763) (lf 5570207763)) (node (lf 7718002739) (lf 1008908577555300392) (lf 7718002739) (lf 7718002739)) (node (lf 1024097) (lf 127550328922160) (lf 1024097) (lf 1024097)) (node (lf 3326217) (lf 8560090972305744085012) (lf 3326217) (lf 3326217))) (node (node (lf 10268893333) (lf 6346382602065745772560) (lf 10268893333) (lf 10268893333)) (node (lf 16845856939) (lf 7896161321232462676012) (lf 16845856939) (lf 16845856939)) (node (lf 15369543845) (lf 8707493781512778776584) (lf 15369543845) (lf 15369543845)) (node (lf 3440955) (lf 7305793448880598712356) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3416479) (lf 909834881834975280) (lf 1105927)) (node (lf 1368227) (lf 6715389545532692463640) (lf 1368227) (lf 1368227)) (node (lf 565261) (lf 1004379691844468744) (lf 565261) (lf 565261)) (node (lf 9224480056519836713138) (lf 9003074032256896827400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020038157) (lf 1135014318951071772) (lf 3020038157) (lf 3020038157)) (node (lf 26941055131661) (lf 927827290380369948) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134423) (lf 1004393987374891044) (lf 14430134423) (lf 14430134423)) (node (lf 8255135803) (lf 8707754992490189996044) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946361877) (lf 878304194132918326) (lf 1946361877) (lf 1946361877)) (node (lf 1387139474911428628) (lf 963886874261880872) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1827023) (lf 1062950674377728056) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 8707754996888236507156) (lf 3490073) (lf 3490073))) (node (node (lf 3959660571) (lf 927820693310341136) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 9297978763947629002798) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 6272631650169745866760) (lf 15503777959) (lf 15503777959)) (node (lf 3375433) (lf 8707908128071660404772) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13356032135) (lf 107212047712272) (lf 8707691962986127622194) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 7822257240352062128152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15034073232) (lf 909801897895477256) (lf 15034073232) (lf 15034073232)) (node (lf 139104664461525) (lf 6567779557548658819084) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3154255887) (lf 113260637044776) (lf 3154255887) (lf 3154255887)) (node (lf 15906218149) (lf 783720896249823272) (lf 15906218149) (lf 15906218149)) (node (lf 123159665344664) (lf 1098968476817285156) (lf 123159665344664) (lf 123159665344664)) (node (lf 16980599021) (lf 7748371182666264117268) (lf 16980599021) (lf 16980599021))) (node (node (lf 954848893111279762) (lf 117660831105096) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 135801968418983) (lf 783720897994670124) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 945864779774967878) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 8560036937906308562980) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 9150359758868735950864) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 7896161322331974303790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 7453232278088559411208) (lf 7315742763) (lf 7315742763)) (node (lf 3227987) (lf 7305793449980110340134) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 7453286339975785627690) (lf 1204363)) (node (lf 1826977) (lf 1116971880478736400) (lf 1826977) (lf 1826977)) (node (lf 1035945575395639430) (lf 8265123232001670463546) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135037413930598572) (lf 6789203534629336137736) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 684626317392527492) (lf 878301993096364056) (lf 8707755023276515573828) (lf 684626317392527492)) (node (lf 31339370061861) (lf 1008892084880736284) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206034056095482002) (lf 1004410478438940684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 8560054939110678544396) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035244966473436872716) (lf 954857689941966892) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 130853629116558) (lf 837769590141796392) (lf 130853629116558) (lf 130853629116558)) (node (lf 6510305365) (lf 945849386612178986) (lf 6510305365) (lf 6510305365)) (node (lf 3195139) (lf 828743699055116308) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 1135030264486920288) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 954857684640268332) (lf 16711622809) (lf 16711622809)) (node (lf 7852564549) (lf 1099008059235991647) (lf 7852564549) (lf 7852564549)) (node (lf 3375413) (lf 1098968476816900132) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 828760191729549360) (lf 4630814725)) (node (lf 1319069) (lf 702645109585575960) (lf 1319069) (lf 1319069)) (node (lf 1053962173398212802) (lf 9150539936938691559502) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679251) (lf 8707745983091911983112) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 837759151358033948) (lf 9003056058540317540434) (lf 13624270987)) (node (lf 32438747488267) (lf 783712101901647900) (lf 32438747488267) (lf 32438747488267)) (node (lf 134704470319253) (lf 801722103908155412) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130745) (lf 7305739392490930634764) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403094675) (lf 107214061240366) (lf 10403094675) (lf 10403094675)) (node (lf 1089973376418857106) (lf 116553870278696) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 696349) (lf 1004410480989077554) (lf 696349) (lf 696349)) (node (lf 3440913) (lf 7305739396888977145876) (lf 3440913) (lf 3440913))) (node (node (lf 88520954912905) (lf 702640711539064848) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260044443) (lf 9298113870836938735660) (lf 138001260044443) (lf 138001260044443)) (node (lf 7986815079) (lf 6272559592575707807752) (lf 7986815079) (lf 7986815079)) (node (lf 3178821) (lf 8707745998485074772004) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 1098986069003108400) (lf 4764803079)) (node (lf 3020234789) (lf 7895981166252251250712) (lf 3020234789) (lf 3020234789)) (node (lf 12322920488879339945998) (lf 1004392885984198664) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867093) (lf 6567707499954620760076) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95117487743115) (lf 107213926793256) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964941) (lf 1134992876326420508) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798001593970114710) (lf 1004403882979688484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 9002956940865608237068) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946329093) (lf 981891933365026870) (lf 1946329093) (lf 1946329093)) (node (lf 1499191) (lf 1135023662652096552) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 1004411581708681284) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 8707773011286746021908) (lf 3391773) (lf 3391773))) (node (node (lf 85232590957988797898440714) (lf 1008885487810969616) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1507488) (lf 9150422825756193669166) (lf 1507488) (lf 1507488)) (node (lf 66527500738601) (lf 7231862342004387381256) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539273) (lf 828753594659766310) (lf 3539273) (lf 3539273)))) (node (node (node (lf 22541666164743) (lf 878301992559493136) (lf 8560172053591711318066) (lf 22541666164743)) (node (lf 127005875298439) (lf 1116976278525247512) (lf 127005875298439) (lf 127005875298439)) (node (lf 102157552558725185994768402) (lf 1044909887320743944) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1117027414004498644) (lf 7453223273088327909388) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731956871) (lf 117660831105064) (lf 9731956871) (lf 9731956871)) (node (lf 1433647) (lf 927836086473162792) (lf 1433647) (lf 1433647)) (node (lf 136354475966616) (lf 1004400584578973734) (lf 136354475966616) (lf 136354475966616)) (node (lf 1056887) (lf 747678905225494548) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 138549404860488) (lf 1237015) (lf 1237015)) (node (lf 1107986675685277846) (lf 8264925065921484406828) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1892547) (lf 1062972120894373958) (lf 1892547) (lf 1892547)) (node (lf 3424553) (lf 6567806592340562624548) (lf 3424553) (lf 3424553))) (node (node (lf 10537361557) (lf 783705504831881232) (lf 10537361557) (lf 10537361557)) (node (lf 1026937276495052932) (lf 9298122879135705120814) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 765686706665242632) (lf 16846266603) (lf 16846266603)) (node (lf 3424597) (lf 9002893904764476096550) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p34507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43aa878c5a921e143de2d590f68efb16dc3be51ed809e43f287dc05121f509a612a826884cf0954133446d8aae11b2164c25905910b3612c82cc8597096416545158aa614521fdc3eb07f50fe61f583f8888f0fbc223444187de110221fc3ef087d1a0e12d8682892f0fc424b428784ae0a1a141c25705050a2612b8288859f096416750d7817a435a19cc25b06710cf612d833c893f0fc424f449987e21262140c2570501107e1f6841e89bf155426f434184b60d0219dc25b06750cfe12d833e85a30964168442187da108220ec3ed083910661f6841888370fb420d444387de110a222c3ef088912761f8849c8a3b154c28e45198aa6146228bc5530a2d146e2a9851aa19f0fbc86751cf87da473a8d7c5b1235d466e1f8919aa31309648c451eb8b6a457a8bcc25522f144d612d9134a3d3013487a510384ae440a263c051098d479e2d3867aa3cb06ac8f1c8170ea7211c3a951e185020a1c2e8831ca3bf18ac18e51dd807a0fda8edc57d0cf51dfe423877e900f207440347ab908e1eaa8ecc06f0459475e315863aa3ab021c70751b585020a0c006857104d13c0e78191b4880316bc20051d38c2a18642c6510783de441a8e8c713062e08b28e7c0770bae10828e6c109020a00a21fbc3e307ed472e00a857721d13fee2bf801d05093c1e0c7837e9e073c0c78384b51ff53c0e25684a91e0547260809108a15312d425690a8a38f07bc07e822ca38b16942f85197a32e3eec2538ef08ab715242ad43ff808e0ffa8e1c5550aa213d28e0c5cd0be146fe31386250b1946f60c7837aa377205c422c847108946e622584591db945c62db9170a36f1c2437d51b59e1a40242558ffe99ab33546cb84ab1ae546ce82f8f2d095641b28d8cb4714fe021c50f51af80960be487451ad843208840e951ab8bee02ac2b782c1104e1e263dd8788a353087c11481d2a34f014c20051a5802a007404e51a3a33246728d0c0190139467e2aa855109f146760358286a337154c2aa8496a33317542e88712a32f12c42518ef689370fc424d5195905a1cd64098734a32717bc3159166a3230fb42e5841ca31f095c2e68282a31b03dc186518b8ade09e43968826a313183406282cea30f16542f35183863618be317862d0b190b0e12880ab05853b6e76d918308923b3a8c2c4290b2a0fda8c1c44f1db73b6c22a8ecaa3030abc14a8e8e9bdb37fc70382971bd945fe6fd8e1b052e394a8becfe1053a416a8bdc25101660b0a135c25505ea09aa3e3c8130f8d45e62db805304d145de2da867a8e93204c3a4426580960992135c04b04d545d636284c5039205dc1e9867ca2e716b437c867a8e971eec3a5517180a643a28b7c57b0afa1baa8b6c5730aea1baa86ec5d721b945ae17a8ea8a2d31e043b5516781e21c4a8b2c3ed0aae155421051638d7a1c4a8b0c0b30581457e12a804f04d145768ae85a10b3a42ba8aecfbf0b323f028adc2a1052a3dca8accf95051e3f828abc14d093d0d9e1ec83668e631cc43e051558b5643a28a9c5ab05d6454602590e8a29f02ec220478b90be1e2a8a6ceeb051e3bfa3afc8570ebd03c636d86d90b1903b6076800f01e10a1612b8284a29702ec22150dd84ae43728a4c39d07bd451e3048443087e0084370858ca28b02ec22251438dc2123428c481b903a206a8a0c049027a00a289fc6d703ba0ea289ec6e72277189438951398aa61ba438943fd80a20ff289bc24b07bd44d632a814d067944ce0809131849204ba897c5c500ca10420f4c1e9005144b6048912b8eda1cc64288730a25304a405051278dbe1c4a892c80110be1d3a891c2a904c1448638e87bea23f0a8c16a8260a23b15dc2b8841ca2370ed41164833907e20ca88cc6a103360dfa88bc023001e0ff288ac6330e25444e32986e9067d1d1e41b8746a2231ad4389510f83061a2c0d786b1221b1d5c40e884aa21713140bb51098c560c7a883c6dd0a3105f62d5826682ef05f40088176814f029c17182e11b6d029e6d182e51bd10296053800d0149441635d8712827f0fbc09f51038b9a0dc40398286827f18340628442827b04fc09e822ca1fb09541324777a1fa1dda880c5570c6211b2869c25b21a51df62d585b521591cb6396877c8fc31dec3e9c8130fa51f2e42787e08e3b1c743e550ff8f9643f64278828898f0fac2634781909e1e023f1c7cd0fc51fe60c8822c8e4f1c9c3fc482b8b82103a390c72110551f3639087cca1f70fac26183fa8ef321443bc50f985ee3aba87bc5a70b523f02263c5b3098d43d61f585a907f9131e26383fea1e71de44288782a1e3130c877c3eb07fd439e8738e7b0b523a0a876c84f0eed43ae1f583fc8f0b20fc3c250e984aa09aa873c5ab0b6e3b32872c8190e8320e43a050e3847a03841054199832a06640144193832e064c01450e18aa6040c07f8029091e146428b86090885062e0c6818b0051437e36e81e70a31437603b82868d07050419e467d8d0615d433e5019a1b63a541739018a1b70b8c17082d51d41436673a8f9d05be3df286bc25706220b2286acfdb1f3e0b9474350d38282192c19e50d188a2115c84850cf83c6079c22250cda19a426422c9090a19b114c226909484c3093413050cb80de01cc11650c9809a1002863c04902f5431686290c7005a00c472c50c7a18a36ec01b8da0a18b00bc01a803b1b45) (ReplayFast.packedGroup 6 0x133a979c7ab0f6d4bc63da8822a0c34184212905aa5df0a947cd52ed8b460fda975d2eb25da3ec4150904ea5db0abc1548f92a5d7383c71982a31bb9450605c82592281052e1c8814aa5d30e440c0868d06d14b9e97382e705ca3e6a973cead05c63a0a972d2e51d4e0b8c73c52e585ce0b947c952e39d8a0b847d952e19fae41bc1708ee0a5bf066c11652dda5ba2f242928ab8a5bb148c29d8ab2a5b7066c26f52d9846e06ba96bc68b0d594b560c081831715052e0c092ca828f052c0a3822ca5a7121c27e52d18a6e14e42908af0a59f14dc29c853115d54b36007801701454b2e38c9249846e4922964c00d002e03ba963c1e5045949de0449276a533061c94c52c5840a04f2961c0b92583180c16652bf8c9619fa95ec32701a639d2920c1870d1e085c3d7836684f7042413d831e82cf059c0b78028866f0cdc19a87250e4e120a089c23924820482088c1d707ae08c408981fb022204540d3c74d0ea6069a089c7610eba1d4c3958113034d44d689a81eb06714aee2d6867aa573017413c529d8c624a72956c089035d44d689a92ad06754ade30582cea56b08441d552b386963872958c5370a862bca957c33f2226195428c52ad8ca61462955c1e102d2082a954c333227d4a9e0c3854d07ae1a3c1998367254b1ec438352a381f203dc5f952a1863e09ec1d0529f87e20fbc28b529d82160c7a94dc21502414a663478366a52f00640b9520ba41607ea927d24f0fd54a560f5822ca52706c4922811aa5231d4c3a6528f839205da946c04901cd48160859204a5171ca43c352898712492a943c04707f54a162da8266a50743f4133800f0ae60b32940c04524ff16c4874527d81f2047a93dc5ab0be149e60f081e3005149de0c081aea4eb156c8f181b0a4e73aa42248eaaa4e3113482e526f8d321c4a936c43324d7188c22f52698c9e1c4a933c6230615499602790e8a4c71c843b6526188ae114482b525f8c160b4292ec2f301d9496e0eb86d10755496630182ca8ff315543fc52578fb6206292ac16b02ca00a2929c10b08ed494615c83aaa49f200c268524d81120482925c239011249262ad91e3035d491e02683fa8c5b0c6418f862d059d49163a9873ea4871dd43e45241a1ca156a91fc78b0e7548f611381d2a47703ec23052398dd2147291bc61b0b1948d607180df005148ce202868f2463061c268522f848604ba916c575067948ae02480e8a45301ac1424fdd85ba3f72913c5cd050948962d783f8a44707440525221830606ba90fc5b104cd48760f3851aa437175c20f521983e21ba428d521782020c7290ac04504d1484e08091dea4231d04090520f8b4e17c2906c0452345482e3af8750a413456c050520782020b148ef52058c620c72901c623061948063f48460a3ff17348ce51fd8b9617c28fdc2f504c947e62d483f8a3ef1c9c3e251f581a603b473a51f3853a3e6a8f0c48b067d471e008849a8ecb1e243b251ab809e468e2d58268a31b4144824918588b23a9a8b0c23f07bd456e0338069045945663948762a28f09141ef513b802e0272894c0f90241447e02290fca1c33e542cf8f9e90cb12a479048639b52386c16f8dfe90c33ab483782df202d217e315831a90bb1ecc1d44857829a195419f485581fa4382428c2512355213e12b91e0908f095c8d1483fa2b6456241dc553238d20e601991848db71b6c89d483787b64632415c5fb22c120761f2882a90270fbc8a347ef808244a23dec597223d0c2e1ed830a85830944160443b87ce10ea205c3e5081510461f2841086d30f641b44279849e09e213bc24f04ed0c361ed830c860f0f6c183436587b20d921b1c3d906c50e9e1eb83a6861f0f6c187430987b60c22240c3e9090110361f2840c881f0f94207441387ca104a23ec3e908f912161f4848488ff0fa423f445f8a9e117a3adc7bd0eb51ec63de87b08f4b1ef43d247598f7a1d623a2c7bd0e89085e40e82168fbb20743f74743903a1d0a3ddc81d0fb91d5e40e875680171eec005479d8f761e723bac7bb0ee91cde3dd87368e53204c39448119026204239cc8130e711fee40987fa8fdb20e43f647db90721f6a3c8c8390f211ffe42387fe8f47211c3d14803908e200a3ecc8470fb1209e42b88548f6b215c3da47a190ae1e8240fc85f103d1cae42f872a9017217c405480190be20023f4c85f0fd11ece42f87b28f4f217c3d34825906e20ea0efc83f03bd203e41f880e8fcb20fc3f24799907e1e620c4c85103111e5e42887968ecf213c3b3471b909e1c6a3f9c84f0fe51c1e432870690472184383482190c61c1a40fc85d0e0d15be411856e8ed320842b74767903e15ba3b2c8270add1d8e412856e842f1d9c10b475b8ed2085a3a6c765042d1cae3b1821683bf1d6c0ef41898e9a0622005c72b00151ca6394800a8e4b1c9400547238e46002a38fc71f00151c6e38d800a875b0f5c1d643a587ae0e921d4c3d707510eae1eb83aa8a17152c28544cf8a9a133a266c54d099913462a684d088c3153c230448387d2120a200c3eb0801441e2a9910687ff0fac1ff519d84ae4672864c3eb2191469e1f591a684cb0954132517b8bf645ea8a7c3ef229d455e32a9156a28b0fbc8a251f180da4472889c25b222544fe1eb913e82fb09540be514b87de452a897c3e5225d0ff61f583fca287154c8a151ef809a)) (q (ReplayFast.packedGroup 6 0xac0098011001a0fac1f484790ed60d2471493a122264e6c95c93911c1639542b180ab09061ff400593a30b1a193c88a53a5a2c617c29c8c3491c52321495c82611caa18cc9348e1d27220a2c6fe53a38b9a172c6fe80651c8d4e7e19f83a3075e4e7a9d0c2d305ce0b6c72b8e0b0c064e629cfc7791c154e7620f8dc88fa31f4423e539b8c060bc498482cea7330ebc167539785760fe29cac6dd0a294e4e30182f10c3d4ae62cb826106920d3c1488e291c6e37f41b593910afa0a1a873c601088510e6306844485770134023805300a20fcc2d985af0b5210e415d4f65855e3e7a38fc349211910e600780110056129c2ba858f1eca0fa421c871e9e73073c732c1bd045910e62ba85730b1e10e479c8e65094a3bf47b082a905ce110c130845d0ed61c7491684631eb13ebe27f869509ed39967b48efb1ebe3994221876b08ba1c7491684631ead3ce622984a51ed1399615492b90f130d2c79c4439894a39ba15dc5730b1e15c40158011001e00341f490e705761e2421c8e6d1cb239bc126863f1f5e1dac38e87f32726399c2fa87670b82399420f84cb0a0611f29c9c4450886140422e847d245a132c20f8e649f5f0aa42ba858f0696098472f82dd1f86396a21cc5750ae6163c2b883e908b63da477d863f049a0aa421c8f57084e017c7d7872f0ed6024406b82609f5f170438e8767245a10d422e84431ebd10e6154863f083e132c1a58f39257210e43b58f5f0fe63ebc22244398552093431f83e925721dac3f9847d08721d9c2e18f0b06a20cf41b58f46a573098416d8f191f870ebc19f4faf8a0211f23c4c3e90e3f37446dd8dd31b4218fc12685750b1e0d2c1a88dc31b8a0cf419f836b07460ebc6de8dbf0b8617dc3b28778857715d42b98011001e003409b82bb0c7e1c7c1aa8de91b463ebc3fe8789069a376c19f83a3075e1de46eb4faf8906140422284531bc51c7e2ba858f0e3e3ebc1aa863f026e3eac1a685731f861fd43e684531f4e110c231845d1f4a48b62e0842700be103a7e1c4830a0211142298fa69f570d347d54faf8ae20d549c982b1053a3ebc7d9918b1ef13ebe31f81370aea15cc2b8922d067e0a741588faf25721e1c3fd84810906132c280841f088a3f0a95cd2b906d64baa7d7c42700be114c7d784450886140422e84830fa220727d7cfaf06d63dd29c9c5710b1e0d5431f81370aea15cc1a9833d067e4e4c3fe882f0902120c2658501083e11147e185c1084e17927e1cfc708a63f0a9c9c3a306be1e24396909d25720dac7d98779075e3e0295cc3a31ef21de41d78f6a8ef317dc16f82c28e3f18fc1f487790e3d462e1b58286a13b170c95c477986aa0d4c19e833f1d0a39e41af836b075e39c4739824f0b860a7402e85f723151c7e1a683551ced0aee2ba858f0056004438f8e871b720aec1a48eba85773a1c1a78ec71dca0aa419e833f06be0dac1d78e931d46170c02e82dd04f20aec130471f826e15d4015801107d2116c7ed8e57049a0aa41a7909d0692423419e833f06be0dac1d7900f207a170c02e80ab04f21de438f5391869e0cf41b58e36a6870dac19e50e78aea163c015801107d23d9409b90e721863f647718e5505ce0934015801106920d3c9c8908b21360dac19f900d075e0a3c02e903b26860982873c02b0022439c1aa8fd6a1cf15d49c9835521cd4e4e09b83e906aa379c1a683531f523ec419e833f06d60e8c1d78f771f16093c02e85f705be02ac94582c29ecb3d947b38ef91b9e39ac173834b06a24e4c79b8f45067e0dac1d183af1e123c5c14785f704c245a4161539386960cf479b539186920cf4845538f8d424b6a9c6c5730ae2118c20e938b802e110a9c4c037006236ba9c3c01f01dd0af6145826085771de43b64273803e03aa138c2bd0576093c138827322b14e162d386490d8219fa9bfc6f905f64dfa9c1c13b0c86120a9c0c5ad0d014dfe2d686010c3d4df6362867ca6f743b413b5379802e03aa9bbc011003e03a29bac30106514dce1738260a6e302449b7d1950bc94db62e085e4a6d701ac9af53698c92126a398c73107ed1d8e3e98762a6cf17ec3b2917aa6cb15ec30f53638fda20129b0c12926bf010c0e3809ea6bb060c96b935ba21a06aa9acc60122954d5e02f8092a68702ac9a1535580be0694049535386760ce42be801905114d362e0842726994d4639085e4a69f183406282d0a69b498c2f2534b8bee1d9a9a4c01121dd4d1e2bd8442a68b201c26847d18e4e1f42895d12b04c14d0e3948772a683175c03b8288a67f18048a2533d802e03a299dc6a509fd4ce6231813e88171704205533780da107a99ac5b307f14cce2d4931ea1e30144878533180a616dc877532f8b4e19fa996c4270b82017c20843ff8b660ffa995c4230b82461a994c4d3264f172c20f5325828605e2991c5b309820ffa990c575002209a298fc04721d54c7687292faa637011498cc5b504d14c5e0358280a62b0f5c368881ea487490c13044938afa1074249531384b2095c18d44938926137a934c65324d14c46346833307160d92987c5b323dd49ae07d926aa61b1c3431d530b8d16060c268530983e21ba428c5307846e022493a530581fa03fc014409981360264014530383ae4c0636883a8a5ff1a7c1c152fd847249f297dc2390ab54be6347818706d14bde0c192f58d16) (ReplayFast.packedGroup 6 0x35062e085c30bb6331c88a8c891946431c1a193ff1a81502e2ed835106a6501a9eec5db27ba16ec63a85c10b8650346c184c10d8a16cc33f864b1a820d24a05540d86aa502e8bc90c6a7bb322495c93dca81312d42558d832706342a629cd0703a201149db4c518aaa155c62991cf18a1501e88a90c6a80b341ca01c06b231535e66a091cf19fd342e2aa85571a16473c6bc4d4f8b6e47ba63ac5550aae1062631c5550aae31d48e78c629a0315542ab8d4f239e3402651c5550aae328a3c3cc8903921e1a397d0ed0e5d1e1e64481410f0e500602493f9841205ca3c3cc89198e1e1c9d28c9ea7bf160c2ba861ea18f15542ab93de897f322488a8cc70aa612fc646933f098e33ac2248ce29aa702e41664d438282082426290c6897f32bc2cb8c89198e154c6658cd3267e12fc9fc8d63007e128c1fb87c90eea154c99f85ad0df234c43de93931a3912fe25f84c52572354c1a18d4327ff05049fec209218d4ae636292b8a7f70a8c1548c66a7f3140c64485510aa61314614853118654fd639b87d4a5730724262919e897f12fc95c4cd38f0e327a665c4c71911330e1b5833a9913331c64493f519a64e8c6618553267e112466553f5998e32242a9855727ea4e8c2258cc2a7ef154c2ab80bb088d4fd68a78ccaa69709442c8934aa7e70cf41e05115a7d2331c88a91af191131362908c4ca7e312ec9c153ef9a36473c67d53ed8dde19a29f5c5550aae170c2e08d7e998f331c64293e98e2218ea9f3c0370b2e0b841518260a7cb170c02e829d04ed448e2cb9122a7c7165c1304d7f9afe473c68853e18c060b3a9efc5c30b82335e66b91cf19cd4f1621183f6a78715442aa81d109f9331e9e293c2997715542ab85c30b8232ec8e78cc6a7972b742928c36a78b4f2c9e293dd898636229edc5550aae170c2e08d09239e35d29ecc2af1a694f5e3a781aea7ab165421482a90bcd4f4e2aa85570b8617049e8cd05239e357a9e7c2a31a554f3602181c5276f01ac0514d838aaa155c68a91cf1b05100602884009b131c3c6c493b6a7974f0c26393c588a24f129e4c5510aaa4f1e0e384f6a78b115c6b153b187fe4ec49db53c388a2332a9e0c141067d4efe2a98557229d4ef64228820a77701942e2840ea7471c442a88557274611da392c7270e494ee624c919b003215f48b253b78aa2155427b53b5a3761ac29d9c8030e99443e1cc910ea753192c7e1c1411f854e7e17a93a8a38701b48b24d8983921b248e14cafa73e36242278caea76346a436291c2a6cb15542ab87fa9b3715c49b24d6b8b5e47ba657cd9b273e362465785af1ad532be9d88caf273e36248f78d6b889235aa9d8d39f08a236229d7c5530aae03143068446a75b192c19f53ab908a1ac29d4c5b522a14e9e2aa855324e54e9602884c302f1499e07d9266a74718ec9d0c22b043e16bc98f91ef025d4e7e2a98557087e11049cf8573001e43ac6b5539f8aa6155c8a78c85195e11646cd539d8dae4bc4954512b805a0454170912b012d4e6e20d8419273300342b890eaa7230c0413b52b98aaa154c95c53838c92466a95cc143093149ce1f89156a4cb16c490a521b85ee487a651cca3239e324288ac2f70b6249923c3c787190b154c2ab8c5b8c0210fa3fdc06d08351e1e2248457194d1e1617d80ec8ef34984939456f9cba3c942268f20881309141cf83de857701dc90d4275855e1792005c04700a60144008800f001609d415d8c5f0c9e102419f84511bc6110c2329268881311e498484450add0aee005835505750b0e03282768577002c023805300a2193c005804700a20aec1a88dc48577003c028804704ea0aec204800b0b4218fc9cb84a10056004400682c304c21dac3f984830a0211142818dca85871de48c582c28ef315f419e836b05870b0c6de4409826e01440238275001e04ec6e18c5b002211e42288dcb08861114984833f0c5249a215dc2d305b64e646df427580164e5c0238051057609d409b84511b950b0e1458dc084eb4e5c00582bb0b0617cc31f84a1008e014c028802b002200341f487791b76372c12685a1015a10243b5864f06a20cfc19e8dc507460ebc1b58dbf1b7a0b6c161826126ce1e1c13a8728881315ec2f983e90fe61d9c38d8481099610249ce4779a72e002c1aa8053008e0aec2b7c4511bc50aee0068011005601440298047057612842b7864f8c9e0d2c1a68dba8c9f370c1aa8dda8adf183430085830af618fc1f4833f067a0e8c2b78dbb1bd2375c09b835304a202ac3bc8ddd0f0e0dac3fd87291baa120403284cb083e37822b7c60d0c121814300857b0be609341aa85a106a2316c6e88dbf1b8a1de41b587851b7a15bc2e193a51b9d002e15d804700a601440158011001e00346e98deb190a1144726800b1cae0b9c2ce864f0ed6098495c8349069e39547148e37222a15ec3028609274944566428443088a18a48899163238237f41458e1c8c9f011c0288dd3026e014c6f593970942002c72b84511c9a004400787810fe60d24714864f088a1404241863d273d193e2c1860d067e382c1d187788017011c2288e4d00a637ac0288dd3026e4e5c2508011001e11e430084450a02002c3c087f309064e0c2b6863d1c524e6c9d08e0b05860e8c19f400ba72e003c02384511c9a1804222850100a637ac12680511ba604dc64284a10576))) (q (q (ReplayFast.packedGroup 6 0x8a224cc349069e4c8c6828d4b1a7e0dac36281d1074112062408499096212849c184a71acd126624c848109f20d546b944f9893212040a885550aa612d466a83f122ae0d246a344998902129c27c849919c612d467c4499894205442aa85530a1212d424c8cd48a1312842aa85531ace126624c9321233513e6253848109424e0c2588d66890312042508575233616cc27c4481890212840a893b109f312cc2538d96890312842aa855326921262057c7d30ee502a6017935480b7016c05480af0b2a151c029858f21de02bc2c98d830b2a13e2057c0af00b645e405440af8aae155428491cf0a8e0f8c24084a1015e318c41c87c10e4210a402c827519f914262a383e3090212840578c6310721f0439084290a1112062ed805b0152445424093312812151a240c05b01524cc42a383e3015e318c41c87c10e4210a4240850980b209d469744818bb6016c0549115015e318c2848d0b07d212046c185b50ad616fc006805322ca151c2be88390f821c842de867e8b7f016c05485db222a12046c185b50ad6142468583e9015e318c877854710721f0439085bd0cfe15f463a45bd815e318c21480590d4a1b148c382b11a0115ae2848d0b0956469c2a344818a12342c2ed805b0152445425685091a16155c2aa91cf015e318c24082af19f914262aa8553277112062a8855507d2120435284f48903016c05480af18c6016424085e7105a1f1c41c93310a8d120602d80a9015e318c21491790a8d02a62aa855719ad016e054805b1b06176c6c4856a8153016c6c180af18c6176c05484290b7902a602d8d830a1202bc63180590bb615a4240834b06aa0d4405487871a0116f62a384c30ad70d5464445698062165c13a82e3105e1dd489144818aaa155c6bf405b8bb6016c6638c890902328a284c5550aae34bc8e78cfc8903131495c85091a01016e02d83490151016e1a78d010d8a15442aa8569015e318c1a78d010c961b142aa85570902473c02d856b0ae210a433f84f98982151a240c64b22e6165c0578c6300b233f427c8d1104ea498c240456b815e318c01882a90b2e341c697805b06d644ac2bd833b19464fdc1d183af1aea346c3de82d522d245ea2b4c19f09f9151e2aa855727a114260248343015208240a0817a8a0b16cc86444f98aa2155421484f509823412240cd07015e318c01882a90b2e448c9b982d305ba328c67d80b9075e0b3c19f857b00324592057d365015e15ec2b885530aae12040948ca3087e4c7c6ba844d1abd12062a8855708ed08a619d81db875e213a0d0c209251902be2ed91c3015e02a42408d010342339c88a931b06a6360a0d0c0af0152120468091c31a0e176c0d08351198e32246c18d43194502be8e18d0700d608a43878331015e0dfc14340afa38602bc6298ce6815f0d2468385db279a322202cc5db0b76170c2e0805918c6470c0ed91151912431c27c80a9015e0d2c68092b91b0513e62ed85bb0b86170402c8c632386076c64484811a02502c6a084c51b0512068e1940483b7170c2e0805918c616ec68381a1218e485498d85751b060d4c1a68d0100b602a20d0c349069e02a4a018d00815f176c1a18345280d016e388822b1a0e0dac19e833b00320ebc18e828880b317042e185db19fe02bc6c18059198e44546448ca3218e0724024834b015205049fc40598b82170c0578d8327ba4f4c214803318a216fc2af85670a8e12d41a683f70f7e1f243e287f30e961cdc41280a9274e342c02c81370902058c24181d900b61774297866880b3170c2e080af1b060d3405493a71a164f749e984290066157c25a83f70f7e1fcc2b381530906068c2e085c327ba4f4c0578d83096a0d54863815300b231440d085470b7e159c21480330abe0fdc3df87f3069a02a49d38d0b09021344404875b10061f0439085bd0ad215ac0ed85090e36208403f86a70bd502a62aa85571af1016621480330abe0fdc3df85c10b8615a42b580590e3602a48fd8ca2815f33fc2e085c327ba4f4c214803318a216fc2af85670ad215ac2aa85470aae4ae465d84f9094212ec1fb8d0b0f7e04dc3f984810906140c28293db275e1f0c0d181a109a220243ad80590e3602bc9f747c38f86170c2e084f90976342c2b384a119fe4ae465d813727ba4f4c21480330abe0fdc3df87f30906141424087c90e6e1d2c3628c510b7e15442a381630a4a016c2ee8a8a8f87170c2e084f90976342c2b384a119fe4ae465d813727ba4f4c21480330abe0fdc3df87f30906141424087c90e6e1d2c3628c510b7e15442a3819f02c607d402d85dd279513e62e085c319fe4ae465d86c527ba4f4c214803318a216fc2af85670aca15442aa8547270619f427c8d0b0dda067c255813707ee1efc3e487c30fe61d2c39b88330902120c0b181d900b60aa486385b504ce0b4c30e861327d5016e04b80930462016c02c90d3a766134267fc5c10b8608a42aa870f0aae176c680940b1b06467c88a8c89218e13141a18d41239e0e048698cfea33f17042e18d012816360c9ee93d3085200cc03d855f0ace05440d291a9233e128425d83f71a161efc3e481370fe61d2c241852d02c5467e2e085c32816360c15893dd27a610a4019855f2706467c68586a5095650361fb87c10e4217aa9eec5c10b8616ec63a93dd1a02502c6c184c10b6635041a791a7218d) (ReplayFast.packedGroup 6 0x3ba8cac7ab25f145ee00683faa2ef3f5c8aa8de8a277003c89d516989fa13fc25c938ea2af2bfc8ab8afc9093495c2ad47db8fb62122316c3b5018218b28b2c3b5059d455e2028b02a2ab109c7e3512b8e323502891c711067a0cec1d88145045944561198d40a1df13844f850e3a3ca156a86fc40509a143261e3833ea18f0d347f54eb79dc639ac1a68eb6a13f0f4c076509d8aea15c4143833d1b7a37f41a68df09e6f1e044154f33841205da6cbc13d02e53626113812e9b07109c214909e9aff46540484d7984920f7a6adc3df040e03b26accbbf0cc22ef26a5c20902e6007c0734d47828e127a6a2c2af22fd35069da855a9a7305745574d2f9a5e156a358c68d0d6134d622a844f1f7134be40b868d2755349e03691909a4b403414a8e549a37040418c4d159a2a3ee42298e7a9a2b11642258e7e9a2302e40754d0b8f4e33d2684c219044604ba683d0af217a1134772472f8e5e0242682c129008203aa680c465229533fe0c1924899fb0bfc1964cfb80da107267cc23d025d33d642086ac99df005c1664ceb8aea15c41b5918b00320d02673c1e1029d2156111885499bf0f9c9b34cdb8a9a490266bc23724e9335608492a090a30b7c4284ccb8b324fb213ac59104e932ee97392e0995708d493b4c6798da319a2dfc1490b7d328e01b9372845316541144c9b81f649b264bc2552369315e16f8c568ad31a842b44c938062448a648c29d2139323601f938890730f8c41c482b84a220aa644c04522a9321617992c298fb154c86f4c6d864a0c8c46d4c6790ea0c8443c4c63802600548df4c5fa5d60a7c1568de698af02ac2fb82c098a7010c0e3817898a3169c36091c08b8f171c2e4871295171a341b348ab817202d418e48a9890e20ce0f38518905f0d3c1a98dea904b1c343858657237d124e110821b0415065600c819509251f162e7841c8eb701c4116474ba5d61d1e15582b125dd1cce11e80ff04591cc62e182768e1f1c3c1a583491eb11c3e7998355210919a6334908b06aa3cda334c34b06923d9a2fac429084a40020c6d199050e06348ec45bf844a16f6934833e89f3088427c456b84ae0fb42eb80f08ad312ec96d4547915222ac2c6435b86660d6a27cc23d0416438c06e818a897f02e416744998e161bea04cc243107602642a9929489031c6496b4229884647720edc2f301d500d642286ac805f016c2a885550bb600d424081db1ade00bc64484bf098a109c27b81c718e100be240803503b635bc2d6802f19c61be41a783491a9634fc362864b0cf5076e01a802f0902338c2cb824d27e2359c0ed84f900b60f9402c8547026e00ec24c82610ed615a468c856b193e4efc6b180b3045115ae01a848100b2016c1f284f903b600bc67185970a8e15a468c803b27e2359c24c82610ed604dc12680ab04531c6c02f822918e115a601d93f11ace1264130876b049a4ebc6b185f50ece18f43218d3f075e0cec1b5834f1a95151e02c85db191213149e48c71084e15a4695449985c634aa240c4c1090205449d844818bb6332a017c5db222a054424c85db222a12042da81db006a4fc427c805b1ace04dc98d8c71084e00bc2a38d4b034a4d54399874702c609ac0fc8c9e8a8f1b143e241db806a076c8bc931b18e20abc69541db806a076c2a3815109324f3c67145478bb6322495c85bc893313049d841db854e0ac4671932318bd00d60ed84990bb600d42b5870f0cd21cc42b5803503b616fc24c805b0846165402c8481007a04dc1fb87c90f821d2c390834f0bce1d6c2a347318aa2155464484c5278d1c3e02d84230b2a176c019870f198e322425f8c8d19664d34130834305ba325c9d48c928e1f00cc02d84230b2a120439893548cd3176c62b8c5f069e331a2b5c03503b616fc24c805b0846165402c85db222a4c6c240803d026e0fdc3e487c10e961cdc39093550bce315c0fc8547872e058a01ac1db055a0ac42b581db054e16fc24c805b084616542ed8c8d198e00d4240813707ee1f243a5875b0726058a0edc4f90a8e1c3c36281db0bb64ae464487c50cd2336c15793c318bd1f16388822b0b6a4c64133800d05d20f4418e91770afa0a123adc1f91919076e325836b067a0cec00c81da8e1f151c3878cdf263631b41578d268e1f151c1518d268a8f126402d84230b2a176c2a3803f0e1e326c663848107ee1f243ba93e71a4d1c3e2a3803f0b2a016c21185db25721d6c64445478932016c21185950bb6151c6469115090200f4387454780b6108c02c85950bb6331c01a84810a8d1f0e9de92d68f0f055c54f45bf8932016c211859527e201642ed8cab198e00d424083f70f821c842df85e48d4f200442045bfa7e216fc67782a31a6916fe98d93d918f9126602d84230bb616fc9cf8499191212fc95c84c519ea35641a193ff1a8912669cf85bf0f0e12643538cf489334e7c24c8553267e112467544998f0e4fec15382a31a4e13e424c86688f0f00f402d84230b2a1d6e240870f87ee1f0439080590bc91a9e1518d388cd30a8c1a48d248b7f183c2ed93e88b7b349c15782a318da4c6c66f456ba636319a2a3c3f70a134d443e044f989f234142a9855708923424642914f1a22116c64844f98bb64e8a24cc06b06d6462c2be833b03b70dac11581da845308ac1aa834f0692126468a8d5b1a8e01ac1b5918b0afa)) (q (ReplayFast.packedGroup 6 0xb6474b4035806a2162a27cbd506662f72949c23501a6055c949544d8e32156aa25c0d5155533d698a8cf4a88f1c5c94452e18a6a2ef2905c33d224645ee00f8019021940b64ff832113a90d868cf80a50c5615cc1b0832704be0c844d389ff011a40b41e283d305962824308863525c238248fd82d71b6d40b64dc80ed02ae03646d191ed1b410d868cf80a50c5218ac2b98b171346273c4eb89d5288e0f141e982cb13a6511415c83610c2240b431a8e08a05b18a42b886350c6e40e42138429206240b420c841d09c245ea1b0c6d101f6153c310870d2416277c38b855b102a1e2c3d987e9262a0c3c1d3846104da0d84198840513a2276ca24c19b0705511e315919f162e268c4da815701da0364a2385432889511e4e785730c320f1c16589d321b60ae439191ed1cb52c5e31586290e1618841918a4516222c4c11a808901f2511c54783d301ae046c39d87e908be10c421993d1162d511e07c82350e161884069815702361cec39e87e90ebe117c0fd843103aa076428d8b16a33f18a4315870b288e0f4c11f83df070a467ca209439289227b44f289eb0a6e510ca2687eb1006512c29e89eea89713b4270943f282627c2a24c6290c5618841928087046a2de429b9443289206c40d7815d03062dec2708b7ca89303e43a787550fd21d0422f93cb88a2046a8cfc3850c5218ac3858a4315fa273457b8aff233e08d423b94490fd61d4c0d881af02ba060c9e58b00a893326c935944b1609511e31580a501da511ca20943b0726055ca2489eb233e18a44f6862b13ca08bc0ab870b0362513c3a7875113f21fa43af83c724d627a40eb845103f5513e37689ed03621d3c3f4944d993649ac4f9944b88624f42a24c08701aa368431b91ed1b6a0a8c6d154478c5218ac5218afd139a2bdc546919f046a03dc06a8157023611dc39f91370ea60e140d84ef985423be2a22cb1d0646278aa21c9f5064a2dfaa20c9a5064a2952a1fcb09287b27dc1928b80a87726dc1928aa4a87327e41928b82a86f19a438784270c59397e31681151cb239bc1a58e5e9a73055c69c5435810e052a9cec3d9273950ce1ce86c8a7eb3e3c16b8e86a41708dc11a89de9de70abc1508ef29f53075c90546698cd23bce7798fa91fb14f4e9fa80908c5b4f4c3164f8184be490274ccf811cf20b5474c4f8185c20b5c7c0543183ae505aa17c2d71cf550b6961822ca857055c0d54fa9869a0d547d454298cc22f32a13c7d3058550966f3924f869638920add2d924921d3c37f815a900b493c23047ed880a504ca118805041e1fb423052f1a5e20e9aa11c1832826508689281aea827060ca09541f9f7a0a8471e541d83022a2aa0dc51b0a2a07ac24d54198302505e0ab920aa82b10143875413880a1a2c2684ef38cd23be2387c70f1de5482e117920b035550462028f4aa81f3c6c16a8efca817085423054098852109c8504fb78852109c7db540783be08b26bfc05f1afe4db2948d291035550160a4822ca21b44340d750cda19a3b1475e844b1d8138162d385a91c8137de6fb83011c094b4e96984fea80717142094f379e6e0982896c0311926109c02f912ca7ff066c1c053fb991a4fe69fb82609b4f369c74e84271d3d4fde3b7879906511f6e3ed86b2a6f74dec3b553f1a07240b421190309dc33b846db84271dad4fbe19989e8a163394c855842521613cde79b876aa7db10a481650e58472156c872811a8587171416153eb8fba11829f4c74f0dfe4f763d38368a7b7052496151a78d8e469a9ecc1570e2a4f329e9c25d0c9e374c1a48e28a7a34b6c28d403b807609829e7c9e90e161c444f3833b06663fac4238e24a54b4a9498853cd8d66212c3ab81b1836208340d653cb89c22c0a9e4c4ef160d4f1e9838afca0470ccc811485390a61bc29e1c41d02120c629dfd33100ee18c43e253bd85b23e029dcc2ad05263dda9d9c073050d4ec69d88e33052e37ca9d8c2af052a3fca7c6c2ab05263752391c7231f1939de72c834d1ced3e961a68ee89de73f24779834d1f49473e05b91cea75f02ec07553a3a7463efa0f1c1e303da0f529d4cfbf1d0a11347e753a385ca39ea9c4ca4902ae2a527e3c2e51f8d4e0e7bc82e51ce14dce27e93678ad20e829aac68d22554d462138e7ca69307c41e04d359a6a3f3c2248fbea66301dc14253219baa0a5c6f351a980e646a28bbd2e122ee0b647c584271f094c668e7822c9f1b3e3416b8e84a5df1e843d452e78b864f943bbc7770bc94b866f48e7385b2375a391c2e505b239ca316c64f1bd5085e33092d683bf088c316831882b7200486f41339c8e39542118e408163198438a80f90a9e08d4356884b10821d5c3ee8217262a207c0d581af08be04cc05886cf02ae056c03e81df0e454b6e0f881e707a91e9603a84db083d1c1e3d28706a5870ec419f52b9846e4ae2944c18125114ae634681810e32156c40b87530f56211495c52a78da24a9a95cca8b03560d3435652a19e9e12bc7b3435d82ba19941ae52958e2a19843565277a20608b293ac06b00d20e0a936c71924af08dc2ad5241811a17846f351e59ef63b9c1a68f6e8f071e5c3c151d9841203b28e7c20101cd352e0248d4aa387060492451b582ae4d72879c00d233509de87982768fa71dec3e9912ea3530dc414351a78d8a16e28cfc089011a27328cdc0b70402) (q (ReplayFast.packedGroup 6 0x19947f785a71fd51df65838a8d09de14fc58046cda8862c1a217c3f30c560d84204842f287e11d45e5442f8f761884315862906c209141ef838507360fcc217877d0b1e13bc1ed8bcd174a2ec44938b8f28521c542f0854f01f61a3413786ab109621043ee878b262a207c935923b061e1b342038cde8f770d841f993c9085d1df62778b7e885f18ac1b08409048a0f7c1c2839b0ae20a0c1f9842f0cfa13e43be87bb1ab22ea429e8b9e9ab30c94315857106c209141ef839b050617846ac826f0c6e403288ac1d11bf9356623a89e68f772c2c29e8b008efb2e945838b8f1776178413783f51ffe16a4806442f8ae20a0c57b8b7b16e62e0c8bf8b770bc20fd438a877d0d62212c3dd842f28b616a441f44f98cca35621f9c70b07e613e430c94749a5f178469744f986c2102427c8bff8a6e2f3a27cc62b06c209141ef83850c5251f4a3d83f30ae20e6c14185790aee15d42b99115078a05b419d84f917fe2c2c5c98b9b0bc209bc19986371fd513e62ac870b28ca4f4427c883b0885445629b8bff1616178488a547d8a6e2e0aa3dc6290ab211da88ac719172634bc55c43f386c209141ef839b070a10241f983d30a622e7c5808b89177a2abc2f0868d0e324452a3cc32515f550eea1d8a8ca8ef27bc1928b00a87350e458545698a9218845bd8b8116e6199438c83d90d1a1ab4420881f0a6a2a941e283d316ea1b445c143f38a6e14c45df436187e60d84a3d945486c30d8423a94770ad218ac53583f307a651dc2b4862b28f20c8451c8535149551e6534853514790fcea3b856907e618aca3c547ba8ee15a41f9862b0c3251e6536832114a551de2b483f30e16299430c94750ad20d841f98a6522d329741e98a3b0a6a449623a8a60979302f4166456986c211d42b448059876199461745698ad20d846bc83f30c521c2c3108635224a2f241ce867509c61bec5ff880506422d9c5aa9169165520165da92d517262f1407d8804979344945e4863528a951d633b86fa979315a431483f3224a2ffc5e4832116de13f43859471115251ce2908b6aa8e314e45514bc98e1618843868bcf179a2ed438c82370ab6205c40a88030fd2504c64d923b24d62f145e484030862121c28e945d8442137a892c6350e16449427f86710df550b60ae8a98a24b15a41f9912506422d7c2988b6ea24b2efc2988bcc97ff2ea41908b488ad318ac1b083f328ba18d423a8d79070a18a43858569073a19d4271942d0df62fd46048b1d17ae2ffc04681812466449496c542d8e161bec5f645698c560d841f9945d0c6a11d46bc82490c5213f42ba85710e161c341d0819b285a137c2b484870df630142908c08a8db2fa45f683d30a722afaa30cb7f17060f4c29c8aa4a8bb18ac1f9836108ea18d46bc84ff0d8a517429884991811517638586fb17f9502607d9383830e20128bfc6610cce2fea1f9c36108ea0fca8b4c0fb03022012535ca4f064229aa891c53b154140ce219903287e7448c1f9862b22d214dc5275169864214dc535512386c20fcc8b486370c6a18ac2b88d79073a0a0c891832128c20234308825f22fe04a488f9383052e3f5a891cd79073a448c31594090a6e2c9c0c086110c522d4407d86350c421b144028b6309c62d6c1fa815d0cce42bc87d8f68900b10143478804a81314dc58c5169a2d218ac1f99409064214dc6035409a2d24d9e29b8b6ca34f13f4a2e84fea2d318ac1f9836128da18dc31a86291af20e841c282490dda15d42b8870d09fa13fc0cd942d26ce45a48d3825d21fa447c006828507060cc438a866102660d643d0884328121acaa16c7110e1a4cc420e8383003201c4a16546f968e0c845f5546da2460c84a30c53717d1448e29b8b4487e70d8423a83f2a13b354c6f6c2cd017a04ba1f9c63706c20fcc314862b0ae235e4a3091230b6e16d48f6911f21fa003400882850f8a37b45218a5514c60e7452b826f213a0abc6fbc5f51ff937b62b983610c5235e489190fd001e110c31582cd001a15c4142911f23f600448f685b50b6e0fcca3086370c6a37dc3158571050a0e749b9808d1bda14dc5bf8301213937de5848b81011a37dc2288edaa247448c3ed546b8302519aa34c2a328c70a2c6fc512386c2092431485710e22448c67d841d0f4a0034038822d282b466c09751238c520d846bc9461070a092431b86350dda15d48d385b321f645a41d09373011a518c09392872246138c96a9467176250545e054678e2e4922a32c52b0a6e2f1aa31c62b0c6e4dcc2b882830b66518c0468d25054637aaa31c62b0ae20a0c31b86350dde4dcc046917ea6e714dc5835169873a45a28d3c5b9234e4dcc33e54618a6e2e92a2fc4b909bd0fce1b0847507e534be1198d2e87e70d846bc86350c5218ac2b886210c6e1f6c3f683f3223e43f400682850cc214dc5838ba50bc234923edc53714c10fce1c287150fda16e41f986610a6e2c1c5d2808d0bc21f6c9f5c5e1085d1fb61c287150d4a1bb432c867d0a6e2c1c5bf8bb1174a03ec04687ed0bc22f0435993671096100c9f5545d890e4e3aa2dc2af052a0a847bb5459814e37a46a9945785aa382286dd42321dd1c8e86d8722a8ab19dc24c53cb81120e5c07c823502ba06c43a787550fd21d049e5926aa8a70224a1150238572408a9add35b0d5951461d782ca9d7318a423b48599d72) (ReplayFast.packedGroup 6 0x1984454848117152e365c9852317192f5e0248172924308dc5eb8bbf12422e4a5ebc5490cc214cc5c4917f172924860c0868d12412f563038d52967346ec19a4b33a60a08b2597c41d271d2c8e1c892b893f7156c4fd8816963f08d4a294b1b870a44da587d1e30351247e0cd891f271d2c3600a802301dd281624688329403058406a8e6e93fb061c86f49fb908a0d8432c92d692430574332935a923f19541c14657891a195a474c48d0a292396024817490f7196432b48598672195a429c92d125e163241dc929125616323cfc91f124216323b4cef30c590d8634781870e161c3440187ab06c11cc63458183046e156c9248817055e4eaa36acfc5084a3ef2369c48909fd133e0ae84ce8d6712249c746ab84b2095c68d43f383020e14385870d0d8a139c0d88ba10e9e1a3c1f944cf8cca4f32203cd3914ba058451d43f38f4e20041b0c4cf253211e41988656866b1acc37f86ae865b21ec43c858c8313317c15592ea830b079c24e4061821a08b201ac3610c5615d42b98409048a0f7c1cd83f3006a18641e382cb067601840c48a07030a0c84383418980c20d8412283df0aea0e6c01a83c7067618ac2b982cb0c320fcc1c2870b03120c9c190825f065a0cd420385e10da61cc41acc3330d1a0d64355879f04224f22355c3590f3e1e843d9884307521bf435546d3878e11d45ee440788ea2fa219ac39b08ea2f52196c3d30659062612283df0aea0e6c1e3833b0ae60b2c1e986190312214c19a883b08ea2cda19ac39b279d062658c8a8f09de14fc58a406186c209141ef8575073600d41e3833b0c5615cc16583d30c320fcc2048061030a0c8429c8aca830b2c6c594883b167101861f9818506421c641b0824507be15d41cd8035078e0cec315857305960f4c30c819f0c52163c310885900c220ec5978361048a0f7c1cd83f3006a18641e3862b0ae60b2c2ba833b030a2164310858f0c52067c1e98719064201843468385152608cc2ad88171006211491986ad166619942728b3080c30f6c2a48a91163e2c8c47488e504660ae40eb80fb0ab620543c587b30fd21cac18783ab074a48ec03086d50da60cd4203840503121da242cc321164220ec596485386420c8c4e889d310770ae4199902305c60b947bf82651d2d06161f986210c5618a41b0824507be0e141cd803507a60f1c0c287190c32097c41d85e110a61a3435888410f4e3504106823315160ccc55e48538a722aea41dcbd117b21a34199883b06b21e7c3d087a710864c4414b86aa90771c2c398c6590df50cb64fd89fd066626e407680d910b1061638c8b13161e2c3454783330d1a08cc41d832d0f2a43b46a0855b102e1eac9888367030a1cc241dc2330e3203e40698b1125f635048728815084e480201ac3f30c560d842048bd7006a281c383832108ea2db2383c475180d00d6315836117ae0fcc01a8327064209141ef839b0c5215d42b988530e0e11d460447078ae615d4315862906c209141ef839b17ae00d41f983270642097c42983850c4220ec1e284750cc21c54a278bdd17e22f541ac83d70da2153c3468706907715cc2ba862b0c520d8412283df07362f5c01a83f3064e0c8412f885307aa28042f084750cc21c5412283df07360e14385862117e22f542a783d90d1a1aac4208843103e1e84367835918020cc496d83c11aa60b3405e883b037204ba500c543157d214e1ef83850e16188490589ff141227ec50085e10e2a19841ec868d0a9e1aac4209315103e27f43678a0525b60f0416680c527a100d6315836107e62f5c12283df073618a4310885319be0f149a28323070a198497893cf0d1a184423a8715166e1b4401a86f0a79f11d459352f18e2a0f6c4eb89d113a6153c34682b90da20ccc9784cdf87e62f5c3158cdf268b2dbc23a944499bf0fcc1b08bd710a6337c2a18475153d34be20281872689337e1918b1d8a8626d2429c62b048a0f7c1cd86290c422c4c5868b1d0a9e1a3438a866119be2a3c1e28b0f0da24c54308885299bf150c58e4bd787e60d84204862b17ae337c19085371815337e315836108120fcc5eb824507be0e6c2ba857316362dc4594853b15420f14165833b1672184431a902297af0fcc66f83210e320d8412283df07360e143158d2f078a14dc5f68bd717c2178434686b106663504420820d27931e9c545517f8d1a33d2697c3f319be0c8438c8361048a0f7c1cd83850c5614dc5f68bd71a5e2b3266fc3f306c209141ef83850736337c19187190a9218a42b9870b0c4245fc9e483c50a6e2cac59d868d273a2dac0de883b08864f429e4c53728e145fe38c85490c561884a2289d10cc21a343568841262a14ec8bf4cdf8e3215243158621161a2c7434686610d5a210498a853b19bd281e9e483270642281a9e4cb1b064627828bfc9b5078a274a6accb2b0a762a4266fca8f078a2c3a5ccc53715451eee5af853b153110be332866116bd0fce315857106c209141ef839b050610242ba842f0c320f4c1e3833b28aa0fcc5c08b0917222adc5cc8bbd04de058419981c91e010fce217861928aa0d8412283df07360fcc21783d3078e18ac3be8575067615c414187bb124e0c9466f85e122fe19946ac85a70b6a516c23a93cf04de279a8bfc47528ed337e23a89ea924f2dec29f8aa48f772dfc5d28b8f172e2eec2f0826f0666))))) (q (q (q (ReplayFast.packedGroup 6 0x1e841ab46a785c60b847364507891a4c2227cc0eb0e45133636984de890319bc27f43f3a5ca4b8a1b0c2e305aa3c621aec237289a20543d98817108a1e8c1cb866502ba0d7435690e305aa1c0495a432da89a1a2c9da41ad846a0224240415b865a1024314832d0c56467c0ad81ad09da35e41ce838517622dfc5838ba5171e138c1378bc125f21a3c69787ae835b056c8cf9125233e35e40ad919f0c4e0cb43158035073a099c1418361099a0fcc27c808d073a0e1423a8b7f171e05740c0826f035a1d3c3d3836306662e5c1e283c7156a15045e644f988ea2eea1f9c32d174a2e7c5c2815d0d8e516c1f944cda33e056c23a8b0686c3189c312803508ea20ea0add19f0c520cb43158621099a056c52a8a5b14b2138c6bc839d14be502452b415b9af20e14196839d065a18ac01a86a702b606041ec82370a92189c31486250c421abc13784f9173a1acc07d866d09c62e841b087eb0e9a117c0ea850722862e8a359c91b12321632357c6a716ee0234357415b8c522e145c3808d09c64b540ad8b8a8d4f18a43108afd15f21acc2718b02899b467c2668a5d22d214cc53244cda33e35e431584cd070a14c435346af8ab22dcca3594608d4f2c045bd8b9f171209bc27cc08d030249249f492d8899b0e741964481880a060c91d87eb0ea61f6440181a9085612ac266432d89f20cb424084e5178618a45d9862b170209141ef838507362c245c8826f0d1e061c97c87af100e437c5d345698036107227cc62b065a09141ef839b0c4e0a0c314803504ce120431084e503a217c420c85690d4e1abc27c86b395ee502457f46af96062df4a2d85e104de37e2353cb8715f22e2c202945b0bc2390a2b4cb8516ee2bf4137945b1bf20a8c6ea44f9a8b61784a318de6890313e4359848089f3120423a862b065a120489b8627006a17c41cd828304ce13e41c286210cca15a41e983c5287213a435345698c560cb42409137073615a43468627006a17c4141826709f219941c2855928761b34357877d124e0c942f089ea8d9b18ac1968481226e05841cd8569070a210c3d0835b125e0f1c496456996e62be419289e689f32dec5808b9f171209bca2d85e103a237e2240c627065a18ac01a824507be0e6c141826709022f2c5c08b09048a0f7c1cd8b9104de2ef49708ab707a62f3c33e86671ef60a8488a4481865a09141ef86cd07a613e41e2848107360e1431486210ad22ec45c78bcd172e153c346871519e915a6196824507be18ac1e283d309f20e6c1c287190ad214cc5858b9317361a341378d0b26211b361968481006a09141ef82670c56189c1cd828307360e143668ab5154a2a34553871904de1a3433286ad10821e9c9888aa9078e14cc55c46cd87360e1433281610d9a0f1c29a8b7f160e2e3c5cb826f06b64bbc98846cd82c2199433e8535160e07243664481848a0f7c1cd862b0c422eec5bd8b011712152438c83db04de1a3424083d3078a2efc5ca86d1254912063158b7b048a0f7c1cd8b89160209bc3148bab01f600d431386250f3e0e14557823317121a343158b7b07b61c642a4870b0c421c3429d8bbf078e2e540eb939d06664c4466d8bb90f4e2edc42084910d5a44d443d432d89020cb43158475180d0cb619684810d6718ac23a943e865b120419686b309c244dc1e983850c5211d43e18bb513f22f1458f8ba88f8718841e29137070a18ac33086a78e2a24bc49883d70da21a9a359c48108ea0cb41e9862b287218ac29e8c5e8d4f15343e1432d89021acc35384750c6a126433780350c4a189c196862b11be24aa497c9e928f22dd2353c6b3090244dc1c28629125e2aac5568ab90e2a19842708ab125ae1a9ca09492f890244dc1178385090218ac23a9439125e1c548da862b09c224c64f88b03064a2df2497c66128711ace240892f02ee18ac31283c70596189c89b80350e1a0e84359893108ea50ea498c2671a7244dc23a8c5f01da199449846b38cfe192c32484fb03361aca498cf1b1dfa24c41808f0d06d648a46e98e5f05422732498ca0113c924be24084750c5650ec62f892d8a8250e2495c6270c4a18ac01a832d18da46fa412c43303ba1b5c89f850b08f20cc4412492387e20fb49c789228fb70dfc1be8197050912062408a610fb60f4c29c8a3a91d310c447447db89021f6c5324481890200d4497892d237e24ac1e98ab712624b845e5492b89022ffc5e546cd9dfa0a2c7864481806a12044958929237e1b3427f89318cde1fb638586350df51b3636684811af250a45e6803504ce2c1c31386290c56188431b8ba50bc202343f68fd91caa0a2c914900c9243066c24486b387064cc49c744818d9a1acc6bc8719070a1c2c490893107a61202498d2b90a722a9a490c7190c4224c41e983c5124124c611b8d3921c606045c48535154d1f0e34587c28d671b346bc83850c4e18a43128237289a20543f480350e3218ac310853919be0f4c27f853717062ed4585893124761cc420186b3178924c649889330b19337e3668d79070a18a411b944d102a1fa438c862b006a18845468aa5155a22dc45a873101f611848df8ab108061b4c9c746cd8c561b3474b83d30a6e337a46fc911064a237a636cc6d121d3a5e31585392875337e315943898bf51dc5bd4c07a882290a5c6c66f0df5120611b855b2572205c5c98b8d108a) (ReplayFast.packedGroup 6 0x2c76388814528092c5e06089fa9093066c27e442d909210b2576caed2562313a576d2b118992b8e2e7842094d73eac77d45078a0e19a2500c64b067901e607f807893ff170413a49fd8e22365a4fdc60705a1258600f833e9263173c20c492f84363622496c0ff032e01e2495c25904aa0bf2493c6050885124605b80b504590cc61988245092224860e883de892318ac248491b8e220c4c18a94068da71b4c19189d891d31c443598bc92235237e006800f021921ee0a483b1067101c6038841c89230cc424886350c6e21ec0ad86251aa600d412282670c4e18a43888481099a106420e8191001a005c038931890f7056c01a824507be099c31a86250e221c8c35982cd076a02f4732448189020c8c81648598d161014a0584d0904b00d4133449188ea12423e1d4571bd11ebe30382cc8f530a547bc82d91ed51abe1999298899b45dc16a82e3207240c42138e08892300d431385f10c560cc40ad8267092235e4a3781d10c4a189c3158629048600d484e84cd0d5e1062248cd7903a21ea40c8862b006a099c312824302b61c3484e86af09be133442c803509ca099c315824302b618d439181250ff208048cd87af18c61494248853118511abe313862904860fb420e800d002e006c07f94150d5d1ea66bc81d10c52189c20c862b1af20e6c01a82670c4a090c0ad909d099a1ea43e18859070a18ac121815b006a1c4431a8723024a06f4116919b0402318c41287ae90b32d141908be8904b1c6411989fa8f872c841908bd08f5f2a541908abe899b056c01a863509991ea65a0832117cd1df6060822c899b13348f78722899b45dc16a82e327e10d5e0fe80ee86630d5c23a815b0c560d5c6bc82490c5200d4388870d04ce0e8419883c70d6618d427e872303360494116919b001a318c3e284cc8663056c31583571af20e8401a826704921894388861f06620f14359872301c2466c09292df09f90cc60ad83310c5629ac3be83210f4328e429d8a528efb14dc53646578c0a452a198c15b0cae0c841ab83310efa0f4c5b8847526cd1df6198815b0cae0c841ab8aa108ea14e45b64707828605ca357c6290e221c348df8199032a2cca32bc62b02b600d438586290c4a0cc44a8894f17e646fc35783d3078e2b2c5ef822f02ae075c06c81fb0eba1ecc405853f17f619bc412865718051abe19883570c56302c29b870686630d5c23a83308caf1234883877c8a0f196419a43578a0e0d5c0ad83230642268a283c62b06ae056c4d3832714890d5e315815b06ae141c50343578c560d5c503815a86af0f4c31583c70d66056c076865706ae0c8c19089b50a7e276232bc15b006a18d43f687230cde318c874450782b60d5c19183210c5600d4a2282670c4a189c2f880a513aa2c741e2861f0d66274c3918611057247bca2c93ed207112064ff832716210d762708be686af18ac0ad8627006a099c2f880a506ae0c9c12f924113fd0d5e0ad8b17139d0cc632b835d0a0e0f1c6bc83850c520f4c1ab815b006a1c2c38683310d5e2b4446788d115c62b6c56a868d066646fca0e87af0f52201c3da89fd25522bb457781950902124442c46af82ae1e840eb84ff0d5e055c11786290c421c344b08963182a46fc06c81fb282e1d740bf81830fd2305c91d84890806137a3d0c22f0c520f6c606896d12de30740c091bf0a9e03ec0d5874f0e5607540ec8c1f228613fa198c3c70c520f4c0ad832107b618843868b51153e2cdc2a780fb045e055c15c81d701b207ec3ae878b0f660c3c1d283310e5609b40bf83828caf18ac1ae85071af20d5c1d08719046e0f1c3598d79070a18a41e9815b064200d438582670a722a5c54988b111660ae48df865702ba2a64337855b102a1ecc3f4880b104a49ac4748a9c8caf1c6432b8a9902ee1994774940f05c61be478c4657846e189c386855b21c6205410881830f662a6c1d283311241141e1ab850706ba0d5c1e9815b06460c8429c89b486bb18ac1ab835d0c5218940ad8321006a1c2c1338b6f16a2240c4828661237e1e7c1e286b3166e0ae432b8a050c3e10fc5b486112065195e5ad867d0cad1e7e5b787318a862a7a283c15b06460c844ef435d8c560d5c29c835d07aa1acc0ad8321006a099c29b8b3b0572141c33e8b5f085e195e7c7815d05c2503c1048ea28a0f00d43138625121624342c6870b140a51ca1aec15b06420f145cc43578c560d743148bf10a0e0f4c564815702b60e5c1178035129a189c312894b0b1a1c2c38683c704ce2c643598bdd04be075c398866f01b207ec3b0875d0f461ecc4058357104a0cc432b8c008e632fe40bb86651dd2503c16c86f91df50d7628383d30c5614e41cb835d25722aea1aec50707a618ac29c8629072e00d445d86270c4a22e42c687190dda056c1e38267151e2af41ae8731158a12249c7946d0be233ec7c0435d8e320d74561474d8e9a3ba23bec4430a291d3616c8efa8a0f00d431585070c4a1d344a68627129616343148bf1159230240ad870b04ce2c6412f84ff140a187c21f8c010c2210cc7e7474d8c56141c3138625006a1c2c27f853712aa254c566858d140a1484602450783ea18ac01a83d50a0e1b362a18c088a0f14d4366853b12aa254c8df85250a0e3012369ca03064e2c52366c53b17f91ace30382ca8d5f0ccc0ab8181045e06aca0c875105c2)) (q (ReplayFast.packedGroup 6 0xb5499e40ada076395485682d501590ca69f082a31056382c72680b30bf60b541608783065120ae2cb93e1267a0b54751878501d608240088f1b0b7a0d24812471fa3ae486c315871f1d0e22ac6b590e71f8211247e84795820a0b3a38fc4571f8211447e885af105643aa056c5a32679014e7288f37226e18ac2a8863908de11d49a290b500a61c7c18d831d25e2173408485ab050e3f6c1cd80ad014a395a38fc1531fb602b49118e5682a70ba40be40ad8c560bfc2d1933d05a60b8477288ab01da03ac1e28209002216f438f8f6880a70f9489b82ff215e4ccc8f485a91c0a3b9497883fd21d6017c0168115027e3da402990bd1fb602b412682a105c20ca43ca879b0e361cd40a9808e9ca33cdc89b862b05fe11bc23a845526b643dc2ce82e31ca143de89b817d21ed4d6e22a846f226e18ac9ad936721ef43dc7e092f123d204fc74384531fa14d9e169845508ea3cdc89b82ff0b3a394699e92231c0b381472091e907f243ac6dc800b0972394299ec03126794d6e17485ab25e14d168c885cb00e201dc884533d85424fe2998c5cd050d4bc618d831d00de17348e0839d050d3cde79b91d725e2169c83985a908aa417a978cf3723ae44dc315855125e21b0c99093198cf61bd497cc5c70be14bc679b907323ae4bc482f91e908b63ac2978cf3708aa41ca977c6c723f93cde89b862b05fe18e423792ef06360c740378223044e041487392f91e6e1be498c92f1050d4c8632386450e254c661258551073a0dcc33d864723a14bc62be906b8cf613b43404f37a5f2486c838906b20364bc47cf8597263e35ac1fe8e1d1d62431415482db1e6d4bbe237813f25de4be62d685af20d64bc6224905ea5df11bc09f939307a64bbc37c8eb108a241aa977c3d108ea03b2956c5b50d01480e36f83c0a39b05a40b891cc9fcb03ec90146918d261a442c64fa585de484a24ac235255910f621e846c812f3e947bf4095892a1472000c09700020252148c2911fca0a9c14d8f6ca5c7106449892df8ba61c4a217c42f25bd4b860e49136a5430aec18f8631126142a69898029239a01ac18f4edb9db642a495052df96ba199c5b84ff385160a7c7f952338026006c050430d8c4649ac919830c83a7063c0e94edb9db642b22b4c5810ad14b0e2be80708523413c1488f92a57301441fd52b18c1210fa952c44f1c294906385863aa47717bc2f680f0a4671f743c9520b805e32ba651c2a1194548062139370a3e7294404489e0a3c73ab416d9016a0cf416c756844d20cd406639190189f57168c7d54cdb8c1e336a8dac3912839247e350891ea367188c91d41958d320652651c59d194528163708a04a33f1b7490e51938d424ffa8bfc5d7266134063028d00866f0fa419b51778bda464a8b4d04f2092108c8254fe59fca0a347cd45d18ba24efa886c4690f890a461488fde961f08dc58750d9802200640515019a1b2443480c82db1d5d4566009801b0145450e03687c4a27f06e411650bf8b5e4c7a77bc06b1ef13b6e85f84ab1ecd39967328edb1df9399625484b51ded21967328865236544d689a8f2d095e3c8289ac4b30962417a59ac1d903ae2cd2892c101025d40b62e882829057003c87347658bf61d944154e43a05a390a88dce0f209e0a747ef51159b6a0a6c6d2509d848604bc080909c9bf74454729829b1bf5445615882992015443686c82dd2031438657c8b071486052c58450d39c360aa47ce50b39b5a10a475e50aba09e41242148e0ea14b02340d74db19b62108c6da5061885210948595039a20e439a819c4af09463942818c06522b140b6a2d94692641408e1528deea02b16848394f779eee3c9c6f38dd505363772793cf27054e0a346fc4f279e4e38ca7bbd01505620a641528f76a02b3f147b8829d1f613f16154828f1fe53eae2cd85951fad3e062cb859d0b4642aa7bcc5d105093c9e1488df29de743842d085a320bd12b62568dc71b9a12a46e944ad895a12d42558e50895b39042568e3a9db712ac7ea4e439daa38647218dd89dab3b548f98f6c9dab0aa41478fe49d2f38641538dd89ccb46cc25684b520b1397e00893869c870aa41488dee9c133eec77884ad1f8137a670d8d899bb20b746ff4d2fa71e13f2685cd0b1c32384c2118e109a174184213842920a933d627f84f50322137a66fc05f00ba3f8a5ffce7b084a39f232ac65517fd336e2cd915c98db417483184251c35318e7cd901705ba41ba62fc72302b5313e80982dd1f2931367cb82dd2029311627f945f09f9307e009802101dd21964328f26962f109476a47a389fe122c27e435b8f460d6a0bdc4ef02f52a2e388860705a22c5c05e822c87532a2c10883a8983b3b6c228845b08ae429222fc44f08bd02c61cb868b030602c260bc857271d09e60328278982b02240d84c0d8112302e0c1910d25ad1eb63c887ac981301040744c078a8614b429f8c44971b51545c691be980b210494a4c0384725132196c719065930069bb8bd697ff053424e41878d1e10140c390d297e30194a014be78602509a5efc041013d2f76330866514592f4638c808924960854872435d86ba2f925dcc013004203a25dbc3df04360e025d0c00d26792e6628a81f2971b1c2c5c64b978aea506a5cac42326d92e2e211870e970f112422b8ed896770e146bc4b338e221c341c1822d2586) (q (ReplayFast.packedGroup 6 0x18ea9eec01f001e05ca9bdc6c1241d4c0e31194089a831c642f0838f04de1ac46a08841041a4f72818c25101561c6a127c24f20613cd618082768acb26a419989aa890718fc24144a98aca3cec2548f348acb12d425590888ac3014c23b4277815615942b0855f04ee0b022b2c261180a1dac2b28781058130169bd826087530e2c199868d0da230143d387b307510d6e199930302c20d6c3db53f1a2fe042c702467584360f7a336c6750cda16329f6cdab1b720d2c6d153cf8b9610620f7c1ef279d493e020924ea7d34f249c3851aa7a32b6c0ab8a7ca70f0fbc2d69386a79f07ac014451d8dba147291cc1f124714f2637086e50b194efe0618444a76b0d5467653ab8b921a642c6539d809a02ec07452f9a5f233829c3c6010b194dc6643936786aa322a9adccd1267b0d5467940b38a9e152c05985fb08754c662e185e4a62701140514175803205d297cd3e71a514ade1aa8cbca557152c2a6863f08f94a4e1aa8ce0a49f02ec0145237a35e33da205c54f0a9a102a8fbd1f723e7152c2a6813708fd46c60a18028a21f1c7499650cb80be1032200c4c308010af62d182bca05700b4048430d81f60c323b2c2510ec940a6022806b01413ede34b87129f47185c91b4f31846a021c8874439818a10e2778c47302024424702c077236138062f785ed0b19379e34a86c89bc74fd417082d51d4509ce008827299d7004c01080ea9987432c144471f8b0a15dc30f46d59de20d541a58f30865340a481584271c0109ee06b944a83c743eca1b40839bce3edc36a40538c56078c23791d7226e092c2a88053078e0f4437b861506521c4c87b85d506e64ada029c62b03c6475c237913724363814029855104f60f0c178831b063a04248d88cc301060e7c27788050c9f07440e4943681071544315913704f60f0c0f191d705e20c6c661846f063a04248d8861b05f60f3c169871f243611d4702805305fe029467580830c9e3e8ca1283fd0b264fec6f1408381062a542a18b4881070294a1b83fd02ee342c04189e30cc213b44f04083822a020c5ff85a127f1330e9348cc2a363175c20e4de38b26376c6f18de11bae094c32083e70b821d92675c0a5021244dc67591b107420dac3278fa307fa50941518ddf1b4611346f151b1873a0a1c2be8cc309da4a3c3274ceba26e33ac1ce82870afa330c2769225251e19a4157877899d746c4046808b136219844d9427b8c56078c8eb846f0e3e44dc90d84751c0a014c1c2824b0aa2366c97c839b073a09ec052841d25260dac1b987130bfe187c2d78ceb23e6342ca1b8d4b249e0abc1508bff1f9a11347de524f9bce0a8c9274de79bce377c2118de0a3e702948d88fa323e619845d38327143d47ce5d48327144146c68d886611442021c5404fa39bb20d2c7064ceb8c563e8c8eb85ff0c3e15dc2378d9b083a11d4052838526261544a1b842f1a9633ac9558171065200a2675d31919d60f541db831d01e647ca949d1d70c560294884831b1c8603cc08293e119d63e8c1e2931923e747cc3308aa313c6022494951f393c22a848f99292a63329443308a52a5f3078c8eb862b1b3644dc12585511c9a4adc18d939324ee15d438986bf074213a435152f1975219845d352b7850e46a4084822d063a0ed49f05277876e4ada7d1cb470cc22d22778cef1069a3e8a87bc62b22121e563ca831a9f7715ec2b985f099d72c2c3308b08988349a419d4805900a199c3308c2c986b2a540438a3e83c744dc70280530c56092c2a8847508de18e49118c410ae616a42d58c3507a60f3c1e28ceb059e04140f18d35a4ee4422675c573015a163c89b82ff063633ac60e82091a6a3eec1aa834b1e6e0b8c78e4f379ea211247af4e4d802e04141439108986b18ac2378c410ae602b42ba85710c7244dc3638e050aa230d49ed8f3719aa0e848c5836f22120c6c3898105075e39348b688570a2d3cde2ba85710aa20e6c274833b0d460ecc3894c358c5611bc6208573186a02b609f80ad088530d662085ab0b52163c2b8913708ea488c31c8e0500a618ac17f8f37186a0c74084828707363074076937705a62f5c69a8fbb8c5a0d541a5933d1e3930d623a8c349e6f11d43158c350635394617780ec988344dc3638e510afa17c261acc3505de307261ac0ed1839194661a840518811936328864d0e2539462a891370d8e394497c4edd894a3eea728c5511c0a18e4315913725e21b1c8e09109020a3934113822308de04fc98983b70c160b3c37582ef253e145c2c6885725fe0e8427783f9183939361e383d1236e1b6c1674e05a26e18ac2a893211c0a1b0c2d393189c0b15443159321226e475c362917290574cb487f936c8f0716bc875471fa1ce04fc056c1050639014e89b84752446014c8eb846f0aa2092c89b832921ce3cdc17f871f015a1e0c22890ba8f070b849f382a327ed0ca63158017003e041418e9109027e0304163822d037a0dc40ce84d709ba145c38986f722da4e4a056c551226e3cdc029862b08de11d438f91d705fe092c0568017003e0414455831d221204fc0608edd045a06f41b8819d09c2489419440ad9056439c3c180ac90570b4c17d8ee31b72165c99e4783878a0f1c3c28ee31b723b742cb933d05aa3a8c9c985af0653112476840ada7c202b46b58ee31b723a8c2cb8782815b4f8419480ac8f07) (ReplayFast.packedGroup 6 0x97c04151d1879e0f4c2bb80230b0a0054075861f2831267e011801501d2267a480c9010a4a24124cfd419133e3b4c30e86f7078e009c00e80230b0a15fc87b82cf03e60a1c8ef821d0456089c1ef837323a13b4e1f783f12729267e2bb85850c3e014c178899f23be235c111929f1da5267e29c8543133d50fe10e91de9da7234429188cc9d970fac1f683ef183a3b4c765863908463b62a1dc209099150e631883ed07de042c236542987da0fbc314846ca84f129c2518dc6a843079c94f541d8a7a26662938998a8330fac1f78c1ca82f4bf491f9266a82b008c00a84750c3a03aa880c10b2201503e1ce869706fe086c8a4540b8fda18eaa03c5710afa17b49fa53a9a48e4ae41054d159a2a4ea23fdd3f10639026604c8ef10ff6437405293b9848a0e6c1ef47fb81321fec94e91c9014a13a423b47fb85764a743fd47c5a53a1f1418f53658e2614347ba533784924522979c46321cd026604c8ff38efa02927bac64d09393dce96d83b922dd026623980988f2f448c5b843639eea3dca04cc36300da026486c879722fe4d9497945d3874235e21b1c79706623fcc31d879706620d8c2e984d9266d0d8e9b293b906c615c42398cfaa7734d942fe436386c6187a989c6f71b354bce3fd87c51af20f0c9794f75889a3dd2979c3a10b7a305a8f8c39b237935063468d4083d32cb41d48b4881370f0c16840999fe64d9403683ed150e049c23991f10ad21fec20e85d30afa1c4c04c86f727e902660c8809b04861c4c3fc809922de501c0f452b583a21eea216c5e108593fce2398d269f631b2433984f69db7182c1db82d08f773fcc9dc8fb08f2f04a4036910d021e45fc9b2847308ea349c97987fb083a47c498f863b081235e438980a3259a4c4c37b802b0086439c6cd82d3079e1b1427184d3256a0cbc3cb876d1db61eec5ad4edba32e4f8c76d52b59ee63dd42268e719ce20a2c95a4e719d1e0a8c73854078ff21c4c0f6916ea7f714dc2988b5e88570fd421552438a1a1322543c62922851b5636a8a868bfb17f42ff871280c3124403052318b46490a7dfc5fd0c06485a7d5d29d124e3eaa7ded2770e251a3e3478183284248c27d5c13f06353e067c08fab1f7e16447de53e58cd619c42c65243807e490c1fb5397a53a04fa99dc69526171a841d052f38ba61a54210520b8c06482a95ec2f125813dce95e8f73052e3ef295ec2a305163ff27bacf7505460a2c8024f759f9a0a5c7ba52b5852e3a0a94cc10301fa110a7d8cff31ee20a5c7d84ff385463fca937c649270d482e9f082cb017a0c7a8fac18328424c2a571c62915c546c69cb83faa25b173489651778c060bcc25f512d831e4eca80bc15b0c753ade75b9017139a02344d25017811602245214eb795fa27ac0438a58982f1a84a244a89a08e0d247964a87a7f63f02542ca9307522a8a38dd0731d620b7c80d447b80be0fa438e871b08f64cb23e8c7d1265909ee13d89ea9507118c7024a77850e463c037831c94e34e3423190eb001a003c9a3841c94bb118c20e4a4188ba48b2490cc172231229e154912c914b0c0462b47b986024f923c8c58309391df61228920874f482c990430f8aaa49ba184c57d0aea17c215bc1eb091e145a107c3b10681048e02191b0823b04741078122851f0c243be82b7135e292c1878a5d064e0a3c52080d3074e2a1c0bb87b90f222294132826721fa15d430c85b50022432475b82b1053a3a9c74491d7073a325a452c2b7135e292c1878a5d04be0c9c14791f514811ee61878a5d1496097c15b89af051e290488f87b9013a005c07392bc8f730adc4d7828f14820c3c52e8a4b00824af23c8c30f14ba292c12f828f056e26bc1938a4101a61e441328da88f230adc4d78a4b061e29741938dd88efb0adc4d78a4b061e29741938a7b014a022c0be825f1bb10e9e52582b7135e0a3c520830f14ba034c99d805314d20c8c07689af14f602941d2c08b1b510d9619180f7023d0c3e1e8830885930d347cf42b7861e2a241e88a5d05920adc90983c714d20ae453b42c985920c261878a8885930b2418482492292014c27f4309859209248a48a4b150e0c242f08a7a8613292c1e88a5d0612097c5348321078e1acc7be817d202d0c2652583d114ba29a419083c704be0c2490d861505963df2184c63b02fa3df47dd82ca85930a3c5208a7105922a246bc83c7070a29dc0eb8333074a1edc3d5830906ca09b48e48a6904de292a1b4c62106620c2a184c2c9151235e41c28a71078e29dc199828f1482075c1d287b70f564a6454185550f721e4445288a70d0a1a345438a4b061229a48bb862b23ae0d8e37b8712861f0a3c2a18a4085930a3c520847505910c26137836306ca0854382830e859314ec542428f847e0f4c54482c9150e0f3c1ef9149078a292c52e838514e229dc19983690da20c8413782b9051e0e9c38287b90f220c22164c3cf14ba0f4c54486610d4a19f4525825f078a0b24190836994d2014c29b8a8485933e7c90d817d21fa099483991d7001e3ac416f82c920350a3e36882b9051e084c10a83ab25e60da2183c2c9017a1df2147c2b90da20c1c3c7878d0f561ed495a8368851b0a341478e0ea047408c7ef54058af6160c19f87daa807180422253ff8b0e15e430f53fb84ba1b5484083491ea54fde3158712a3fb16a48fe53f5a37e)))) (q (q (ReplayFast.packedGroup 6 0x5b646885291329040e2a3816d0206149c29f81dd1da625ac1e688cc83bb077429e87b711ad208e76684512145151e0818547131605b41e389688a8f040c1f883ef02da25a491c885282db040c2a3816d10462324a1088538a56261a411c53d02d9207e68391b9214e114c76847b7a84250720b6c16d0a8e235ca10816d020626644c5454782da040c0eec5430a7e262a0b6ced303ba14b40b641dd82da040c29381dc87471374351416d8206261c0b683a3004616141f5801507a224941678475111203ac4bc80d707ea3a6c15c854682db05b44ca853907a623322a3c97d129105b6290816c860b08e460180d710321d041b241dd87a623220b6c1030a4e2622081c10302da16242bb85850afe07741e8885283bb0b4c08181dd003a15dc2bf80150be2028c48441dd820605b4769899709de266c1e9852511a5040e08193b90a8d040e081830503ba151c272897712ba23fc6a0944e8a8f0c140ee810302da3b4c1f683f10a8e4e3c3db926d102a1fa440f887308e62c8c411487387da0fc49c78b2310772564044887e903f05b4081830503ba0fb41f88547271e1edc38c814b103e21fc23b942901e6439406b83d11229207e769814b12be49b440a87e908e6207a411c95f103f256c64d897d28c51ede0b68ed3060a077429088ac8e3f08dc871454789fa0c16081816d1da6162400e85770b0a0fac2bf801507de13bc270898d12ee151c23a846f110e027c4c08089086638e422b84551d96505472541dd820605b41f683f1131e4e3c2728963115e1c7c0ee822f0f6d077623989850722060476989950a96516440f87a725d209b48e4894d01f61cac0ec81dd060a234240fc74f0356055c3dbc3d311a11c7e27288af07da0fc49c78963072206047698995111a08d438f874f195625ea38fc88d2872152ca2c872b12460774182c3cd12dd040e0b6871f060a13bc2c485770b0a15fc08183d11075040e169871f09de0c144bd8103003a15dc1f5801507da43a4a3880a1253e2412182c7190f6e4bec40c8741060a05b4769882307a6207a411c23901a60d944be85251291207e38c87b725f620643a08239060a035c4be836511751ede081816d1da62224488852510e51b5e23b85078c5218ea182c16d1da60c14290892487570f4407541038e3e13bc081897b1222040c38f816d1da616240138577004616142bf801512fa0f44a3884ef21d220ec16683c711a226544a6833f12de076436b82b907561edc4228b3b0a0e131440f45078a0e1784482410382da3b4c4be83d1078e0f4c48b87190d16153429c88cd116e230445d81dd0dae0ae41d587b51046188431188c707da0fbc081492391a2516444681d928721caa48bc3d707b624ea38fc71f12230f4c0b6471f82da009c1f5801507de0fc40b984c907a22c3437c8c1c860b0f440b6c5890aee19ec0b6946f060a1c7c49948419dd23c3c1a58f1a903f0fbc1f8881f1082140c81b834b2041210681a834b203d207e1f783f11f12140c7c3430585a6008c2c2897d059a05b44aa8577002a43a4a3785890cf62434190825f1efa25f44aa8015004e0ae44b883050d9f0f140b9430587e20fac26443039d320c120b6c3031222245c27284ef0d9e16242bb867b103e0fac1f8853b099205b49dc83c32885207e488891709ca13bc36785890aee19ec1f583f10a7651b446946cf87b6266c4c791cb0e2a153440f86cf10824a541ca8904903f0bfc2bb80150c46261423994290aae088c10e947104d23fec48292091c851b3e1f783f1103e4c5436794548e3f0f3c01383eb002a0fc438f49178b1215dc33d802707d600541f8871f079e0c0a488c917122225f444d839712a124464888917060625f444d86610e2a24fc491894d09c2251c0c192d71096201c3ab9413092a2504238887c924725f429d83cf1175245e2c485770cf60fac1f884ef12fa253429d946d117524464be8950860751bc2c485770cf6009c1f5801507e20c0c38fc17309910c168088f9305b63a9a181d1610aee005487480230b0a25f416694210b1219ec2bf8385078a517ca1d871f2032214c4888925122e1c54330854b0752077448a89231ff61a2c96b88410f664c541d58303060a3fa2a1dc3eb07e250eaa38c5770afe17c2a37c2450b1215dc33d83df07d60fc40e484c8a8db05b426451cb87da0fc4345868d239551a639d811aa8cb15342a5898ca87303e407b943892cb0fb41f8818303022592a31c3ed07e224dc9c78946a8c34124826844b20a1040e081846ca8bf1b44367896aa8b30f6c4be894ca8af10148d95455932a48e44b7545381360bf2a1cc98528722532a27c97d128d51364be8936a8970894389437d8d2e0df2a24c54d0a961212a0cd1130a2909de01b8276a21f0c944be893e9f4b23fc20288f89a37443c3df49918b46098213cc5c504f125964b2938f13210a463dd82908a3b0fbc1f8851c92fb25f4a0c80151a3600747d280a32265510e46088d7075222f27d2cfa52885346ea21801d0afe4ee41438d1b1af20bbc0e89132a88718ac080831f003a15fc14393b9020218ac18f8015276e2c34899541992fa0f3c0118585078a0b3c909521186e60a1a8e8d2110ea9259e1f783f112ce48e44bc51cb92c64e3c4c7499f881221ba4bed1d1133d24268e585890aee16141f5857f07da214c484897d253f) (ReplayFast.packedGroup 6 0xb660ab8271810e06c20f8c4d9083d07161ac890f038a0f444a941c586b2243c0e283cf117107160e282d9126a09c41c48898838b0b6449a81c503e224e41d4835b129e151c4a1435991c20b6449a81f112720d641cf82d9126a09c40f8893907420d6216cc1c503e224e42c5825b04aa15e412b8259182e251423d8385073a253c470868b0a3a254c33d86d10e2a4a5442188270de214d4487825f1f1e0b647cf453588f60e744a7851d12a61c540e281f112721b441c2825b04ae305c4a2868b04e2226494a8843104e1bc43078183079e24ac45c80c72861147628e82711132096c12b8c17128a11ec4708385030607c449c802504aa0964009825f07a622e40b981571dd23bac16b8fa888f7096c12b82dd8cea0dea138c25b04ae09c48f8893484e310240e281f11272162c12d825504b2253c138833307520e2c83c901d1f42254c8b983d120ee0b744874359866611ea138c94f038a07c449c825b04aa095c1c288e106660ea44a983d1121e097c1ac8f6f052e3e420e2c1c5117209c44a98661129e14d41cf83cf121d14d60e29161117111ee12d8255070e097c7d0439f91c2097c0f8893904b6006c12a825700260e741cf893506663dbc7c882950146376a138c1c507a622e20e2c1c5113211ec4a981f50cb2096c012825504b2004c0ab8173108209c41e8890f1dd60b5c60f8e5884e3096412d865904aa21041a583d1121e0b5478e41c5848a0f7c138847b12a607c449c839b126a238419981c504be14761e8890e838b096c12a82571dda3dbc7c881c5052a376a138c51d129e11ec4a986630cba07c449c886704b6095412b825902a205541aa815f069a0d4c04b8f6f1f420f441cd890f126a09c4470451d8a3a14fc4a1451d89da14e44a5447b83ea0094009847b0a3a22640b985348a8f14ec276894a8a6b07c449c825b04aa095c29a839d126a238419981571dda3c041458f1c8a6b096c12b837d126a0e2419981571e5d1476204847b8cc2253a0f8c3c5078e0f0c487825504b2307c9ff901882db07c40b64461880a1fa440084610e0a437a21ac7190d610fc626982ba87df1adc38943ed817648aa1f5c63526410f8661c8adb0a5e30ca1e0c5a30b2a3e6a19bc6930bb1093e00a86e30dce38020eec5c5049d05b612d82590dd20f02081ceab20ae1164834407f8b3e0fda013c157260d008e213908e803b1b545c58668802b077403f816d004e00742bf82870046040c00a83e110fe02844be833710fa1b1c1378df287c300742bf8287020600742bb8015081235e405183f0866f040c2bb8015081246941f04027821e05b403f801d03ba040c1f5801507da02840138959066e0fbc3638d0a87df008c7074337864a5132013c015003a043c050816d00fe07740118337221e383c00a801d021e02842bf82870206162401385770d8a25f449f826f067a09a46fe8dd5069637c219bc015003a043c050816d03ba15fc1438337086a040a19bc07f002a007408780a100460fac1f683ef1c5638b471784231c6618e42258e3482db01fc00e81dd0afe0a1c475816d10ee23d40118103066e22540c0823508f62414273846f11fe3e94347447b80461564a33890d07a63b4c48088b282db4724471847511ea11ec44a818108e623e407d86230a9e0f640118103120a4b6411b940928ce1d3c47f890d0e56138c1e981d511f614740b6447b88e623e4311810309d6502447f407f866e01fa21ac577002a0fc636383e184d2390a042c39f1af101fe29a8d790a6a00740ee857f050e040c1f686c50d8e151c47a88a312b24724042807f127e09bc1f09001055e3f8a1f0d1c9127e11cc4b981dd12b209bc43583eb07c210d47fe859307e110d60ee895904de162401383ef0b3e0fc4802843312ce0ccc19e8fea87e309bc01181030d4a17042f182af10523f9438e878f232a10421f0c1030d4a0f841f583ef07e2401c804900d1ffe10d421b85c10b2a178c414847b0ecd151e08186c7003a07742bf828707d60fb423991c908ea151c2c288f9120a23ac471930311fe138c29888fa8b0b023444d826f113d151e6fb85f5084e3fda0eec103073a077229ac547112a14d445145478a8e220c04388f48a8f023404488768a6b022c43745299c5a108c719451f884a10a484b41dd820625f47fd867503b90f3631c8d0a8047040c01183851af2267c081840912fa3fec00a83851af200741e680a10046226c44a808b0206147c011838507be37bc10d826f03ba227a28fc023070a040c4be8d79081221bc44d832511290f3601188a3066f102408140239676008a15fc0d305723a52067c28d2045008e4be80cf00450766214902e819f07640818589004e0cfca07402383b20e141c4801d0afe0a2401385890682008c2c282d1002a067c04f8957107621fc49b9161079a1cf43af88bd03ae08d4434819f004e0fac00a83ed07de0fc40b981571b7e36f46e58dcd1b92370c0fd82bf284e140c03280cf066d0f3607b8235033e009c00a88bd02e6055c6df8dbd060204820eec697070107661e281d9072622ca0ecc3f107de48e41f6897d070a0f1c1e283c303ba4e3ca3280150046067c0138173045e055c6bc80e7079a0764297896512aa24cc44883db01ee034c395875d03f50f364a48889124a0c8c0698e5c83bb0e241c988ea82db05b428f85351199)) (q (ReplayFast.packedGroup 6 0x10fc2a880590be6358a02cc22b0aae154c017843f1a62155465780590aa2115c2ca8ca708ee043c0948c79085200cc15785e5105a1cd4048805d00be016a2aac22b0aae154c017843f0aaa47a43c686391b19155631c873c8457155c2a9802f087e113c224822b0c721cf48f48d6e8457112422887110c7632bc2a885570aaa327c23b822b235e338a115cd2b025231c4157810f00b2165c018822b1a3232147788d5f00be4802115c03105aa1ef4453876b0456016a2aac5510aae17ca10fcb6f0cc22db2017c7030c0215ec2c18587110200bc63a8d75043e15542a985570a6e14843288c48844b00349bc421f8e0618e42bd85870b06220444a8601005e180c68e8d31043e32bc2b985510aa647bc6b18423186614ac61c421f8aa2087c1128553194e331c16b815103f2082c9688ab4805f1c0c2a8855708a200bc66985f3a74211da017c57323de00ba115d0ed0f7100be22487030c7232bc115860323be15ec2c18587110217cc68c8d2b04a211241f380590aa215542ab841908ee357c0948c71084e0abc3c48301005e35cc2c9936d10521d9c31f86411ace4e9c69f478997d214dc5f647038e061cf43c4878d1b1a11246b7478d88aa113c6b147898ae6161c2c191e911411cf639e8cb308a2363239ec45b089e329a381c5730aa6155c8a78441222e1c0c6b7845b193d1c0e22a845719651bf61fd83f9001a4472361c2350fa5151e38b924a88f707448b4435b94d60d543c4409d801e005c060809d039644fa1acc14128010c2e25c91f880430c2c3819250803700840e2825504ae006c3db92331c8611bc43a890712060c1446d83d1079e242c2a188b080371024919801b06b20d6c2a3435990ea23c404488928037006c12d802504aa004c316847b06b205ca35bc45b20b916161aa8f2e8aff0f3c07445779cea3a941a58eb088f7096c12a8364857f414c7c9834b207d006e23d801b0aee1adc1e783d1057e21c223dc01b0aee071419286b7079e0f4423d88b08aef008423781c511160c94481401b804218a42c5801b22e61edc31d401b8aee21d401086290036004c2bf840911ce027444983890b0a18ec37c846f1216240ca2388f08b0b1b0c47880891c1d15de00d825504ae004c42187b7014215fc20486c3019e209c7c943a58472047a1b2cdd9256638320bdcf2d1e3a0d2c775416d8302060c2f54021804223240bd836512da05b41e3858513390d9646480210a7222fc0b683c71196148c46a4021804223241b283d10a7214dc46a4365804223240bd88cf07a2150c4ce42bf8a76223a010c6b7004223240bd81c510e2221444588790466075c15c92670f261e3440d87b524a21bf42ad4021919205ec0e28021130624a446782b90462034c933923f06c9008601088c90026039c1d281c504b2231415f891c874b004c0e2802500360e9445a873d0f263f9446d826f122615dc0b98897013a055c0438dc08e7b1d0c06a92fc874b071415c80d7282d0d661e786b682f723240bd835907a21ada1acc02100260d6430e80e912550d660e288c301ee48cc12d82550042096400980e7074a22c447b88db0462034c08f873b0e7a1e2c3af9267057223b490181d51cea0d6475243a584aa095c12c8e430c72406445a891901aa0e92461d23304aa095c12c88751c8618e4461417b919205ea461cbb9203224ac43c417b8b1615e4835825b003609542bc80210b0e1604009817b08862ee4875841d0daa1c3c4668669084625fc2a188c2919b18e460e48c9879e00842c3844319d615e400983d327fe43ac60e48c78b4e1a023adc0750eb51836062860d059923068e091088ec74b2409741db8172076a207c763081d0d5e05b8356917b18ec45dc70d0d911f4e07c818301121184a3445eb8fa609e22f4c60b0b19157e2f5855f0bd122e62e792de8fc31714032830108261f841614015802a4f9245bc015280d048e00a81228cdb005433648b3802a4fa2457c015249d22b600a93c8914700549d548a1802a4fd20f7c01503dd227e00a90a8913b00548e6489b802a49e244cc01524751a4600a8690912b00547d14891802a2e32446c0152609222600a925482cf00540b34887802a4502317c0150c5d220e00a9234910300548e9487f802a46fa43ec015230521de00a916681e300540784193802a064a0c5c0150315215600a8854833300540cc4029802a00a22c6c0150b1921ce0be921b0c75214e42990d490df396c1aa8ea290db39dc743486b802a4444305866c90d30c4c17e8c5e90cf0b841718ece90a70b841718ee485930b247c8484384aa095c721829103a2095412b91591c8520ee22984591ff1209e1c3839311391ede2bc85810be11e3e3638d78851b0a2c146475d8dba1bea15ec03f057919d633a8f268e9701ec3a5468f92361ac2244c4890d1d1c1601f8990841f052410746e789824cd20f5c55127ed02560f580948d6f319c0e244cf872e133a358c60711d11a3e2be8b2e8ceb0a947e24663a8b63b5232ec391195517d60678f6d1f260a646ec417b804a004c0bd81728b13305c27e45858b1214ec2c245899196148c46745858a5e264a2bfc25b04ae0e741be457784b6095c8f845479102021c450453584aa095c721451d843a0f7a23dc53b12150e7e12b825910bd0d6e045808d10d9071612c825710be07121acc34903f5) (q (ReplayFast.packedGroup 6 0x227e00b889e994f3ed47d0834d1ddd310694e810b11c10b1e16391d6962f31046d88429162d327e006899291c30f744704c4987420f7a172ccbb05ca029a5ebc82b0e250b9617284271dc20b8c73e42e585a60b84172832922e232ec8aa80a692bf43f4133800d12bd0b1e1698603058e1bdc1e393e1002e31222a8ce5f17ad0b1e16989771b361af42a883d5058e0edc9dc8245031a206e94e85608aa318ac4bb823f078a0f7c9f0920b235232ba163c2d30d7a180c30f85ad0b6215d42c7805312ee0f541d782c7076e206c19385510a6e150c4e345518aa214e44e5482b8d4213f240dc2d30c561af4029881b110a32cc3988717193e14ec51c8a9125122a5240dc2d30c561c4c35e80ed00a6366c659881b1056329c4bec66112fa0e5c527853b147120ae1b98fab1055329e8918b6c9057146c653481b8c561c4c1d086a307be132c10e91091036437463385570c5a19a43879437105532ce1698aa30a721542657c1050459329e6538a9f0a5e2da2653c53b0a462a7264fc53b136931e6188838298930bfc0e2862b0c32312487b4c75a59a04ba638d19d025a0de41164c67904e0a1a626c2330462277a624c713104e1a7c1434c419d923b342138dae98670dcc3894c1fa85e3e0a5e2ce7d05ae3e125dcc34906aa40925c9c4b109663f025c6c4b3096242bc1718fc09717369c16a897b26a2368a371c6e30b19227e006889e965f0c3c34e858c961f3ebc26484d509f928ae1d48c36942326fc29d8a20941728b45158a0b07522842586c62d0cd235fc3874a898c560bfc0e28619129129ae2d7939289bb13ec2ae84dd0459295600a88ba933f39ac6d084291cc526760258d109337051c24d49999cc639b42258e66932f3c5c16b8e6a932b398c16b8f12932722e420e499193223d3c6e784251ea926464c88429084637224c8cdc7084e3d2a34fc69f0d3616323a6c6f50e250d861b0874c833b09cc075819d0921263e3048712931b2c3c92b486790ce4e8a4c5c08305c60ca2353c6a71cb20b9477d49898d721c4a4c3c5ff07dd261602081da93071bdc4b849818daa18b4214866892ff482c18d497d9d8e0b847da497b9f160b5c741497982ba06c2437c2d505c221ba43ac3a722e5081643a820503fe253a4bbc3b501824f824b9c6f70e2525c635f8712904b209431d496f806a18ea4b6c5b11f7e187a4b5d11909f90ca68588d831c7e108c72241d9865225ac0ec8e0292d7108c2128e0692d3187c36c858c92cf1a4436441c381b2035c4df41b7836e070c1164965a1663b0a4b1c0c321cd257e2b8828692bb1754908495b90ee0ddc2fe858c92b308b40c9888a92af0a1c44d81930459227e00c889e92ab3eec16749538e121b224a8cee91f1e0d347bf494f833a08b249cc5ad1272187a11dc23b0ff125360a08910927318641f586f31271252e2d7861e92931a443da494789b6106a0e5c1cb037212424a2c0111221250e4ea83231621250614285d510f2366a49fd13b039b06ec0e6822c8513209c144493b892203aa49cc8270b1924de462863a9233050401442c992320b2249ac93502ba05844d04935935e055c4e14933869e0d4c7cf492b94ae295452c8a5b2606297a494c34f06a64352492c6f70b8d248e4568514923b07cc116491b876a0bf248cc3551511245e6269062922b4c249a74145828a08b2489cf5b06aa3f2a488c8770679111e2898609088d243e3c6890d8a22512a484c3bf059d241e5e28ba9176a2e0c9818b92920b0efc16849018dba07ca444c5c70be106fe1278712836701240d981bf0922222407481fd108523fe10e923c831f063c116442d8e3208e4045842c84bb097446982a105463952444c01b0922012444480e891f71c4c017910c830f153c1ec818680e701cc037822c91f3164c25a93c491eb16542e085e291db167c8ee47fb8ba21fec8bf48eb83fa08b235ec62b049235e408091c90d7a08b445f91a911d318ec2b888e38af6209c37b861e8d7b484c6bc862b076a030446493e1059e475c35e8fba91c30dcc1b888c911af030411648d58d2e50ca469cf9f20e20aa470e475b8886110430485188cf30bc4a284647862627ea2f4d40f110a21dc2f446458cf2191432386370e2500be017875a917300bc45c409d805e02721f5c02f07d521ae017886a87df00bc1f748d1805e3102467c02f1b2d018601780608bfb00bc2fe48cd805e4d92465c02f1ee923260178fbc918b00bc88248c3805e3ce2183c02f060d16f601785bc917f00bc69a4491805e1242326c02f0c99225e0179320911f00bc971488b805e330a443c02f241122160178fb6831b00bc0c64733805e1cca2e3c02f0b8d21e6017912690ef00bc9344875805e4b12438c02f258d211e0178886828f00bc0a34843805e456a36dc02f0db5209e0179198903700bc42347d3805e458a3dac02f10ed1e4e017913c827b00bc09e4713805e1c4a116c02f04591d1e1c2874703123a5a3c6c02f0c9a351a3c4cb450a422d0a3b3c02f0eb6107239ec60305e20b2c30692188e3f01ac913430d84de0c32388c63f26951c0e2be867e8ca31b1c8e04509852e10a428488388be70ebc1ea4587a51622922abc00d252d155600682848aa7010c0b94551946a2dbc1938bcc8457010402dc0eb002e028202cc1830e3d00be38885550c7608ac2ab8553005e) (ReplayFast.packedGroup 6 0xf5433489570f3e0c8436649578736102401a830905a6397c19e83d50cd24b42437c86f1af20b4c01a86c7066222ac080833107420c7c90b837311911cce11e820101c21ccc4ab495981722f54464494985a61e4a492c2951e0523d648589030a7622c2440d1c125fd21be6bc80350d8e35e401a87b710de037410080e11a56064c1d0486f806a0c2423a82d309fa04940958d792592489c1d088678336305c9ed822c8f2716947dd85f1124a187a371c5ab22a113de2cf85a319b63f6a208c5a7112e19ea1abc0bb08d9016e02d80a685c71c3c36a84250c590b863fc86a285ab01241ab42c78b5609aa0f8c7c30c9a06941b0409d8e26018e3c986e280b7219c212899710ce10945ff82e31dad00d6169803500c6010404e805a834f0914443409d806a04a4031c03501320b1c1698063014a1204122840907be0cc488f863b013a0b82031c1a700c60b4c163803503e2090c3918127037706ec0e683b5060d07c61698035259a0b1c03181a70e461ebc31d41a7806a025e169911e80c7018c3be803480c70b4c01a9281058e4b3495e8959034e011c4bd8595008600ac04c82e11af20e1416a85c121b201ec23a8635012e13f427f84cb09420fdc3df87c10e3a1c8420888f50bca018c1908be92596299a04bcd79266e1b144888096834f0b1c01a809905a64a0496692bd05c235e41c2824908e60b544ac85c100f64edc05181f100ae210c23a8b11167a29240ea8b45217e0f6c07d854f046e25ec2ca936d105220b438e87c70822132c0c184f7034e128411446998d321c4a170c723006a42fc17048258c1625ba334c6e926910b864ac897b08460b5216bc5fd0dd5025e6f1886f10da0b5c04b42d5978a0b541708e9c8c9b193481382d51f65193617193bc89f316b41f58680813b4b043018bc901390676103819c899b124407742e5912e4aea0f8c9591ce20a8c14b82d71ed500d60f882d3104a07c401a82c70c76189424082e5099a0c3c88642e5806a0b1c24081f105a62f543d782e5002e4432187c2d3001a005c16684f883e300d400d82c705a607c41e986f70c3218541e3826701da0b2c2408b8b11720c3c31a8948861f07c401a801b058e0b4c37b83d301da18541e382cb0c32099c2408b8b1172220437c8331140e1c4c326830f19661a6420c83dd002e00640178463173107c633485ad05a607c44a1c61f0c6a261a33cc9d10712268a334d21b006a0b1c24082d30c6a366c0f88669131619e42d790eb244a0034271841e8cf300d4163848105a618d4334898b03e223546cd8283081219e44ac897b085225f43d28de308120b4c3678de70606107c1a9855713291b3e1ea83dd12e2250c1dc81d88cf34b0430186792416003c00f86cf130119a66b5866892fb0f1446893ed05c2338a4a1c3d507720ecc017898108360e8e271817683e307c41f5917283e300d4163848105a60e8c1ef823f1b3603b44a185b122f249fc9c9861f001a341c0f885fc92870b1c01a83a307be08fc122913712f90e8e163803505a60cc44398d9b0746307c6b585af21d6252c00685fd050a390c4a181f11715307e16982c7006a0cc41d18873140e317c334c2c7006a0b4c3c28273078a08242de89810cd218b415789428747366c1ee89770c064e4c5e4896f183e15d411683a30e2525f60c4897c9967378c4ac86a9060525f616980ed140e25f46594c5f99d6378c3309444983f25dc5e4896f183708b41bac3750e253046100849100c2003407546999172107c34c88809457446415d497b983e0b541708e9a92df0edc165449b8c9a126a4acc97b05aa0b8474f46b1839e072410541d988d608b201ac2d303b2209401a8959125e076411e82c705a61c8c358863a92b30764169895912de09aa4acc1d9006a08046958475047a0b1c169863b1af20f14386870b0c4e1acc68088fb243a46a42668d7483b30b4c90f81d89283306c5158c1083b30b4c01a847303b234244978733133e0b1c67c80fd257a11d45c583d319d615420ecc035047a11cc16382d301ba46bc070820108ea04946b583d31b364ffc4ac87671c8607642a8cb450a6e2d2201ac2c705a6250431d803504ce15444978c5f1adf0924358455185a618ec01a826706620b1c5ea92c90f863de48868663099a10242a8938906c1250616382d31ade342431a847308ea09246bc812f10e603fc07e92bd21ce250437b851b0e26264c4ae8b8b1aeb390c3c44941858e0b4c1ea8d9b12821074721898b1acd35be16991fb1af211cc6b786f7259211d431a8d6b13261c4c0ec895d1c8635ce54a8539168935be23982c723f60b4c9648d9b050a390c23a8d6b083a07646b3cb4914d72a5429d8b44933f264c989841c93172e2c535898a932b26544cf82d71b7d1b3696886cd1591358e017841e9abf00348e780729a8f01cc1404d419a5612440f9499785c23f1a4cac9950852265a4c5c08305c22c5a0ecc2c70106262c16a8c8503b134fe2b990ea9a6b1c241d983829117209c4454d318eb630723e1c7c305c639ca68ec21d1a3934ae09581250459125ea0d84969a3b2f242bd888a858f0b1c68cd20524261582683c1d905ae2c5a5c5cb8b05c20b5c4bd8bc5084e375a675c25f12f60abc6d18ce385ae375a669c6150c321bdc663c69f0e25330e38483b306fd32ee18d831d00de319a657c06f050d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43f42b8855483bb00d43e141bb8b1a1a7c43b87da81c30f940ee40978c161c4a048c0e1266e03843528473006a0b4c0878097025204ac132832123ae18ec3138bd51a0240b447b8c631c8606ec48b8cdf084e157c4168735012200c47ce844f1f310c863c780e0837744348798766812f03843528473006a0b4c08781bb22e20c8404b86d304ce43f42b8858f0b6a0034015804f050e10748e492830d4e1c6c4308cdf0d9a178c41687350f8e024414e8fe11fc623e477f443388660c321b0c361069a15ba369c1bb0642025c1699171006a18ec685910d001a43f2190c2d302fa06ee80c81bb06421b4a473c34d1ef516ce2d990ea8643038412c88b705a6239c19048fd802e0a02473d2771c9a20923d7c02f128e08b21dfcd3f059906ee0708259116e0b4c093812d233a472441281bb259a1ebc49b43b584ce43f42b9800f08850c1e1838825076a306a1bac19b0d4208b41df8712860f0b2c183860b06e906e6529839716e1063e14193990501038616980e104ca06e416980e122e2063c31d82490c4a04bc437d29918391b4e169892f0d7a35bc31d41b98da603860c7847508e60b4c0dc812b024a0384920886f242618ec6bc88e7073613f427f819b1a56466c0068f7909122cca473c8f7006a318c092812b05a6043c14483a11c86239c46192c92336264c015804d122e24a47c08d7e90df038498681b905a61af44ac40e1837211d4169830911fa484c6bc80e1073613f40cd86a11a564f6c8cd8383001a489a070c473037235e43db82d3074203749649191031e06e447e863705a61edc23a8d790742037472f891123d224a407083c70cd20f82070c1b90f6e35e41d080dd05a625bc1ea40dd81ba0384100886e92df06e431b8d7907420b4c1e98e5f12de02dc0f983f30eb925be09288c291fb3eec16986bd1aa51f0e3e1905c91ef00d46f448e7824a04ac06e80e1040234ac3fc8d470316390c0e288f711e2239c98188fc925300d448b8c6d0f8610946c443b78b921a8a0dcd0190372181c170cfbb0c7506e680c818f05a61af41248dec831f0b4c88f812d024e04a4169901912520edc1da822d031e1af431d83df0f5e06e4966418f825a049c16986371f76171c3898c7123920b34966818f05c124a60949019025a049c169892905a61af4359863a92533eec0d182cb059e43dc966912d045923066ec8f97084a3e52078c6150c3203c4663488b8dee17fc30f4863a3363422429d0e70ef10a2614490f311150f8696883e08f8700d4627472383361a8460b8d2b10f216fa000d36f00011c6e01a88628da70b4c0be46cd8b76170c2e0841d1fc51a9e01a871a85bf00d4808905105be3a9a240c59d20290d86752845b20890cc6363879286471a7c1bf42218d3e3c1a02dc5a50c3d00d601a863900b5029e1139103063d016e19180a7006a0b4c122840927720cc41ef81d11f760c241f9822110a61c8c0d188c3017a2f2446482cf0216172435183c7268a17c427285a900b62012110c361014e102401a82d31f7609141ef848100a6088492944819186068c8ef4361806a0b4c0538409066247a41f9824507be07240e893b90646088424083610b96171c17183b311a10d8619180a7081200d416983311f76354c9dc918f048a0f7c0e887c30d9a07241b08221090247a41f986a701da0f145c688d10da60b8c2728d628d4f080407643f3a6f61044193c6f50b8d0b867dd830917920b840d1c0c122c9029e19380a70346088400d803505a618ac2f785ed02fa1c8c2f48e4d12f50c9e0d183230e460b4c19880a70442014c19383a1188211da193c1a30646029c029803509fa0c2439183f3064e169c46089290d4d23061ef821d221208fc2ab93311f864462193c3df043a2302191c2d302fa00d2053c1a3006a0b4c053896f05a600d441283218c6e2312053c2d3034600d4053896e861f45bc96984de814f00d411082d3014a281c18781a3104a171c0be80a71f7612049bd82cb0112023442983c70cc2278a187c22106460c9c19089a68347068c01a86c712f9068e0d1830f0442158690285608dc726d40448a948d1b27840448b468c9b284450e430f92fa0b4c19881a31156232402981f1a61613f20d1c221006a0b4c0f883dd1a96068c6af92268347088401a80a505a61b8c1988fbb1aa61f0c24086cd064602240f8830923d2281c2ed836103461934237827301da0c3c1e983c5232210442de82e28c9b0f741c284fd13be44ac342868d0e26274460b819b27b60ecc42b85bd092208b49c7801908d604320f8c221006a029416986e31f76354c3e18481140e44dc32684fd05560c8c0f8808907220d6488c89d0864708845228323134525f616982211ab525ee93b88c492af0304167422184420b4c35e4221806a18e44ab803504420b4c31b8d7910e61f4c412872292af088401a82d30662255c1218fbb061225ec64481270e46209416583b50e26171c3fc818f0d4525ee1218221006a0b4c0978bc912df05f4391495785a60cc411080351f7609244398723059a2f2463a486f831634aa110c2d30d7a088401a886f05a61ea62048792844335e443781251186080411046cd85421ea2110cd7910de090c1698409066211d401a81250d9a0f1c72f88c30442350436e85c728964dec8db46cd8736102401a830905a6397c19e8fbb1aa6) (ReplayFast.packedGroup 6 0x18dc7dd830906c2342409780ff253246440e483f308660c2c1e3833b0c5a0a5415091e48aab239c7b7430b83920c242aa91f90b520c2c27285f10d62145c48385c705ae18b414a82a115da19847bd4555903e34541aa828b054236f2219c1c9061210cc1e3833b0592453431644338d7a155418586b10a2e4b4421946bd974e2ddc5c28ba904de19847f4455598da040c2258453107e36ba1b0c30d047a1e4a186c09127721af41868091048603c46a3886105010c3604893b901e2390c2aa86350002056c3859171239211cc1b08b9d16ee2e14137830d1fce112c7f045558c7603c414fd21b1c850a36315902c819f033c14682a1053e37ca1b1c89911890b5e1d9833a81e303c46bc423d88120242078c1d1012308f416b80f10c5602447bc80ff04920f4c3b1409181e218dc11e847506c60b5c0488e4309fa43f41338c17002215d486440f188ea0d8c11e80910aaa1ccc09580f11f7617343a38285242612fc41588788e8f00348cd80728e67155416b8d0901e2173412486bd0e4701cc14240f18aaa095c11e80910c7603c437b88268aab11d41b1823d0122155439184fc8aab11d4239836305ae08f40488555061209241e3812f01fe13f427f9191182e47849c7455585ae08f431d8e430c32099a16bc47506c6024412485550d7a1ccc914871f11d108f63a382d70c56189c048863711c647ec721823d1ef1238e16b86350c6e1d1c3158625049204bc07f92991ef2390c8b88c1c8e8f11d404882d704920d8c2aaca870c563bdc09384fd0336247c59942d78aaa0b5c1b1809108ea1af43a388e30b9a489c11ec23d2591238e27e86a1182e066c38983b30b7e34aa3a3c2d7012209241b18fbb0c7211d42aa892f025e21bc8fe894e8aab0b5c1b1933308e618e409492cd1f760dd62218c1c85af18ec47183750122366c2aa874725d60dcc6cd82490d7a0b5c142496d89fa13fc25e938e8aab25b42aa927e91c70dd4721921f0c750dd623a87330c764b341b18127025a02446cd922924263efc167837509f91cce86c836308ea024427e86a1182e198e38985d3876616f21b1d337012108f611e8257002e03fc0cb8733025d0d868b890fd193e342a16bc0ff002e00349ef8073025e03bc0f382d68123174c6bc86c70d7a0d8423980010122056c80b88731c8604a496690bf1ce2439c1b1436184ae0a0c2b888e3116d02466bc84730d8a02448b891fb243647b487e887304ce003c00889270aea0cf41b0881e812335e436286bd049211d423980011c86049c04887ed130618ea048ce4321b2198c3628091086625f496d84e3051102461c2898709c6024448349878d8a0e149438c53226a0a3c5df946b171125f65c78bcd16fe2eec13786671fd121c62b885731c9a4ecc43882ce92df1b7438942d7a896079416b4959830606bc230874e929f13f43508c449293209c1414947982e45fc9c7443396fe2c1c5c78bb108662f1a495c8b91ac51f6e3369334812324ac38b92d5249100061698091243e00023c4c0f105051cc680984291bfd1b4e0f785168d9f0eec92c44cd8a4214e454e43418a6e1cc20f1c3bd02920d02042c193005208b40a4838280e307bc9df4001800235e404880710c6a260a038c2d308e600046bc8249229202143698091006a366c266807108ea18d435e82831c86078c27184191ace342c2d7888b12e1078e1bc8d9b244a1e243ed841909b61b3a038c4cd05a602449ef8d9b08e600046bc8385049245243698035078a0cec23a86350d7a0de41418e4300e21f6c271893703c6342a49bcb4916222c8459e8b2d168a2d0438b8623254d1f6e9128d0b0f1101c60388767040204ba3c4cb49168a14cc59f44cd812211cc0008085006a04a485f92cd10a50de62d6888b13110a26421894e80030244169828927be1f6c95d84731af20e6c6cd93ff06f21b4c01a86350d7a0a0c26685fd0e26252c000812501ba0f541dc88c2899b390c9ef92bb1b364ffc121810f0d4606443668ef30002037469592c9099a0b54107841d0056342c5864001833e043c91780fd01fe01c487380008d9b139491240019c863bcc6858b471692419c33086cd00023872144c3790fb6090c23983d3078e35e41cd809108ea1bdc30c86150df21b4c01a82d30c6a1af4468878923de0a249648e43133e342c6b9478984860b4c9178d0901fe4a640c6899f0a36390c327878891f32c9c58c8b6326062d42433c5390a622a62431cb690a5a2a7a416c74725d51f6e23a82d301221f6c2d7888b0ba618d45eb47db85a61af41bc824908e6174c6bc86d3012218d44168e4306e60dc43ed8712905b11cc048803505a620b46cd85511a1610743b38861801a218a416c6f717ad1f6e169888b0ae20a14006801721ce1f6c8cd8d2a8fb700d43bc47c79d621f0e7cf82db20350de609480910c6a0de2148c1d105210de63be812d024e11d496687c30ae215cc2ba87c706f2484c27e922910cd0de604882d303464b0493b822d23920de438947c781224b3459d919d23924af43e347c381224564096847505a6222c38987c3272613f43508b3b0f8f0e8418147c38c2a1a7c62446d381221b4c31985a505a6222c46247779f2a417c1a590408e3720fc70846d392920242353c0351d523e5416d90128bc7170c3bb8c908adf00d47ee8f6c8abf15d4599432184ce)) (q (ReplayFast.packedGroup 6 0x2e62093c1271af1146e00b8284893b0ebc17e43d9a34e07ca093c375000202441b7836b06da47241e181270c6e1c4c2df85bd025a00448d18792824f0dd4048800106d6472412483c310ae0db431d862715160bf40938d090ece34ba093c1270abe48521bac09105f611cc1ba83cba77200021bacd7900024cdc04880010c36096c30b869f06d60f0c42b861d06ea342431a91310e2621dc94c85170dd50dd600090d9067e16f48a1891f09f90cee269814d125a220a19cc895061713f424484fe85c313f43d1938e8487090c57a853d15d100060008d7884670f2c16841ed928a09a200fc01f03da4fca0cace2b08b238d20b9c4fd07e61c24187401da762446a000c09107a211d40008091003a03940b986c70786065417a8473046647a41d081c906120cdc19d82e123ce0b8a170d3cf09ca090a0cac19515e5090e29f8543188d05ce00e82430252024400082ef05ea484c0b98409078618ec8168e4305132c9c5b78b6d07522cda0b9c001003a090c094809105ea05cc177921301ca0e8445b82831c861e7a121c09105f6007623a801c8467074411e40fd893a2b7200ec289003a074491780fd1a12090c89284730002351c11982e122f21a7400e81d1051200041218473224a48bc07e8d091a8e08cc17091790c763eec43742e181220f0c0e8922f01fa090c892885505c2514a119c1d10d8e13ac31d8233124e1d1c721428981220bdc00e81d10c723424121912508e600046a381731c8608cc27584e50d9a15a20cacaf515a20ea456a40258672065419d401d87421b1c0488025003a0a2431d862504920f0c898885525321d1a144c3a10d8e009400e84731a121ac4000838501220bdc12483c32262351c0798e43164e293c5a88b37153e0f64185423391f22d12012c0250121007696683a10d8e02441e18473003a1d8c31d401d849211cc1d080010d62436404883c30672007427185530d7e1b1485f84c9024e18d44878288803b4b343638091003a18ec312928706e9007686c8553259a1b1436390bf05ee439c11987790132007219bc941187108ce61c8adb0a8230aa0b9c2571c86240a03cc5830c160edc3894025a4260bc48eb400181220f4400083370f6e0094048817308e608cc07280df01c60bbc0c59213231e01e4695449d95a62b7c1d48ace80f31edc96892cf09ca07bc9e78078846705cc012824300020cdc7dd8091245e449431c80fd25321d1ca294167903e059c1198295093a20ec4cc834d1d151276785834d1fd908ce11981f783ee36cc2258db68467371c1a68e2083ef11642268e4a830f30ec29d8adc82cf1ccc35e416381820b42000c1730002095c12a8e430a6e242a000c02502e61274048800101be038c0c584e508e6024407180e505de0bec90992411a5618ec447902d00f207bc9684001893a0094272800122f21b9c0b98025048602448928d091a8e390c91780ff08e6106c2ac8385078624dc32788d10c6a2152000c02502e648bc07e84730002486c430400182e6009491780ff048611cc24e80fd02ce139420d8091224a34246a380f30942067c2ac83850002043c02a90c51c86223409883c3126e342c58b8991065e1e6c3a48163046614ec0fb8b2b16aa061c5b3449d82e611cc19b8559012215e48bc83f9244a0fec92386fd05fa15d4920930d0022342467a813f0a3612722bcc87123f621c42bc889301220bbc909902d0c75224e438809101ca05cc721886690e315e4012817308e648bc07e88618c761a764938c1c8af3156419b802502e6024417d8569839206f41218091245e0bdc04891251a12351c30b92990c6a13d42398055111a065444a869d0bb21c4c269814f0a2e0ecc8b74337881200920b9c1d1004b0e840488473066e004c2bc856921d60f3c3638025002605cc8ac825504ae390c47888931162055c4c843378d8e0cda3c9c09105fa44c407e8eda866f1e4c19b863b0c4a21848fd917910de44c2430c79323ae18ec81680910786092419b86b108e615647218d670d8a215409280e313fa04bc43083fb09c624c4a1b48618d8a260242ac091125e20ae54582fc828f051c4654793866e02443c99213240e04048bb91308f27024430b8639066e1ac417d921b1a1244c412492991a8e390c96888670a2e215425e84b900a90cde36392cd025211cc04883c3066e18ec8eb8763924e27ec17e8747a2f23072399c1030896114c8b546bd820649c487c433781221ac4966812908e6185c31a861b21ce42fc9c9869124261c4c98b877901320cdc45692d08d630f3c04844339b360a0a096c12d024e08b21f9cb2f0e250d8644c87d2861b14e4583430b830208bc0ab81d70a9e4a42164c15105910b5618493da847b1b1c1d04091847a02440008475160e0f4c29c8a8c847b0244000847526e62c2a097cb1d067103be07785e481e329645c291c3174903be9318704812302446bc40dd819e3e4c6ee82951ee10246186823d01e2024412180dd01de0dcc7dd86370e2604bc9098101117e427405c8908825f090c91380ff0e8e48ba077c30d047a03c404882432662463c006801701fe484c91780ef10e2470206ec09127720c340be830d047a0244078847300020c243db84750c6e04bc09291e901ba230c96482d527b646441f982e3174a14e4555412f8002024412180f108e608f423a91c9061a) (q (ReplayFast.packedGroup 6 0xaac45142998b120a6425f492d966a07ea451c2931b7a0d4c6fe44bf9c3a0d4c6e043579d5a10a46d44305816a0d5a0adca570716298a063c0c709fa464c33740c78002031c496801d02b60c1445190ab08ee0bec4b2892f022a38ac7198423097e118c716492f925a031c00e815b060a000430e89e30a6e277a451c0c7125a00740ad83050c3a0f3c6b343058002228a0adc92d003a000401a90ab2092383c7ef904f13aa2d145a38595060a056a496c639018d228e27e9193125912fe08a8e2b089a38ba077d0491fbe413c7c983c10b8603ba187cdad052a3a3216fc9df136a14ec4f14097812e12fa063c0010dae0f7c10e91090002006c31b82df018e13f41e183d107be086c7dd830f0f2f0bf437090cc861f16ac2f883f31146172c18740c785be0f0c1e883df047e000406382f501ba1e846b384fd23260a243cb89e1164627423cbcbd10f2d0b7e1ef821d221208fc00080ed05be000475b81951b590b7e01a82df0c1a5182011d093004638aa496ceb721c1247654782b915251d2648e845708aa3b123a3c74708aa24b23a3d09508924262337c7490e8d163633786770b1924b62279090923f1244074491da12a116c75e491b9c6e0d546e24917922e0a4c1558df4922f384414c8fe0921f38d47fa829520a124368248e2b052a3fc2485c00d083d24266d4800b1c2d241e2249068920727540698a94867b182c3754145828a0cf247cc3c715f523d689c83d491e3107c9508cee8d6b096435a48e9800211da473c5cb1ac521ae4738dac8d6b21ac35a48e79d860aa473c45f5828e08b2067c5f501ba033c7c648e381b2035c4da48c7918e29221c6c38d0732304a465c00101d9231e5908391168d2236446911505620a64747489f8b9a29da1c7ca6f071e29fa449c71311721a8a446cec31b5a0a7474647478e8e29441c58a468e8f0e5c3a348839bba38dc1a583551c3e25346e2488180e6489a3b2d2270032501235ac6b50f6a225c463438791020e1c1c98a6e872b1d941c9839514fd1c7e38f8393072a298a3b2c765168d22065248389164121f61a38f9090e321c41c9838714ad21c6521838915f121be0a2833e8e930e4c1ca8748908321045dc8950907720ec20f48619cca382242aceb306963b42424c36d076208b241dd16f117115be2b78fe6903f081c100822c8f6f15c48ed47a381d20f3c07541e9964207a45a347a18f42293a3c9c34906aa3fba34ed0d10d3a11247604765872e292235bc3cf0d6d1af677a8fd1069a3e9a0a4c035054648c20a3c90d028d05160a48144824f1af409347638c0a11123a4c38714e51d1e1c9838916511cce78f9053069a40fa35bc3dd078624722ecc5d90d6e3aa22ecc45508ae3aba081c5d902051c7e584839714851a0632586808dc318341e1934e8c0b18144c741b182ae06c2366c57b28a51af64998eeb06a23cb213bc30104ed1ac64428c6688eb1a5c23a449d893a0cfa355c49d27590b261c9828e82f70b240bd469da1a23af234dc53915bd193e231934719f517662ec92711d5d176622584531d510a6e14d907106a63ca22dfd2052312440214dc29b0b133bfc1a98fe882c707940b140e18c8204d405585f701c1160e24689228af343fc995431f8c5e0c7a2b4c0010149064e2cb82a30325157e2af844908a239ea2afce7f08ae3ee22a9c6b90bfa19b229ad04d1d4e11348244475873a2eda239c035122d06b631181ac84ef0b6c13b43e7806a318a1ecc03526e90f2e30a8a8886f70e5c4bc43758622347219cc035202d0cbe1cf887c865700d41974323806a0caa16bc65305ad0bae175899c861700fc97642bd806a0af20f1c65303c50b861788976812b1b8404a42d5875e15d4174857312c20b3a13ec5d50e25064e01a93f882e70f9c3b2415b853a4b9a093cf1f1f260d548294125806a056a07fc61b0002006c44a887f0bb1039618089ce81c71714320885081473c847ca8349208102165d082fc800311d4071800127720212048c6372895021604883c30002028c177921301ca021409584fd0336305c8bf82e1234e3502051c3cb0122049c30b8001014624bc042861b0c6a1874239812522660f3c89883c301fe05cc29a88f482e71a7c1c18e0502e60a12096c32304ae0dea093c0a3125e3424092808500024c349208383049244cc41387228147028c04881270c36185c0008085025a095c0e891bc825b07441104127814600040928085261a074478340a3824a049c12a8045010a000404892cd01464edc0c9927525fe4c3434d8894824f02140008091024e185c8ac861b0d3e49d431a87130c3a11cc13e84fd0616066c60b8895025a45fc1dc8172824f0004042827d012213f417e819b182e48a4096857b024d09f6315889f2392000413e86ab012211cc19c862b0c76049600093b9024a0004042892f067616ac16a433b910217c216ac001012218e417e808505aa18dc27e86a1182e1c4c91380171db50b560929132824f246c0b141258796021400081250e3e1622092c091079e024400092cd21b2481c2398d2707b20004424812c81c74cdc00040df85fa1274168408580024cdc00093b908e635e404280010122049c06f825b01c6064c16a8d2a810b049c1ba812900020dac1b7809101be096c07181250256021449681931a56052492080e50c76223c1e18d010676) (ReplayFast.packedGroup 6 0x30c578944a81830304a25860b12092bd68578e57084a42d2579c35b211a3f6c1a48f6889ef13dc8ae4af18a261112577d43715f91c0e2b8870295db1b74a0d4ae99106137a571d06f1ca60a548054adfa21a342a56ac34d20e92b4e011808306a204ca2dbc5b7263d2b461508fcc907f20fc6f04a5594aa2f1a567d30923120b3c37285149527509472a483f9c460d2c723409d813a0a623c6c2091801127e3c6917b093d046610a81188a2325242888d468e371c6c41f8ddf051637d24a8c951283d2a4671f8e3908a636ba1e0c3c11f2a165c82d4a8fa3c63e6a522cdc1148a3872545ce5d1d620d347524a8984e605e22a9cd9b0aa52a1e25784a320d90e0e8ef8caf0635065e3868c170706065c5714a858b5a4f7c33d4a7b806a2a941928a8c94ef03dc07d89ec94e702d408649c795f62c2c57c83a9161126ae6d4829d1d1126564e38537139524663158f788f7b1dd43de4855a462215408a899482f301240bc411b846a046a284c5950a110d061a08919154511de23b92d115ea14ac577492585420abc08a8e8284fb0a0c816916f04f9246629c8b6e916f0a8c1578dba8c0f2e844d544778a7224921cfc6c108ed0c7e1cf831e86eb088c1ba45818b0222da18ac6070629111e061844684b7096c48c4a6f8002006a26ec4dd1f5d1e2612b87889273095c49c440f87ca103a03cc60700f1256e12d895a8c8b169c32245098b86142223dc47b1a1522ce2d688b28ba71c2c2e94271873209c252bc0d31d4d00a60b88169005129562968ab4941b28347f44a47a72e183218ac315179124962a18924948b0d546ec4a338626489a49bd0dd220224da509d3db041528466e08f29084e3c8a506ceff06aa3db2503d3430afa462a4fec4bd1a5d17d600891a089ab135c26a85f493770dbc1d987129357006c9bb88ae935307442b4435786ae3aa24d3c42f0265023e018808e933b0c649a0490d89fa4b4c48649998846388a4cbc9d113a60ea44f14319a40a0c62084d2a10212042c20d4319863238142b893c290ab48c442a49959c820d2c710498f9d66114483e49258a5a312a432c865124a28ca4c5c00d234526269cb934e92f3390c1b58768862f09747ec8f651bd504be9a988d1062e04ba4bbce41022a3b423b4c76902f524964e4853b146d21964bb8979164626ec29d8a0e895b219449284ac930f0a5c1578dfc93072a445428aa092fb0c648bf4979946a28341d48a1292ef26a44d889ab075226ca4b2c00f04d11ab638c86ac92c3199c5a44951855e0a8c6ef494fa0b2129482f494da40a10e488049459f2a416c1548e1086334814702832f25860c624a0c0bf21cd0ef61b6836f077a512c1164937a2fe0a04816806f08d9218e2668862926740e462d492fa10e113475d49178b8630121dec22d077a21ba486d45d0a2d2336466890c921f14fc29e8aa2921b3b747e049038a7a14fc2938af0920340cc71d84a51c8123e653d8b3f010e286246bc1e70a2d05d6006817483c70a0c6a381e3104d233625784a31fa9228e06a811c911b3dec9dd8fc891071c2438683f28f2f368c1588e828ecf0a0c41386df05060a046a38827002e0064480415b82b60e241cb8b908e8f0cf431d467980023ae2099c13320c2428421390ac8b1300d4753452993ea035455a451f92062bf21dbc4e5076d11de262932e88eb4a749a2446b88d61d9a193c32726f5091e237841883a7091c0e9401da28e0072017c02f045a1d9c083802887d702f446b434789224a3214cc1410b7909ee20c841b0af64e2a0e1d04908ae3a9a011c0230a3e14a207fc1c304f503be87789ee81bb1354466401da26e0072063c0010dad007600e80dd018e11d41e883cf01de0bdc17d882d068e000400d86170c361a444b3869d07d603fc231847681df031c077801d079e0f4423a80dd0002006c45b930d0c761b24312866d053219e42c442998002006c06388b701ba4c34364863b0c4a19b431483df043200741e88299273e16d413492ad001e1924698429981ba18ec1ef821d221200743cb8d010e8d007606e80ef018e11d41ef823f0532007233cc2ab05260ab46fc401d806a000400e8af9160e290c4e68a8d030215240ab853b022223e458540ef818e11d433c80ef01ba18741e782f7105a0d1c44140ef8002006c06388b701ba4c34364863b0c4a19b419e8679079e03bc2c48f77122e37ec9cf8459111916263d0858907122c942998b2a81df0b4c8249051003a42ac077939f230919e606e8679243e20b406383df047e220c438800101da228c4718eb106a239d2451c6350b5a222c1f74883905a000485580ef11c61e14753467980020f7c11f80ed0bb116265938389149d12fe43c833d8002006c312862714a9067607680eb002e0672187c3bb06790376063847501b906fe000801b037e16f214cc03510e1037606380dd07be08fc36085ef0bda000400d86bb05320c3c31b87b5068f1e841c48d59164d0c3e067915f097d0a6606386bb01ba0e1c1ef823f0d8217bc2f68001003618dc46287b505ae0a643d08679011238741a38e0c8533033c8af829881bb18e406383df047e1b042f785ed0002006c35d85890c6e1ed406e8d670f420b7c0448e2b1c6a0c3c22c8dac861f0b1c44140dd81ba243448791fb08b20c3a2c4d0530c6e231416b903f0e660d2c8d58f92897f)))) (q (q (ReplayFast.packedGroup 6 0x215c9c7802480b726a43c4812501e20dd41d087d30bfe016a219cb77064a27aa1bac7a901e10b86039933081e31e2490f8e43086603c42a9837505c2230a2a9c789243e390c0928d9b07062caa219c1251222006416b8c6681e31e2490f8e4321ba04941c28001006a10cc0298553100e3adc54980f1107d201e2bd8603070503c601a894b128a108c07845538f120e840928a6f112e154c9c044338f12487c2198e428f13487c0008125006a4ee41ce856905ca1e2431c8e4306d60dcc8bf85fd1296251475b8a93107e0a8c21192f11bd51e2609293b90ad2487c68c87891c860c4447047898c0604941ce8a6f0b4a029c66391c11a6a25fa2eac03516160f142a1814a861b1df42b440f3806a0f4c0a580f3078e0c32079c001024a03cc1e3920a81e700d4092831b15ee273407986190c2a00d41e9814b11b6049429c8b0708de2bfc57e8cd30dee188c57c83f327062c0a186c12510160c3418e87890baa25ca186c125006a4964403830c9017088c10e8b2112e5201e89b824b0dee25cc59083730fff0b8465d4379824a00d431d800101da08fc1ef91af1ad62bf411580ed04e60f4c1e282090b7a26041bc82e48fe31fec58b40f381e603dc18e8af68fbb131462947d7a32645fc49047ad967249b20b2c16519cd1c4600091c10e03029400e433f942609cc19f46898b524702343c3f907f615c4485453189b224aa285cf3708aa113c7a644d1808204a444344b7933608b2215ca87129d10161a5898e877b49dc18a871284df15a4416420da2c20f520a2c3bd0289077e1f4871082e70c248f3414b829628ec25b8aad04de2abc0b98ab51556077c202820d085510160a58a3b02e62ad455584b7155a1344106c405041913463eb87e9096e2ab40b98ab52366014c55244b782e611bc55a426f829628ec2778173156908362748ab083bf00044db8807155505fe44286f50fd505ce0a58a3b02e6077c55b41738f5a052e1378ab502962ae438b820d000226dc0b98ab70fba2a340438aab0a8e470c0bf8aa7110a0e741d6ccc307a9044e38b8547042a044a0b9c26f000226dc55a814b157205cc5588183151a021c1cc946682e700044db8a8d04de2ad4a1a8aa715561a940a5826f156a067c2168403271e4b4c96e414b84de2ad411b819f041a2a34555808d000226dc2688ab702961c641cc842d0bc212dc895926d2492335c2018ab10d0a1c043448687102e205440c821504224e3c4b788790fb221143d9880b0e82048423c8ab315524fac19a83250a160d342cf81730759134629884d109c62ac2268c8b5041a09bc55a8a8d0a6219cc3f58aa70fba2aac11b84d10e9e1e9c1e386af15511fae442889911a91f761c98a8c896f2a341cc826f156a1c6467f8087096d14c61378ab50a622aba3a2c183092909be5558001136e014c53d8053154a00044db808901ee08d41378ab103062c6c8e884948cbb4d8ca2b44d183064292137c26f09ce2ada137caab09c22abc00089b708de2ab402993cb15490836310812515561ffc55b80010c5218ac4db8aad154a083451d826f011208d4894873f0e761d4c401878b0cba504c41b8aa7156209b48c9838509c234e460a420d8c562a943148aad000226dc3ff8ab7155604943ee8ab509d22ac4345840528ae1fac3f888030e8a13441069129100f022c546446181f244a4230873a8fff1f7455a8aab024a0004314862b136e2ab455284f31476022411a91290e761fa4a2b84e715611f762ac826e8f5b102451d426f956a0004a3d41df83be14dc55c41df800226dc60188150f66205c3d583c71552451c9dc8a8d070a2a9c35792a926222ac4559853104da09bc36e8aaf154a121c0ef8518896f00044db44318e321c5c5e74369897a4c9219ecae70e250b7e25e928e81f718ec0008eb90c760004986924108de03ec4ed82df13c6138429e89d885bf00040f589cf13ae006c44889d905be49ac64d843113ba487429f89b485bf000400d889113b21fac3ff82df0a4e277216fc00113aa006c44889d907ea1bec32c84e91346057425b853f08f231f44da40fb800203ec19e89e281f703ec37683690c7503ee00091d7139e18ec31489d701f618844ea938313a20e7416f43698002278c4f0868b06d2212c16f838525290da600089e10c52275c31088070fba21644ea433d8c760b7c1c280010c56273c31489d701f60cf44d183d108124ee41e389cd13a2274c15c86af0f5a0da219ec3d3248218ec31484cb0002006c0cf856907a222444ea888f024a05dc49a8a1085bf132c8a3913707be08fc16f833d09f90b7e00082de814300040504a5d8b9629721b7c71306de2342322c6c10c8903c65d48ba50e2e03c259bc0ff164d2cd68218e0d05523e42599ceb722ae384a47ec94d11fa1112597ca3f0a862a02595c283262625220a5ca3b156a2a9c55b808902952ca61b98282964f39d46d482a91d592c8e86e893701ba137a480c08912012c86039895c8c634a743188c3295c735145714b1da0be387421490709633130c0bb498f931e115c2248eb495cf182c16648258a56301c57346098c1214348a2468f904a1a3c38946fd8dfa13849cd465589c2195252ac53914a9266e26b899a861f21dc1878712917322e420f4a919a2a0a840fbc1f7152125164a8894490472e1c4114b0d88ca2412578c46d120b) (ReplayFast.packedGroup 6 0x50dc91284ef05110ec60bd88d107620b5c4888713002214c43c1847a86df00d42ea89c681e718d430e83c70dee0f4c00087850df2451c90d836f031a03cc2bb81e391c6052c06a89cc831b486c3be93b9048a390c14681e30dee0f4c3b387ff0319078e9dc8e43051a1024136887521ba451c122856103c60a041418d47044201bc2bd8af111d24b843b44561a772390c14690dd228e0e1400088070ac2252c02d847b10b20f140768b3690b34ee472190dd0ac2014c2df88e88ac300041788560907f36d459382a11d050a261ea82f10c3618e44be840927721df472182890a72260a32ac65524e5170e26c81088aff220c41f425ba7ba096a1d2d31d074908ce11982fc8657118c67d40e581ca3da42bf8e6f120e0c346e98f2d0afe39bc08a80e51ed245e477e82a1065515fe2bf8f6101ca3da42e1844b1ea5170e2e18d4f1df915fe072857f1a0218ea2bfc5c31dfa16ac02590e9017600042bf45c38b863d4c4768f6123d23cb401a830d10b2374a476c0e511d921667b388b514e23d622e1c0e508aa3da2072cf2d01ca0c346e98295055e0aac7868f671e92173442c40e581ca39bc8d78efd061a374c31c85c281cb24ac1868dd31e5a045448582f11e1a3cb40008f1b10be0392495c30d1ba63cb408a890b0c3600044ea892b05da45e44be8f53084a3d62495c90b0c36000400d8efd12563d9c2e686332382225443b86c7000a0d0c7a4492b861a374c2ed85c292170c346e980011e5a00d408a89cc910f00fc2cb803505464f8c9318b9490971654157922d21fe2e522e1cf2d1ece00d445a85c31eb2212c5388d6b1ec21144737484b9ea62a0c2248f6080d701ac05045c39e1a212c44385c31cde23947a98a711ad63d84476c44f1ed1170e42588870b863da4476890788b23d4a476ca7108a63d82443c8b51eb1170e0188f0d053a212c9f1876b21da01742e188871e5a4e441788f1a910f3c34425859711ca3d4c3c1800f00620a749f1876b21da170c02e8c0505fe4b0444348e5853a00c49f1876d0e42165c214931891b70d0c00248af88c64d62443cf1b27223cb2425c0351e591a6e34d8543108f14dc56d469b8d3630e241fc69109f9207e1e980fe8f8741c475890651f3e38743e188b48f37000430e909e8e0f29540a5460b92e60f522ffd11912b6464a2a9c6c108211486113837f195d016638b80588a03115448344b584120bd407641b7a45602d405b81b727b912160e385f517be13fc472806900ce090447542c38a4214ac5b742c19cf236b41508ea6828b21dc0a242bd82ae50b2096c60b0f4a1ed4456830f025909268bc85ab241a0592110c709104e2ca20d2c8950c7506862ff8968832709bc2e680ce831712d44764165a3820072023c2ff0325001682380471fde212c7d6803505160594846859d000a1dac15e803b210243ec79d40058316421c0d0884b1f5a0594846859d008e3fbc14580350f0243b43f982c3210a29c499c84632102409401f85f718ae0b0475d80050012453c602850104f6159c265848509a642220d0c165211a207c0238fef0602409417f818b210e0bbc306418b82ca113c84641658c72212c7d680471fde062c84082bd0ed643b40b2828b2116068471481290082076c812809906020b0c84241a18b860af43b687210b460a2c21485e4831735ac0b2cebb107e212c7d68ebb006e011c7f7828b006a16bc85f90eb1c524894007805d0972114484394032612262479a9024811f010c0e38706808f023c845884b1f5a165c82382a3008e420401a87050eda1c845ca9085150611248434047808e42340c59047217e38a408a8552808f06844258fad011e422c82380350442421445a8e29008e01ac12b845b263e4a1c75d857302ca0692110c1a114e2069622790868343212c7d69047011e422c1518597006a4204382876d0e42112c5ca9087150642120c5c84b1f5a411c047908b0546165c01a81a11c52062c84087050eda1c845ca80992109062e0d08e2900d6011c0504165825202ec457914517be181c247818b02c906864258fad011e422c8238035114e4214649876f0f320a8c67e917e811f088471481a11d76411c4258fad0542023c3cd82492102045487a800d19fa489a047c249210216a482381a11d760884714811510963eb41508735108e421402f808f21e23cec0d288868657328c3b787990655211e124908103423aec538908708a618e48464249a08e068475d82211c5204544258fad054200d438287730e6a24bc124908500ee2972124c05f084a40aa110d333210215a48ff81a11d76095c22c908d125e16944d48601044106864859047006a212c7d682a1034209248468d6b05f6420491884b10a7e3cec104814a849347a422a90808343236c8428077034225748bf93f10ba20c7445582ef1191068646d908500ee173420f8e0510963eb483c91192682267408580b905de0d3c79d81a10492211a46dc42511b5242e71487ef80d61fba0d9c1b30ad1236e8f49080916b165c154934d1925221e328907890b31b1c8e2484b90960bdc17a881f2119212e8b8908110963aec8d784552119212e8b8883f88ae420241bc98b244d207e22d8eba901716ac97747a986022c420e5c1cb2275154e6b58eba88d7030c49f4375840e11ac40f43479a9608240e081b5068d03c64c38d24804b)) (q (ReplayFast.packedGroup 6 0x1d5c3a181190929085e1cb821684b300d42b74253862a0cf20b0c28f02c228e20f6c0010e01054e2d6887f07dd043e269936881fb1b1c2d591c101fa1b1c40581ed058e45e4906815304a6043c0b983d3003e083a129c6c726f6000412987b682a71b1c2128c6d26f6000476b9003022a1edc14a83d3136903f6363880b234600ac16391790b5648340a982590ca203f2144c05d206107b614491ab03d90a268d1802b0b56202c3638153238205f41639179241a07e46db90f91d9e3a847488ed7052a091c212877b0e6a055c9ab42599cae3b9485a8af5207a41cc08a805f2382403c14a872f048d03f6163817d0cb21b1c8d1801122f246ac1848fbb04b2174c00f83c307a20e843758c1701fa13ea12cc6c70b8e49ea129c3d3137d036e08a80da84a3118c8a5424780be171414a939083c307842878791219d083e61a89be83db45e40f689a91ba2202c7ab84250d8e16ac8e08f0b00023cac14a89d5022a39b48a98f1910be1ea20f6c6391ea107a61b88d4683b71974a0941bd8b9a0cba0c8d145250e12e4094939d248220ca0c6c18d22f23a0a0c6c1910dce06320c8d0fb1cd506361aa8ee2830f04a40d94167889e059c22d8ed882cf059c22a90a282cf059c87d8f5c82cf059c8bc8fcc82cf4c3c1aa90ba82bf16545ca40e38afa038a0aac1291309041e083843c828f00040ed4135840623aa08bc765231d037606e849a81e708640a340f184b217a2073c39305b1038e2ba85828183169c35a40998ce61bea00fc77d003d01e6510832517d9007e079801f0c764ee414680c11c8645e48fd85d901320f448a380f3003e18ec31488e909de4df403c893127720a340608e4322f247ec2048ae301e2038c22d8b1681334ee4079801f0c760a3406091471c8647ec19c928522f20e14314862700f243f4006842108f6026420488e901c713bc3f688048183451c0e481bd00f203cc00f863b0c524c348eb93b9048a000407384ef126203048bc86e7248e0fec1fc80c911be15d434788c3041e406457740c180f203cc00f863b0c52039c49884ef228e06f420493b901c60b4c1e880c126fa269a071c0f3003e18ec31491d7048a000419c80e30bb1039e079801f018d038e60880ec81930f0c41540c195fa0f441e181e88133039c758407981e6007c31d84e90cf1019616582cf014e0faa00fd1470392102403285a7003e1bd44444065a28e007c1e883c708124ee4122863700ca25541f580a7032201e41654065803e0f4c1e8817d078e4ee4079863711a205ec01a814b01821bb4000889f108203b407180e5000a05541a4806510da1c3c08a80990c5901961f2825101c60014072815f069221b47bd8fdb019201942c340e3806a0d6c2cc85f70c2620c441a87810f3a045c071834d06963b9a08bc8a507b20a2c43640e39ede1e4c78040c1803e0f440be83c707a603cc20493b9000218dc468817b006a052c4f489f713ce0ccc002866513de13bc3ae89f50a4a27ca00fc0f308124ee400086370822007c8fd85ab241a09a4133915f03da45e40a9801107860f3c44f8117026a038c50584ad093603740604135885e260c00280e502c22c941998b3081c7045c9dc8637003e054c44f85ab04d200ac006917903da457c90691fb08121044079816714ba038c0458805026a2a2c14a8e92826b0454073d05f08b241ca071c0e707c6061c071800501ca37f47058e471cae38741298135114a02ac032928a81c70f8c2cf818d1b8237446e48dc31b7e36f419280e2831b0d3422c8e26830f36846d5834d1b71059e00f917901e64ee431b85ab03da457c204841123f648340a9889f02ce099a08bc637003e16ac13383c322f2457c8fd8409082203cc1848fbb0be2171c37580fda4863072073ce111c4225dc1a68dc6818345e40b3899713c1007e2048245003e47a42d485f10b8e030407383cf1ee6082a073c4092772007c2d485f10b8e0b5c8e08fbb23d203cc8fc80e708de4a7487a800f28a63b6c1ea866908ed039e27788e8818343c400f40858092082448f401fa28e072431b80f32772451c1228001010a234416b8911028a21dc1e283c3075e007c008801901ce32ec086846718390216204863708224ee40bd803501fa437404280c1048e0632060c63701fa1024208817b0132021431693b921ba172c2ed9147070a091c08b408588123eec18493b921ba11d42e580f3048a000427288e7264e224c35180c107721bac96d81e70109045e01a8001030e13a408b808b13de0f0c505411793b22c945ad8b5d022e4d52123c17b0132172c36a84a1030e134c43084ad095210bc1a480e4830f091c27a40fd881218dc20880fd0efa0b8a07ec0fd0942102431b8411100a00140728349172503f62048637082205ec01a80f327720914000828906123eec1b780fd0cc2287c5a38ba7064a0f0c1e78beb030e014c19b40fd806a00045d48a2116920f0c1e7832501fa2fb4029853918710dbe36a84f7000a03941a4803d1fb60fdc22587bf0d7a1c741db8713120a490c17092b108ba2232144c4090c6e10440bd8035277206365cf8c2f185a303c1e183a9183103ce31c818d0c6a10249dc80010c7203cc1728289168e2d240f48661078a0f0c076851f06de3ac2144c4090c6a18e407982e5228e486c1c293b9048a1df40e483b106de0f0c1e788d11302) (q (ReplayFast.packedGroup 6 0x336402492b680af00d4642917705e600042a7854b01da015c2379359015e2eba02bc1e5024a00d42a7854b0a9a15245d88bc1178e042c11d86e9227222a434a84dc808b153c2a580571b3e0114641806b196a35ac6b88d3b006a18e46ce84291096360445780a105e645dc1678ba3015f1ba490e40a180d632d402b8d9f1a4648dc02b8d9f00d632d469d80351ad635c40228c830b460a8405787051b021dac45787cb0166363a035c06b19ee45e422b8d7080d7015c6cf84511b1e0114641824d0142348c99c8d8100d635c40c880cb019a229c13a406b88a2363c0508d23267236040228c830b4601aa050c0ab05b609342288d8f008a320c0c88d710b4602840228c8300ae367c54192f308c6344c00b919111ca36720c8c4511b1e0114641802d00ae367c200922514e203942508d8107ca017c2c191f3026e1c92022c25500ae367c31c8d9d0322363c85f8d71008a33dc01f81551a4602cc69d87bd0fcd095665a80571b3e06446c790bf089a35c20c8c19100ae367c038d2f308c602fc061840c808b064403680571b3e095402282931b1e1804979846300e202fc206c3e311d1064602b8d9f0322499467b429380ae367c85f8d71089a46bc65a419180ae367c0c882758c7236720c8cd8100ae367c85f8d710846102c38e87bf0616015c6cf90bf1ae2115c1638187196902866c0806b815e34ea02bc05700d6363c538852480d7064467b844b0ae9015e0c88cf71b02015c0358d9d0846109c6b885b7190501ae6c08057032233dc2d5806b196a47bc6b88425242a320a035cd8100ae064467b806b190610942ba406ba66615ba02bc2751906015c999852480af09d4641819119ee015c38e882900d6344c2e28d9d1a76164414985e480d7064467b8275190601140354057808a153c2a6840d00ae028213ac4550b0a32d42a7854d00be103438e88291ae247a46ce85c104ea34ea2c2c19119ee11642bad1791ae114c62a7854d00be109420641918322149622a8d7085cf00d4150826083230644018859d05ce32d48f48d9d055214c43b5852504c114c68f48d9d0a9e1c749168d8114e214c2173c2e71b3a47e487884a101ca15d43b587f323e6160e25c8d948aeb06446518d3a85cf0b9c0c8854f19261dac38e922d08a636045388d8e83230644641456f88b235c22b0c64f08d702fc23541918322116c65a419188aa35c40c88531889e363a0c8c129008206449d74525806a34ea057c035007e153c2a682a100be109413080af0819147e2a7854d05161f820c8d1e91b3a29c46c082d30c1e0bd467b88b5190647bc2b9819089eb0f3c49d44ad879e0892164c7d31f75044e089803516f6000419a83cf158612b40bb8a6902ae0f0c5ed8a03162a15a404382c918b23714088839d03022f4a089c113095a0b2458a4367870a4582089c4ad00020cd45f284f517f2280c534808902262ff40d780a524ae1bfc11a8faf0a3e2f4c0c08cab0e9e1d543d3874106ce44a45f7862910f20ccc5ed451f873a383a0d7c089046a205c40c87530e8206bc10a836e89eb12b4534800114060cd45f2808909ce2fdc3a287550e82228c08e8ac301ae0f3c5bd44ad88120cd65fd8be5003e29a40008a03011212b45f780f909ea0dbc39f87530efe211458a85e1073209c415a8355066913d600f8a6917f600d45bd83cf02ee0f4433e8ac317fa19840ab80e4895b11bc254c01f09fd12562ed81a688f701cc633443d84be0ad2210c08d072606c21f5d22d00be4f4a1f1c55d0f5d0f666638910800b329c1ec80e5069200121ecc34b0b090ede1f5927687631b742e341ed8d8e07b2163c4b1058d0dc61a880e485a30fac168436f846a493218fc795063d018e38480628397072c60443698b2e245a1add20511d10cf6884810507790cde315914901e250fa197c32f08b611546d492471c210cbe1978e1b244a384422b84491b5238542379358865f0cbc617853718550cbe1e98ad9065e36a406a800114310cbe9238e1108aa386c0008784862b0f44076427b88c609ea14bc945052e113441f429b84ae209c6638713050e0a0c348801f19a90a5e5688e4885233be46e7426991d219e423641a7853a15a4148829d0ad2071c18a829b053a01142b4829704d215d49ed8001034d0a6e98d829c852f0a4c14d873285270a742b481d1053a1eec02282970ad24c6c90a85750142019c149909b038e07347a293db15a90a4e14b829d0ad20a4c80681c7039a3c249ed90c6852f0a742b481d1053a15a495a832f052e0ab4746800105ea08aa197c29d065e499414e92b50ad10cbe14e8569256a0a5c15683151fea0cbc22c8ff0865f16dc14e431593520a7214fc01f07410a76721829d053e0c5490d845915c50c5614e8e43062a0abc14a91791ff90c5614e8e43062a0a5c8bc8df4862b390c8bc8e3c853f0a7c14e8e43062a0a5c8fd8da4862b390c8fd8db4853f0a7472191fb23010a76721829d053e47ec756429f853a0a7c721917922fa486c22c906e853b0a7c721829d062a47ec7444315853e390c8bc917d053a116490d8fe6853f0a7c70d8e191c860cbc025831513550cbe72190fd065e0bd46d4432f9c8609a42d88e1b062b45e422c8e1085b307241b442cf80024972165c5ab1016172c2e882bb27e2470486e917f09b2477c09688c4858f12bc07241198112) (ReplayFast.packedGroup 6 0x18e46b640458816012c63f403b806e00ec6438045098e3272022c04504e9023e321813b2891011601b803b190e131427c86f9006d00ee02284a1006e00ec39391f3097632a201dc08f193a11546588771017e32540478c9d0b4600d401d82a3028d02fe01b80bf194a18042d68c8b192a0bdc06840bf811e112464e408f808a130401b4045806e011465686450df232c422a808e808b0114650807f193a12c401e407f8dce00da022c037008a129c2588ca9193a192426991c70b65011603f8c55006e0114047c6e719390116214804480ff00dc1ff8c9d096200dc1ff8c9d0a9e15242248ca50c9e118c05f80c307c630f2022c54f184211242318ca4807b108c0668228806f037401b807f190e01149b39179007900de01e824d007a47a4022924722f212e404780fd276a048c01b933d0089048e022863f007a152c2a68355089e33c467487d114e2339207ec08f007a491c25c807f23d200dc022854b0a9a33446678ccd0c7e113c3e88cc914e23312047c03d248e12e403f8037008a152c2a4808f18b23344666812925561bbc22787f701fa3322047c03d22f2023c0948255007a491c25c9179006e01142a5854919da33cc95586ef089e1fdc67480fd901e4e740fa8544811f01141aa8c5c80ff43ec01e406981d206d40e084908097153c2a690ca807b03740228001007a12840348c9d0966330425a8ce106a2012c6a44069807a12bc022404b83923cca01ec001006e012c149803d08aa01fc07e403d809600f40228069011e062c3f98123255600dc22a8d93032203f62248d8a811f012c01e8033008a167c3df883907ee10941aa808f024600f4025807b0002006c01b84551b3203f409ac2cb0039048e01b809f88aa35f2047c037055901a601b82ce8097000406e8037008a152c2a48c9d1ada1bbc2278d61017601a4406804a80d3037464e8045006e35b42278d6101761bbc000854b0a9201a4025c54503ea0fb4074804b198101a601b8d6d089e358406e8c9d0002204441e807f008a1fcc9558d650e3a00dc6b6844f1ac200f4660806903223572034c54f0a9a017c91684131ad216ec2b38ccb06aa1a9493d8ce0807b000400d80dd006e01142a58549007a32746b68c6f0dde01a42278d610176193c3038d5d03ea023c2a28cc1101a1c740f283551a0640a4670408f8a9615240fa81fd04061514421880d0f961fcc05c92ab02463592034c03d18de037464e8001008a12cc2528cc100d2359201ec045095e00f2034d35f011e019e0348067026901fe10483ec807b0a4c01b818708aa320401b8455000200f46cc89a91aae0d3c9068cf2807b0104022803d08aa00dc03f8d7d00da027c0e883531aad061e0c38292859f115466842ad88aa33ca0c3c03708aa33440c38c8083171094298912103150a4e06e803704eb115465840cb88aa320205cc0bb0172032a12ac3550089012e0259292849b1284923423b806a34a20f2c54f0a9a2fc206ec45b006e115c6b6804521f645e49ad40cb9a2e02cc6b0406b9ad2109c6374037819600dc03580dd03ca115c6b041e580d600dc065845101bb32742248ca4819700dc0358401019633242288c8681970114035803722f24d9c1aa845119d100de065806b008a18e406e81e50b6216bc9c68c951a6e33646948d2d006e12bc03f41e58c0218e430f8c951a6e0794632823b1a5210048bc8cbd06aa336211dc0010c7234dc214881e83cb000400d86350c0215342a490bf08d634a4a0190e70c9e1b742378d2d07e6108c61840dd819618040688035008a15342a4861901ba2f045e686671776138c3308bca81bb0004065860101a216bc01a854f0a9a11bc2ae89ed173a2eb44b1844312821fe411684e108d6296c26b89011755034609280350a9e15342a4861f14de034436e83f3175a11bc5e040d18a9e152c2a48baf08de2f1a065c001008a01ac06580d101ba07942d7931f0c0229c43c19225097208ec08a800f28064c248738013080215342a4846f0c3a28bc27184e515d24e3c24988648477002c63d41e5880245e49b840dd81a20114035840122f24dc4068804522f210042288cc906aa33a2068c0d108ae0372068c0d1008a352417b81e481bb18e40358c9d195a034464c80cb055a0114354824d19420374000861b0c2e006c4b3844904763292126c4230af2102a11dc54f08c609ec47484e1187d034606e80cb05a601ac022861b000218e40688c9d195a1124652823b18aa485464588870ac2328211dc54f109614246508a83191d0346000854f0a92115c6b4859308a2358406889a918de04542138d5d08c609ec51284e1144503466b4823b022a0344637921519c20a8c9f1876b0eda1c74390840b0bca35742dd832a847700042a78549143a11bc50b40dd80d601142578c9d094212cc2528cc11aca050c22880dd1ac107961a88ce081bb18d406e419189a609ea0a3c6391959032e17b80ca80ff108c03f80cda242102a065c06b008a325466c84571a5216bc1fe92b6815f02bc62e82b119e102be15382a518fd01ae17d806a8143108c205406b80d6011400080ed041232f41aa91af19b101ae31c800100d6152401a80a111d2481417d89f516fe0c941bc40a1806a0bec2379359000201142a7854b0a9a03b45d78bad233e13842738bb51756197c5d9406b808a015c000814705d6))))) (q (q (q (ReplayFast.packedGroup 6 0x361c2318b4a811f021403f8067008201142a7842905520284003c2a9085200cc2a7854b0a9a023c25188390f7e1f243e087cb0fe61cdc390847f08fa0024003856d0ace024c21d9187072e3542050c4631679023e2248d84810b01fc0338045009600ec01b854f0a9615346788ced085201d42518cb7009213146108975184e30a420b84630da501fe0338041008a012c2a6807f19e23374269842905622d0203fc04500f6010403f83f10ce901fe0338041008a153403f8d5509a610a45a0407f806e01fc25d810e80ff050c0a6834f068632fa033c07f009633840208d49069e33040338141068634f2033c03700fe33042628057a7fa00ea020c045009600dc02086c500fe35a467091751982019c6b281230ffa1dd402b4041808200ec22a84491b3222bc6c34041806e45d4362804500ce021403a84a30081021602284290096333467684b1029234ca033c0370976134c00f84fa808b0114033808f007604a49114067800600ec0338c6b00d63532033c04b00ce021462e408f800631cc01d80cb089222bc63b4085807600dc1a7834318b2350c6344067800600ec01b8085011e33142629361038e019c0ba408f8096000c042834f19c90216035803a808b012c001803b006e02149918d5d19c204a4036804526c20744660834f1a91021601d8037261e31ba03ac4ab23ee20e2035c129003e011202bc23b192501160368bde808300dc2a5854d10721efc87687f308fe023c0988cbf14020d7c1b580fc805f01d400c804903fa080c017403d8b2a00cc1fb87bf0fe600ec2a5854d029234cc23f81312801000e01b8045000612ec02b8639007a1094065803b006e010409480a9017203a201ec03d00fe358402b8639089e35b202bc04500fe00ec03581290152021405081551a0a0be40598d291a2e338428f80571a0502ce022803d084611246c340a180fe0282042c03d00fe04ac022803d0846059a01ec003008a00f4042806b80d6108c2128c7e80d701fc0354085806e12ec9c2403d807600dc00184bb008a01fc0948607017200f404280a1817e35b2042c03b006e12ec094860703c2340499f93590a1a119c1f78713039a137201ec03b017634140018037097604a430380b900fe153c2a68455007a34a402b8d030fc20bbc68b4057807604a49b592232052030c6604003808a01fc0018d650846364431c84551b25011603f8003007601146b28d33010a36142258d9300ae18e468f8d9101661f8c050408580760114001807f1aca00dc22a937f1b25012e01d939f006d011603f8045010a31bc02587d50e5a1f3c3f280d11ada0374095c44f1ac1037601d8609006e12ec03f8045010a31bc02587cf0fca00ec680871d10521f5439680d11ada34a44ff8d690c920fbc99740d180fe00dc324803b1a52015c68b82470166340c6b08257267e4e1c2868826810b00ec09480a9008200dc25d864901d202142ae801f17be17d40c28842810b021401b84bb0a9230ac29e8c38810b00ec020812901520eaa022c037097600ec0228041025202a468280e905a6021405cc3d30c8902a605a80b7127d021605c8045007604a401e808519e21c14918876b0e3a079425880dc810b00ec2a6902905d634346908be71a6d011605c8085006e12ec324803b0cfe1b143608d55008a31fc3ea80330e6e03449ab80a9033e333c024932481a300ec13580ae8173021401b84bb0c92176c2ca85c101421c7441480d10cfe02e435286c50bce02bc66e93d518d50346050871d1052176c01d803d02bd02e6135803a810b021401b85a70b5a11546cc4085806e16d42d685730976192401d80a10e3a1efc22a8cf3061611246c580bb228a452c2878467096212dc668812b040648aa01ec7ef034d000e01d8003009a16cc01b4003800600dc01e8cc1098a021201ec03d000600ec2a791f30fea1f340f28d0301a202e46b48129245a31ba05cc1e51a06153c0688d69017248b463781d12052030e0618d4881a3314401b40c3869e338205cc54f1ad248b42b48c6e807b000c2508085094e00f2042c0030076030c04787f50fee1f343f281e50172340c09d808501a231ba042c1e51a06095c01d8049006e15349968d690d8213fc27d80010aba0664042413b807600040e484b51a920d0c67040c382a234f40a0801f018503f66488cb8818700ec0bc803d807600dc2828cc08007128c00187bf0e3a1fcc8f980c2800700dc2a5854d007a47cc23f847d000604c42b1863d07ee108c21280fd18b20e7c63f40fd81fa333c31c82ce81fb1f7401b403d8fea1f3401e80c38142079401d8037018603743608c51000232e4262848481bb00ec6678d0d01a304a49b540c38a6231640618c7f08460112061c037098a169c36091eb22ea4afc62e8c6b068631a201ec7f50f9a07942988037007a030c63f8c5118c1030e01e87f50f9a079401d812901863434814922319e20d3c6aa40c383ca00ec3f7863908aa343a05fc4231b3100ee05f8457007502fe01b86e7018635a401d845b017d030e01d8037018603f46b685ad02761dc42288d610c0234a406e80d081b700d401680da82771c9c01b84c5097633040918d6481fb183c07e40c38076030c69480370b5a00ec2288d610c02034430e84f88247129c8f940fd818600ea06ec2f725f103360f382410415030e22d8d6c817f) (ReplayFast.packedGroup 6 0xdc01fc6c502f500de36283dd000a102401f81ff00e60a1c23d870b0ad2257c170812f166a351c1049133164e43741b288d302be0d2c3208f9707ca01ac102813d09c613549d2803700ad01ae7cd85930b760bfc1e9856921ae3df44288d9b21a500fe097895f04ae15a41ea8767007e05ec1b28557002a319c86b81010dee476480c8eb6807f1ae43a6866b0ce218ba00ac55727ba319c93b884e800b00140d38257002a18a431d803f0c36185c34880df126e43740a7806b020e051a06fc03f000a0054314863b081215a41ce82f7031101ae01f8005002a18a431d81a700d60bb49028c9680d700140d385d700d610242b486c5032501ae00a8629000a069c31d803f0c2e095c30d86910e2624dc586895300d60f746a3406b802a18a4002863b007e185c0d382570c361a44389814f0dd2234430e83cf005e11bc00084090ad2481417680df00d643ec3b440df924a0442035c95108ae4fb201fc015000a18a431d81a704ae00fc2bd88270bae366c49c87eb0dba053a01fc005002a18a431d81a7007e0e7402d83cb050500fe00284090ad2019c0c44005807e0f743c7803f049618e42f685ef0cf2006c00a84090ad2037c002806b003a45e4067406ba31e0a1434b801700d500162f685ef002a0cdc002920481bf17b42f784090ad2037c06790dd066e45fa06fd179026900fe36383de807300e4019803f1b4500560a980010b02006c07e81a7067218ec8eb8283050a189401788d5281e005c06f85b5002a19b434040fd8d8e0342060c0c101fa246a060cddd105e36ea00cc01d22e2033a002ce4d12f616042f7833707be08748849331003218ac8ef80c1005e4584204856905d2048c2ab8005055618b20bac0350865058619e885e82bf0234045856482b702fc6dd828b1b79055645b829082a710242b488e90496452490d863900a600ec0d38d47031e252422382970546157a0a7c8fd126d001e3d280068043075c15c8020829b060c11a808908c105261178397285504b613681a681d715a470c40638a6e2da2017c03b00c6475c000801b0b024c3431d8625005e1b2433692471fe600740a98f78805f018c01d91d70b0200040178ba1050a069c034863b0c52195c36b84ed09e6491c2858097857a0582017c3cf005d018e363809701a100be0008225005e00ec11580630d8a1b1c19c80eb025a13b48ec863b0c4e18ac1428d0b226a069c59f412d8076018c00086c70dad03ae0269247275e03ac27680b504d1018e000802f00c604b40269247098203ac27681490d9104b6000822b044a007448c803b0c76018e000822b04e6006c2f685ef23d218dc46286bb003a093c03181bf022e14848ef4097805e18dc18291e90bde00ec2c080010036231435d88ad028e25342368223043a1344440801c80c7000400d870900c6025a08bc283022e06ea035c06f04fe051c236402f800201ac87d81b3005e04b410181fd11f61c2c0a6801d0576381426d81d8829b00ec363863a825b01ac00081b6805f006c349814d005e2e82035c06b007613b427184f10cf20aec31d91e903d901ae01d8001248e04b400c937700d6443400c814d0e26000400d8011113616041e9863b0f4a17bc3639329115a00740a7830f12f904b60aa92470002006c886814d0e2601ac0ad85ed0bde464436393270f4a0074591812d12f9056e0aa910d007618ea0aac00102a712b45d0414d8e121a5445c41498e1a0c1447440418082279a0a3c713115a1d8a034c04900d230020a1c3d3062904ee7428e6d06aa3b92098cfcf06aa3d7a095ce691d020d5476f412390ee1272088c9950a72150c51a410fa26e12a207ec34f06e103760ad85f3000901ee03d8c1c81a344dc47440cb8d82030e2d38309064e19ea05fc2a1052a3b9a05cc827050902ce2348418815f0bfc0e2862e81431a543da409fa08a3e741a48f2a8007000c948409380064c52047c00302210216001882080ff000c395407b94ba25b203ac17b06d6049a033d21f02fa0ce2030c42b00af23e4197404b806a1f1a022c8e301aa052a020c9a5046e06041c8804113f20f4c0a5815703561d3c3d383c727de46d2020c53b02960f141d489e88077000400d803b008219ac379815280830bec01d85ad128500f60f4807300c100ee02082fb000200f407580490c6a18e41128d6b235e08ac01d86bf04e623544648911109e0112020c2fb000200f407580490c6a18e411291af04e60104474810b11aa24441408045834e0de40bd404185f6000401e822508de014c086403d80020bec31a8639044a35ac8d7822b007602d48ec88ab01da01040d38379007a01142ae814502f5011647483050f4a08fc2484041844a03b4142803d87a6366a01dc9530d62007201bd19722ea2332003c20106e9000e0038003006e172c9bd40038006001c31c8d7d007647a422a8d5c800f000c01d80370082001c9878d5c800f012c001804119ca35ec022803b0852001c02b8cc50092072416c803d094635da02bc007000601046bd8045006e01d46bb84bb26fa1be404f4007800601046a6804b19ca001c1a78cc4800f00dc00384bb0286015a003c003008235ec022842900963394154803b1aee001c03a84a3198a48c4024800105a64eba020c07f00ce0104022807b009600dc2a78085011e35546c880af069e128c66784c50892)) (q (ReplayFast.packedGroup 6 0x1ce4055901b05123fa2055c0db015629c481a405da01a41c481d805d04ed037612e8db91dc63ac47518e9300ba0c041b440b185761364058400986aa0022058c5d112fa25cc9c9400980d643ec058805f217e29c473385031b42168431f85af21d6003c8bc90c5244a128472e82e70ed61f2c3f9806708fa120c22e84cb001210ec08485fb257a396a058ca7100be01ac05886e70b5e43ac005863f21f6489425084511e4a4f9c3b5877321da1fcc39c800305e23c5405587b901b63c1429682bb099611f2058c05b21f629c42288f5c80d743ec03d91790dce04ac8bc90fb00f61b9c228806a80bf43ec03d805f22f21b9c05890c11fa60d547b1405b80b647e2058d1b10986017c8bc86e702761b9c8bc805f2362130c5388451026242f203dc4d309721a1a02fc6e722f201ec92391b107f215c41fd800d083e134c05892b914e2017c229891281633b7c5388453216d01ee02d860f00e7019c234863a80df0f74116406b94e23f2c85b83551eb5019e37e88e880bf45e4095405b8b52172c87a85f1001a138c993405786a2236a022c6fb183a1b7421c403f8b4e131c0b240299472150c5294019803245e402d40198032398401480191cc2011477780191cc23c7c02b8f4527ce1dac38e8783001e114401f8f4080af015c31c8f4680b700640148e6080af006422d8e60808b116c7a3403f861a371453890e714823cfa014c4571e79006600c8f3d005211247a088af26b23cfc22e803f0c723d1201fc30d1b8a212c78f402980323cf422a8f46803347a47a29247261e35ac07284b90cb23d1c00c8dc5263e04a42b980a91812113c7a0914b08ce433c0e6856880333d0c07280191e7e29c40144019884e170402f80190e3a077c40e8f1108ba04fc014c44f1e810066213882913fe3c7a001c029226e006400f83a1006a000c0148afd00a62bdc00f8a430002273427684e708de2c0458181ad15fd00a601a8003003e290c00c8af9030200044e68b0700522c2c01f83850a8e2bf201fc003006a00a45858b0722c214ec0a54029806a0f4c0a58003003e290c0ab801910e22be40c08001139a0f1c0478afa803300d4001801902960f4c5859373006a000c00c814b078a2bec1eb823f22922c241e98b0b003e290c00089cd11b22374029846f15ee2bfc31180b11606138458093cb15f9006601a8003003e290c00089cd046a04940fa80191616055c0148385078e2bec047818316061a844b78afd182a1d443af8045125900a601a8003003e290c00c8b0b02ae00044e68a6f024a44dc583817f16121c7c38c93c680331bb40fa812500324524442839d04360eb200cc0350006007c52181570dda07d400089cd046a0494584871f0e2a1984297935d160a2c0c35088f48007000c03383c5003e15a40028125006a0f1c01483a1003209bc998889f0aa6155c06e4029878e019c00f8569024a00a431d8789105900a6014801f000a049401f83df0436330c5eb403f800a04941e3841100ce0f1400f80011376016c2b480351d6e18b46a5855721e201ea014c067078a007c2b48001000a049401a913708de0e844dd83c70f1218ec0b980ed1d6e3eec31690f127ba110c0fb4003806a29bc001814b024a4584002801f07420f4c3c4863b0bb60d9c00080350052014c23780571d6e05d4a1e800107a600d401f89f913ca27b438a81db099e03ba01fc3d3006a0c9411a8b791706508c38a8b7d099e138419a4029824a4584002801f07420f4c3c4863b0bb60d9c00080350052298c4d2805714ca298466a853304720cb401f828f14be464499d938f0e260584243916d0ca100a60929161000a007c1d083d30f1218ec0b980670ad20d9c000823f006a00a44fb8bcb179e0c940438533086233fc5c08bbd1786029c99d871302c20edc1b5831d113a18b2014c12522c2001400f83a107a61e2431d85db06ce000401a802913f227d433087ac805304948b08005003e0e841e987890c7605cc2ed8325010e13f40339161003e0e842b48367047e0f4c09280352676066c38986cb076e00a438c87ad19ae49b49658661069a2054108885d173500a68b0801f07a6049401a8bcd16fe1c5466a8161063a133c1b58105177600a43164003800207d40768002807f00d42df8403085a2962001c0010006007c2b481f5024a00d475b803f0c7601ac29c852880d736d4151921f1b4500fe01a801f1d6e001401f80d50e3e001400f85691b5a05f41d08da3051636941b591c10b4e4fb201fc0350a7227d2001c01f000a00d4029846f00ae000c01f89f680af00d4a204003845e44dc0928873070a014c125801f006a00fc4f289e913da29dc0eb80031d6e436c0ba4003806a27941ed822f070a15a40fa812513de05dc0ac800302aa056c0c192271102463c110917f13e201bc079938e807f08bc89b838500a607d40928035064a021c5bc8b7501f20f5c0eb80370302060c5b98b7d0d420f5436d87130c1625bc270843f248247e460e403780fe4f5a00ac015081215a414e86c7081215a400c4015881215a4002895f006e45841ef882d043a1b0400a8126806f257c204800507ba00dc1e2805700d6088c00a803e80d70f7402b8037078e0f144af90dd05c211ec37486c5000a10242b48b3502f6234c0bb834b163213b446083e080af0b5c43d847a806f0f744af8005025e) (q (ReplayFast.packedGroup 6 0x3a468580f3079e0402079c00f001a0424366841e81d30034008804900a2010c0278047005600fc079918d01de03a2079c2fd0e1622ec3558adf231a03a41be8313017103a62048386807f0124027802b05fa010c028800d007e28cc00e403f8092013c015804700860044074803f0612127402b40e9808e013c00886c10d76198c02b402b8c72003c02480510086011c01583571a164bcc93040b59f2a37642148f9a8057003c015804900a2010c027804705a602d4416804700a201243bc8051008e013c02180490056004c008800f25e61804873940308ba11940748e7508ae3e52074c3c106a20d0c130876b0e3a03a470e8e0d0b5a444c1ec40e981d24154916905a81d348c425080e920e21be444b938081d348b447290650df20e9c9c040b5905a383c7c9904f27c61dac29a871d25e6439c520904a80af0afc02b887d1f3d02761138c7880b31b1c8eb404781fa01641cd839d0006013c02880490022003c1e78177008e0bf41e1809d0c6e3eeca298053016a11d44fe40b58786027405383dd06e60c4438988bf0d6e144c60e409d8c76475c4fd404781fa01641ce80130006014430e8635016a185c30d869f0c720e6c1e7817709420004027804300920044007800d008e11bc270841b21ce198c411809d0abe0a8c07989d4813b020c2028132808f03f400183cf05be004c30b80590c361a7c02886350c720e6c0bb839d009e0124015800f11d213f44fe841501d20274411855f008e251a07ec059020a0b748c98043009e03f40c4800307a20f3c1e1800d02464f042be841e820b000c082812522fe0bc418c4125809e010c07e818900060f441e78059024744dc027804300a2359c56993b9221504160088049009e000c02c82fd001e0f0c32380ef07be44dc122812312d503f689b80590006013c02180510092004400683df0436091408280ef061203f4083c49d12d50416386870b0c660e0443480b8820313ac1d140fd8b4a0592079c03510a90166027804300a20124006805901e60074998828110d218ea079c0590006010c028800d07be0074178821d109d016600180f3003e0e8400283cf02ee18741c2815109da138c3d080590a721e7a079c003009e014402482fd01e630748eb86e080b32a7c54d8059154503ce00f823c81df503c44283b3053103a62328146807300e46468ddf005a39ea070c649092d037e31586270c52146c49340218f161ecc01040dd81be03746d680e901c238d2074c61b00760592070c4551c55037e0018e0e81bb18e40ca40db806a1624181917908ae4122020c0030e2e037429d814b0082000406d89cd22c20e744fb86610bc21eb2020c00101ba000c38b80db033e01044f389f700061c5c06e80db0a6627bc29d814b24ae205c3d583c509c627a435789f081bb0e241c98af9072e0e4c06e8b09266e273206ec3930e2e000c04492fb0a76205440c814b0f661d041b78213042a26341a283c526022bea06dc1af25f502de8dd86ac816b225c0b987b7034902c658b845b065102be2708b66815701d450640a99366023451040a1856e506203dc109179223c2039c34b208901be057831c80cf1154729405b80b6019c1ef821b226e007c2d485f123fa1724622405b80ce0f7c10e913711d218dc31c85a921d6004c007858100b611b4035c6bb028d019e363806702e616a436385f10b8e00048e0863921d6003c8bc91e900d60bf440d8eda80d716a436385f10b8e43ac00885d30002172c8e086390056003c8bc931f07fa47a400192772032007c75b8dd91c3637046d48e1d1bde384c7068dff09020382033c5a921d6004c00680670b96443499380a10be1019e37385a921d6004c03383610be20f442be85a907f243ac00780130c72019c1b091e922f217c42e4800123820ec4035871324ee40642bd86df063e00442e984ef263e0e840018eb708de0cec60b89090436127a035c5a921d6003c2f8857b088a0f4c31c917923d223a48808233059a406438340678c721262031c8c50be1013605c81a6807b000401e804d01521e8a01ec03d226e000401e804d0b6647a400490fb248e12e403180670e12254c0358517235a2432035c04d01761e8a033c51510664e72031c00923d201342d9803d21f635ac8f78573228a22f4986867911d211b411388ff18890176424886e807b0004923806309de13848f7858f0ae235ac8bc804d23d2002401e83cf00ba000c688819d23520d7c0d3846f166623dc239825907ce109c2f1403da48e018c27684ef097235ac87d9179009a16cc8f48009273a03a405b80b500362e8436983a124824c3423781eb0df601bc2ae803d06da069ca1b8b430a562d22031cd6b23d21b5a02fc2c300c62daa02ec20709e9012e9fd8b6f0a7a2d6a004c05b001235ac039400980be16bc875800d00121bdc45c899309b218a44b9400980be16bc875800d00b601ec02580090576106c0d3846f14e2017446b834080bb20ec1e484768013017c2d790eb001a012c0098009001e43ec8bc86e709b2017420a806680bb107444a862910ee051c35e845110d9012e02f85af21d6004c006888b27be366c43f841f09b21c4a004c6e721f60024072806b00be16bc875800f001a45e485f90c500b602c402592bd05e2170c1de87c48097097409b83e90096037400581f900ba4f8c3b5877308a2) (ReplayFast.packedGroup 6 0x139c59f8b570d8611bc5a5405f846a014421783970e2a1bc442d8119167d011e04a804300960f3c001801f00022d7c4f18a531616035c0ae804700be19f421781b901ca2a24763405f846a139c5a48b670112060c06181a8808f010c5af80950096007c529804702ba00044f183cf1616035c001856903ce09049be805f095e4ea45a480891c21017e0728a891d61011e021804716be149c5b540478a7a14ac5ac40438002025404c852b0086017c1e2801f09c213b4028823f013e28140f380cd079e47ec001804702f612ec46b80bb08de1d6a04fc71513ba29345a18b61072e027a02fc4ed003e05c426284c30f1a007c052805e813f08d43308c0c80bf01441e7800321fa17643bc805308de18e462d873d00e219843e14043812a026429b800100be079c502823f00860f1410583cf23f6000c58380470c2205ec04f803b1509010e50289df003602ac0b881690f1a079c1e292af079e000c58390fd0c22035c2bb80431d5d026600080a309da014400f8a5313c613845a48b67226e0e1458f8098814700044f1809500be0f3c58580d7000608fc50280af04ca476401e83c5008e05ec051802f08aa4aec04f40af879e000c11f81e7140a0f14105804723da13142bb40a1879e000a04ac001014202544878a990a862d7a050c095068202844da812b09de2a542768a39011204bc02840a1812a0d042a189e301aa02bc2778b4914a61b0c04cc46f16a9025604c80950142218c29f8b5b0002277c06a80b1003e293a058c6dd033e02c428c80b700a20e5c0ea8157189a277c0fd87610ea630545a240b7843219cc08283d10f0a000c90f8577229221ea058c48d091e02c4339810507a21e148648003243e15da058ca4f090e2d8c0c1805101622024059c759029102c623c848725ee2d8a050c001012a14b429f801b01421b741e8800301da44dc05886190c2a18d4663801f12e20e82058c75d0dce1762050cb5913ba035423789dd168613bc5268b4f0d8613845b0409581322a7c05b8a990a4e2a7404a84f302ee28e415e86dd15322a541fa856901421b8c23884e7026a2a5c44794111535028609a8dc6812b2a5402880b71532149c54e8099153e22c40988a390cca0c3409a84e90dba02849ca8aed012a038424d8309016604ca050c13509d2000413d80a10eba0c9c18a80b08143028431c813281431c0c93780a108ca24ca09ac6e7244a1d72098ca9907ea01440cf8001014a1b8c0cf8a99057a05dc33280e50dce371a05bc099153e02dc0008051152a13bc51c89b50dc6138454d812f872e08d4028942308de2a5a05bc09909da2a7a04cc539099a219c36e812f147204c404c805111621bec44886590e9a1a141cb80b724d904c651c80010c3a26d400181e301da2a540008089014a36a2097c001026218740f18003099a14e443389b509e2014438c8239074a156c0978215102e11e4243880325ea2a6a098c559099a219c00084f10dba1bec33b88890dad04be9ca89332612441c30e879b0006078c0a58acf240a247474a412b89c22a6a042c845010904a648a84388187491408e40619a160182055c1c922c1019636380c30006016c4d48065015604a470840ab935218e4032800308aa04a470d407382522912032c6c71f76016c09580ab0346000c0be807321ee0ebc032877680e70c44097406588aa1b1c7dd812b0156068c00186390c6e05f48398f9d025e087403283af00e504be1ee88be8157000c31c8637000205f480c831b068e09b4055889e825718e402d817d09ee000c00086c71f7626a4095901903ba0d1c89a81310f7e1c74097846f22961402098c8f703ba00cc80c83f70a020944494412f800218e40be812b20320d1c02d863713521b1c1ee801f09fe13f458784c909961c4c24584d325a6135c2398929092244bc12c8881077208040f9412b800618e402d86c71f7618346a981028253000400f8eb6824b02f412941238002072a083c60512090416339875c8167173c059403180620b9a071c58b01c504064bc882c806b00d454740f38c0a2c32074c62b0705036648883770cc5028644b938680a302840798aa100a22db4277853f16b902860748b0901e62a8400080d901da000c05040f3968e03a4001805116da007c1e98a5116e200044f0853d16ba13842378b65029a2d4a074c3d1079e2a842a18b7081432944052868d1b5101460288539154101461e9853716e1013e2ab802b04b50126481882515d500561ce8014808f4f0419f40439b3622ca015c04700a201242ec83cf0056187430d804f251e004e02380510092003c009846f10a5004e25e816f008e010c0288013001e13f447486390d36342c23b92f3082a248a027c0e90056011c027804300a2012400780f30c3a1b1c1e7928f05be13b40808b1d1a1602d423b92f3069602841b287770852410a080cd67128a03f622b8b2681e7014402380490bb103a68ba802a807f4dec02b402b8092013c01582fd00860044006803f105a033c5199331226e03bc1ef8309048a041a01fc0490056011c02880e9007e46341ca816b07a244dc6b3403f80a2011c027803f0056010c0248011215602d4079849d0c960d4458e40f3807e010c02380511a1603cc51582dc81e7010c023803f00a242ac074804f0cde05bc1e8867d00ad03a601f802b008e013c02180510092)))) (q (q (ReplayFast.packedGroup 6 0x23e009802d023d01ee4f58611144101e601286d680ef0094a054071804a4c32003c0071a1501b6463838d071d01765a28a7d073230da02cc025226e031a01cc0250c7500ae06a927c804b007c01580250002006c30a861908de18a405b4025805600443148025007214742364039861a18e40088039105a010a01cc05905ee00e202cc02b08de18e40088059015e154202cc6010022187c2d8882d0aa100e6001800b0071015e09380570282036201cc025079900b607b80f917c500ae00880d0804b00440128e05001200b2012c30d002200948bf800b0039009631480250022170c18c8109253a180c26d84d3082a43741bf80710e2617fc18783bb0c36255c28b40258002006c008861900120094314830d003a01dc2b58698804b002430e80111c0a0074036899e8027000402c80250056000c1e88013007100960028025143e0c945f54039804a01e2015c02500060f3c55f8325137d004e38a802b0cc2000c1e88039070a007c00989ad045e055c2a080968027000c1e880390786009400f8325127a299c5ec80130a820d7202ac4e1022500e60128003079e19341928be9157e14ec5f6402b80560094001801f014a0f3c89b83d1078645e400e8d6722fe325c002807a80570094001801f014a0f3c015913707a20f0c01c8d67000a033c27e87d7231d00e61378d6680570094001801100aa00ac31d92410c4a01640d380b9002e026a015c0550022009400183c307ba0bbc0158227017a0b44064925f059100ae02a800305de0f741e883c3004a032c1c2801f014a0f3c0158039000a0e841848fbb00ba0b443169103041e0a8405f815710da04544d6403980060f3c00f89d516922cb49c48a951492023c07281830cc200e45a084e300a1015600183cf0022007c1ee80550056009417e80a500b202440658637028a18b414a82a11742489c2aa815a8123004492081a7174202e202cc003079e025202ac00300220bf401283cf00aa18ec314805880ab00441ee80cb00a901665d08a7280ab089c012800307a20f0c17e801f014a0f3c8f4863726ee50042de86d50c5a2bcc225891f11be11bc2338d6705421af2012c003003e02941e7801b0786014c06180cd0022475c1e883dd06b601641d082ef00aa042c9a280e109fa009404e40558c56016466a9109117e00ac8e0868906e6024402a81ef22d9033600180c300a6007c05283cf07be0f4410e91df05de0bc48eb805b1ace00141ca864d01ba045416040c381860f7c174943e818700448eb80a380b20c2493d85ab05d206f202cc01100b1027e06a81fa812f4d7450c84e11435024e21f84410ae62592019c03307ed01ee49084fc80171b9c005404ba36617ac7f2402d861a0072011c30d0e921a740e180030c72008c00e8a8305ee115c73c8ea71d7e221c76140238d3a3af4715802d209204540688e2b21261174231908f00460fac1579048801701ec85f803d0022016c8bc92250f0612e4021804b0016393c6f282a71c6101ee8bc805b00221d2c02140618562010a025c09f10d50116093835900ad00ee0bb803a8083049c3418056805700ac467403f910a227a01ac03500b6000401b8ff3003900de1e88064806b00041e983d101da0f4403285cd26f6016c31c8035008a000c00a91c10b5618dc44f837710f20a64093403587a201940018015238216ac2e6803e802b18dc000801b06c5004e0eb83d70732021c38a82310d16060c9108f3123ea302c01b874f0bc217742ef865b01ea03e43d98093081e17e492d40118002007c01a861d0c7218d400a839d05ca004417b804b008500460208011049600d430e8015073a11bc1e7861b00a6007c00080130aae233c9ee810c809702940804041806a187431a8015073a0b9431c83cf05f60bdc1788001003e029491281770076069c18b8945100a115c3f8403b885e025c0724015802200d430e863904960f0c029801f00020a7c02184ed0d8a069c002922522fe09f42888014806b00d419880ba806b004400180530496000411085fd0c6a25cc6cd894b050a1c8c11281070ef100560528060802300d400f8569002218d490f863901c2010c00a83a112e60b9401d896d020100560088015008500ee3fd93f111c100d600f80010c72069c0708011000618d406180410ad2487c6cd88e9253a03342b985af01461a9401d804b0942138c01a8a47024a01ec23640a3800218e40d38011003e000c31a80c3019a16bc474929d01c21c4c020921f074213f460b86cf014609cc2e940a38ad2028c2a840e18d7e07c2066c0111b3618d400f80010036187c0d085fd12e207c2061c01b0c2a186405bc57f12e5004600f80010c3602dc8758011001a0ff48bc80a50c72030c50380430dce1da2061c6390177069c02140b785ee000433c861b0c2e18e402181a70536029430e801b079e02dc17283a108ee22b408085d712d902de4a2803b000a03f205ac26d092902c647c80b1011a022c4d740b193b2022452540af85ee20b2055c0ab13323892055c4250852420a01cc961167d00d601c86a7006a0f04a0680a3806a0d5c05a82db0e6101065838a431616010457e4049980e012204fc797054e0a946da4099a5364b2a02fc4030859011e9678242808702541e980950086012c00f8001079e0f1400180470a7a292c4ec8b011662184406b86d100be) (ReplayFast.packedGroup 6 0x1e201bc5430033010c001801b078602bc04b801b009e001402b80670da21c5400f805d07b611bc02986230032015400984e10bc20234267808280331c543458085042d00160028042802344044744001811e004403c8019003e0244404846f012a00dc04087df07ea01f400093ea806f023ca0984e10081004600c884d00f6004403c804b086a023c2f0807c80331ec403d8079003e02440c091b5003202cc0274019878a0ccc04c4011871601e2003c00701420062003c02f007600dc01e80190022007c2b480070c4e18ea01dc015053d00de00c83cf00c900b69528e1a803300bc00c80a9006e232c17a83d1002200f42dc80690246026c00f91d7053e18ec28380a5009a340401d80e309921224474883b0caa00b200cc0a9006e01a401e812311960bd404e809b07a23464913801f053e0064264885726520b8c00a401980761c6c02382c7051e02c400c40a98786232a000c001015101ae537806a80d3000403440b594de045a058c001016102be0008110815729bc3ed40a594de228204ec0011ca1026e0008ba08133000450a4097800226e204ac0011451024600089b2811f000451040838002270a040c001145901fe00089b080fb00044f1407b8002283a03cc001146d019e00089bc80bb00044d040578002272202ac0011389014e00089c0809f00044e5404b800228d2020c001146100de00080ed078600049bb93ad0d8a032c034803d024603b417a8ba10022007c1d091d70c76490405c8197005b00540418991069200b200dc3d10036009401b80cb0672475c025863b008245c42ec4041a0320f1c359401b804a00dc0658339003e000400d80a51d6e0f4c31d86270c4a16340bb84071b8100de012940b003e000400d802507a205f40018037226e1bec24c86d9113213f402b91930081013601292410099012e0008142805b02ac83f907b084e3882010c025018d00660cf8015004a00042379137014a0e74010802b005a03e41b7873b0fd2006470d863b0c42117a016c001033e02942378025003200b470d863b034e037c952402d804a03ea015c021226e0e74029801500060f441e78043070a00ac07c8235064a2564016854315962b142f08715099e0152016cacd01aa055c60a9245023500ae1c2819f000200ac50489cb146e076c0ab8a3109c24df40bb8bdd01c900ae0cf80010a8626e44e481db0bc2198438a89c5279a138449a4021a26e0e74000805308de00540108051144e2fcc19292a306de1cfc3bf802b17660f441e78c430a862b92015cbf3144e0c941c2825f056a02d41594021a26e0e140cf8001014a11bc01089d70bc200ac00180191c3100ae1e883cf1452270433093d88043014c237802100060f441e7802b064a010a015cbf50a862b02010c235033e0004052805308de008439f836f01ee2c4c2f0801901d5008689b8385033e0004052846f0ea61f643bf922106f606c40108ae116960f3c2f0843d17550086237802509c22d342f093eb0032019a00ac00100260054237801f00a644dc1c2839d0042285c59e8c2514f200b411a808702421cfc3a9922106f6308c2708c208043005489b839d003e012c53f805d009e11bc0298001135a00b45338a490026009475b825f00422a043088078804300044d6801307a6083c118802b0e7600841e38a7480bb00044d68a49226e0e14052846f002600640278a5901ae097c08e873f0efe04b4159404f87a20f3c597404b802a44dc1ce80530002007c052846f0026012c027801900ba0f441e78a210a8626fa02ec9d5002627ac12f8dd90642069a027d137073a287c4ea8013004a013c75b825f00ba0f4c510807b00f319847ce928520e5017689b824b009e3adc0298013004a006c07680ff041e055c72e854327ba155c8f681771442043480c8891060d013e1e883cf1442150c107404b802a44dc1ce838500a6007c237801306be00b411a804f11e623bc0288b11009601f404080790e761fa48d9926b086e017203cc001011e025406b83cf1d6d01761ed878b10023f942f5827902da4bdc3bd807f02721ca2025c23502421cfc39d87530f161fa4910804a809f08d400a846f00a600b489b839d070a000400f80a50026021c090873f0e761d4c3c58019034e09b47f28beb06f648841ae4019804a016c7dd8e1b1c2211642258da92296385200ac01f00320e148b0804f00320054535805d0726296202ec015108e00545358019000201741c989ac80bb00545358001014a006400980d30a7629f402e8087005e36a200ac019070a009403c8b49072a1a5c00a84bf23ae1f5c7d84079803201e45408385004a0e5400a874680f30e4c00c404f8032007c1e783d11ace013c1c98a80809f0e4c53e853b147d006600c83cf003200048b0806500f1006600f8091073a004c00080a5012e02641e8940f1c1e013c107801902ae14ec54040998122004c000809b13d602640a5409b873a00bc01280db281e414497282d504cd0266048839d005e004c000809914ae3ada04cc091073a000405280131c1d025e0528013168a28748ea8a7c8123000404b8b45143a30dc00f8a7d010e024439f875327a209c204bc53915ba007c00089bf0472004c1078a3f24da20643a08098812b004c0008095041e44a456b4095802600ac45140918026228c56d402b802600ac53c80871679)) (q (ReplayFast.packedGroup 5 0x24008400f800e00140128c1d22f2016c00380250dce003c0b390c306a23f5a007c061000e0094002830d03ee45e43738040800f0c3400e800f0096003c003805b0b9a00741868629000a006c8c78e4d004e17bc011801f0cdd006e00e801a804f01ac0b2401d800e00dc002802500b600740be80a30002176200ec005000e1b1c233846f004a019417e8439004e0094002806505fa007438486c7000e04a4318829e803b0014363800708ce118c2378629004a03cc389806505fa031421c8edb0a1a029c45f84df039e13f2003c007001f00e406f80ba800f009409f8007000a0bf4001805b0bb1001e00780df0072003c06f8007027e20dc44f80ad06e61812007c093076a00740078263124e110c2bd86e500c600e200ed1a30175001e09f9179061a007406f80390b5646ac2e6889f102623a40e9803f0e21001618680070009002e046808b00fd0016017801f000a00f400e800b0b9a470490785ab0089001601e801d001617340008003000a0bbc0744005800a0002005c00b00670064000400b807a0074005846f007238141468d0b0029002e27e803d003a043c25084cb0016174401c400b804a342c00a806d00164124828904f2096166c68d8032804f4b4c28788c2802f41447538453209900360068017077d002e0138e2b008e002c71a4047804e38ac22d803d1b59010687d80c0804f11540128e34803744dc00d804f0cf2007c1ef8569043a0f0c00e8027000a1f5c27e4005a26e19e400d8039009e007c2b4801d0b9a0f7c10e83c3004e483c12483cf00a20094020831d09fa011c1778921150601d45488004804f00e42e68697110a503c2f780f10ca601bc013405187a2006a027c05b00b1006e02c801b003e15a4025c05b0039006e89b88e90c52006c1ef801f0436011c1bb871319860832023d119281e13f2020c041226e007c47484fd0c5203ba020d1370d4244640a086790cc500ee0b3818d08a242e201bc0250a0d00ae0129240804f173405a4019804a475a002c00300320bc400c800300020b1400280510056176c31581730532004c00f87a1072e00dc10f86610e3201f40138aa2806f0e5c07287ad0f0d00ae8eb800080330d6c000c003079e006c0218001064a00140018019159a2b2c00f83c3147a2af404383a9157600ac5648523158e004c02f91a68057007c0158a3c803300041188043064a000c00f83c30a8629b45f0815703ae039c3a8875f013d000600280370032006c0004019806e006400f801b012100660028043006e00ec00c801308421d4c40b80410c5211bc023926d0095011e01280350c7501060098043011a00ac474403b8036) (q (ReplayFast.packedGroup 3 0x1480c8001003200340268042800f00940008003000e00140814001800e0014012800922f2040c06180008013001c00280250026002401981028013004c012800505fa002400b80390c4a002c00890fb0aba058c105400b803e003c1d0800b0029004601c86250c4e00ac00380ab09ce01dc27683f9172e0122005c0130022007c0028025000e00b401d80430bc2002a00bc01300410026009802b00e20022008c013005601c4008401380b6032c00f8025000a001c0fb81031a2a13dc0008013152200c417f83cf006a1dbc014879901120c8a007c007001e001401290cd00b601c4015801700230004004c1eb000e) (ReplayFast.packedGroup 1 0x61a001c00080090dce001487d9179000601ca004c065001d0016003802522f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34507 : (runProg 6 (evenMask 217) (s34507,get4 s34507 0) p34507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h46 h84 h88 h90 h94 h96 h100 h102 h104 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,Z7367,(R u1 Z3 1)⟩,⟨(R u94 Z705 94),Z4805,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1763 u102 102),Z5499,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2732 113),Z6783,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z152,(R Z4010 u100 100),Z7596,Z152⟩,⟨(R Z964 u84 84),(R Z5020 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2107,Z6023,Z2107,Z2107⟩,⟨(R Z3016 u90 90),Z6911,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4236 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1130,(R Z5201 u84 84),Z1130,Z1130⟩,⟨Z2295,Z6248,Z2295,Z2295⟩,⟨(R u63 Z3237 63),Z7055,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4628,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1392 u95 95),Z5325,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2533 113),Z6599,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3517,Z7190,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3767,Z7417,(R u65 Z29 65)⟩,⟨(R u79 Z747 79),(R Z4867 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,(R Z5761 u100 100),Z1817,Z1817⟩,⟨Z2806,Z6808,Z2806,Z2806⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4082 u100 100),Z7740,(R (R Z190 u84 84) u100 100)⟩,⟨Z982,(R Z5071 u84 84),Z982,Z982⟩,⟨Z2136,Z6067,Z2136,Z2136⟩,⟨(R u127 Z3063 127),Z6944,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z378 u40 40),Z4288,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1183,(R (R Z5237 u84 84) u100 100),Z1183,Z1183⟩,⟨(R u46 (R u38 Z2350 38) 46),Z6339,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨Z3320,(R Z7085 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z567,Z4733,Z567,Z567⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5376 u100 100),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u49 Z2550 49),Z6713,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3564,Z7215,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R Z7491 u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z788 79),Z4914,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1919 u102 102),Z5831,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2921 49),Z6847,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4144,Z7842,(R u65 Z237 65)⟩,⟨Z1046,Z5094,Z1046,Z1046⟩,⟨(R u108 Z2176 108),Z6131,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u108 Z3111 108),Z6974,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4340,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1287,(R (R Z5271 u84 84) u100 100),Z1287,Z1287⟩,⟨(R u46 Z2367 46),Z6416,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3395,Z7110,Z3395,Z3395⟩⟩,⟨⟨Z603,Z4760,Z603,Z603⟩,⟨(R Z1499 u95 95),Z5404,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2597 49),(R Z6734 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3633,Z7256,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3882,(R Z7536 u88 88),(R u1 Z102 1)⟩,⟨Z887,Z4948,Z887,Z887⟩,⟨(R Z2002 u40 40),Z5967,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u26 Z2978 26),Z6889,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z284,(R Z4194 u84 84),Z284,Z284⟩,⟨Z1088,Z5165,Z1088,Z1088⟩,⟨(R u108 Z2269 108),Z6195,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3162 127),Z7034,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4454,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1356,(R Z5298 u84 84),Z1356,Z1356⟩,⟨(R u49 Z2510 49),Z6539,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3454,Z7151,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z645 79),(R Z4782 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,Z5453,Z1659,Z1659⟩,⟨Z2667,Z6755,Z2667,Z2667⟩,⟨Z3661,(R Z7310 u88 88),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3724,Z7387,(R u1 Z12 1)⟩,⟨(R u94 Z714 94),Z4812,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1785,Z5505,Z1785,Z1785⟩,⟨(R u113 Z2743 113),Z6791,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z159,Z4032,Z7622,Z159⟩,⟨Z969,Z5041,Z969,Z969⟩,⟨Z2112,Z6032,Z2112,Z2112⟩,⟨(R u63 Z3023 63),(R Z6918 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4248 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1151,(R Z5206 u84 84),Z1151,Z1151⟩,⟨Z2314,Z6264,Z2314,Z2314⟩,⟨(R u127 Z3253 127),Z7065,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z536,Z4660,Z536,Z536⟩,⟨(R u26 Z1397 26),Z5345,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2537 113),Z6620,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3525,Z7196,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,Z7444,(R u65 Z34 65)⟩,⟨(R u79 Z753 79),Z4882,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1834,(R Z5769 u100 100),Z1834,Z1834⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6817,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u1 Z195 1),Z4098,Z7756,(R u1 Z195 1)⟩,⟨Z986,Z5076,Z986,Z986⟩,⟨Z2144,Z6079,Z2144,Z2144⟩,⟨Z3086,(R Z6949 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u104 Z392 104),Z4298,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1204 u32 32) u56 56),(R Z5245 u84 84),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R u46 Z2355 46),(R Z6363 u88 88),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3325,(R Z7092 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z587 u44 44),Z4738,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1470 u30 30),(R Z5381 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2570 113),(R Z6717 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3574,Z7224,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R Z7502 u88 88),(R u65 Z66 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z4927 u84 84) u100 100),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u46 (R u38 Z1929 38) 46),Z5856,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u113 Z2946 113),Z6860,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z249,Z4164,Z249,Z249⟩,⟨Z1070,Z5098,Z1070,Z1070⟩,⟨(R Z2187 u110 110),Z6139,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3119 u128 128),Z6992,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4352,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1296 26),(R (R Z5276 u84 84) u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6455,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3418,Z7117,Z3418,Z3418⟩⟩,⟨⟨(R u108 Z607 108),Z4766,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1534 94),Z5411,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2622 113),Z6739,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3641,Z7264,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3922,(R Z7544 u88 88),(R u65 Z116 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4959,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z2009 104),Z5979,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2986,Z6895,Z2986,Z2986⟩⟩,⟨⟨(R Z295 u102 102),(R Z4203 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u94 Z1107 94),Z5174,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u108 Z2275 108),Z6203,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3166 127),Z7038,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z492,Z4488,Z492,Z492⟩,⟨Z1366,(R Z5303 u84 84),Z1366,Z1366⟩,⟨(R u49 Z2516 49),Z6559,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3467,Z7172,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z656 79),Z4787,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5469 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u56 56),Z6762,(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3680,(R Z7319 u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R Z7399 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z731 15),Z4842,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1789,(R Z5613 u100 100),Z1789,Z1789⟩,⟨(R u38 Z2773 38),(R Z6796 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z164,Z4048,Z7644,Z164⟩,⟨Z974,(R Z5060 u84 84),Z974,Z974⟩,⟨Z2121,Z6040,Z2121,Z2121⟩,⟨(R u127 Z3045 127),Z6930,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z356,Z4256,Z356,Z356⟩,⟨Z1167,(R (R Z5212 u84 84) u100 100),Z1167,Z1167⟩,⟨Z2340,Z6288,Z2340,Z2340⟩,⟨(R u127 Z3260 127),Z7070,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4692,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1404,Z5350,Z1404,Z1404⟩,⟨(R u49 Z2542 49),Z6663,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3540,(R Z7202 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,Z7459,(R u1 Z38 1)⟩,⟨(R u15 Z760 15),Z4893,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R Z5775 u100 100),Z1871,Z1871⟩,⟨(R u127 Z2852 127),Z6823,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4122 u84 84),Z7794,(R u1 Z212 1)⟩,⟨Z990,Z5082,Z990,Z990⟩,⟨(R u46 Z2154 46),Z6095,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z3096 u44 44),(R Z6958 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z406,Z4310,Z406,Z406⟩,⟨Z1235,(R Z5251 u84 84),Z1235,Z1235⟩,⟨(R u46 (R u38 Z2359 38) 46),(R Z6372 u88 88),(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,⟨Z3352,Z7097,Z3352,Z3352⟩⟩,⟨⟨(R Z591 u44 44),Z4749,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u94 Z1479 94),Z5393,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2574 113),Z6722,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3579,Z7235,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R Z7510 u88 88),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4935 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u46 (R u38 Z1933 38) 46),Z5890,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u113 Z2955 113),Z6873,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z260 38),Z4176,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1075,Z5123,Z1075,Z1075⟩,⟨(R Z2214 u44 44),Z6163,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),Z7000,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,Z4364,Z459,Z459⟩,⟨(R u26 Z1303 26),(R Z5288 u84 84),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6463,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3433,Z7135,Z3433,Z3433⟩⟩,⟨⟨(R u108 Z611 108),(R Z4771 u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5433 u100 100),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u113 Z2633 113),Z6746,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3647,Z7271,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R Z7565 u88 88),(R u65 Z127 65)⟩,⟨Z925,Z4984,Z925,Z925⟩,⟨(R u104 Z2065 104),Z5992,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3002,Z6901,Z3002,Z3002⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4214 u84 84) u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u94 Z1111 94),Z5186,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u108 Z2284 108),Z6223,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3199 u30 30),Z7043,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z503,Z4512,Z503,Z503⟩,⟨Z1375,(R Z5312 u84 84),Z1375,Z1375⟩,⟨(R u113 Z2525 113),Z6567,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3493,Z7176,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z660 79),Z4793,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5484,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6766,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3688,Z7333,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R Z7409 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),(R Z4861 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),(R Z5665 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u120 Z2790 120),(R Z6803 u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z172,Z4062,Z7665,Z172⟩,⟨Z978,(R Z5066 u84 84),Z978,Z978⟩,⟨Z2131,Z6055,Z2131,Z2131⟩,⟨(R u127 Z3056 127),Z6934,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z374,(R Z4274 u100 100),Z374,Z374⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5218 u84 84),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2344 u110 110),Z6312,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3270 63),Z7080,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4708,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1414,Z5361,Z1414,Z1414⟩,⟨(R u49 Z2546 49),Z6703,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3547,(R Z7207 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z7486,(R u1 Z42 1)⟩,⟨(R u15 Z767 15),(R Z4904 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1879 38),(R Z5785 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6840,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4130,Z7815,(R u65 Z226 65)⟩,⟨Z1025,Z5087,Z1025,Z1025⟩,⟨(R u108 Z2164 108),Z6107,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3101,Z6969,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z424 1),Z4322,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1282 u90 90),(R Z5256 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 (R u38 Z2363 38) 46),(R Z6396 u88 88),(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨Z3378,Z7105,Z3378,Z3378⟩⟩,⟨⟨Z599,Z4753,Z599,Z599⟩,⟨(R u94 Z1483 94),Z5398,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2593,Z6730,Z2593,Z2593⟩,⟨Z3594,Z7249,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R Z7525 u88 88),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4942 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1943 38),Z5959,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2965,Z6884,Z2965,Z2965⟩⟩,⟨⟨(R u38 Z267 38),(R Z4189 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1080,(R Z5150 u100 100),Z1080,Z1080⟩,⟨(R u108 Z2223 108),(R Z6179 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3151 127),Z7013,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z472,(R Z4432 u100 100),Z472,Z472⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z5293 u84 84),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2454,Z6488,Z2454,Z2454⟩,⟨Z3439,Z7144,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z622 15),(R Z4777 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5444 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,(R Z6750 u88 88),Z2645,Z2645⟩,⟨Z3654,Z7291,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z139,Z3986,Z7577,Z139⟩,⟨Z941,(R Z5013 u100 100),Z941,Z941⟩,⟨Z2083,Z6000,Z2083,Z2083⟩,⟨Z3012,Z6905,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z309 15),(R Z4224 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1121,(R Z5195 u84 84),Z1121,Z1121⟩,⟨(R u108 Z2291 108),Z6232,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u94 Z3221 94),Z7050,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4572 u100 100),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1387,Z5319,Z1387,Z1387⟩,⟨(R u113 Z2529 113),Z6580,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3500,Z7186,Z3500,Z3500⟩⟩,⟨⟨(R u46 Z689 46),Z4798,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5490,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2713 49),Z6776,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3703,Z7354,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,Z7368,(R u1 Z5 1)⟩,⟨Z708,Z4806,Z708,Z708⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6784,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z154,(R Z4012 u100 100),Z7602,Z154⟩,⟨(R Z965 u84 84),Z5036,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2108,Z6027,Z2108,Z2108⟩,⟨(R Z3017 u90 90),Z6914,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4238 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1133,(R Z5202 u84 84),Z1133,Z1133⟩,⟨(R u46 Z2300 46),Z6255,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u63 Z3238 63),Z7058,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4634,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1393 u95 95),Z5326,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2534 113),Z6600,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3519,Z7192,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3769,Z7421,(R u65 Z30 65)⟩,⟨(R u79 Z748 79),Z4876,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,(R Z5762 u100 100),Z1821,Z1821⟩,⟨(R u63 Z2826 63),Z6809,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4084 u100 100),Z7745,(R (R Z191 u84 84) u100 100)⟩,⟨Z983,(R Z5072 u84 84),Z983,Z983⟩,⟨(R u46 Z2141 46),Z6068,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3068,Z6945,Z3068,Z3068⟩⟩,⟨⟨(R Z379 u40 40),Z4292,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1185,(R Z5239 u84 84),Z1185,Z1185⟩,⟨(R u46 Z2351 46),Z6347,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3321,(R Z7086 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z576,(R Z4734 u84 84),Z576,Z576⟩,⟨Z1447,(R Z5377 u100 100),Z1447,Z1447⟩,⟨(R u49 Z2551 49),Z6714,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3566,Z7217,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R Z7498 u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z789 79),(R Z4921 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1920 u102 102),Z5837,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),Z6853,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4150 u100 100),Z7852,(R u65 Z238 65)⟩,⟨Z1048,Z5095,Z1048,Z1048⟩,⟨(R u108 Z2177 108),Z6132,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3112,Z6979,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z441 65),Z4342,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1290 26),(R (R Z5272 u84 84) u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u46 (R u38 Z2368 38) 46),Z6428,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨Z3397,Z7112,Z3397,Z3397⟩⟩,⟨⟨(R u108 Z604 108),Z4761,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5406,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u49 Z2598 49),Z6735,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3635,Z7257,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,(R Z7537 u88 88),(R u1 Z103 1)⟩,⟨Z909,Z4950,Z909,Z909⟩,⟨(R u104 Z2004 104),Z5968,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u26 Z2980 26),Z6891,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z285,(R Z4196 u84 84),Z285,Z285⟩,⟨Z1089,Z5168,Z1089,Z1089⟩,⟨(R u108 Z2271 108),Z6196,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3163 127),Z7035,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z481,Z4456,Z481,Z481⟩,⟨Z1362,(R Z5299 u84 84),Z1362,Z1362⟩,⟨(R u49 Z2511 49),Z6540,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3460,Z7161,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z646 79),(R Z4783 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5465 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u56 56),Z6756,(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3663,(R Z7311 u88 88),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z7395,(R u1 Z18 1)⟩,⟨(R Z719 u110 110),Z4831,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1786,Z5508,Z1786,Z1786⟩,⟨(R u113 Z2744 113),Z6792,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z160,Z4034,Z7631,Z160⟩,⟨Z971,Z5052,Z971,Z971⟩,⟨Z2113,Z6035,Z2113,Z2113⟩,⟨(R u63 Z3024 63),Z6919,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4250 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1153,(R Z5207 u84 84),Z1153,Z1153⟩,⟨Z2321,Z6272,Z2321,Z2321⟩,⟨(R u127 Z3254 127),Z7066,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4672,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u26 Z1398 26),Z5346,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2538 113),Z6623,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3536,Z7199,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3794,Z7450,Z35⟩,⟨(R u79 Z755 79),Z4887,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5770 u100 100),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6819,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4100,Z7766,(R u1 Z200 1)⟩,⟨Z987,(R Z5078 u100 100),Z987,Z987⟩,⟨Z2145,Z6080,Z2145,Z2145⟩,⟨Z3093,(R Z6951 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u104 Z394 104),Z4300,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1205 u56 56),(R Z5246 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u46 (R u38 Z2356 38) 46),(R Z6364 u88 88),(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨Z3327,(R Z7093 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z588 u44 44),Z4739,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1471 u30 30),Z5390,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2571 113),Z6718,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3575,Z7225,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R Z7503 u88 88),(R u65 Z67 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4930 u84 84),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u38 Z1930 38),Z5865,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2947 113),Z6861,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u38 Z251 38),Z4170,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1071,Z5100,Z1071,Z1071⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨Z3124,Z6993,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),Z4354,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1297 26),(R Z5285 u84 84),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6456,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,Z7128,Z3420,Z3420⟩⟩,⟨⟨Z608,Z4767,Z608,Z608⟩,⟨(R u94 Z1535 94),Z5413,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2623 113),Z6740,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3642,Z7266,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3934 u100 100),(R Z7545 u88 88),(R u65 Z117 65)⟩,⟨(R Z915 u90 90),Z4962,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z2010 104),Z5983,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2992,Z6898,Z2992,Z2992⟩⟩,⟨⟨(R Z296 u102 102),(R Z4204 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1108,Z5177,Z1108,Z1108⟩,⟨(R u108 Z2278 108),Z6204,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3175,(R Z7039 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z496,Z4496,Z496,Z496⟩,⟨Z1369,(R Z5306 u84 84),Z1369,Z1369⟩,⟨(R u49 Z2517 49),Z6560,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3488,Z7173,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z657 79),(R Z4789 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5471 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u56 56),Z6763,(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3683,Z7329,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R Z7401 u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z732 15),Z4845,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,(R Z5615 u100 100),Z1791,Z1791⟩,⟨(R Z2775 u56 56),(R Z6797 u88 88),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z165,(R Z4054 u84 84),Z7649,Z165⟩,⟨Z975,(R Z5061 u84 84),Z975,Z975⟩,⟨Z2125,Z6044,Z2125,Z2125⟩,⟨(R u127 Z3049 127),Z6931,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z359,Z4262,Z359,Z359⟩,⟨Z1168,(R Z5214 u84 84),Z1168,Z1168⟩,⟨Z2341,Z6291,Z2341,Z2341⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7072,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),Z4694,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1408 26),Z5351,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2543 49),Z6667,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3542,(R Z7203 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,Z7466,(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z4899,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1873 38),(R Z5779 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 Z2886 120),Z6826,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4124 u84 84),Z7795,(R u1 Z213 1)⟩,⟨Z991,Z5083,Z991,Z991⟩,⟨(R u46 Z2155 46),Z6096,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R Z3097 u44 44),Z6961,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),Z4312,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1236 26),(R Z5252 u84 84),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u46 Z2360 46),(R Z6379 u88 88),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3355,Z7098,Z3355,Z3355⟩⟩,⟨⟨Z593,Z4750,Z593,Z593⟩,⟨(R u94 Z1480 94),Z5395,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2575 113),Z6723,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3589,Z7236,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R Z7511 u88 88),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4936 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1934 38),Z5918,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2956 113),Z6881,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z261,Z4184,Z261,Z261⟩,⟨Z1076,(R Z5128 u100 100),Z1076,Z1076⟩,⟨(R u108 Z2217 108),Z6164,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3137 63),Z7001,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u26 Z462 26),Z4366,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1304 26),(R Z5290 u84 84),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6472,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,Z7136,Z3434,Z3434⟩⟩,⟨⟨Z612,(R Z4772 u84 84),Z612,Z612⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5436,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2634 113),Z6747,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3649,Z7281,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,(R Z7566 u88 88),(R u65 Z128 65)⟩,⟨Z926,Z4989,Z926,Z926⟩,⟨(R u120 (R u104 Z2066 104) 120),Z5995,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨Z3003,Z6902,Z3003,Z3003⟩⟩,⟨⟨Z300,(R (R Z4215 u84 84) u100 100),Z300,Z300⟩,⟨Z1112,Z5188,Z1112,Z1112⟩,⟨(R u108 Z2287 108),Z6227,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3208,Z7044,Z3208,Z3208⟩⟩,⟨⟨(R Z506 u90 90),(R Z4560 u100 100),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1376,Z5314,Z1376,Z1376⟩,⟨(R u113 Z2526 113),Z6568,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3495,Z7178,Z3495,Z3495⟩⟩,⟨⟨Z669,Z4794,Z669,Z669⟩,⟨Z1712,Z5486,Z1712,Z1712⟩,⟨Z2700,Z6767,Z2700,Z2700⟩,⟨Z3697,Z7340,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R Z7410 u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z743 79),(R Z4862 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),(R Z5668 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 Z2792 120),(R Z6804 u88 88),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z178,Z4064,Z7686,Z178⟩,⟨Z979,(R Z5067 u84 84),Z979,Z979⟩,⟨Z2133,Z6056,Z2133,Z2133⟩,⟨(R u127 Z3057 127),Z6936,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4276 u100 100),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5220 u84 84),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2345 u110 110),Z6316,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3317,Z7081,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z557 79),Z4716,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1426 96),Z5362,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u49 Z2547 49),Z6704,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3550,(R Z7212 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,Z7487,(R u1 Z43 1)⟩,⟨(R u79 Z785 79),Z4905,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1897,(R Z5788 u100 100),Z1897,Z1897⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z6842,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z4132,Z7816,(R u65 Z227 65)⟩,⟨Z1031,Z5089,Z1031,Z1031⟩,⟨(R u108 Z2165 108),Z6108,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3105 108),Z6970,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4324,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1283 u90 90),(R Z5257 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u46 Z2364 46),(R Z6399 u88 88),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3392,Z7106,Z3392,Z3392⟩⟩,⟨⟨(R u108 Z600 108),Z4755,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1491,Z5399,Z1491,Z1491⟩,⟨Z2594,Z6731,Z2594,Z2594⟩,⟨Z3613,Z7251,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R Z7528 u88 88),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4944,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u46 (R u38 Z1944 38) 46),Z5960,(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨Z2966,Z6886,Z2966,Z2966⟩⟩,⟨⟨Z268,(R Z4190 u84 84),Z268,Z268⟩,⟨Z1082,(R Z5153 u100 100),Z1082,Z1082⟩,⟨(R u108 Z2224 108),(R Z6180 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3152 127),Z7014,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4440,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5294 u84 84),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6492,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3445,Z7146,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z633 15),(R Z4778 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5447,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6751,Z2647,Z2647⟩,⟨Z3656,Z7292,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,Z3988,Z7588,Z141⟩,⟨Z960,(R Z5014 u100 100),Z960,Z960⟩,⟨Z2099,Z6007,Z2099,Z2099⟩,⟨(R Z3013 u90 90),Z6907,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4228 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1122 94),(R Z5196 u84 84),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6236,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R (R Z3224 u110 110) u128 128),Z7051,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4576 u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1388 u95 95),Z5320,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2530 113),Z6591,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3505,Z7187,Z3505,Z3505⟩⟩,⟨⟨(R Z692 u30 30),Z4800,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5492,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2719 49),Z6777,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3704,Z7356,Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3721,Z7374,(R u1 Z8 1)⟩,⟨(R u94 Z709 94),Z4808,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1770,Z5502,Z1770,Z1770⟩,⟨(R u113 Z2738 113),Z6785,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z155,Z4018,Z7604,Z155⟩,⟨(R Z966 u84 84),Z5038,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2109,Z6028,Z2109,Z2109⟩,⟨Z3018,Z6915,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4240 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1142,(R Z5203 u84 84),Z1142,Z1142⟩,⟨(R u46 Z2302 46),Z6256,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u63 Z3241 63),Z7060,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4636,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1394,(R Z5342 u100 100),Z1394,Z1394⟩,⟨(R u113 Z2535 113),Z6607,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3521,Z7193,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,Z7422,(R u65 Z31 65)⟩,⟨(R u79 Z750 79),Z4879,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1822,(R Z5766 u100 100),Z1822,Z1822⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6815,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4094,Z7746,(R (R Z192 u84 84) u100 100)⟩,⟨Z984,Z5073,Z984,Z984⟩,⟨(R u46 Z2142 46),Z6071,(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨Z3071,(R Z6946 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u104 Z383 104),Z4296,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1188,(R Z5240 u84 84),Z1188,Z1188⟩,⟨(R u46 Z2352 46),(R Z6352 u88 88),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3323,(R Z7087 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z579,Z4735,Z579,Z579⟩,⟨(R Z1468 u30 30),(R Z5378 u100 100),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2568 113),Z6715,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3570,Z7218,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R Z7499 u88 88),(R u65 Z64 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4922 u84 84),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1922 u102 102),Z5846,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2940 113),Z6854,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4158,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1051,Z5096,Z1051,Z1051⟩,⟨(R u108 Z2178 108),Z6135,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3113 108),Z6980,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4346,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1291 26),(R (R Z5273 u84 84) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u46 Z2371 46),Z6444,(R u46 Z2371 46),(R u46 Z2371 46)⟩,⟨Z3399,Z7115,Z3399,Z3399⟩⟩,⟨⟨Z605,Z4762,Z605,Z605⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5407,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2610 49),Z6736,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3637,Z7262,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R Z7538 u88 88),(R u1 Z104 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4951,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z2006 104),(R Z5975 u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u26 Z2981 26),Z6892,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z287,(R Z4201 u84 84),Z287,Z287⟩,⟨Z1092,Z5170,Z1092,Z1092⟩,⟨(R u108 Z2272 108),Z6199,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3164 127),Z7036,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z486,Z4468,Z486,Z486⟩,⟨Z1363,(R Z5301 u84 84),Z1363,Z1363⟩,⟨(R u49 Z2514 49),Z6547,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3463,Z7170,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z647 79),Z4784,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5466 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u56 56),Z6758,(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3665,(R Z7317 u88 88),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,Z7396,(R u65 Z19 65)⟩,⟨(R u15 Z727 15),Z4834,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1787,Z5594,Z1787,Z1787⟩,⟨(R u113 Z2745 113),(R Z6793 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z161,Z4036,Z7632,Z161⟩,⟨Z972,(R Z5057 u84 84),Z972,Z972⟩,⟨Z2115,Z6036,Z2115,Z2115⟩,⟨(R u63 Z3025 63),Z6920,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z349,(R Z4252 u84 84),Z349,Z349⟩,⟨Z1154,(R Z5209 u84 84),Z1154,Z1154⟩,⟨Z2338,Z6283,Z2338,Z2338⟩,⟨(R u127 Z3257 127),Z7067,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4676,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1402,Z5347,Z1402,Z1402⟩,⟨(R u113 Z2540 113),Z6624,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3538,Z7200,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,Z7451,(R u1 Z36 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4888,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5772 u100 100),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2847 127),Z6820,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4104,Z7767,(R u1 Z201 1)⟩,⟨Z988,Z5080,Z988,Z988⟩,⟨Z2146,Z6091,Z2146,Z2146⟩,⟨(R Z3094 u44 44),(R Z6956 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u104 Z397 104),Z4306,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5248 u84 84) u100 100),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u46 (R u38 Z2357 38) 46),(R Z6367 u88 88),(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨Z3328,(R Z7094 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z589 u44 44),(R Z4741 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1473,Z5391,Z1473,Z1473⟩,⟨(R u113 Z2572 113),Z6719,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3577,Z7226,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R Z7504 u88 88),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4932 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1931 38),Z5868,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2952 113),Z6862,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u38 Z257 38),Z4172,(R u38 Z257 38),(R u38 Z257 38)⟩,⟨Z1072,Z5101,Z1072,Z1072⟩,⟨(R Z2211 u44 44),Z6147,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3125 63),Z6998,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4356,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1298 26),(R Z5286 u84 84),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6459,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3424,Z7129,Z3424,Z3424⟩⟩,⟨⟨(R u108 Z609 108),(R Z4768 u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u94 Z1536 94),Z5414,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2624 113),Z6742,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3644,Z7269,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3974,(R Z7556 u88 88),(R u65 Z118 65)⟩,⟨Z917,Z4965,Z917,Z917⟩,⟨Z2029,Z5984,Z2029,Z2029⟩,⟨Z2994,Z6899,Z2994,Z2994⟩⟩,⟨⟨(R Z297 u102 102),(R Z4206 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1109,Z5179,Z1109,Z1109⟩,⟨(R u108 Z2280 108),Z6211,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3177,Z7040,Z3177,Z3177⟩⟩,⟨⟨Z498,Z4498,Z498,Z498⟩,⟨Z1370,(R Z5308 u84 84),Z1370,Z1370⟩,⟨(R u49 Z2518 49),Z6563,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3489,(R Z7174 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z658 79),Z4791,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5472 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2678 120),Z6764,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3684,Z7330,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7402 u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z735 15),Z4848,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,Z5628,Z1808,Z1808⟩,⟨(R u120 Z2781 120),(R Z6798 u88 88),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z166,(R Z4056 u84 84),Z7650,Z166⟩,⟨Z976,(R (R Z5063 u84 84) u100 100),Z976,Z976⟩,⟨Z2128,(R Z6047 u88 88),Z2128,Z2128⟩,⟨(R u127 Z3050 127),(R Z6932 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z365,Z4264,Z365,Z365⟩,⟨Z1171,(R Z5215 u84 84),Z1171,Z1171⟩,⟨(R Z2342 u110 110),Z6292,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3265 63),Z7074,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4696,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1409 26),Z5356,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2544 49),Z6671,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3545,(R Z7205 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,Z7467,(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z4900,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1874 38),(R Z5782 u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6827,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4126,Z7796,(R u65 Z221 65)⟩,⟨Z996,Z5084,Z996,Z996⟩,⟨Z2156,Z6099,Z2156,Z2156⟩,⟨Z3099,Z6963,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z414 1),Z4318,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1241 26),(R Z5253 u84 84),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u46 Z2361 46),(R Z6380 u88 88),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3357,Z7101,Z3357,Z3357⟩⟩,⟨⟨Z594,(R Z4751 u84 84),Z594,Z594⟩,⟨(R u94 Z1481 94),Z5396,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2576 113),Z6728,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3591,Z7237,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z87,Z3874,(R Z7522 u88 88),Z87⟩,⟨(R u113 (R u65 Z847 65) 113),Z4937,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u46 (R u38 Z1941 38) 46),Z5955,(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨(R u113 Z2958 113),Z6882,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4186,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1077,Z5134,Z1077,Z1077⟩,⟨(R u108 Z2218 108),Z6168,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3139 63),Z7006,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u26 Z465 26),Z4368,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1308 26),(R Z5291 u84 84),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6483,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3436,Z7142,Z3436,Z3436⟩⟩,⟨⟨Z618,(R (R Z4774 u84 84) u100 100),Z618,Z618⟩,⟨(R u94 (R Z1551 u90 90) 94),Z5439,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2635 113),Z6748,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3651,Z7282,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3982 u84 84),Z7575,(R u65 Z129 65)⟩,⟨Z927,(R Z4992 u100 100),Z927,Z927⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5996,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3005,(R Z6903 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4216 u84 84) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 Z1119 94),Z5189,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6228,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u94 Z3210 94),Z7045,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z507,(R Z4562 u100 100),Z507,Z507⟩,⟨Z1377,Z5315,Z1377,Z1377⟩,⟨(R u113 Z2527 113),Z6572,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3496,Z7180,Z3496,Z3496⟩⟩,⟨⟨Z671,Z4795,Z671,Z671⟩,⟨(R u38 Z1723 38),Z5487,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2706 49),Z6769,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3699,Z7341,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,Z7411,(R u65 Z27 65)⟩,⟨(R u79 Z744 79),(R Z4864 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),Z5683,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 Z2794 120),(R Z6805 u88 88),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z188 u84 84),Z4070,Z7687,(R Z188 u84 84)⟩,⟨Z980,(R Z5068 u84 84),Z980,Z980⟩,⟨Z2134,Z6063,Z2134,Z2134⟩,⟨(R u127 Z3061 127),Z6937,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z376 u40 40),Z4282,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5221 u84 84),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2347,Z6320,Z2347,Z2347⟩,⟨Z3318,(R Z7082 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z562,Z4718,Z562,Z562⟩,⟨(R u96 Z1427 96),(R Z5374 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2548 49),Z6707,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3551,(R Z7213 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,Z7488,(R u1 Z44 1)⟩,⟨(R u79 Z786 79),Z4906,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,Z5819,Z1912,Z1912⟩,⟨Z2912,Z6845,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),Z4140,Z7817,(R u65 Z232 65)⟩,⟨Z1032,Z5090,Z1032,Z1032⟩,⟨(R u108 Z2166 108),(R Z6115 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3106,Z6972,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z434 65),(R Z4329 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1285 u90 90),(R (R Z5269 u84 84) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u46 (R u38 Z2365 38) 46),Z6411,(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,⟨Z3393,Z7108,Z3393,Z3393⟩⟩,⟨⟨(R u108 Z601 108),Z4756,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1492,Z5401,Z1492,Z1492⟩,⟨(R u49 Z2595 49),Z6732,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3620,Z7254,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R Z7529 u88 88),(R u1 Z91 1)⟩,⟨Z864,Z4945,Z864,Z864⟩,⟨Z1977,Z5963,Z1977,Z1977⟩,⟨(R u26 Z2969 26),(R Z6887 u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z275,(R Z4191 u84 84),Z275,Z275⟩,⟨Z1083,(R Z5155 u100 100),Z1083,Z1083⟩,⟨(R u108 Z2225 108),Z6187,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3153 127),Z7015,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4448,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z5296 u84 84),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6535,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3451,Z7149,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z634 15),(R Z4779 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5450,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2656,Z6752,Z2656,Z2656⟩,⟨Z3658,(R Z7293 u88 88),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z146,Z3992,Z7589,Z146⟩,⟨Z961,(R Z5017 u100 100),Z961,Z961⟩,⟨Z2104,Z6008,Z2104,Z2104⟩,⟨(R Z3014 u90 90),Z6908,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4230 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1125 u88 88),(R (R Z5198 u84 84) u100 100),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6240 u88 88),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3232 63),Z7052,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z511 u90 90),(R Z4584 u100 100),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R Z1389 u95 95),Z5321,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2531 113),Z6595,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3506,(R Z7188 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z702,Z4801,Z702,Z702⟩,⟨(R (R Z1761 u100 100) u102 102),Z5493,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2727 113),Z6778,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3706,Z7359,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3722,Z7376,(R u1 Z9 1)⟩,⟨(R u94 Z711 94),Z4811,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1771,Z5504,Z1771,Z1771⟩,⟨(R u113 Z2739 113),Z6790,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z158,Z4028,Z7611,Z158⟩,⟨(R Z967 u84 84),Z5040,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2110,Z6031,Z2110,Z2110⟩,⟨(R u63 Z3019 63),Z6916,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4246 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1150,(R Z5204 u84 84),Z1150,Z1150⟩,⟨(R u46 Z2304 46),Z6260,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u63 Z3247 63),Z7062,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4656,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1396 26),Z5344,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2536 113),Z6619,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3524,Z7194,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,Z7432,(R u65 Z32 65)⟩,⟨(R u79 Z751 79),Z4881,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1828,(R Z5768 u100 100),Z1828,Z1828⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6816,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4096,Z7747,(R (R Z193 u84 84) u100 100)⟩,⟨Z985,Z5075,Z985,Z985⟩,⟨(R u46 Z2143 46),Z6072,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3082,(R Z6947 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u104 Z386 104),Z4297,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1194,(R Z5243 u84 84),Z1194,Z1194⟩,⟨(R u46 (R u38 Z2353 38) 46),(R Z6356 u88 88),(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,⟨Z3324,(R Z7089 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z586,Z4736,Z586,Z586⟩,⟨(R Z1469 u30 30),(R Z5380 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2569 113),Z6716,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3572,Z7219,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R Z7500 u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z791 79),(R Z4924 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1923,Z5849,Z1923,Z1923⟩,⟨(R u113 Z2943 113),Z6855,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z247,Z4160,Z247,Z247⟩,⟨Z1063,Z5097,Z1063,Z1063⟩,⟨Z2182,Z6136,Z2182,Z2182⟩,⟨(R u108 Z3117 108),Z6981,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4348,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1292 26),(R (R Z5275 u84 84) u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2401,Z6448,Z2401,Z2401⟩,⟨Z3417,Z7116,Z3417,Z3417⟩⟩,⟨⟨(R u108 Z606 108),Z4764,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5408,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2621 113),Z6738,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3639,Z7263,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3915,(R Z7543 u88 88),(R u65 Z115 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4956 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z2007 104),(R Z5976 u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u26 Z2984 26),Z6893,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z294,(R Z4202 u84 84),Z294,Z294⟩,⟨Z1095,Z5173,Z1095,Z1095⟩,⟨(R u108 Z2274 108),Z6200,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3165 127),Z7037,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z489,(R Z4476 u100 100),Z489,Z489⟩,⟨Z1364,(R Z5302 u84 84),Z1364,Z1364⟩,⟨(R u49 Z2515 49),Z6548,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3465,Z7171,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z648 79),Z4786,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5467 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2671,Z6761,Z2671,Z2671⟩,⟨Z3670,(R Z7318 u88 88),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3745,Z7397,(R u65 Z20 65)⟩,⟨(R u15 Z728 15),Z4837,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1788,(R Z5610 u100 100),Z1788,Z1788⟩,⟨Z2753,(R Z6794 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z162,Z4046,Z7643,Z162⟩,⟨Z973,(R Z5058 u84 84),Z973,Z973⟩,⟨Z2116,Z6039,Z2116,Z2116⟩,⟨(R u63 Z3037 63),Z6929,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,Z4254,Z353,Z353⟩,⟨Z1155,(R Z5210 u84 84),Z1155,Z1155⟩,⟨Z2339,Z6287,Z2339,Z2339⟩,⟨(R u127 Z3258 127),Z7069,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4680,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1403,Z5348,Z1403,Z1403⟩,⟨Z2541,Z6627,Z2541,Z2541⟩,⟨Z3539,Z7201,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,Z7458,(R u1 Z37 1)⟩,⟨(R u15 Z759 15),Z4890,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5773 u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z2850 127),Z6821,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4108,Z7768,(R u1 Z206 1)⟩,⟨Z989,Z5081,Z989,Z989⟩,⟨(R u46 Z2153 46),Z6092,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R Z3095 u44 44),(R Z6957 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z400 u88 88),Z4308,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5250 u84 84),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u46 Z2358 46),(R Z6368 u88 88),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3351,Z7095,Z3351,Z3351⟩⟩,⟨⟨(R Z590 u44 44),Z4744,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1478 94),Z5392,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2573 113),Z6721,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3578,Z7230,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R Z7509 u88 88),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4933 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u46 (R u38 Z1932 38) 46),Z5871,(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨(R u113 Z2953 113),Z6871,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z258,Z4174,Z258,Z258⟩,⟨Z1074,(R Z5117 u100 100),Z1074,Z1074⟩,⟨(R Z2212 u44 44),Z6159,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),Z6999,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z455,Z4362,Z455,Z455⟩,⟨(R u26 Z1302 26),(R Z5287 u84 84),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6460,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3432,Z7134,Z3432,Z3432⟩⟩,⟨⟨(R u108 Z610 108),(R Z4769 u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z5417,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u113 Z2632 113),Z6745,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3645,Z7270,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R Z7564 u88 88),(R u65 Z126 65)⟩,⟨Z922,(R Z4981 u100 100),Z922,Z922⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5991,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z2997,Z6900,Z2997,Z2997⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4213 u84 84) u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u94 Z1110 94),Z5183,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u108 Z2281 108),Z6212,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u46 Z3194 46),Z7041,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨Z500,Z4500,Z500,Z500⟩,⟨Z1371,(R Z5309 u84 84),Z1371,Z1371⟩,⟨(R u49 Z2524 49),Z6564,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,Z7175,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z659 79),Z4792,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5481,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2684 120),(R Z6765 u88 88),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3686,Z7331,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R Z7408 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z741 15),(R Z4860 u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1809,Z5639,Z1809,Z1809⟩,⟨(R u120 Z2783 120),(R Z6800 u88 88),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z167,Z4058,Z7657,Z167⟩,⟨Z977,(R Z5065 u84 84),Z977,Z977⟩,⟨Z2130,Z6052,Z2130,Z2130⟩,⟨(R u127 Z3051 127),Z6933,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z370,Z4268,Z370,Z370⟩,⟨Z1174,(R Z5217 u84 84),Z1174,Z1174⟩,⟨(R Z2343 u110 110),Z6311,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3267 63),Z7079,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4704,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1410 26),Z5359,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2545 49),Z6672,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3546,(R Z7206 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7478,(R u1 Z41 1)⟩,⟨(R u15 Z765 15),Z4903,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1875 38),(R Z5784 u100 100),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6828,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4128,Z7807,(R u65 Z225 65)⟩,⟨Z1023,Z5086,Z1023,Z1023⟩,⟨(R Z2160 u44 44),Z6103,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u108 Z3100 108),Z6968,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4320,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1242 26),(R Z5254 u84 84),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u46 (R u38 Z2362 38) 46),(R Z6391 u88 88),(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨Z3359,Z7104,Z3359,Z3359⟩⟩,⟨⟨(R u108 Z595 108),Z4752,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 Z1482 94),Z5397,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2577 113),Z6729,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3593,Z7248,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7523 u88 88),Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z4939,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u46 (R u38 Z1942 38) 46),Z5956,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨Z2961,Z6883,Z2961,Z2961⟩⟩,⟨⟨(R u38 Z263 38),Z4188,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1079,(R Z5149 u100 100),Z1079,Z1079⟩,⟨(R u108 Z2219 108),Z6172,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3140 63),Z7007,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4424,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R u26 Z1309 26) u30 30),(R Z5292 u84 84),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6487,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3437,Z7143,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z621 15),(R Z4776 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5442,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z6749,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3652,Z7290,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3984 u84 84),Z7576,(R u65 Z130 65)⟩,⟨Z940,Z4995,Z940,Z940⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5999,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z3008,Z6904,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z308 15),(R Z4222 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1120 94),(R Z5193 u84 84),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6231,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u94 Z3212 94),Z7047,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z508 u90 90),(R Z4568 u100 100),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1382,(R Z5317 u100 100),Z1382,Z1382⟩,⟨(R u113 Z2528 113),Z6579,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3498,Z7185,Z3498,Z3498⟩⟩,⟨⟨Z676,Z4797,Z676,Z676⟩,⟨Z1736,Z5488,Z1736,Z1736⟩,⟨(R u49 Z2707 49),Z6771,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3701,Z7353,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,Z7415,(R u65 Z28 65)⟩,⟨(R u79 Z746 79),(R Z4866 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1815 u100 100),Z5698,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2804 u102 102),Z6806,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z189 u100 100),Z4072,Z7739,(R Z189 u100 100)⟩,⟨Z981,(R Z5069 u84 84),Z981,Z981⟩,⟨Z2135,Z6064,Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z6943,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z377 u40 40),Z4286,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5235 u84 84),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u46 Z2349 46),Z6327,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3319,(R Z7083 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z565,Z4720,Z565,Z565⟩,⟨(R u96 Z1439 96),(R Z5375 u100 100),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2549 49),Z6711,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3563,(R Z7214 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R Z7489 u88 88),(R u1 Z45 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4911 u100 100),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1918 u102 102),Z5821,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2920 49),Z6846,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4142,Z7841,(R u65 Z233 65)⟩,⟨Z1037,(R Z5092 u100 100),Z1037,Z1037⟩,⟨Z2172,Z6119,Z2172,Z2172⟩,⟨(R u108 Z3107 108),Z6973,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4332 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1286 u90 90),(R (R Z5270 u84 84) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u46 (R u38 Z2366 38) 46),Z6412,(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,⟨Z3394,Z7109,Z3394,Z3394⟩⟩,⟨⟨Z602,(R Z4758 u100 100),Z602,Z602⟩,⟨Z1493,Z5402,Z1493,Z1493⟩,⟨(R u49 Z2596 49),Z6733,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3632,Z7255,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R Z7530 u88 88),(R u1 Z92 1)⟩,⟨(R u26 Z875 26),Z4946,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z2001 u40 40),Z5964,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2977,Z6888,Z2977,Z2977⟩⟩,⟨⟨Z276,(R Z4192 u84 84),Z276,Z276⟩,⟨Z1086,(R Z5156 u100 100),Z1086,Z1086⟩,⟨Z2241,Z6188,Z2241,Z2241⟩,⟨(R u127 Z3154 127),Z7026,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u26 Z476 26),Z4452,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1341,(R Z5297 u84 84),Z1341,Z1341⟩,⟨(R u49 Z2509 49),Z6536,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3452,Z7150,Z3452,Z3452⟩⟩,⟨⟨Z643,(R Z4780 u84 84),Z643,Z643⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z5452,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2662,Z6754,Z2662,Z2662⟩,⟨Z3660,(R Z7308 u88 88),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z149,Z4000,Z7594,Z149⟩,⟨Z963,(R Z5019 u100 100),Z963,Z963⟩,⟨Z2105,Z6019,Z2105,Z2105⟩,⟨(R Z3015 u90 90),Z6909,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4232 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1129,(R Z5200 u84 84),Z1129,Z1129⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6244,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u63 Z3233 63),(R Z7054 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,(R Z4586 u100 100),Z512,Z512⟩,⟨(R Z1390 u95 95),Z5323,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2532 113),Z6596,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3510,Z7189,Z3510,Z3510⟩⟩,⟨⟨(R u94 Z703 94),(R Z4803 u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1762 u100 100),Z5498,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2731 113),(R Z6779 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3710,Z7361,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34507 ok34507)
