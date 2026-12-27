import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s33980 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 1062940778772611108) (lf 57349)) (node (lf 88859811120682653817520134) (lf 981902379597906006) (lf 8560172059089269456956) (lf 88859811120682653817520134)) (node (lf 47834057990151) (lf 131949449314368) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 122607492628530) (lf 16040927463) (lf 16040927463))) (node (node (lf 79174032212100) (lf 3424599) (lf 1098987168514752548) (lf 79174032212100)) (node (lf 7315267621) (lf 85766202163224) (lf 7315267621) (lf 7315267621)) (node (lf 102158438020456222141603906) (lf 8855446079352376918102) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943791) (lf 1044957722384859206) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 107212047581200) (lf 1098971775351783466) (lf 7748434236364146507923)) (node (lf 7852204053) (lf 10469507100) (lf 7852204053) (lf 7852204053)) (node (lf 119311441649815) (lf 909808494965243924) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147507) (lf 972852292208590856) (lf 8121147507) (lf 8121147507))) (node (node (lf 10478164998020038606868) (lf 837769597188259894) (lf 115454224498736) (lf 10478164998020038606868)) (node (lf 9224227824150620029082) (lf 1080959575597252654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 1062972118746890278) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 828743699055116308) (lf 974959) (lf 974959)))) (node (node (node (lf 1597575) (lf 3424565) (lf 103358119936036) (lf 1597575)) (node (lf 31338833174565) (lf 79169132363792) (lf 7969939299124273365052) (lf 31338833174565)) (node (lf 50033081278475) (lf 123159664394326) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196226605860044840) (lf 1044940129259290680) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 13624500363) (lf 3408225) (lf 118753430536228) (lf 13624500363)) (node (lf 131403384971407) (lf 11677319192) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 666607518017028104) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 1062972121162809418) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 89620666875928) (lf 1062942977796210730) (lf 1237015)) (node (lf 101717107957911) (lf 8043735265026314502172) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865689) (lf 12818186276) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643491687329514818043960) (lf 765686708812726280) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 778267) (lf 981886984287633466) (lf 1062977062656868400) (lf 778267)) (node (lf 8389140541) (lf 1008906378532094006) (lf 8389140541) (lf 8389140541)) (node (lf 140752589668512) (lf 1004421475568648234) (lf 140752589668512) (lf 140752589668512)) (node (lf 1958111) (lf 8560090972305744085012) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 1098976173398310948) (lf 13221568645)) (node (lf 57728186064937) (lf 8855193839290336739344) (lf 9002956972751445442630) (lf 57728186064937)) (node (lf 15839346884) (lf 8855392031758801862734) (lf 15839346884) (lf 15839346884)) (node (lf 15906726091) (lf 122608163717180) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 3178861) (lf 891803990382477350) (lf 9731956871)) (node (lf 7583834161) (lf 14362001432) (lf 7583834161) (lf 7583834161)) (node (lf 64327403610133) (lf 105012487913480) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896979) (lf 1098993765584724050) (lf 7986896979) (lf 7986896979))) (node (node (lf 48930482233365) (lf 837759151358033948) (lf 909828284765110320) (lf 48930482233365)) (node (lf 66524816023607) (lf 102265856147496) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626206978123) (lf 122609103093796) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 7305757404690416893960) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564815) (lf 138551552344128) (lf 7969840217733447778360) (lf 1564815)) (node (lf 516151) (lf 123157785346106) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 108858027065392) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 9002857866071852417044) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355835527) (lf 3260747) (lf 972880879511109668) (lf 13355835527)) (node (lf 7181033515) (lf 1134986279256588304) (lf 7181033515) (lf 7181033515)) (node (lf 1071978770998050958) (lf 8043744303011894837332) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980484331) (lf 122608700588100) (lf 16980484331) (lf 16980484331))) (node (node (lf 10805715081) (lf 3424633) (lf 7748479278952925855782) (lf 10805715081)) (node (lf 8929061901273685835922) (lf 1008926169741606936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 972894631594852500) (lf 122605478903828) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 68727597867123) (lf 1062977062656868447) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537361547) (lf 92369916002344) (lf 1098981670956531760) (lf 10537361547)) (node (lf 12416630952) (lf 8265069178910537269288) (lf 12416630952) (lf 12416630952)) (node (lf 51133398294557) (lf 134148203995172) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180221) (lf 81369229459476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15100813457) (lf 1597560) (lf 101161244426296) (lf 15100813457)) (node (lf 1614019) (lf 963883575726948416) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 129755190755376) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 9002956945263654748180) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 90119) (lf 3326247) (lf 882798990016725028) (lf 90119)) (node (lf 127005338443943) (lf 1008926174237950042) (lf 891816085681651772) (lf 127005338443943)) (node (lf 12027736546106338197510) (lf 119860592590926) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911047) (lf 1098976173398679602) (lf 16040911047) (lf 16040911047))) (node (node (lf 92368641532036) (lf 3211609) (lf 111056849027108) (lf 92368641532036)) (node (lf 1351139265865973802) (lf 981870486713761816) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 120410953392339) (lf 8855446081551400173658) (lf 120410953392339) (lf 120410953392339)) (node (lf 8855513644349823500462) (lf 1098987168514957382) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46731190542357) (lf 10939924496) (lf 8707691958588081111082) (lf 46731190542357)) (node (lf 7852040213) (lf 1134992876326354972) (lf 7852040213) (lf 7852040213)) (node (lf 9076798002144061571222) (lf 1004421474092253204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 6789149491433807593480) (lf 16577880279) (lf 16577880279))) (node (node (lf 12684861595) (lf 927848737836482614) (lf 129749620490288) (lf 12684861595)) (node (lf 4362575931) (lf 116559910174766) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 860285396771553322) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 909808493555744788) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335443) (lf 3506487) (lf 5369102372) (lf 1335443)) (node (lf 26940786663433) (lf 79172890460176) (lf 8707836083671761879100) (lf 26940786663433)) (node (lf 12175328519691862294538) (lf 123159932829786) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 131957033582820) (lf 1098983324787834936) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10537279621) (lf 3514795) (lf 134148203970596) (lf 10537279621)) (node (lf 1071961176664227982) (lf 927841584031383576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972369429) (lf 860280996443275272) (lf 48933972369429) (lf 48933972369429)) (node (lf 111225898279995991730552880) (lf 122610042732624) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3691175955) (lf 13086752792) (lf 9003074050948594499626) (lf 3691175955)) (node (lf 135801968418983) (lf 8043744272225569259548) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900403601495457816) (lf 122607492284452) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 8389615731) (lf 828737101985349640) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319067) (lf 1080971125435793466) (lf 7969822200036403380274) (lf 1319067)) (node (lf 499741) (lf 131953610063926) (lf 499741) (lf 499741)) (node (lf 942183) (lf 1044928579018416170) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 7305739396888977145876) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3260741) (lf 101160438923300) (lf 1105927)) (node (lf 128105521160359) (lf 819734301314039824) (lf 1062968266563715152) (lf 128105521160359)) (node (lf 61028331806791) (lf 8265105228598277226574) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846250187) (lf 1062952873400983612) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706443) (lf 3285391) (lf 1062940778772693030) (lf 13892706443)) (node (lf 91882494649641645491159056) (lf 983064) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 64327135043605) (lf 74773166784520) (lf 64327135043605) (lf 64327135043605)) (node (lf 7718199347) (lf 1044953867785855064) (lf 7718199347) (lf 7718199347))) (node (node (lf 48932092846089) (lf 10940022812) (lf 101161244229680) (lf 48932092846089)) (node (lf 4362543129) (lf 1008898681950699560) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608357357961242) (lf 122609640030244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084829) (lf 8707773004689676255240) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 2214830105) (lf 14228676692) (lf 891813886658396216) (lf 2214830105)) (node (lf 1564847) (lf 8043735281518988918842) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 5369225264) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 9002893894868871446548) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3178833) (lf 1098981670956531748) (lf 7305658333200028598407)) (node (lf 837765199679471754) (lf 123154966773776) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412305) (lf 8855419056655101018196) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484325) (lf 1062957271447494724) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570207763) (lf 3187075) (lf 8707755006783841157158) (lf 5570207763)) (node (lf 7852204083) (lf 123153356161048) (lf 7852204083) (lf 7852204083)) (node (lf 1098997070629994644) (lf 1004396185324437524) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8121131093) (lf 1099005867393450088) (lf 8121131093) (lf 8121131093))) (node (node (lf 14698111123) (lf 954870334661230632) (lf 107758314094640) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 954855488033030184) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 1004400584578973734) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 1044916484390027284) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 352291) (lf 16913031292) (lf 7969939296925250109496) (lf 352291)) (node (lf 1613893) (lf 963886874261880896) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 134148203995184) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 1098959680724238356) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 945849385739436068) (lf 1106053)) (node (lf 127005875364007) (lf 1080987068958376032) (lf 8707755018878469062716) (lf 127005875364007)) (node (lf 127007486173319) (lf 138552290541646) (lf 127007486173319) (lf 127007486173319)) (node (lf 15503777959) (lf 1004410481391730744) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033385995) (lf 3391835) (lf 118753162035236) (lf 5033385995)) (node (lf 26941189349415) (lf 92363272028184) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410819158163) (lf 1080987063925211232) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129856913457) (lf 1004418179181199434) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670547) (lf 954870333050617872) (lf 846770193803214890) (lf 117108525670547)) (node (lf 1499191) (lf 119857237147676) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1062954525352886292) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 8560036922513145774088) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684861589) (lf 107214598504502) (lf 1098993765584617520) (lf 12684861589)) (node (lf 499771) (lf 11677925422) (lf 499771) (lf 499771)) (node (lf 70925010313297) (lf 1004406082405629994) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105535) (lf 81370034864148) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 127550328537124) (lf 1409359877)) (node (lf 57727112241161) (lf 8264843985735028801552) (lf 9003074060844199149628) (lf 57727112241161)) (node (lf 15772377291) (lf 131956428636256) (lf 15772377291) (lf 15772377291)) (node (lf 131957033582760) (lf 1004410481660166204) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 85771571773572) (lf 3228003) (lf 765703199339659302) (lf 85771571773572)) (node (lf 7583703087) (lf 524312) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158341) (lf 1004400582565707784) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731837160) (lf 134155384815696) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282159251) (lf 117658683621400) (lf 97861903990832) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 9298167905236374257692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687700) (lf 122608163455012) (lf 123159866687700) (lf 123159866687700)) (node (lf 8255332443) (lf 972852292208689160) (lf 8255332443) (lf 8255332443))) (node (node (lf 1826977) (lf 1597504) (lf 846774592655032370) (lf 1826977)) (node (lf 139100906021021) (lf 1008906380142968886) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 1099000916034355242) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 7969822183543728963604) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 1044936275599491108) (lf 4764803079)) (node (lf 127555698237606) (lf 7822257235954015617040) (lf 9002984000946279481426) (lf 127555698237606)) (node (lf 100949364644900102929465358) (lf 8265123242996786741326) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 909834883244310596) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 828753596270444582) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 1008919572671741976) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319301) (lf 1062954524547579912) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 1062972122102333528) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252200188107210760) (lf 963877533110681628) (lf 882808885621522480) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 116559507521576) (lf 8120639513) (lf 8120639513)) (node (lf 999919527894007962) (lf 12818546724) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366077) (lf 747678904554389524) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2214797329) (lf 14631329882) (lf 9002902921859335503928) (lf 2214797329)) (node (lf 96718788228421268288241696) (lf 14227767360) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 122609640030256) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 7969903248337021779988) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541666230281) (lf 3293521) (lf 1062957271447273508) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 7822347307946563190800) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513262256791076880) (lf 1008922872817385556) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7584210991) (lf 909835982755938374) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 3416479) (lf 882798990016774186) (lf 10403094675)) (node (lf 3422855189) (lf 92369446043676) (lf 3422855189) (lf 3422855189)) (node (lf 48934106488855) (lf 860285395295158292) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461525) (lf 666607514862911496) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286173) (lf 95668450885678) (lf 108857020432432) (lf 1286173)) (node (lf 103916399648923) (lf 9298239969427482083368) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492374438441861148) (lf 1004410480183771174) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606910140) (lf 6789149498030877360148) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1466531) (lf 1008919577168183374) (lf 9002983986652628320312) (lf 1466531)) (node (lf 11953940565910645915652) (lf 1135023662652096576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 882810542271004722) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 765703198936973348) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3326257) (lf 1062942977795899428) (lf 1597573)) (node (lf 8486322021408760414342) (lf 131954482544752) (lf 972880879511273532) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 131955623329876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 122607895183416) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1400971) (lf 3244381) (lf 134148203872292) (lf 1400971)) (node (lf 91277957943850287122169870) (lf 981877083783626776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8043744303020015894674) (lf 122608834625599) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084186193) (lf 122609103241290) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 116558702747794) (lf 981891930814890000) (lf 8707709972986590625834) (lf 116558702747794)) (node (lf 93696104730989123407855654) (lf 138548935098396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348761) (lf 1099000914557960212) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528305946681) (lf 6936741458422261956616) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 270351) (lf 13087752250) (lf 1098997064119550000) (lf 270351)) (node (lf 8389107771) (lf 8265123225404600696878) (lf 8389107771) (lf 8389107771)) (node (lf 106390194929471084095471648) (lf 1004411579963850794) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056383) (lf 6789203541226405904404) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 846774590507466788) (lf 4630683653)) (node (lf 31338833158153) (lf 7600815242275805528080) (lf 972885277826285636) (lf 31338833158153)) (node (lf 15906463941) (lf 138554572243056) (lf 15906463941) (lf 15906463941)) (node (lf 7315742763) (lf 122608163618876) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723147) (lf 3211625) (lf 765703201487142950) (lf 5301723147)) (node (lf 4362477609) (lf 131948912050200) (lf 4362477609) (lf 4362477609)) (node (lf 64327672078421) (lf 891787499385962504) (lf 64327672078421) (lf 64327672078421)) (node (lf 140753663525096) (lf 1044950569250971730) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14429905047) (lf 131954482479128) (lf 1098976173398310960) (lf 14429905047)) (node (lf 3825655833) (lf 8264925063722461151272) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 108858027065380) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 1098953083654111240) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826971) (lf 123158389325888) (lf 9002983983354093436978) (lf 1826971)) (node (lf 138551150198940) (lf 1008908577555349562) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876163) (lf 105015977410608) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 7231970434992514236436) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 891816085010481188) (lf 10134560903)) (node (lf 127555698237576) (lf 981863889644290064) (lf 9003074076237361938520) (lf 127555698237576)) (node (lf 131405532717199) (lf 1008919574282502222) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389501029) (lf 1004418178778546244) (lf 8389501029) (lf 8389501029))) (node (node (lf 10035244966473436872712) (lf 3277173) (lf 8707691956389057855526) (lf 10035244966473436872712)) (node (lf 837769598262853778) (lf 116556286296088) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307415701) (lf 1098953083654496264) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315699) (lf 129749620613212) (lf 16846315699) (lf 16846315699))) (node (node (lf 6107144219) (lf 1080953531236483100) (lf 972880879511109680) (lf 6107144219)) (node (lf 12416630952) (lf 131952670539816) (lf 12416630952) (lf 12416630952)) (node (lf 53332555817045) (lf 127558314950692) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 828743699055018004) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509830161) (lf 16107462768) (lf 909828285973217336) (lf 6509830161)) (node (lf 565315) (lf 16107044928) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 14966030384) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 1098959680724140052) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061028098951421956) (lf 3227987) (lf 945864778902454308) (lf 9740061028098951421956)) (node (lf 4093992997) (lf 9298113855443775946768) (lf 4093992997) (lf 4093992997)) (node (lf 1728595) (lf 8265123247394833252438) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 1004418178912763974) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 3441023) (lf 972870983906361386) (lf 14161207443)) (node (lf 4094107669) (lf 95667980976156) (lf 4094107669) (lf 4094107669)) (node (lf 103367511432038939215151126) (lf 1004406080929234964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416615636) (lf 74770012209160) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10478020867438799962132) (lf 963877534318641198) (lf 1098987168514752560) (lf 10478020867438799962132)) (node (lf 102816351084699) (lf 11677466670) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 1004418176765280294) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 6936741465019331723284) (lf 1056879) (lf 1056879))) (node (node (lf 1368103) (lf 1008922877850550356) (lf 9003074058645175894072) (lf 1368103)) (node (lf 15369543813) (lf 1135026961187029056) (lf 15369543813) (lf 15369543813)) (node (lf 7047274567) (lf 1004413779524010034) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 91264834125860) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 93461709930532) (lf 90117)) (node (lf 88859811120685952352403462) (lf 1008923977362178134) (lf 8707746011679214305340) (lf 88859811120685952352403462)) (node (lf 56630687883271) (lf 1135039055815114816) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577798375) (lf 1044957721042681906) (lf 16577798375) (lf 16577798375))) (node (node (lf 756683911430455428) (lf 3490135) (lf 111056043720740) (lf 756683911430455428)) (node (lf 7315365937) (lf 10469212184) (lf 7315365937) (lf 7315365937)) (node (lf 102157552558725185994768402) (lf 9298167937122211463254) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911055) (lf 1062958370959122502) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 734172510832263184) (lf 6936777505910978658346) (lf 1220629)) (node (lf 4093943829) (lf 954848888547180572) (lf 4093943829) (lf 4093943829)) (node (lf 135804116164807) (lf 1004413777510744084) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147495) (lf 1044909887320260616) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478164998020239958036) (lf 100066497396790) (lf 118753162035248) (lf 10478164998020239958036)) (node (lf 9224227824150619963546) (lf 95665565204526) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 1098969576328912934) (lf 1827035) (lf 1827035)) (node (lf 974943) (lf 846758097833033748) (lf 974943) (lf 974943)))) (node (node (node (lf 1204363) (lf 3359031) (lf 107756703318052) (lf 1204363)) (node (lf 22542605918217) (lf 9663873040) (lf 8707809062073997606972) (lf 22542605918217)) (node (lf 12175328519692063694914) (lf 131955757547606) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282196226605860028456) (lf 1044957721445335096) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 10537279627) (lf 3440993) (lf 1062968266563715108) (lf 10537279627)) (node (lf 855780147877691534) (lf 1080959575597105176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076883) (lf 74773166325768) (lf 51133264076883) (lf 51133264076883)) (node (lf 111225898279995991999184976) (lf 1098989367538212938) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1677910035) (lf 107212852920344) (lf 8707836073776157229098) (lf 1677910035)) (node (lf 135802102669491) (lf 8265096193911231774748) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769369) (lf 6375735332) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445145505848) (lf 765686709618032648) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 778263) (lf 1008908582051905594) (lf 1099005860212703280) (lf 778263)) (node (lf 4362575901) (lf 100063611715638) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564909216) (lf 93464864456746) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1958079) (lf 8707664924895688933396) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1220741) (lf 3178821) (lf 846777889042399268) (lf 1220741)) (node (lf 57727649128457) (lf 783705504295010320) (lf 9003074066341757288518) (lf 57727649128457)) (node (lf 1695823) (lf 954876378753957966) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 1044957721713770556) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745239183) (lf 3195245) (lf 91264834207782) (lf 11745239183)) (node (lf 7583703057) (lf 14630469656) (lf 7583703057) (lf 7583703057)) (node (lf 64327672045637) (lf 122604673957896) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896947) (lf 1099000918718709842) (lf 7986896947) (lf 7986896947))) (node (node (lf 31337759285257) (lf 878304192388087836) (lf 101160438923312) (lf 31337759285257)) (node (lf 31339772715033) (lf 11274813480) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398212635) (lf 14965932068) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 8560136001704948105224) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826959) (lf 13825761358) (lf 8707709980683172020280) (lf 1826959)) (node (lf 516143) (lf 138550948364346) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 122608834625584) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 7748515297854340235284) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 103360267517988) (lf 11208417415)) (node (lf 102816082649227) (lf 113259361976336) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998018190) (lf 8265105231896812109908) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104396091621) (lf 1044942872669577284) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87970662170760) (lf 3449251) (lf 846767995585265702) (lf 87970662170760)) (node (lf 4094107699) (lf 119854821228568) (lf 4094107699) (lf 4094107699)) (node (lf 1098997070630109332) (lf 1004393986301149204) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121131123) (lf 1062977070374420584) (lf 8121131123) (lf 8121131123))) (node (node (lf 12550643867) (lf 107213658521640) (lf 107757508788272) (lf 12550643867)) (node (lf 1515688) (lf 8855364989270316662824) (lf 1515688) (lf 1515688)) (node (lf 68725718605853) (lf 134155384815652) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 945837291111481364) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123156108116112) (lf 16912449571) (lf 1044936275599687736) (lf 123156108116112)) (node (lf 1630403) (lf 981897974504865856) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 129749620613168) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 972858889547218964) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 155655) (lf 3375405) (lf 891806189405683748) (lf 155655)) (node (lf 100616656707719) (lf 1008926176385433690) (lf 7969885255928744820796) (lf 100616656707719)) (node (lf 12027736550504384708614) (lf 123159127523406) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 1099000916571226162) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3227993) (lf 1062960569982205988) (lf 1138699)) (node (lf 1351139265865924644) (lf 1008892084880637976) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 133605092925651) (lf 1008926171352268890) (lf 133605092925651) (lf 133605092925651)) (node (lf 1974385) (lf 1099000917913403462) (lf 1974385) (lf 1974385))) (node (node (lf 5704458261) (lf 13087408144) (lf 7231970447087142141994) (lf 5704458261)) (node (lf 11363716799950966112292) (lf 113260167282716) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 9076798002144061472918) (lf 81370236551188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 6936723444023752441864) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805813397) (lf 954870335600754742) (lf 134148203872304) (lf 10805813397)) (node (lf 4362575931) (lf 117659421818926) (lf 4362575931) (lf 4362575931)) (node (lf 53332555800657) (lf 860288695306485802) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105591) (lf 81369229557780) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597587) (lf 3359035) (lf 115454224236580) (lf 1597587)) (node (lf 57727649128487) (lf 702640711002193936) (lf 9002983988851651575868) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 131956025983066) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110461608) (lf 1098979471933562936) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1187973) (lf 3539297) (lf 1062977062656868388) (lf 1187973)) (node (lf 3288719401) (lf 1008906378532012056) (lf 3288719401) (lf 3288719401)) (node (lf 51132995625029) (lf 74771018940424) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107241) (lf 14966030416) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838659603) (lf 1335320) (lf 828760191729549360) (lf 5838659603)) (node (lf 7010591510958326464662) (lf 8265123215508996046876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449987481624) (lf 105015708942372) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 8389615723) (lf 846751500763267080) (lf 8389615723) (lf 8389615723))) (node (node (lf 1319063) (lf 107214866939962) (lf 9002839868166017318962) (lf 1319063)) (node (lf 1024061) (lf 12214796342) (lf 1024061) (lf 1024061)) (node (lf 843843) (lf 1044957720505810986) (lf 843843) (lf 843843)) (node (lf 8658067577) (lf 7453313349478921994260) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 945857082320945188) (lf 1006706695)) (node (lf 128104447402121) (lf 100065222246416) (lf 129749620588624) (lf 128104447402121)) (node (lf 44535523106831) (lf 8855401038958056620110) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250155) (lf 1099000917242314812) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222791) (lf 3375473) (lf 1098969576328527910) (lf 11745222791)) (node (lf 1466419) (lf 16912449560) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 122604674056200) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577896691) (lf 1044957723592818776) (lf 16577896691) (lf 16577896691))) (node (node (lf 84626873552489231146975240) (lf 13087506460) (lf 1044936275599491120) (lf 84626873552489231146975240)) (node (lf 8120705081) (lf 1080956277062369320) (lf 8120705081) (lf 8120705081)) (node (lf 104576584825608357357895706) (lf 118760074313764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558109) (lf 1044909887320621064) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 2214830097) (lf 14362632278) (lf 7748524324844804292664) (lf 2214830097)) (node (lf 35738222010417) (lf 8265096210403906191418) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 6375997488) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 7969885233938512265236) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3211601) (lf 945863679390810148) (lf 1122313)) (node (lf 1053944579064422562) (lf 131951059927056) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434513) (lf 981901275053113428) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135039063399416036) (lf 1098986074036666436) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5570256915) (lf 3219847) (lf 1062940778772955174) (lf 5570256915)) (node (lf 4094058533) (lf 1135030259721961496) (lf 4094058533) (lf 4094058533)) (node (lf 1761367) (lf 105013292957716) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 1099008059235991647) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627467) (lf 1080956280485314600) (lf 1044942872669356080) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 8043744278822639026216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 860288695038050342) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975724) (lf 1062930883167944724) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 417827) (lf 954876383787122766) (lf 945857082992246840) (lf 417827)) (node (lf 1459221260487139394) (lf 981901273039798336) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638241477) (lf 1004403883919212594) (lf 15638241477) (lf 15638241477)) (node (lf 3375385) (lf 8707908119275567382548) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 972870983906312228) (lf 1138821)) (node (lf 6715398561535624495238) (lf 123158389522528) (lf 7969903270327254335548) (lf 6715398561535624495238)) (node (lf 1035945575865442498) (lf 117661971955796) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870068535266164902) (lf 1004411580903374904) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033517067) (lf 3490139) (lf 6174670884) (lf 5033517067)) (node (lf 25841409253391) (lf 11274616856) (lf 25841409253391) (lf 25841409253391)) (node (lf 133604958691475) (lf 9298240000213807661152) (lf 133604958691475) (lf 133604958691475)) (node (lf 62129856716849) (lf 972888576562495562) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670533) (lf 963859940119330832) (lf 7969840210036866383914) (lf 117108525670533)) (node (lf 31339772796967) (lf 123155772080156) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 1062972117538930708) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440295481) (lf 8707610875103090622472) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 846764701413228692) (lf 1135007172595253302) (lf 118753430536240) (lf 846764701413228692)) (node (lf 4094124061) (lf 138550143057966) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471084095537232) (lf 882810541734133802) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056439) (lf 1044916484390125588) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 129749620228132) (lf 2483101701)) (node (lf 31339370061861) (lf 9297861653864642740240) (lf 7969939303522319876164) (lf 31339370061861)) (node (lf 14698504331) (lf 15033368672) (lf 14698504331) (lf 14698504331)) (node (lf 131957033566376) (lf 891816085010505788) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 1171471) (lf 3260771) (lf 6936741474914936373286) (lf 1171471)) (node (lf 35737416622097) (lf 116553870213144) (lf 35737416622097) (lf 35737416622097)) (node (lf 46734814781461) (lf 1004403881100640264) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507124990184) (lf 1004421478253002834) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14429642899) (lf 117660831105048) (lf 972875381952888880) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 9298239962830412316700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564376788) (lf 107764957872164) (lf 14564376788) (lf 14564376788)) (node (lf 8255135803) (lf 74772965097480) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269911) (lf 113260637044800) (lf 8707709977384637136946) (lf 1269911)) (node (lf 12685099164) (lf 12482773050) (lf 12685099164) (lf 12685099164)) (node (lf 1892581) (lf 105015306240048) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 828743701471100948) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 1062950674377408548) (lf 4764852231)) (node (lf 127554691580040) (lf 9664200720) (lf 1098993765584699474) (lf 127554691580040)) (node (lf 100949364644900102929432590) (lf 8855419053356566134862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194667) (lf 1004413780731969604) (lf 7584194667) (lf 7584194667))) (node (node (lf 1187857) (lf 3539313) (lf 7969822193439333613606) (lf 1187857)) (node (lf 133603213631667) (lf 113257751363608) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112149942421) (lf 1062924286098661384) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 1099000919121363032) (lf 16577880275) (lf 16577880275))) (node (node (lf 84628054252200188107194376) (lf 981874339434151964) (lf 891816085010481200) (lf 84628054252200188107194376)) (node (lf 35737953443865) (lf 117659019165736) (lf 35737953443865) (lf 35737953443865)) (node (lf 1126021967331868826) (lf 6376095780) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329235005) (lf 765693303332306964) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4362346521) (lf 15033720928) (lf 909828285167910968) (lf 4362346521)) (node (lf 96718788228421268288176160) (lf 14362001472) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315726437) (lf 118753631862832) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 8707773011286746021908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3342673) (lf 1098986069003108388) (lf 9739988966106397196292)) (node (lf 3288686629) (lf 8043735258429244735504) (lf 3288686629) (lf 3288686629)) (node (lf 1513271052884099088) (lf 9298167936022699835476) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7449960527) (lf 1004413780866187334) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013707411) (lf 3539325) (lf 891806189405732906) (lf 12013707411)) (node (lf 7852154917) (lf 7822176177757792567324) (lf 7852154917) (lf 7852154917)) (node (lf 65426781003847) (lf 1004400583371014164) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041812513980628) (lf 8707529810309797806088) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 51129237069845) (lf 107214061174830) (lf 972886377069330480) (lf 51129237069845)) (node (lf 138001394393267) (lf 819750793988456494) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492372788973043740) (lf 1004411579695415334) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1139548161054703804) (lf 6936723450620822208532) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 335909) (lf 1008919579315667022) (lf 1062950674377703480) (lf 335909)) (node (lf 11953940565910645915652) (lf 981902372551442496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 882803389875388466) (lf 1892455) (lf 1892455)) (node (lf 3244315) (lf 91262686642212) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 1098971775351734308) (lf 1138823)) (node (lf 8486322024707295297670) (lf 138549404860536) (lf 1044938474622943292) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 14228062292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 1004418177973239864) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1663115) (lf 3277149) (lf 972892974139195428) (lf 1663115)) (node (lf 91277957943850287122137102) (lf 1008898681950502936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929188018558074372242) (lf 122610042732607) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722499121) (lf 1044946171204460618) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 116558232961156) (lf 1008895936393117712) (lf 9002857878166480322602) (lf 116558232961156)) (node (lf 93696104730989123407855638) (lf 7822347314543632957468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882073) (lf 122606686879780) (lf 66526426882073) (lf 66526426882073)) (node (lf 66527500640313) (lf 7231889363602151653384) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 778273) (lf 927843788759089210) (lf 127550328897584) (lf 778273)) (node (lf 68723570860061) (lf 9298167915131978907694) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471083827036192) (lf 1004413778987139114) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023663) (lf 6936777493816350752788) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 97861903990820) (lf 4630814725)) (node (lf 57728185999397) (lf 7822176171160722800656) (lf 9002983993249698086980) (lf 57728185999397)) (node (lf 1663173) (lf 16912449656) (lf 1663173) (lf 1663173)) (node (lf 7181262891) (lf 1004418178241675324) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723143) (lf 3228009) (lf 8707628905994274553894) (lf 5301723143)) (node (lf 3288670225) (lf 8053587992) (lf 3288670225) (lf 3288670225)) (node (lf 51133264076821) (lf 1004411577682149384) (lf 51133264076821) (lf 51133264076821)) (node (lf 1990771) (lf 1044957723190165586) (lf 1990771) (lf 1990771))) (node (node (lf 13745439023113) (lf 13087211544) (lf 846777889042399280) (lf 13745439023113)) (node (lf 8120639543) (lf 8855220874082240544808) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278219) (lf 122608834625572) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 8560117987306438590472) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237135) (lf 131952334995520) (lf 9003056040948131495986) (lf 1237135)) (node (lf 16912982172) (lf 1135009369000771642) (lf 16912982172) (lf 16912982172)) (node (lf 1876131) (lf 122608163455024) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 846758099175309332) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208302727) (lf 3162443) (lf 909830483788398628) (lf 11208302727)) (node (lf 1400875) (lf 1008885487811166224) (lf 1099008059235991644) (lf 1400875)) (node (lf 131405532684431) (lf 9298167932724164952142) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314408036) (lf 972885278027612228) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10035389090458612408334) (lf 3309941) (lf 7231970444888118886438) (lf 10035389090458612408334)) (node (lf 1089973376620322978) (lf 981902372551442456) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704738771093) (lf 1099000913752653832) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 129757338239068) (lf 16309182643) (lf 16309182643))) (node (node (lf 6107389979) (lf 107212853674012) (lf 103360267518000) (lf 6107389979)) (node (lf 12416630952) (lf 11275272232) (lf 12416630952) (lf 12416630952)) (node (lf 68725987057755) (lf 129749620613156) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 846758097832935444) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6510092321) (lf 16107044931) (lf 8707773031077955321912) (lf 6510092321)) (node (lf 581699) (lf 983104) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 127556167467056) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 7969939277134040809492) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92918464454791) (lf 3277139) (lf 972886377069330468) (lf 92918464454791)) (node (lf 7315218469) (lf 8265123208911926280208) (lf 7315218469) (lf 7315218469)) (node (lf 50033618231379) (lf 8855419057754612645974) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194319) (lf 1004421477447696454) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 3506559) (lf 93464662769706) (lf 12013756563)) (node (lf 7852236857) (lf 837755296893321244) (lf 7852236857) (lf 7852236857)) (node (lf 103367511432038939215052822) (lf 882786897200971796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980628) (lf 828737101985251336) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10478164982626875818004) (lf 981891932828155950) (lf 972888576092618800) (lf 10478164982626875818004)) (node (lf 138001260109979) (lf 954858784151830574) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 1004421475300212774) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 7969759133148945661972) (lf 1056863) (lf 1056863))) (node (node (lf 88858040197222780681601030) (lf 1080980471888609364) (lf 7305793462074738245692) (lf 88858040197222780681601030)) (node (lf 1026937276495052932) (lf 1080987063388209216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 122607492530226) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 972868784883023908) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 828755793682972708) (lf 286725)) (node (lf 100617059377319) (lf 1080981571400237142) (lf 9002893916859104002108) (lf 100617059377319)) (node (lf 12027736550504854511682) (lf 116562057658446) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257863) (lf 1062954527366152242) (lf 15638257863) (lf 15638257863))) (node (node (lf 92368171745412) (lf 3539287) (lf 945866977925742628) (lf 92368171745412)) (node (lf 7315365925) (lf 927827290380009496) (lf 7315365925) (lf 7315365925)) (node (lf 102158438002440724053245970) (lf 1080981566367072342) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 1062972120894373958) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704425491) (lf 837759150552727568) (lf 6936804527508742930474) (lf 5704425491)) (node (lf 7852236837) (lf 981870486714056732) (lf 7852236837) (lf 7852236837)) (node (lf 9076798002144061571270) (lf 122605479264276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 1062924286098178056) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361557) (lf 107214598045750) (lf 6174670896) (lf 10537361557)) (node (lf 9224227823600260169882) (lf 1135002771931004974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 1099000915765919782) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 882786895388868628) (lf 909407) (lf 909407)))) (node (node (node (lf 1335435) (lf 3408183) (lf 108856349163556) (lf 1335435)) (node (lf 57727112241189) (lf 954842291477086224) (lf 9002956967253887303740) (lf 57727112241189)) (node (lf 12175256455500754599946) (lf 14362280022) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132506789404841) (lf 1062972119954849848) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1187979) (lf 3473761) (lf 1098997064119549988) (lf 1187979)) (node (lf 1071961176664260774) (lf 100059853537304) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369477) (lf 122604673597448) (lf 48933972369477) (lf 48933972369477)) (node (lf 111225898279995991999184944) (lf 1099000918181838922) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3691192343) (lf 107214597963800) (lf 9002983978956046925866) (lf 3691192343)) (node (lf 101717107859607) (lf 8855392004271011168284) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498068) (lf 14965669924) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643749955257345633878072) (lf 8707628889501600137224) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 778255) (lf 1008913531397734458) (lf 1099008059235991600) (lf 778255)) (node (lf 8389140541) (lf 113261912113206) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 122606955757610) (lf 843877) (lf 843877)) (node (lf 1827007) (lf 9002812830075578630164) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1613957) (lf 3195205) (lf 891813885987192868) (lf 1613957)) (node (lf 57728185999369) (lf 95667175669776) (lf 9002956974950468698186) (lf 57728185999369)) (node (lf 44535523139655) (lf 9298113889528636407886) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 1062952873400721468) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 3244397) (lf 972868784883105830) (lf 13892722831)) (node (lf 35737416572945) (lf 15033171992) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995510293) (lf 1004418174752014344) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332435) (lf 118753631895640) (lf 8255332435) (lf 8255332435))) (node (node (lf 48929945329673) (lf 89620667170844) (lf 945857082320945200) (lf 48929945329673)) (node (lf 66524279136281) (lf 927833887450071080) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626072694811) (lf 115461539381284) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846119099) (lf 8707709954294892953608) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627507527822) (lf 13826023502) (lf 9002857885863061717048) (lf 8191210140627507527822)) (node (lf 1564859) (lf 7822347331036307374138) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 111057050353712) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 7969876226739257507860) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3490127) (lf 1044938474622779428) (lf 13355901063)) (node (lf 129205167055019) (lf 116557896908816) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 9298122900026426048596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177957) (lf 1044957722250641476) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 3506553) (lf 8560136018197622521894) (lf 1204243)) (node (lf 3825623077) (lf 1135026961187029016) (lf 3825623077) (lf 3825623077)) (node (lf 9002984002601856041108) (lf 860280997248581652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867093) (lf 1099005865245966440) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698127515) (lf 11275624488) (lf 945863679390810160) (lf 14698127515)) (node (lf 1531963) (lf 8043735271623384268840) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 1004396186532397094) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719037) (lf 972858889278357524) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 303139) (lf 16912769148) (lf 1062950674377605176) (lf 303139)) (node (lf 1663171) (lf 1008919572671742016) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 129757338239024) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 8707836061681529323540) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 909820588183601188) (lf 155659)) (node (lf 127005875314855) (lf 119859854639194) (lf 891816086486958140) (lf 127005875314855)) (node (lf 127008023109831) (lf 131955220676686) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 860290895269298232) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885804043) (lf 3277145) (lf 1098989367538040868) (lf 2885804043)) (node (lf 1351139265865973796) (lf 1080949679992307736) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 118211795902611) (lf 9298167939321234718810) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129856946257) (lf 122609103142986) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5704491029) (lf 927831143100301328) (lf 7305757423382114566186) (lf 5704491029)) (node (lf 11363716799950966112276) (lf 116558702215196) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9076798001593970114710) (lf 1044916484390510612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 747672310303211528) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638229) (lf 981891933365026870) (lf 972892974139195440) (lf 103914654638229)) (node (lf 35738222026781) (lf 123156980039726) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313305) (lf 1004403883382341674) (lf 70925010313305) (lf 70925010313305)) (node (lf 2105583) (lf 945837291111579668) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 118753161773092) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 7822122127965194256400) (lf 1062952873400959036) (lf 31338833174537)) (node (lf 14698537163) (lf 14630715482) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461608) (lf 1099000916973879352) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1286289) (lf 3162467) (lf 1099005860212703268) (lf 1286289)) (node (lf 4362477615) (lf 1080963973643681816) (lf 4362477615) (lf 4362477615)) (node (lf 64327672045651) (lf 105012487651336) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303419347177) (lf 127558314950736) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5838659591) (lf 1597464) (lf 846774590507466800) (lf 5838659591)) (node (lf 9076653869361651925158) (lf 9298140883638609985564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 122607894986788) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389615707) (lf 909801896485978120) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319055) (lf 1135009371618508858) (lf 846774591849726002) (lf 1319055)) (node (lf 8389107741) (lf 138550679928886) (lf 8389107741) (lf 8389107741)) (node (lf 843811) (lf 1062954526829281322) (lf 843811) (lf 843811)) (node (lf 8658067569) (lf 828743700665794580) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 972878680487821348) (lf 1543577607)) (node (lf 128105521160329) (lf 819734305072136208) (lf 1099008059235991632) (lf 128105521160329)) (node (lf 61028197556295) (lf 963883578008715342) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 891820484734795844) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3457393) (lf 6936804525309719674918) (lf 13892706439)) (node (lf 3959873587) (lf 963883575726948376) (lf 3959873587) (lf 3959873587)) (node (lf 134704738771155) (lf 1044909887320743944) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846332147) (lf 1062968272133914712) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107210772) (lf 927848736091652124) (lf 1062950674377408560) (lf 84628054252200188107210772)) (node (lf 3825541145) (lf 1134999473396121640) (lf 3825541145) (lf 3825541145)) (node (lf 120410684874907) (lf 118753631862820) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889492573) (lf 1062924286098538504) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4362346525) (lf 14362894422) (lf 891813887463702584) (lf 4362346525)) (node (lf 96716463925156082222497824) (lf 8043744288718243676218) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990819) (lf 14965932080) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 8707754996888236507156) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13745036271623) (lf 3244369) (lf 972885277557686308) (lf 13745036271623)) (node (lf 1053937981793255562) (lf 9664659472) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192721) (lf 9298140914424935563348) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 1098986069003329604) (lf 1957999) (lf 1957999))) (node (node (lf 5570453523) (lf 3375485) (lf 828755793683021866) (lf 5570453523)) (node (lf 4094058517) (lf 131949449314328) (lf 4094058517) (lf 4094058517)) (node (lf 48934106587207) (lf 81370236190740) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676557187077582389332) (lf 1099008066416705644) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14698111115) (lf 1080956277062393896) (lf 1062957271447273520) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 8855419032465845207080) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441861204) (lf 1004403883113906214) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131196) (lf 1098959680723779604) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368227) (lf 963883583041880142) (lf 9002956965054864048184) (lf 1368227)) (node (lf 1459212463387459588) (lf 1008922871206674496) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16443613413) (lf 860290894866645042) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 9003056024455457079316) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 93464662720548) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1135030262339436640) (lf 8560199080687033729084) (lf 8486322024707362447522)) (node (lf 963883583311200390) (lf 119860995244116) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908841) (lf 909828284765167672) (lf 1908841) (lf 1908841))) (node (node (lf 1171595) (lf 3178845) (lf 127550328799268) (lf 1171595)) (node (lf 61026049810471) (lf 927833887449874456) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361377491) (lf 1135039055815180400) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722695761) (lf 1004421477716131914) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 85771907383428) (lf 963877532305375248) (lf 846770194608521258) (lf 85771907383428)) (node (lf 30239992635415) (lf 131951865233436) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603545) (lf 1098983322371915796) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528306077785) (lf 765686706665242632) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 270363) (lf 102265520652346) (lf 1044953867785797680) (lf 270363)) (node (lf 8389107771) (lf 8043735274921919152174) (lf 8389107771) (lf 8389107771)) (node (lf 106389051217826615441096736) (lf 882798991828877354) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056431) (lf 1062930883168043028) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 134148203610148) (lf 4630585349)) (node (lf 26940786647049) (lf 756683906530738192) (lf 945863680062013508) (lf 26940786647049)) (node (lf 129207314800843) (lf 138553498501216) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 1004411581171810364) (lf 1925227) (lf 1925227))) (node (node (lf 3154255887) (lf 3309923) (lf 7305676356389798494246) (lf 3154255887)) (node (lf 62126769446959) (lf 119852807749656) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135158293) (lf 1004410478170505224) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753663541484) (lf 115455097012306) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12282159239) (lf 119859854393368) (lf 1044932977064558640) (lf 12282159239)) (node (lf 1515577) (lf 95668786282536) (lf 1515577) (lf 1515577)) (node (lf 15034163414) (lf 107758515421220) (lf 15034163414) (lf 15034163414)) (node (lf 16980599027) (lf 1044909887320358920) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269903) (lf 119857706909760) (lf 9002857882564526833714) (lf 1269903)) (node (lf 16912982202) (lf 954865381221597242) (lf 16912982202) (lf 16912982202)) (node (lf 1925349) (lf 122607492284464) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 8707691946493453205524) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 1098979471933243428) (lf 4765048839)) (node (lf 1044936279962468488) (lf 927820693310537744) (lf 9003074072938827055186) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 981897976518230094) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389501035) (lf 122608700489796) (lf 8389501035) (lf 8389501035))) (node (node (lf 44531361898505) (lf 3178869) (lf 828753597075750950) (lf 44531361898505)) (node (lf 133602945163411) (lf 981901273039798296) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319253) (lf 1062972116733624328) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880243) (lf 127550328922204) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 1008895937198424092) (lf 909830483788398640) (lf 1269787)) (node (lf 66524816023593) (lf 119858042454056) (lf 66524816023593) (lf 66524816023593)) (node (lf 1126021967331803290) (lf 14966030372) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68726792364093) (lf 81367081975828) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6509830169) (lf 15033983072) (lf 7748542339243313807416) (lf 6509830169)) (node (lf 96718788228421268019740704) (lf 14630469696) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852597349) (lf 122610042732592) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 1044916484390387732) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061023700435124228) (lf 3162451) (lf 909835981346619428) (lf 9740061023700435124228)) (node (lf 4094042155) (lf 8265096187314162008080) (lf 4094042155) (lf 4094042155)) (node (lf 12396716473473078771728) (lf 9298239993616737894484) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449731119) (lf 122608834707526) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 3359103) (lf 909820588183650346) (lf 14161191059)) (node (lf 7852154901) (lf 8855193845887406506012) (lf 7852154901) (lf 7852154901)) (node (lf 47834326425623) (lf 1004403881905946644) (lf 47834326425623) (lf 47834326425623)) (node (lf 138554908754148) (lf 747672307484622856) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 51129505521685) (lf 11678277678) (lf 1044943972181000240) (lf 51129505521685)) (node (lf 103916399583387) (lf 837765192497971246) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839492374438441811996) (lf 1004413778718703654) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153060609204256956) (lf 765693303735009300) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 303109) (lf 963886881576763476) (lf 1098979471933538360) (lf 303109)) (node (lf 15369674949) (lf 1008923970718318656) (lf 15369674949) (lf 15369674949)) (node (lf 7449944167) (lf 1004410480989077554) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 828753594659684388) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 97859890708516) (lf 1204359)) (node (lf 1384489) (lf 702640708586242064) (lf 1062952873400860732) (lf 1384489)) (node (lf 1663051) (lf 138552693194836) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 972882535221231672) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476787339) (lf 3318163) (lf 115454895603748) (lf 11476787339)) (node (lf 96218744414351) (lf 92367030124568) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 127558314950719) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 70926084153425) (lf 1044957722653294666) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 954848892909928580) (lf 1080953530431176720) (lf 8707755008982864412714) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 8043708243428550230044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769429) (lf 105014769303588) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950943288) (lf 7305676339897124077576) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 221207) (lf 954865386523361338) (lf 129749620588592) (lf 221207)) (node (lf 532541) (lf 1080959576134516782) (lf 532541) (lf 532541)) (node (lf 140752589668568) (lf 972882534281707562) (lf 140752589668568) (lf 140752589668568)) (node (lf 2023647) (lf 801722102901522452) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1122437) (lf 3506497) (lf 972875381952888868) (lf 1122437)) (node (lf 57727112224777) (lf 8043537100045640073232) (lf 1098986069003305028) (lf 57727112224777)) (node (lf 1941707) (lf 8043735292514105196622) (lf 1941707) (lf 1941707)) (node (lf 16040960235) (lf 972882535489667132) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301985295) (lf 3309929) (lf 828753594659766310) (lf 5301985295)) (node (lf 7583703081) (lf 13825064984) (lf 7583703081) (lf 7583703081)) (node (lf 64327403610181) (lf 909832137216704520) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679251) (lf 1062964968028889170) (lf 7852679251) (lf 7852679251))) (node (node (lf 48929945346069) (lf 138549404860440) (lf 882806686598234160) (lf 48929945346069)) (node (lf 35737953558569) (lf 9297942731852075089960) (lf 35737953558569) (lf 35737953558569)) (node (lf 67626206978131) (lf 111063492804644) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315739) (lf 8707691939896383438856) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564823) (lf 13087211584) (lf 9003074055346641010738) (lf 1564823)) (node (lf 532543) (lf 113262180548666) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 107764957872176) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 7969840197942238478356) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355786375) (lf 3195211) (lf 103359462211620) (lf 13355786375)) (node (lf 3959808043) (lf 1080943082922835984) (lf 3959808043) (lf 3959808043)) (node (lf 1071978770998051014) (lf 9298239990318203011150) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091627) (lf 1004421477313478724) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 7453331373773036159014) (lf 82209907429036952849072136)) (node (lf 1089971177395601554) (lf 1080981565829988376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 105013292859412) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 134148203995228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85232590957988797898440714) (lf 1134996726765027356) (lf 1044938474622779440) (lf 85232590957988797898440714)) (node (lf 1515702) (lf 138549740404776) (lf 1515702) (lf 1515702)) (node (lf 53332555816989) (lf 129757338239012) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 891794094777729044) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805813393) (lf 16107724912) (lf 9002920936257845018680) (lf 10805813393)) (node (lf 614467) (lf 16912449600) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 127550328922160) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 945837291782946836) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92918464454789) (lf 3359063) (lf 108857825738788) (lf 92918464454789)) (node (lf 7315365931) (lf 9298140877041540218896) (lf 7315365931) (lf 7315365931)) (node (lf 63228026216531) (lf 981902374564741206) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194287) (lf 108858027245638) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 3539327) (lf 1044928579018031146) (lf 14161240211)) (node (lf 3825508373) (lf 102265050841116) (lf 3825508373) (lf 3825508373)) (node (lf 119311441748167) (lf 1004410478975811604) (lf 119311441748167) (lf 119311441748167)) (node (lf 138554908639444) (lf 846751500763168776) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 85837127663781805736280084) (lf 1008901984982138926) (lf 1062960569982206000) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 981880382318706734) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 122606687322150) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 8707628896098669903892) (lf 1007735) (lf 1007735))) (node (node (lf 88859811120685952419553314) (lf 116561319755860) (lf 882808886426894396) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 123153356161088) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1004418177570586674) (lf 7449927751) (lf 7449927751)) (node (lf 3440927) (lf 91265639432228) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 846770192460890148) (lf 548869)) (node (lf 96218610196615) (lf 117660831383638) (lf 7453376421863937851452) (lf 96218610196615)) (node (lf 12027664488512300269574) (lf 117661569302606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257831) (lf 1098983324385181746) (lf 15638257831) (lf 15638257831))) (node (node (lf 92368641532038) (lf 3178841) (lf 972888576092618788) (lf 92368641532038)) (node (lf 1351112876781551652) (lf 954848888546885656) (lf 1351112876781551652) (lf 1351112876781551652)) (node (lf 102158438020455122562727954) (lf 1135024762164019286) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040714415) (lf 1098987173548294214) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946361877) (lf 89619861864464) (lf 7969822195638356869162) (lf 1946361877)) (node (lf 7852236821) (lf 1008892084880932892) (lf 7852236821) (lf 7852236821)) (node (lf 8191327264458147414166) (lf 1004418175557320724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 747672308155727880) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386186389) (lf 13087719478) (lf 127550328799280) (lf 103914386186389)) (node (lf 1548349) (lf 113261375242286) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 105014769352746) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 891794094777827348) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597579) (lf 3424567) (lf 111055640854564) (lf 1597579)) (node (lf 31339370061863) (lf 1008885487810838544) (lf 972880879779774524) (lf 31339370061863)) (node (lf 12175328513094792527882) (lf 138552827412566) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132506789388457) (lf 1098979471933300792) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1286283) (lf 3490145) (lf 129749620588580) (lf 1286283)) (node (lf 1071961176664260750) (lf 12214255640) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610195) (lf 1004393985495842824) (lf 64327403610195) (lf 64327403610195)) (node (lf 111225898279995991998988336) (lf 122609640030288) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5838675991) (lf 107214866432024) (lf 8707908131370195288106) (lf 5838675991)) (node (lf 135802102669479) (lf 9298113862040845713436) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565912) (lf 105015306240036) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2056315) (lf 801715503818473480) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614215221262) (lf 1080966176089964602) (lf 6936804531906789441586) (lf 86441664369572614215221262)) (node (lf 68723839311901) (lf 123157516910646) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 1044940128319766570) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 6936804515414115024916) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 909828284765110308) (lf 13221666949)) (node (lf 101716168335497) (lf 8855220860888101011472) (lf 9003074068540780544074) (lf 101716168335497)) (node (lf 61028331806795) (lf 8043744299713359953998) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943787) (lf 1062954528037240892) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3260781) (lf 1044926379994775590) (lf 11745222795)) (node (lf 62126769446929) (lf 16107044888) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045589) (lf 1004421473286946824) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332403) (lf 122610042765400) (lf 8255332403) (lf 8255332403))) (node (node (lf 48932092846101) (lf 107212853215260) (lf 972878680487821360) (lf 48932092846101)) (node (lf 4362543145) (lf 954855485616947240) (lf 4362543145) (lf 4362543145)) (node (lf 67626072629275) (lf 115455096930340) (lf 67626072629275) (lf 67626072629275)) (node (lf 2072701) (lf 8707754990291166740488) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 14227767331) (lf 7453376419664914595896) (lf 1318945)) (node (lf 1564855) (lf 8265069188806141919290) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 122609103093808) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 882786896999645204) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3539279) (lf 1062952873400696868) (lf 13356032135)) (node (lf 129205167022219) (lf 119856431841296) (lf 129205167022219) (lf 129205167022219)) (node (lf 62128917192783) (lf 8265123246295321624660) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980517101) (lf 1062957277017636932) (lf 16980517101) (lf 16980517101))) (node (node (lf 3422724115) (lf 3539321) (lf 8707709970787567370278) (lf 3422724115)) (node (lf 3825623061) (lf 1080987063388209176) (lf 3825623061) (lf 3825623061)) (node (lf 1098995421161226388) (lf 765693306889125908) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389599349) (lf 1099005860212703327) (lf 8389599349) (lf 8389599349))) (node (node (lf 12550627475) (lf 13087604776) (lf 972885277557686320) (lf 12550627475)) (node (lf 67623924883483) (lf 8855392010868080934952) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555767837) (lf 122606686961702) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653501) (lf 81370034765844) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 319523) (lf 16912449603) (lf 1098979471933440056) (lf 319523)) (node (lf 1728707) (lf 1080977167783411776) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 134153237332016) (lf 15906709733) (lf 15906709733)) (node (lf 3227925) (lf 9002983966861419020308) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 93463857414180) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 1135026963804553306) (lf 8560181066288524214332) (lf 100617059360903)) (node (lf 118211393151111) (lf 13825409102) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 1004406083345154104) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885902347) (lf 3359067) (lf 115454224498724) (lf 2885902347)) (node (lf 1433647) (lf 1134992876326060056) (lf 1433647) (lf 1433647)) (node (lf 133605361361107) (lf 9298239996915272777818) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129856913489) (lf 945866978798223434) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83418980732527781374738436) (lf 954852740864573456) (lf 7453331375972059414570) (lf 83418980732527781374738436)) (node (lf 11363716799950965997588) (lf 117658213859356) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1777753) (lf 1044957719029415956) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7969741112153366380552) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684894365) (lf 1008913531129298998) (lf 115454895603760) (lf 12684894365)) (node (lf 68723839311931) (lf 131953073193006) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555800609) (lf 860290894329774122) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105567) (lf 972858889278455828) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1089541) (lf 3440955) (lf 6174408740) (lf 1089541)) (node (lf 57728185999399) (lf 8043483056850111528976) (lf 8707908141265799938108) (lf 57728185999399)) (node (lf 15772278987) (lf 138553095848026) (lf 15772278987) (lf 15772278987)) (node (lf 128108541542568) (lf 882810542942093372) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1286277) (lf 3195235) (lf 1099008059235991588) (lf 1286277)) (node (lf 3288719377) (lf 100063611633688) (lf 3288719377) (lf 3288719377)) (node (lf 51132995624981) (lf 122604673695752) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837160) (lf 129757338239056) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5838921751) (lf 116561319460888) (lf 882803388063301680) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 8855446047466539712540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866687700) (lf 105015977410596) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389615675) (lf 74772159791112) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564833) (lf 1335360) (lf 7969840214434912895026) (lf 1564833)) (node (lf 8389107741) (lf 963870383869182006) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 1098983323848310826) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 7748461254658811691028) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 101161244229668) (lf 2617319431)) (node (lf 101166412513416) (lf 102264245534736) (lf 972892974407680082) (lf 101166412513416)) (node (lf 43435743043599) (lf 9298122896727891165262) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023324234301610) (lf 1004411581708681284) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892968591) (lf 3482023) (lf 7453313359374526644262) (lf 13892968591)) (node (lf 92487031319406406267060242) (lf 981897974504865816) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 119311307530389) (lf 1044957718224109576) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662547) (lf 1062968266563772504) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252196339615170568) (lf 954870333855924252) (lf 1098979471933243440) (lf 84628054252196339615170568)) (node (lf 8120639529) (lf 113260972589096) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967331868874) (lf 122610042732580) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329366109) (lf 8707836055084459556872) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830173) (lf 14631067738) (lf 8707755016679445807160) (lf 6509830173)) (node (lf 96718788228421268288241712) (lf 13825065024) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8929278100447367282850) (lf 115455096930352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 9002902902068126203924) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13745036271621) (lf 3260753) (lf 107758314094628) (lf 13745036271621)) (node (lf 1053944578863022218) (lf 138548129792016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271053890756686) (lf 8855446078252865290324) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584211023) (lf 1099000917779185732) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 3391869) (lf 846770192460939306) (lf 10134659219)) (node (lf 7852236851) (lf 756690503600504860) (lf 7852236851) (lf 7852236851)) (node (lf 65426915254343) (lf 122605479002132) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576213) (lf 666607514057605128) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698373275) (lf 878301994572759086) (lf 1098986069003108400) (lf 14698373275)) (node (lf 103916399648939) (lf 8855446054063609479208) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839366271999406669852) (lf 1004406082137194534) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606975676) (lf 747678905225494548) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1400995) (lf 981897981551394894) (lf 8707836081472738623544) (lf 1400995)) (node (lf 1459221259480481796) (lf 116556286296128) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906676933) (lf 1004406082942500914) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 9003074038853966594068) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 1044928579017981988) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1135030264486920288) (lf 8707773033276978577468) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 123159530176596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500754985) (lf 1004413779926663224) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1269899) (lf 3195229) (lf 129749620490276) (lf 1269899)) (node (lf 91276186993368266130636814) (lf 963862685005709336) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8929206034056162730178) (lf 122606687084582) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129722695729) (lf 111057050501194) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954848892909928580) (lf 981874338628845584) (lf 8560136020396645777450) (lf 954848892909928580)) (node (lf 65424633258023) (lf 10469965852) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526963769431) (lf 1098959680724262932) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 6789167505832317108232) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270359) (lf 12483584058) (lf 1062968266563715120) (lf 270359)) (node (lf 4094124061) (lf 8265096203806836424750) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471084095537184) (lf 891817740988891178) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056415) (lf 1098959680723877908) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 828760191729549348) (lf 2483200005)) (node (lf 57727649128485) (lf 92368640737296) (lf 9002956971651933814852) (lf 57727649128485)) (node (lf 8634058124478159274122) (lf 16107110512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 1004413780195098684) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301739535) (lf 3178857) (lf 7453250308979743342630) (lf 5301739535)) (node (lf 62125695688721) (lf 123151745286168) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133264076869) (lf 891817738707189768) (lf 51133264076869) (lf 51133264076869)) (node (lf 140753663541480) (lf 122609640112210) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14429642887) (lf 123158389325848) (lf 1062947375842476080) (lf 14429642887)) (node (lf 4362543159) (lf 7600842277067709333544) (lf 4362543159) (lf 4362543159)) (node (lf 15034163412) (lf 122608700391460) (lf 15034163412) (lf 15034163412)) (node (lf 16980599019) (lf 1062924286098276360) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564827) (lf 123156241842240) (lf 1098976173398556722) (lf 1564827)) (node (lf 138551150198940) (lf 981886979388473402) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990885) (lf 105015708942384) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 9002839851673342902292) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 882808885621522468) (lf 9597689991)) (node (lf 1044936279962468488) (lf 954842291477413904) (lf 1098997064119582808) (lf 1044936279962468488)) (node (lf 113813078204559) (lf 9298140911126400680014) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389533805) (lf 945863680263340100) (lf 8389533805) (lf 8389533805))) (node (node (lf 44533509398537) (lf 3195253) (lf 8560118003799113007142) (lf 44533509398537)) (node (lf 133603213598867) (lf 1008922871206674456) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704738771141) (lf 1098983321566609416) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315731) (lf 127558314950748) (lf 16846315731) (lf 16846315731))) (node (node (lf 3959660571) (lf 1008913529384468508) (lf 103359462211632) (lf 3959660571)) (node (lf 66524816023577) (lf 123156577386536) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 127550328922148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 801722100888141844) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4362346513) (lf 16107044899) (lf 7969903268128231079992) (lf 4362346513)) (node (lf 1597507) (lf 15033172032) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 6376095792) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 1062930883168305172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098481635332) (lf 3195219) (lf 108857020432420) (lf 9740061028098481635332)) (node (lf 7315267627) (lf 8855391997673941401616) (lf 7315267627) (lf 7315267627)) (node (lf 1513271053890756624) (lf 1135023662652391508) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194347) (lf 945864779774967878) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 3383707) (lf 93463857463338) (lf 12013723795)) (node (lf 4094107685) (lf 9297915703657241051164) (lf 4094107685) (lf 4094107685)) (node (lf 103366625961301253300994070) (lf 860290892853379092) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 138554908754132) (lf 765686706262540296) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 51131384569877) (lf 954870335063883822) (lf 1062958370958917680) (lf 51131384569877)) (node (lf 138001394393259) (lf 8264979110216524578862) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 122606687223846) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 6789167512429386874900) (lf 1056887) (lf 1056887))) (node (node (lf 827429) (lf 981901280086278228) (lf 8707908139066776682552) (lf 827429)) (node (lf 14295801989) (lf 1008926169741606976) (lf 14295801989) (lf 14295801989)) (node (lf 7986815079) (lf 1004411580500721714) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 846767993437601828) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 101158828245028) (lf 1335431)) (node (lf 26940786663461) (lf 819734300642705424) (lf 1098981670956695612) (lf 26940786663461)) (node (lf 58829979639883) (lf 119861129461846) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196222757368004648) (lf 1004421476508172344) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11476885643) (lf 3375457) (lf 1098993765584617508) (lf 11476885643)) (node (lf 131403384971431) (lf 95661806960664) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 127556167467103) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926084153393) (lf 1062960569982378058) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 116558702747780) (lf 1134996725959720976) (lf 8707773023381373927466) (lf 116558702747780)) (node (lf 101717107957927) (lf 8265069172313467502620) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332377) (lf 122606955348004) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445950812216) (lf 7453250292487068925960) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 221199) (lf 963872585778118714) (lf 134148203970608) (lf 221199)) (node (lf 4362575901) (lf 12214337590) (lf 4362575901) (lf 4362575901)) (node (lf 123709958062240) (lf 972870984376451114) (lf 123709958062240) (lf 123709958062240)) (node (lf 2023615) (lf 7969795161945964691476) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 1044932977064558628) (lf 10000343173)) (node (lf 31339370061833) (lf 8264898028930557345808) (lf 9003074065242245660740) (lf 31339370061833)) (node (lf 1941701) (lf 8265096221399022469198) (lf 1941701) (lf 1941701)) (node (lf 16846266603) (lf 1004421476776607804) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956875) (lf 3342697) (lf 846767993437683750) (lf 9731956875)) (node (lf 4362477585) (lf 14227767320) (lf 4362477585) (lf 4362477585)) (node (lf 48933972254741) (lf 909801897895477256) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679219) (lf 1062972121699680338) (lf 7852679219) (lf 7852679219))) (node (node (lf 18143619751945) (lf 878301993364799516) (lf 891813885987192880) (lf 18143619751945)) (node (lf 35737953558553) (lf 100066832859176) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278171) (lf 111057050353700) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315707) (lf 7231970428395444469768) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826967) (lf 138549404860480) (lf 846777890384609336) (lf 1826967)) (node (lf 516155) (lf 116560715481146) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 107758515421232) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 8707709960891962720276) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 945859281344233508) (lf 11208351879)) (node (lf 3154468875) (lf 79172890787856) (lf 3154468875) (lf 3154468875)) (node (lf 999912930287337614) (lf 1135020364117508174) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175177963) (lf 107758515617860) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956873) (lf 3375481) (lf 846767994779959334) (lf 9731956873)) (node (lf 1089973376418857106) (lf 1135024762163740696) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098997070630109380) (lf 81370236092436) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007157) (lf 134155384815708) (lf 2007157) (lf 2007157))) (node (node (lf 10537361555) (lf 1135014318951071772) (lf 1062952873400696880) (lf 10537361555)) (node (lf 12416630952) (lf 7822347321140702724136) (lf 12416630952) (lf 12416630952)) (node (lf 68725718605909) (lf 134153237332004) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245757) (lf 909808493555646484) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15100813469) (lf 1335416) (lf 945857082321141816) (lf 15100813469)) (node (lf 680003) (lf 954876376337989696) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 127558314950704) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 8707809040083765051412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 756683911430455428) (lf 3408215) (lf 1062958370958917668) (lf 756683911430455428)) (node (lf 4094042149) (lf 9298167898639304491024) (lf 4094042149) (lf 4094042149)) (node (lf 50033618214931) (lf 9298140915524447191126) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943823) (lf 122608834805830) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 89619861536784) (lf 1062942977795948586) (lf 14161436819)) (node (lf 7852204069) (lf 9297996768450533867548) (lf 7852204069) (lf 7852204069)) (node (lf 135804250415303) (lf 1004411578487455764) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 74772159692808) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020239958042) (lf 1008913530592428078) (lf 1098989367538040880) (lf 10478164998020239958042)) (node (lf 9224227824150620029098) (lf 1008901980485582894) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 1044957720237375526) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 801722100888240148) (lf 1007711) (lf 1007711))) (node (node (lf 88859811084653856798556166) (lf 1135023667417153620) (lf 7969876248729490063420) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 1135030259721961536) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 1004421476105519154) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 1044926379994693668) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p33980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1614286450b8b0a142a284c5850a110cae1e3832a865f0f1c19742e183e20b8216dc1f105b50b7e0f882de84e307bc138441b87c6106a20bc3e3082d104e1f18412882b0f8c20a449d87ce1272282c5850a09141e2c28506a6cb19ec5dc45578b06155a2a9c5830aa515462c185508aab160c2aa459f8b02167a2cec5810b3916862c085a0a69f0f8c9a7532787ce4c9a98cc1ef26314ab62c292aca5a307c496852b5878e4ad294cc1ed25314d8e2f486f4a6c319f435b535f81c6017c10b535d829a4d6e45187ef91c61fba153c2130432182c153535981ea04729abc03907e14d562df86f4910722a4441482791c6209a9a9c05f03894d4633e86b091b7212c46d534f80ce184420d534d8196031c01643f187b20fc29a5c5790f7a165a59fc2bb057a29721a1c343094e130425e8fc286870d0c25a84b11f890d0e7ed84c924650cf61a1833d15260cfc59f433d86a60cf29a4c7390edd0d0e5588b9f06862d0a24dc3e709354c161e480c32541223e25a923490ff1ed42be854908f6223c44888f711e2227c43f9305032e13e29a3c5e70c5d1fe642087f8a667076c9995345857e0b04520454982b61ccc23d8548a6871cec1bf459b8af2166a1fdc04107f54d06303862ea67f19e433b85cea67b228c470c8e311c14cee2bc81cf0ace165a99cc6070c554cde7f4923d0966494a99ac78b0f261daa24dc6db093548967e092250966481224dc0ff09354cce2bc87bd0b2e4b6c5d1533187ca19342e74381878a0e02997c05b00fd4cb607a849ca0d741ac25584a320d941ae84d84b720d54cae2c285810a614ca602d8218a64f160c2c284968c1f183c30587a6a64b0f9c07a849aa6471cec1c052d38f7e4b4a553c3e709350cf6553833d15611f6e45e889d0fb54c86198813501094c7e1f18605082d08560f6860704294c7605a829a87070f141c1531b878a1cec1c153198c9a028413753178f561b9c3ac42a987920aa298ac5d70c3d4c4e15293118d0a1a042e7452989da14a21f6c3d907d9441e28d851918653dde2eb83f09e2f3c5c7bb8145220d4c3e1e286cd0da20dfa986c6f70d9e13821f9c5dd07e5212e44e884aa61717b43b486f4a61321343f4c8330fd149ee308927aa60f04340be53058a3a165a230c581018a1182981c67107860adc05a829887a71ebc1de81db074a0f4a980c7b107a14bfe2bc87b908da166297ec3d90bba0fba97dc3e30b0e161420d52f983c24b9291fd2f90bc6177c91f52f9a0e2176c83952f781fe127a18dc3c106354bd63eb8844a5b30ef496c52f3806a0fba978c31f24f54bbe016928105aa0cba976c585250600b40af81c4a5d720d4408c8f710214ba645087f591e21fd294fc523253d4b9e39b87350b9d4b9606180e2a5c740a486182231e5d085e0f68216a4f707b493d52e18446425a96fc7390ee14a762c380cf25394b7639e848f0aa54b6e41e88a79152229a96cc1db07a94b5e02180f100594b56399815b06d54b4e33b87a6a5a31b6c07f82dca56f17fc02a840a8faf23ac3eb51c18cfa1ad28d4d04d256e47c4184830505e63ec48e091a9259f03cc966c0432597064408a52c9908622dc1f886e90c3d4b1e39d87a6a58b1efc3b552c38e721daa960c7c710854afe05881850316071295ec05900ae004495c837503894aee42388c591ba231295cc18f01c202c295bd04d0bda47bc1409146a56b1c4409c832e90b7216c4748842a567006c0098080a563178401c84c907e54abe36c874505bd4ab638881390a114aae0a8872325531fc445488e4a54f136c08c52a58cf61ad2951c1ad03560aa43cd8330a54319f4154529f87820494383831d0e46208c47b88de823f1ce42a94119823e005408c4089813202c2043c0890022021a2d1c5810b454a663038249064a018c10c46b981e20452359c6b30f1a1ae2078c0f101de0712402d29910094a763438460a51f0f2415347758b0e1a1c23247738ee61e243ba527783e249da003c00700064a3a404c58708c11f4e3e9880890af227442b484f91d2216a3e3c7c7109d001600280010bf607fa94dc84f253323a445b5297887e425a806c6390c6e403294ac85110b94a4e058887b804604523e7c7cf10f522e62fc84088f971f2c45c52918c3e16a4376481b8f9e206a428c7cb10a14a3e31b84269183216c47488c0a51b17a42f5907285470f24151528b89b24a1a944c8e910094a1e1f083faa50b17ec30f47df919e1f7a941c133026e00b2940c135026200b293fc73902ca154a93ec6b50bce1ada93dc06704312ee62c1842d08c12e8e1de83d2957703cc16e46fd80f601f401646f78dfa16dc37b4aaf955e2a9655d835106762a9255dcaaf17460ce455d4aaf86960cdc1a48aae976f0e7493c8391177215645db527987222ed28fbc6a10d3647da93bc0f30da20b7293ac5d50e2e1bb2938c31f06b949ae0f685bf05a6086a8d5d1ab24d649c483482e5236946ae8d582fb05c60bdc820526da4da0bec17b9034a4e71e443c48163070149c617482ff207149be81082f3225949ae93591aba3560bbc1829036a357415417591aaa4db407c182914ea4d7410c8d382f3238949a6934869b0d2a4572934d15f0d4248ba933c349069624ea932c05f00c60712931c0430239498625284b71fb9497e1ec84bf07d909f613e8283050a400a92ec1db07a1) (ReplayFast.packedGroup 6 0xfc040943f803a0452a1dc42d2875219e3fd8866a87b05a40e2543b8f121e34a1cc555286f06d440454358f161e34a14543391e605faa18c043011150be02180b0a85b06d42aa542b8f96200aa13c205054a0a8c3cd9426a8530814154942783760cc2a12c61100ce1062a11c48908314c060679300a843187ca0fc7cb1089507628f934aa8372abc89d53e1878a4f82a0cc03f254600b2a0bd22b1f7a13248ff5415836a038aa09c3a3280550463f7883907a9503e3268808a71b1ce49c6540d89ba4a1a213c1db084d502e079811aa81316d42e286f8a80f09b4134864d2741501698c8440912322444505403974605fca00c7f710794ffe05b80daa7fb46241429028a7f71f049c953f9841e0b4401653f781464fd605492eca79b055c9e6416182be058401653f382ce07129e6c39b27991ff63ef87fc9197232c35353f182c64c6a9f7c15f0222064a9d6c0b5275a22929f6c78b0f261dc29f5c7c10e761dc29f4c6670ee14f9e12e90eea7cb1c243d353e38cea11429f0c73f07021b5636a87a6a7bf19d414c53dd907a4f6e453859aa7b3017404053d78c9609c29eac74307054f4e24485530f2614229e8c3a70f622e8a9e7c157279b1cbc1b653cb8f8616829e4c64304d54f1e2f89286a78b1f0c9c953c38f622e8c3ad93c1919220da9dfd365085a03340648551092200b29dec16527194da69b486a6a77707643dc866f24bf02dc92f535b8b364d6c0a853b98f824daa9dbc2a305521a0413753b58e724e3a9d9c3d1264205429d8d2810661114e05e8452a75f1d142ab53ad8fbe036a9d5c205155d4ea63e1936aa74f0acc05a93a597464e0406d53a38182038a9d0c16f0aa923ce3fc88f2a73f078406280e2a73b056c399836ca737016c10b539984f642c29cbc607042d4e560938150a727077c2d0539182ca15529c7c4890a9d152e396854aa71b10b42aa538b885a4a729c4c42d270f05bc3a28554a70b07349c1c7bb17454e063f0883ca6ff1614244927ea6fb030c947537b901e20ea9bcc7bd17454dde33486f10ed54dd6974817ea6e7030c98944278f7a2e8c96d8426a6e317a4317536f82ae05fa9b6c7390aa9234e41f88d2a6d707842d05369a63a166a990c7f110794c7645388d0a62719f494753018d0e4a3a979c67505351f8e2f586050c5d037606e87e30d514bbe3e78848a5a7232445052c9846240c295fc3ef10961ffa95ec12702994ae6457889ea547015c02c81c4a53f179c3155291834e22ca92fc0db0d4e1f8e3f188d2a4bb19ec2314f778cfa0a9259fc0ff0db60b7a47ec011003a047247dc5e1259123e602192be91ef0f1c97748f580364af2478c5d525210a9e0f682a690ff1c1443f48ef878e4c82475c3c9262523a61a2929e91c70ae459f45498af6152246ec0351eed1cde39b92d291b30f0c98e48cf877a4c021f9c3d907e522e61ec92f2915306bc951489d87b622e22ccc03d25710f561de83d485330f0c14c442b87ba10aa213c5790b3110161ed840488170f6c205431d87820c72100c1e7040107f60f381fc83ff079c0ff41fb83ce07ea101c1e704050a6e1e1829a852f0f0c14b436987ba109a18cc3c106310b3e1df836883d707ac1674893877a49721e8c3bd07a10f3e1de83ce879b0ef41e643ef87b20fba420c03924bd0fae1ec83ea890b0f7c242440787b6101a204c3db081112061ef848089070f7c241454b8af6152a228c57f08a11fee42087fa907f210441f48179082205a3f1c8410fc5069e45481a68fef22a43fb486591522192419c8a911251f8645487e08fe322a43f8400f9066003a40cc83310311f7641987dc90e3227443848cd919e2332407c8cf101d208647188209103238c44048c991e223ba448c8f1112120b6478882c903f23c440f480d91e22032457c8f7115d1f4647b87d090fb23dc43e486391ee218a415c8f71055208e47b8822916b232446c489b9192226a446c8c91119057646e815c9133237444c486d91ba21b242fc8dd10bd2226475888890d723ac435480191d220023e2c8e90f8921d647488748f0f23f43c348b391f61e1a458c8f90f0d22be47a87868b6322cc2d848ad916216c2401c8af0b61200645685b08fff22d42d841a79002069a3fec7ff034d1fee40181a68fe71ff40d347d18ff6069a0aec7f302b9003e3e8800e8f9b1f3400747c98f92003a3e2c7c5001d0dae1df836a86db0efc1b644f98afa13e227bc57d09ed13ee2be84fa88a715fc229442587ba1092214c3dd0851108e1ee8422890f0f7c24345978af2165a2c9c5790b2516562bc8594a4c312fc930534b83b64d2a9a1c3c526850fee1f083fa823f160c08f532983da4ca2998c1ef26614c8e1e29322a65b0f9c99652f18c224bc297fc1d925fd4b663de92d8a5ef1b6c97b52b187b24ac29b3c1df0b454abe0f892aea5ab0efc96a52b787b64ada96ec58325b94a861e492a0a51717ac94542a587920a92232c58708c909a60f7826884db07bc136426b83de09aa2a7c5830a9d10de1f28436957707c455d445f8b0e117a22ec58708b9118e2c38462865b0f1c1964331878e0cc2199c3c70665125e1f38496870b0f141c2437f878a0dfa1bec3c506f908660f68218843707b410d426f83de09ba16cc1f105b10b760f882dc893f0f9c24f449987ce1262109c1ed042510661f184188a1b)) (q (ReplayFast.packedGroup 6 0x14430e807508d610226edcddb2a4632a46938d6b04f6543ea978d889bb71944693952b1ad536b60288dda9b2f17e466bc6950c3933462fc8cb6995332f46544cc180ea1f6c30e4cbd87d236b46934cb78d421872654cd271ad60f1c1e48ca900b6335c10d85bd2a5232dc1729530996f349c6d385d92a6e35ac6568de0995354e4a9d8d6b2a16349c6d385d92a1e0fbc421884f1b2e32dc654827b19a210f465e8cc1012618ec22283689b2f35aca858d271b4e1764a9b950f047a549c6cb8cad04f65492a9ccd271ad600eca9c8d27007636b66b5843f087654ac6d64ddb888a10226d3d5371ad6376c69382731b4d4de615693789b4f542c6d35545855e0afc5c055418bf2187294ad29506d154de6b583c70792085412495412a6a34aa6d6cdad1b7a10fc6f04dad9ad6542c1399537087e36b2aa1c5e909ae4a1aaa0c3c71ad60f2410a82492a6a54c46db553f832250baa9ec6b50c5154ee6b58d332a7336f4a9bc2732a16364aa9ac3c7155d54ce01a83f125ea01d2a98c2732a16362a3ffc8570ffd54761228035109a21143ee87cb00ee0d1498a550b878a0f1c1e4826b2a1609a2a6bc8270fe53b96093949b1cd74aa40a64d27878e2abc6934e2180a201da6f8c5c50de932b61e2952f195a34cc6f8953105d639aca6f8e2e9a4f0d746954cad995a54bc6938e2129e234aa743c6cf1c5303d426a8aa69c430f1417482e31abe537c6974cad878a54cca9a82eb05ca32b471483b51c4138a63b48e21a9e2383266bc24729ad32b6656803b2a1e3a1c7728e290bf253641238cd700a254741f74cad843a535c10e83c7195a0d647104cad846e08f46565535aa5e381c1e294ff1b1209e4a6f8decaa6754bc1798db304e653fc6c455319a660bcc6f8552f878a0f1c1e4952d85b60b642df801d043554ae3cc83c50f460f1c1e495290b7a193c10d801b04d154a61e283c9050209ec1358d86aa4f00cc2fc8051078e213442287dd0f9601d430e82e505860d746db5525878a0bc41758d1129fa391aa91c3c50792548632680a104e1547e34b861caa3b0f1c42688450fba1f2c03b861f06a20d7471453db8c760da2414d3db1051546e2918c78aa331214a8bc7cf10a9545628c8c8aaa2715fc05e81a6943f287c1a08a20aa231c54564550f878e0f24a86c61100ce086aa85c5bd0036086aa84c5f90809541e27e950580ba1062a81c0930c7610a2170c3c5078e03fc36d82e0a517011c9455501878a0f24a7954ff878a0f249e454fd83220ecaa7dc6d105b55036023940ca9f317ac94354f78d9e53d62f486f8a9e7026413454f1878e0d72a77c5f929db014420554eb8bf24c52992c4fd264953a636480ed0909539e07a811aa9cb17c426b83faa81b17c4a064d6b878e0d745578d6aa9c71374a70c047250d537e3b483b4a9bb17ac1fd54db8d9e4cb2a6cc3c706b1535e1e383c900b6084a27cc51b09f153561d088cea9a70efc39788aea9a30e541d08bb2a99f208c41a54cd8f76075c16393a4a997532ca668c0b08d629a2a66c46d08ce298aa65ca6b181a11a461854c983de07b415246d58db21b52a63c6ef0de24c42a62c78b0a15530e0f087c30b454f8e05e93e2a983013c01a807725ea0fb2a5fc16f0e8a154a969c7af25a552f605f80c1005952ee3e085a0a7034e041ea54b98e1e0cca9ffc1d908d24ffa9e7c3af04ba4f3aa5bc56902fd13e6093870509f152d68338f45046a457a47dc80111f552ce11c9030a96317941f854afa95e52c48288235229552c6121823d203d52be7948f3b046e3bea643c5230a32321aa56c50b099a143296bc09903de4b5aa41d483186d52ae2338b14a953143c29185170a0a2b029bac1cf02b215749ba859681fb0d1407e431d868a0494383831ca94f2b14a52d10718415256a4a8ac8a94704e4286535b83aa4d6a547c55b151d52860ea8150a93f527461285231581527628b85191591526e382871e81fb0494a4840f981fa03e40e2549980820212a4bc51f1835525628e8abea927004c00d8084a9231ed40ea852326b5523e124862ea91b189c359548b83a60e843d8834907a152261e281630389521e0b18382a90b29b461b846b181d1d0e0b284310aa91cfe3c4873f0e8649f42e744f7836a0ff422b84f708f21542a07c26d0cfe503aa41c467181d203e056880ea9031a1c0678462901f203c9fd947d94da51f461b547f87164e7612e939ca8fb11b4619547b86da51dc5d1537984ba0e2c399815b26f251e61b69477905a20daa3ac09928e55086a1083eea8e7190c13652eba5d60a62a38c09904d94fc61d893f0901f02b4407546f83b64de2407d3fb28dd1de612e838b0512202c407881110760a643bc8ba2a8df1efc33392a528db30cca35ca6d08d2303aa34c1632645519e36886f8a607075c98187bb102220d41ea48cb82b215849834633915e232a318c6310b6618ca107c0cb041e0aa23fec7fd01b5519601e80b0a8c7122428454618bda1bd2a2fc04f0401511e3439446a8bb192c137475b8e5a1d6aa2dc03f01015166098832aa8af0a8c1319280a8ab4a8c040545385a24d320afc15f02220ed40c9545181e60b62a27c1390a154b4e2cb92d30eb1513624f84e6a8974d34154544987ce0f942a85447819e0aa2a22c1f3203d510e368930a88674a7498c930082db10cc0b68554a883) (ReplayFast.packedGroup 6 0x161c1a886e71dae14ec29f8e9d2a9a36acaa8857502e2072408c84df0a1e014c2428c8301ca1dac3308ad70229014e0f481270e0a11fc0a687eb10fa1f4427d808d00a61f12aa8c1750b0216142919550aac73ba4a8d86bd2a2a17841f88849116a1bb476b853b0e9e556674e843d1dc5546e77485850b063aec1f392f71c060bcc6ac55159dd216142c195591d760f9c97b8e032a2a546c17a8d0e8fe722043f9551b899e54e2a8ac1750b0216142c18ecb2a36545463e551b8b0216142c1851b2a35556677485e107e2210c43a86bd0902558c9959558aac711e41f4925f09bd4c9e31b88790f9e217c424842900060fca97dc05d25f502ee26484b10176343a24cc499264e00542db9286aac31344a9d555f8b0a161ca98555d88ce31a2aadd4e11a1d55662c0858318ce3b2c28b8c6aaaab134ca9c55538e8e1bd2593c5810b062c9c636855d18e555362c185871bbf0284326843695d71b4416f4ae5a90630ca56ac01b01612a1e9958eca817754e475d40b9817202ec3e24a8591c21c8a0baca8502ea2b2a542ca850756390a542ced70b02160c0ba8a89150a35645438dde95a74f043ab4a8784e636ac0c8836f1a1e0bc47014a859bbe2a1477187e71b5609cc6ac4a85850235623f3c6430a63026413744f586de0ed2200c3091ab105d66ac8aeb1a1e2b943a38ed72a9a00dc0ba8171076210041788e030da2553c16f8ebb01ca12bc08787e7113214c427a85748a633b5c5758d0f08020bc4701954f1d7612bc3688ae502ea0ec416f80e50ed23b8c2ef803703ca55342c185872ab22b4c5718e810a7611f42988e9c89eb16042c2955288032bac2008d0e82eb2bac687817508030c24774417595d6343c01b81e515ca2b5419a8ed72a9a32742c085770b06161c36f87691dc60bc42ef8e032a9e3aec1ef80e9095e2a1caac8e8109da13d476584d71cca0fc4421884d0fd2043c0ba8173150a2b845678ae308021ed439287c511ca02e40d34a8595d6343c1788e032a9e3aec76b8a852aa92a1e2c08583150d556676b8aeb1a1e0bc4701954f1d76160c5688e9d0a762b0aaa7c5850b0654da542ced7150a2bac68782f11c062b943b48ee30bbe00dc0f2954d0b0a160c1f292f71d7603a423d847d0a62388e7408ad18b0a160c2c38413082a16f400d84368a630f7c2c085850b06161c276840107fe3b2c29884d71cca0fc442188010f8a18d40458436950b16042c38a850aba2b42575cae51dae55342c185871c4604642508d592a9e1da495384d509ba3b8c7658ebb1cca177c276803b07e23a044218aeb10ea555e011801d01e64bec70185bd1a3a10dcaaac53b1d39553e7118d591dd2010c08a80f305e6380a98ec36f076538a6199835c9c470644572ced72a9a1e5c3c785810b0a160c721876f0ee22b94021843d1ab23a741758e030da203cc714811b1d76136c29d8ecb15c2145c5714aeb8b0e161408a801108292b967218d0f0606356256bc013086d2b56aa78ee9263a388a544ca8915aa2b842b48ae495ab15742b18aea950f2b5456b855d150d554e28b95518a6a3b2aaa7ce232a9e356417b82fd1c860644687554faa9a356471181bf0b0a1e742c382fd05ca343c70192a7023249dc76584d506624d3c75d84ed1d014f7e05e93dea63b0bfc6ac4c618b0a160c2ad856518c131962c2858318ca156463f5309a612043a97fc88910894bae05e867525d51aa63dc846d25fe4c743544c7b8b0216142c1858718f231ec2338c46aa9b161456054a58b02161429194a4aa970c441af4e05909a1f74702554980b60212702ce051c41551e07a849eaa7316142c19538aa771b3c993553981ea1262a9bc3e725ed497e2c085850a69381642287cb109a1f7442187c70bf2548c70280510c3a01d433782c303a2497aa98c05d08294d9e3e093669643156c59054ab83da0942547d4ab16152a265448a8f151554be26883faa58f1efc963552ba83e1872a94c71b045e187aa8fc2432a3d549e02a81feaa4b20b41b555178f2a153aa87c36f063e0b62a6fc4850016102aa58c7150a49500e39c854ea4ff1c5430d4e0784da16f410b4e058bf201442044dad8bf236b26f6c4872a2e22726edc31f043136be2fd945e9b4f17e430f4d89863e0b726b5c7112945357e97783f09aa300eca584d4587a233de656871e99cb33dc693827119c934f63e888349a2b1b3c37c4cf1839a500a672d50119e23394a8082f11b1133c668a8d3d19e20c247034d159a7a0bcc1788d149a7b0f1469e827b076a1da46884d3d84f60bc41e294df1c09347607686c9090d33de69382711a3a37b41788cf69a6717b437d4d1d9a4e09c468e4d2faa02364a68ec30305d633c265ec7b70e3e0f54656c83f11cd2f2698a88bd10960faa5cac8b5118d1f963db83d48fa7171437947998fa62132138ccad04e10b863e287e484e30b841e283c707920b64a2882db0046171436882711a3a32f41da8d451a6633742598799078a1e943c883c9076649fc6a884e70ed610f469e853b179209745ca4cbd9abe33741838d2e995b32f465683091ad6379c13995011b5d32b61e283c7195a0b6a675d2ef090932b667585c5195a09cc6724d6b878a0f1ca7d4cbd878a0f1ca284cad878a0f241354ca99ad6542c654950f1bb6349c1398de1197a349c6d385d92a6e32b46b555238bf2))) (q (q (ReplayFast.packedGroup 6 0x3adc22485d92ad63b1c25283f1108a1f2c6ec8cb71d5507f602985d919de538c21e81fd1986394c01d84ab07e221143e5843d18f6371c65b8e8c83fb014c2ec955b1cb200ec1f78843251207f470d82e505ee37f4a218e3a83fb010c2f680530f421e5c3c781b903fa1da40c883b9022a03cc1c28643192507f6aad8797037238ec1758dfd02ea49dc1c18311063e190c04c8d7904da17ec112828f03f932be11b823d195d330e29d94e300a617642c085850b06161cab8956d1852307c6048e7b269e1054aaf8049198639747548cc708d208f4a994cc38b16146472a8d7719860894a604e7b8a763564276858b1ce935667548d591cf555d60218797037203cc0ba802d013255ce9658382aadb12acab65571a9c633bc2c085830b0e136c60a8c29181212ac2b28e55185e119c3338c2aa9c733bc2f694e2aadf1f7442c556d8946397262bcc3d0aca315aab5c4db265555a62768c7caab71354a9c4d0580b65262677c05319c633842ec955b1a2610fc67e803b07de21143e58cef1a09559e18f82da99df33bc65bc5d9046e32daab2c03b07dd558e2c18587013610daaadcce1050233baaacc5871d7e3a9c7488e790d2a555e2228c0caaa306441dd55478692546e0a69515a6420f42a6fcc8f1665324e35b866a90fb324c43e8c5c8ff31fe43c34ee9a83e4c52771cd99269e359276bc74f0dd93b2e2c285870bf617e47324c8f991e15746494ebb8cce0eea756c0f302293a762228ad69d1717ec027823103fd3a062c2858700a2013c732ce85269e3602711c64304dd38862fd85f91b57346c9a78d3a99ff076c3de83d525b64d2a671c5850b0e17ec2fc8ce3269e33fa6bfcb170aba30ca6acc5830b0e111460444998b0a160c26584989a3b347438b87151c3d3476769871b1c59343e2c08585186652746124c9d89b24caa63dc5850b0e17ec2fc8d75269e39ca433c86708a116be2d785a729bd163e2c285870bf617e42c6cd71269e393a278c5430a824a42227c5810b0a15dc2c18587181e30cc6168c25089e11342c7858d0a86150427884ef2521314e1218dd495a316142c38d7b269e39ea3a6c23d1c411a6601f82472a911a362c285871b0a4d3c74545fd8b0a160caa344498b0a161c2fd85f91afa4d3c73f44038c8619aa200c581182d0ffe29d8d1c82eb1b440b9c0f305bd02ee985838281230c7c93b40539d5a31ec73280530176100476584db1a1e00e476b84a107da210c43a884f099a3aec074809102e63a7429d8445090e16bc211417398f6399402980bb08023b2c26d8d0f00723b5c25083ed01222114435884310ea21340ba8d59024e133475d80e907b232742bb954d1b5607a422481730b52100c1ff8487001e14fc04687fb03aa07442384173889231ec7328583087a55346d581e90f421e3c35780bb00a6100476584cd1d76356426d8d0f00723b5c25083ed1092226c4218175024e03a41ec8c9d0b0215dc2c38e230bfa15bc62881c902e602e43fd45fd8b06161c279cc2b08ce3022224cc7b1cca160c21e8ee30bba55346d5863903d21e843c786af0176014c2008ecb099a3aec6ac84db1a1e00e476b84a107da0244279884510d6212444d884310ea03a41ec8c9d0aee161c2fe8e2310021b1434c859108921e1c3468c528d3316042bb85830ada32243a6868d0f0d17f627985a90bfa0ffc243853d0f0e164434c846e812302ec02984011d963b5c2668ebb1d02024429d8ad11d3902462c385851d024d3c6bf81e71092226c4218875109e05d46ac812718f6399402980bb08023b2c26d8d0f00723b5c2668ebb01d20f642508c9d0aee121c2d786c50d8213ec442888315a23a7421184290172111c04888b30ff616440e4856e9c47356405d805308023b2c76b84cd1d7631ec73283d90a7611f474e954d087a36ac77186390bba20026accc7b1cca014c05d84011d96136c6878039099a3aec07484a10f421e3c6ac8e9d087a3b8c75686af07e6210c3e38875090a16a471184051c8716042c28e039842119c6114d5998f6399402980bb08023b2c26d8d0f00723b5c2668ebb01d2128429d84830f9e21241f644019dae02ec25080530b06161c200884310ea3ba47018d5909aa010c75d84ed1d02555c08a4d598a1e31ec05d85850b063562701c1751dd2146420088491136143c63d80bb094216142c181710ade15d47218d599a1e13841f392f71c060bc46ac4e438176014c26a81911d76390c29d87552ab1100663d8e650176128420083ec9dd316142c08ead199f162c6104c7b8176014c0ba87a10f1e134426b84dd1dae3aec7658d0f028a333caaf8e8109da10ec21f8e9d0d5e3ab429d8c7a8177014c05d8e650be2556c02980bb1cca17c40ba932b1d9605141fd8cce8177014ca9d8ebb017612ac76b4449889216443c34ad780aa17fc204447f8d92121205dc1750b0216142978c13182e146476540539dd21e5c3c7858300a6399405d8ecb1dae11fc2658ebb087610fc74e8ee30ed62a1e29d874f185d21f62338c3888ff2a1c05dc0531cca3ba43cb878f0b02161423f843f017511fe0ba8581220d02ee76b8ead1dc61dac2c5874f1905014e7748053094202ea029c053080300ec6ac40539dd21004ab18d0f1dd2546c35e84792a2a17841f888491136210c43a83e907b205d464e87970f1e16042c285770b06) (ReplayFast.packedGroup 6 0x1634368813d1ade390471d805b048e0c7c6ed84ed05ba16f401184371b7638dc11b853b16d504f636884d1027604f46bc8247042504f6276813d042635f42c08585199e35da109c7a10386016c109413d8f42070c12382a9192e35f42c085850aee160c2c38ac11716301c60f8c21027a050405e86750a7614fc2c588668b1b38046fe84ed0b1a10ec6fc458d8b0a160c2c6458f89da163629d8c1e89530bc417e83030f42070c70f8d7b1c7e37fc123805b0da2084e18f821305b60dbc947447daa76352220fc4a12656128420f953b08923b7c2608ec68893131c25d8ed2883f107c25d84af1d65107e75b84a91d8d04ee09d813f8b0a161c6d5413b827e1a3423e86150502107c179830905fe04ec0fe8cc2883f16142c38e64827f11f42d68d9107be04fc65d8033047a17640468615083e33bc2c780bb089213742c688dd109a21143ee87cb0c3a547c1618e8100e911f62c285871b864d3c6b344498c2a1e843c7841f027e32ec11e858f01761ac42c2858708924d3c74286971831112630a87a10f1e1ac41298d810d2e2d9a20fd25f027e32ec11e82fd198616b46c883df0bb2079404685810b0a160c2c3861515a20514178813b06061b44224934f04a62a6454a8a9b152e145c23e861f116e200431a841f0b5111262248d731b860c7c16d836f04e636622d6c5850b0618541f392f7027616b4346955b05e233ba2d6c5850b060f9c97b82f3027516ae1d8876e8b53558c6ba458d8b0a161c2c6458f8c2a33bc2c28587094254e46c8858f269e16a472784ab1cfd16a630a8cef094254e46c885870b0a163c9a785a900864f1a2d4c68d095a39fa2c7c61519de1284a9c8d910b1e1a3425395768b1f185467784a12a723644021858f1ae212ac6be458f89424f1a224c5850b0e510a09fd55f1cea557c09f8e351b8609fc69d413faabe370c350878f0c2a1e8435b8d73089204fc2de85831a7608dc2c78cef2ab6558c6c88e7f1ce614ec5b6820d048e49dc66182e50275163eaaf8d731a76016c09f85bf0f4a070c17882fd0276330c18f8247054f0b6c1b782a68893557c69d868d061235cc09f85bf0c2a33bc17982ff0276330c18f8aba827f4bec69d813f027655c466192fb1ae6023430a85d90476112417f82f719de1a3471a80f30b1e064472792630076136c568871b2841163e2f884dd28cd04fe97d813f19860b9469d413fa5f634ec1788d730c2a1a64677408d8c2a17cc2fd85f9011a32ec97d8d730b1e33bc2d4813b027e1a6466145a98c2a17cc2fd85f9011a32ec97d858f12c633bcab88cc31bee0bdc3468e350da205d4985836f1d9609ec6cc458f8bf617e40468cbb0be635cc4b1844985e20bf409d956d198502362f985fb0bf2538c2fd85f9011a04ec09f8cc30b0a161c30a934f12c60bc447d8ecb0502370a09fc2e512c5023604685f90bf604fc66181491b8d04fe04685f90bf604fc0a284492a221a32224c13f0da211241818962889317ec2fc85f31aca1e840e18d731c6a0c7c16e82db003a0dbc947821a827f185447d89631d9617e42f982811ad902362fc85fb0be61854046868d027e33bc4b1804305e60c1409d80f3022a06446b28e34827f17e42fd808d2ae61a3209dc5850b0e3882046c5f90bf62b4464e858f006a32642fb85a50b5216ac2d685850aee161cab58ce32af2128426683f10892364442180e910ea1214243853b0a7e31ecaa68617027e04ec27d88850ff6012c3e2808d1dc5185e2fd85f915a255e42668d91089216a4250956b19c603a464e858f006a16941f8884310ea121c29f8485109a1f743f48c990bee16042bb810f0aba1fcc30b8ae8aaf317e42fd9577a6562b423f9c07900ee072c026804b0fe613ea6fbc2ff12c5327630a8c9d0be635942fc85fb2ae61a3426b85f10df21b446fb82f112c555ce1848962993b32746774c998b0a161c64c934f192d55c6aaf8d732adb091c02d8ddaa9c735946b954439c6a4d3c6b74e7b908e39e6462865a9c4337dc9a78d689b8f1c6c5644d918b0a161c6bc934f1cf132ee2c2858719764d3c6534d6d9b8635962c285870825330e2c285871c264d3c6b648fb83fa02ec02985fb0bf2258c34688fb05e635a247dc0530bf216142c3934f05e637da0fec05311f617ec05d81fd19de03cc0218cc325961e5c0dc838328a20c7c6b282791add330e02985fb0bf21a343218cc3013209bc1b783051add23ee0fe8cef01e602ec3d081c311f6010c6c881150322371c15494749b8f392c13c8db09b23010c079879703720c7c661957328a123ee93888fa9a3f091c9944cc3998651d2649d2890fa923ee0fe8c9319de03cc02994751a3e03ccaa787970372010c21e811503220e0c16f86bb087e09e471d83df0bb207946b78e371c62089431d803b11f5347e021811503220c146c841fd99de1e840e181fd28ea0aa4661c099008603cc0f8831f1576172c016820706b1258e2c285871c4107f602180f32596347c69882751a4902ee67780532ab607f46a4843d087e350469b8d550bae12ac1f5884310ea0ffc69481750da2258c6618797037251d405d4cc3a4ee0c7c649c7a103860aa24b1ccef24ee1b440ba81f10086014c3d08797037e06e43ce8d2d06624c2c69883830c8602641368d2527f250a412083cb12c507f6677805303fa10fc730803b2ab6)) (q (ReplayFast.packedGroup 6 0x258615682ab12c1333e1da83bb02c60e12662c5d71171330ea57823304823c0a47ac09900ae016c47a8cbba76e09a265ac559283932c6388944e995f17a49a04ca78c02180c3d34c9d8e0e0c6a64dc099012a4a3a64cc489192d299e6148a6708d2302264bc1650aa531ee0ef859e98a710dc2204c4180ca10525c5c4950aa52dae322843695a318f42f385ce956709340434a9b8c12105a54bc06103892a561058330848b08fc12294b294ef29dc7cf82eb1ec929de18182ed2079272e0ee80c10389271e4e382f1061246da4e3cfd905e63e724b1c96323760c247d0496385e60bc47f649338daa0b7a498c587018a071247dc1d302992376a518139099a142a458c55d0b2d224649889330b9d21e60e681d703a62872153c517054d15ce29d83ff0ae61fce44c88788e9b1d34086810715651d36540810b16051a66166830c8c3719fc2e745af885a16b6a1d85a1035206b42aa85958f2a2022294c1cf0f7a504a288c78d0f2a1daa254c583287911fe288854911221652205c341067e2ba2153c7b5293504f6455883f25b103b6752954d1b61039e2c0858318522c442b48c2e81770c2417a8d28817302e4ab0813b017610ec3d0878f0b0a161c30a843f0d5e039c7558eb71d323b6c34a844509da312a073c0e70f421e3c30a86af07fa16142c3955909da14ec6038e431d19039e2c2858301ce13b460f40e78f421e3c30a86af0b02160c75f8ea70d2a162c64440bba4be02e4763843b1d2a5584759853b02760ff421d8d591d2902e692f813b07b6023430a813d0bae02e467780bb2ab6102c0738d4f1da23acc6ff81e500761b2495f86350c6e558c74a40e78816185405c8cef2ab6497c05d813d0c2a33bc254813b054e0f6c073869908fe34a46a4852909da1b2407684a519d511fe2eb803b07de210c42688750fba11fc3a68cc5196214ae27694e88953175c09d82a707b616042c294a501ce1a6425488bd109614a401d83f10a3e14546104529994a352425288dc8953175c04694eb0c3616bc34b8caf1a4911fe25284b71d6d107e0c894308817185405c8cef2ab6497c09d80bb027a0a9c93b831f01cf175c0738d4f1da2387c01d823b1d52102c97e40e78f421e3c2c085850b0e185435780e70e363094619948309da3a9a073c7a10f1e185435785851c36389470c84ed0d2a308a05cc13d01721fcc073954f083e175c01c83f1108a1f2c424888d02760ff4294954f0b021e742d640e7827a107c2eb803907e221143e580e7011a0bc46fd8cb71b69039e09d87f301720a9c254805b027a107c2eb803907e221144358849111a210c43a85811a8634a407382e708fe34b43f482471aaa00542c580830a562d5c069861908ed1fce92f8885054e12a492f8d4f05fa084c70f45ada9522b12294d4eb0a5216b223fc2f11a9213b423f47e98b0a160c34fc6cf093d02e615384a900b604f420f925f0276175c01c83f1108a1f2c2c2858301721b3c24f80150d3e5294042821d29d51cc602d80808d3f175c01c83f1108a1f2c3f98dd50d423aa205cc13d083e497c09d85d700720fc442287cb108621d43e386df011a15dc3f48c9b1d6603a43f980b9080a120c242866f0e621b046a78dd50d3e08dc458861f05fa219e470871e8fe7023430e8d4f046e375205cc12724be1fa475980e9193604f420f813b0bae00e41f8884302060f6c2c085770b06161c76384e1182e271c60a8c0503aa14ec29f866f0172119c43347e9883e497c08184e10b02161447d44a9827a107c92f85d700720fc442287cb109a1f7442181030b02161425487f30fd2138447dcc130a32305a3f9c5850b060f9c97b87f3110b37fc1788d4e8fe7160c2c283e725ee051465882f119491fa63e380390bae497c09d8cc70fd2548c75447e9a4be314a346c6d11b1112a692f813d083e175c01c83f1109a1fa42c08583157e2b0c56284a90b022b142c28ac1293a3b1a254c1030b0a160c2ae84e1021e1b3c072849e827b497c2c085851cba1a3409e84a9196904f6346813d1a6d1a3692f8e5d02761854677955b1cb213b473085810b0a30842c58e548c2f1b4437a45af9aba08f466a45ad9a9208dc6e845a9900218d4ab1458f8f6a4dd22c6cd5502ee34c2227cc4118de11a453b440b908a1f2c6cb42a7854e497c6bd42a7827616042c28615054e35c4205844f194e12a60a28ac5293a2b02205c5850b0e33bcaaa843b1af235d42768c07088a35da153c13b0a1e023430a85d7095216346778d1b03ca102c6bc953909aa0a9c687440b87b6161427684a5139627341f888430f8e21d42d7840b1002012435e86c91b0a55d46b4458d9afa12a409d85d7083e0fc442187c7011a16042c285830b1a307c610840b0aba01240288b0f194e02bc05680808b1b04ec2c2858309da35e41f392f71ad20bc468d44a98076346a227c44f087635d2227c13b192e35f422784a91b09113e38a844e895310ec6ba85850b0617c46be952f0b1e35e2153cd850e2a35ea09ec7a503860c2418182fd05e204f46c28e4b1c5a382c02d8247063e376c2df82a6827b0bc417e813d29ca35c47088df50427091c18f835e827b0bc417e8303095204f46b88e311c2237d412386d1042504f609d82f105fa161409e8deb2a9e386c2768ac1294a309209ec5f100824a1c09d82f1060616142c1858709a2) (q (ReplayFast.packedGroup 6 0x40dc17a8f589bb709041138ffe94831edc9d94a39948228e451fc467147d291e92e9443049e09642f585b5278e4f749ab821d0ba216cc3438207053e105c9e890711ce6528a521ca4705820b0c1588a42973b2e7416082b11bb52e768fb82ad06962e728fbcab906a230026edcddb06a22a7a8f1d1f723ca1a5c8f14f3ba5ea3cec1158f08a5eb090c11490d69deb08fc1138ef4a4bb4bd492e949ca94b4e8429853b383a64ecaa4eca3525ea527482f80df01c2510c03e824700d64d5c19a85b90f461e843c687cd1c6a071404c8121250652942d194a9958e308ca4b8519186152963c685a10a69525e1c38bd9158e074c0a887ef1072233c4498c39277230c2838d49720e1528e805827720fd4afe04b92bea93b4bd4a2a8a3488b311642205455a56600f495f92b30f461e8401e859928a93b9602c850c9ceb2a4c0838af091c739d44718ee4a5eb4bd49ab549784ee40229abd357292b0b041588b78a5eb28d499e92f50c6209242da879b1d8d515e61b8ac71862148c61c8bd918622c542b48ebe97032e0415882bd1669510ea1e9442a8a70af45a152f5a67a28d497a905f066a0e1ca2b93571d96094c3cd86870186081ca2980e3153630c40d5850b158e14646115457a0be0cd41c3850f28a73b2c3ca878d015a2c546188bd91d7e15a42b38c3926ee306297ad05f25ea417c5ac4b8197022d2c1568b3aa89f019c10b4f039dea08ac781544396b24bd615c8bd880f34bd403c543d857a0b045a154219e0208a47fd541d958e504e61b852318614f7606b93dd053e4f42809d0a304ee404a772c2c3146d031e0638ee4a7f317ec74588050c394f7606b947127a33c1413b8ef6a78f4e9c14f94709fdb1edc0e98fec97cf2f9c2348bfaa74f425c13b900ea67b4e9c99e53bb87a232b439153ad809e39729d3c2c30582294a7cec6e729351f360da8f9d054505760ae87cca74b0194280841886e30dc416f53a1a74206eca2b53a18f461e843cd81c528a60cca9cacd6d29294d5e5ec82ad171d4d163de9374948f551452e82ad148d4cf653582bf17b12e0615c82ab170139d673a88e314813fae3f7882711c23faa5b6c03116d93fae64e814d05ea1c7a7eacfd50d421a6c7f54fd59fae1a5c7ea53258f561b9c38f530399620d7a97dc0d721314bde3da81d50a46166a56ac01115a904c609882dea58f0dbc2984d738f3235ca95fc189016138860218e20a4bb093431850ab900e215c95b505fa1561a6c82f50aba1561a8484b51bb8a364e5275bc1db1d6d4446102835ca15f14b4209505f8d2e42527f6c31d299e0f42765c1e10b6a16cc97c8eca9f4307842d14f9d86ea027c9db4ee581320a8a771d35d0b353b5e0a6819d02f13b2e07180c50d113b1e0618e3501c614c41b781ab1c513afe9a592db11253ade3de93dd11251f6e3ed80749ce7014472e4e658e664ae2710c19125252dc601180b094c302b41dd4a358f2a1e3451a8a6116e20a0c83290430bd21db48348e651c623882732c2830d3641725b8cb710bd20a0c8324b7185062dc2601c7070e452a163838a8496e31e543c6876d0b6a174483290690bd6415c13b9007013209b414f8ff716e208741268efd009e300c5ec82bf1cbb00d472e4c038582195c5ee4b719ce639945b882b918053a0602e931e9ceb0afc15d8b4a9ce70b0432b82bd169939963a790629cbb01d497a88b89c9f4cf42cd4e4381ca04526e8c1630701298651a8a610bd242aa530d0670f2a1e343b68a6105823742530d0671ba2419c1618a609c6b030c1514a61875629841d488cd815a2c22351c8a5119a1a8a718c34b06922bb2712c84b1989388660186e7180137ee8348717208537de1d58bdc9bb70b041588b829b6b0a7c3444c93818631d60ee80e298bb00d45b6c04f1d16324c03a4a358b6e16d42e887950f1a36bc3508a35043a2db41418277200e0264136828f0d0e0a7c7fb800520ae17c41fa843b0eda41a4831905b0e9e31d462e84b9098e12b422290611eb6417c68d905896db087435086150b6a17442d987950f1a419c13a9019013209b41478687053e4004129800520e217c421d876d215e429c845875318ba111483f8af580ba105a002c5fb000928d66d78a3505061a842da85d104ee401c6da80991fee09b42fd822b051e2bd482b80058c3a22dc45e9289109600141f74af588762db251ac6a120ce09d480c8db5200208ac51a83a915e937461d5839d1805371ea9583ee9b8717ec30e4db58b6a16cc6da4b6d8f2a1e343b8906320ce1a5c13b9007013214c4136829f1fee08ac51a8b7115ea158c9d08b6c9b772d341d78aee9b6b0a7c10b801b04d936c614f826a9b5f425c141905c9b571e543c68770946b02b49a28b4b058628d26ccc5d72841365e28d8ee48ef30ab43bc473f8f2a1cfa6c8c1f127f1361616193ac9b03075c9d248f78b9623da2b9c4ab0ae511fe2ac847e9af7176c76b4cd78ba6335a6bcc46b277535de0e794b69aeb075c9d3487f8a2e21fa568c60115a122c60e788b09ae7175c9ab4d71878a4b1a632c5d31b2d31866308c649adf0f0ca894d6d8a46525a6b4c2c7260523a63da88e89acf1794ab24caf849632ba54ac1351529237638888dc9acb08c46d74d598be254ba68dc4cf2649343e0e693d091271ef44494ceb89aa536a671c0c524b9335613f82732221) (ReplayFast.packedGroup 6 0x40f29aec51f03aa04249ae933aa74f122c29b477783de07b471a4725a506142a390c7250eee1c82661ccc3047e52ba522d3a7055a29129d3cb79055e294a891d123274d55663728758948b291415f8b78970b228c45088e111921c7c3be9316969b02741364b3d967a0ab41558b4c967b2e1415c8b3caa8b30ec3748c1ca6b751c4809512385024d6a809d123202554ae39681590eb223cc0be53b3824e4eca9add12104e6425a59ccb39055654aa59ccb7f05722ce2098c13126b604c433e9526aa5f0e941ab88ce9aef238446486e71aed54ae1568b48aa4f549c15c82ab16f1549e59a82ad1685448e139828122453c4611b821f1e21548e265850ca6bf4e6c9af4fff848608a411a8ffeaa2b1bc4288418182120602a89ce6b0e3d4d6e313935aa9531f8441854538a464ede3da859aa6b71994359503fa6b60aec81f535b948a0aac51b50ad82720cca81fc2af16693dee06393b69ed3041c0858b2496db2db47714f2580d6094a765c20504a132467b282731ef5258e4b18f69192242b24e3c9c721323d8417a903a9c630144a77956f00e935de3ab877d0e3d324617a8309207d1fc609287b301fa528435087f111ca300a098c131288532160d48552826335dc5639453057e35dc3c6813128264dac5354829986e148460c4131a8a60afc6bb8a6b0f1a4daca89868728a635dc792806b02621e6c41494a91d963244a418c850f7a049c718935a9d9704c47928d7728a6544c41480c306ae3b2c8d454a98b662bd403e85bb0b72142c9418c3706ae46a412380c6905316cc3438af5018601ec035879b0a6a52a461b87a306ae2ea40928a41074620a458a5513a8a60ab46bb8b8ea8a735dc5ec53ab8ad20e9c75f4d77858235dca29482983ba20a26bbd33d1aee4cf416093ab29d62f5a9d5c2c117ae3c9409882c126ae4eac55885b30d0e2bd43dc82c100d61e6c9d2935b024a049c5e98b9f2953179c10294a904a14eae9ab85e7066a4eac12854b7824a4d6aa54d4b71c693d2e7a58243046e3bfaa4bc1b30665515e0928c9c8faf01d43e4c7d70f914fde0e7936f872e4dba84ac5550a9e05a45534f4ba12a08d47a54f259e4a510a9e8c7b5224d44a638284faa24f075418e4f6992c63da2792d3570262179c5cec253040a2ae61ae8258905316ec2dc93f6863b0c742918828826304c4551c7cd158d2a7e55182b105822a7a551cab9055a2a8a3e6c2c115611a8e01d83f0826316ec99e935701861a8c19a81310f9a09cc140827f22522e74765c2471c6a01f403585bb0b7216d43d187950f421e3407080990a621bf40b381c502424a0c07b8381292e52a428785a2973b1a1c069821d0ba22e7412981f9040e0a7c7928a9b224e00cc88e8ec780a21f6caa04b9d849216d42f483350f2a1e343cd8ecb015a515c763876c8d4716ec99e81310f9a09cc140912926ae1a8c128829f040a44245ec833f17511a8e351824b1c6a17a403d80c30b7616e42da87a30f2a1e8407080c70a624b5c37e8167038a03dc5ce83808d47093c14f8205293a4422098c6a302620b042dd9129267a5454a89935706ba38d4061825300fa16ec2dc85b501c2031c298928127a1544e16082b10b764cf489482472222544aa8ac24d1d962f5aa88c0ab25014f463d187a10f360ccc1bc81c48d4704c42dd933d22521a8c0ea87b9066a0b042d9879b29d64e942cd935711461a1c3f7911104a638d40358af5294204940938bd3296e2e7a351c5bb0f9a0a0430a81d5058219b4a7593a50d4504c62dd933d05820ac43e68273050244a4098878d274a143ca8a80e10b462f5a9d2c52317b504c616082b10b761f34139828104fe4cf48949511026209449e89356826316e42da87a30f4217a4a8a807b049604c49d280c31c6a2abc8e180e125ae2e72a8fc707068a1c8a9d2c5b517062dcc1a29471221104c603e85bb0f360cc40d981310b6a16cc34493a516fd54561279513053e08145579108aa273b2c5bf551184e60a0433681d529d61a8c30a825126ae0a7c89054eb8582119ca4a8687179d1a8e3dc86a30b35538e0e98107073e54540a753a583c201f42dd85b90b661e8c3d0878d0f3603142d193a50dfa4a0419994db81f607129d2c0c52749533e9548150a96f091c2dd85b91ad604e419980ff167e098c37e53a5812e026c49893a508bd52ce29b84890a6952960a892a90e3d528e09c8330a867007404053dd86220d72792cf25053e3c4a9e8c29f22421a8489353a18f2a1e34974c3b10ee13c6e019803b1e3549762ff952686e303ec1b851f7839a0e9c46751bd81f212723adc15928661d6a894c7cd03e650f45ac414b820e052a6bbc78d26d506060c0819503051fe62bc87f91aed054e24494be829f054c0cb814e9f4706740be4b9d973a0c241789129258e46f25cecfef1efa0bcc298836f1f452bb6974818290f7010c43d4a47882e032c1514a3599222bb428c8c8491eb17fc02a90ab03fd22a65ed82c1186d04c62dc85b70f3622a419893a102620cb23e6d443148e497451a803d27ba037c07093d10bd2092c47a8b9d0f9a47da9e8d44324ba417c9ab8251040a0a7c9e8949d97b251565d4833f158d4f7651a9455148d4f4682993c784ee401297ac1670df947de55785b90b6a5294a1348f58b7216d43d187a120a6415413b90050a6223d41b792d720e3))))) (q (q (q (ReplayFast.packedGroup 6 0x2fee3da87b717f5499e3db93baa24b030403444938f2a1e6c2499494a01f018c3e64e3583b6073c0ea8a809adb2abc8d44cd58a42146c6094ac1957e2b042898ac8992315742b38c1497ff49c41294bf799622dea5fac5e92aed2e862f59576973718242094aef8b662bba5ccc01f00360044105928100d12e5e3db81d31b2d2e1608389c096ff04dc09c87cc96fb1e6c2868e3507ce186a5bdd49f294d26f654a88f68e4b300c3924929a4ce26f41a8892895ff0e241cf83a115fd2dde0d59596960f2adc0e48b0696eb049ca8d44e58da2139259ec11509cd2ce63db87bb186d060e1cf95a92802060a582c5e72aed2bbe2da868895db177472e49c1839a0e7cad4940102f126e63ca879b0b961b74249802c8f9b1e8c3ca87a10f1a1f324bec097012a07124b9c045016125c60308416928f191c13648cd813e07123e6c60f043505f60be87cd15620ab455047f1a72a529a3a6c1a9282905f60be87cd26ad19e627084e90d9e1bd2247c3e707c2137a0bec17d091e151e1568bda89cb55b427242ab9ada30ca0bed4eb015a04c4a75817d275219e433b87cd0a8e53ac0be82ab0cf61e543c686672b36133426b84410ee202945b583b302de047a2a3c66726b50eb666a905d04ea403a155c677091e0ab4a7587cd0e9a04649d487f10a6e51c4648417d891e0ab4a75817d119a53ac1d68131091e0aac156817d015a151a33cc5230cf1151e3ca878d15de25144a3933f26d62c1c29181d5128e25141d58351170a156c2a38b04875b123c1568bdd091e0ab43c6897127260eac1d64971891e0ab43f886770f9a51c437391248fe3148c2908bec8b1f11145e7417da9d64ea40be43ad87761bdc3a681190dce3f020bec1310f9a123c15683a9039253ac3ca83ad0b1e2ffc4db89b916724cfc083817d0a8e2fda2c7d4eb02621f3424782ad07521e543da852306a2514c4e089bf167a4cfc083957d0aba2fe42a3d2dd02da163a1d6c1c9091e0ab409883ad17fe26dc4dc8bed0f5615ac372933f021254ac5fb83510fe2365c5d08bf5092a151a1d6c2ad0a4625c45f88351075925c629187b50392042499d856715d9123e24787cd287a2e3a2c7c1a9036a05a437e80e2891f1f345c894eb0f9a163c247866729d61acc30a93b90f9a2e340e486670f2a1e343da852312e20d5c1d183d1107223843b586df0e4125c6098897112e64cfcac98b7b0f6a0d449ae448f8f9a2e4424794eb0f9a163e0568af8891f53ac3e6858f275207245bf8b9b06ae0e8ca978839106a20844798b97105604c44be897f267e072408386e702fa0c3c5cc8273091e4f345bb48f386ae23ca2c7c7cd1726148c3da81c902620ebc2b48597114222ac3fa883f0b1e54bc5be897112e64cfcab9848f27ee2dd2ab9c1c90f6a148c2b48597115620fca9788a10fea0ebc0c08b7aa9d71f3452248f38a4223ca33cc6790cf61e6c2878521294e55bc4ea8c1713a6122c99f54958dde1b72732c5791cca22c20bec72d0ac605640be51258dee14dc892827321492e1637387b51709514e2919598a87b1f34a4a53a78c8e09aa9aec52303aa159c084933b26ba22840ce87f502f52db6441883c8f9b1e343e6936b16d91f369d387cd0cfa30c2735ce6b0e454e9e16087cd0f1a2db49b58bd68fe31eac3f84fef85023fba3f8c1c90a42042437295a4891f123ca5f47cd8fe219f456387f10f993fe62338abc8fe31fc433e8c370fe20b045ed4e35a74e14323f8c7f11c6a19f45d48ff917b138d6a1e87f116da148c098867d2aee3b2c19a87770cfa1a0434286870f362f644ee9311073a38d4ab9806b1846049c520543d8cfa510a3f8c131287a0b0433e95770fe20cd41a28ecb173d1fc6a7582c1057a2db4069828f28a61fc45cf5453826253aca1e82c10cfa55dc34086850d0e1e6cab8957300d652440938bd296db19f499e431d83aa514c45188e10a461ed4092831d16da03f2ad6c277200d3df614082731ef91fc60ea94531146238429187b90fe138d606180e3035638d27fcc3450a4607543da8feb073a20e44494feb824a1c1c7f5498592520d144c248cb873e232a37dc7690df53c3678682351ff156ae00f8416ab5307341cf83d0ab4f07b4127531783b211a42cd4f0f846a3c3a7d1c5bf0b8a1a22479c10903a60e9c2b588cf107220f43f787f71f4505f60be88f3262d569609287072a25568e3689322ab430f941f086670881567e23c888109f156760b5826cab371e543c6958eab331ebc08385692af9565e0dd80e2ab2b1e543cd82d32b13562419953a7a74e142a67bc35729161b9c67b55938cce561aac8c48b0a11563e333876aab1b199c35943ad8f56073c1d6558b882e35aaac4c1b30709561e3ca878d0dde1daaac2c48f085a153aac1c0430229560631e866a865b07b40f8832caaff191ca38557b8f2a1e343b743ad875a55eaabec1c90b2e228c45087ef0fea3e8e7d1814caaf715a43738b85970a165aabcc6010c5555de30086288c371a0c30d45478a6e4ab2228c54708a155d63d586e50e3d4aa695488faaa37074ca8d5573840a55c409c8af5066655b46b5551b820e0e7ca8d4e35840a0ccc71a82d30a6155c61028252aadf14242828137082d300e1f383e30a091fc609287f1224e2db65b68c02aadb07c41f386db0b9d55ae01e8084aacb0c1c852556185ea) (ReplayFast.packedGroup 6 0x20d43f78881115e23ec89484f90d8a14f407480511bd952461ab87bd03b65244a5086a128214a6e41c883d1102229c89493172a824a6c44e43538bce18a2162c353058903760eb80b70f7619bc23580dcac931c1428d8722ac8f0b1ca4f53218cf61f0c35b42c580e20b14a50932125b1591609387050f6e0f5441c87ef1102238447d84f9096a1c7a894c1270a3644a2b21d321293d59063dc81d908da166ab06c35725b1538e1a494e2a9f30114a7c5607ac0e583411d822f1fe558fe30687a6ac7b329c314563bac4a18c2b18c607049d5346a689630ac7319bc3388b86ac6f50941548687173558d6a64802d269a016c15450d7843e08cc86b54d5a9aa2d7234fc4e90d3e1382b19c1d7174558c65ee8389178558be9c080daac5b16fc37c562b8bda1f4c335562987ca0f842e385b90cd61102b13d61508b9125e3678496ac4b093cb11c6070c5158869fd86f6a4f30e7493c55ab8b8656aa6fbc39d1bed587e2df8970abdb57b48b4919f09923e42b0ec4c522c9586e2d985bd0cd55866041805700ba118ab0bc46b2999581e8a59607203d53565a98b5b146e53545a15615883201844044b09a2d2463c2598f908eb7072c1d7875a832b065c0ca8b08ab6f20e441a8827105656dc18d547b8f2a1e2435853838f2a1e24b0986b0853349a48ab419f8f2a1e2435a4199855a0e2c12e87bb0ce24e0c14c8199033e51ea9c1c813102220b441a836d032a4e0a40ad3df27c6219440a56138c4a189c97352eba5d651bab08c0b900a558161f19604a6f3076c9bc487f8ab221fa6dac6471b6948fe328923eaae70744ab955918e1256425fdc7b317f5515e1a2945688a719d42294db18c8e36c2b07c7392721528e38894a2a89f1844a2747438e821d0aa34c3b128d113c62bd84f0a77f51249df4ee580ba3b92b06d0c7044240c2aecc6ab2bb1582e6188c2b0aba2c52b04c50d0a69581e11290bcac0b18242e756038cb64aec1f556018cb621ac46155ffab9a1c6438d91a2abfb359c31d8093088a0da2afdc6010bd618b2afcc46713b157de02e8a9aabeb180434448d383a6234a581cbed160615745f555f3a6420f32af8c60908aa2bd2af7c1b30aa557b6af68f9709863e12af6c4c7098a45ba964c7b31b2d234e469949e9e073c0c96452e196862d6c1ab8a929b6b182c6da50eb9e52452c11890bc9e9b43ac9708f4cab8b2d3c5ab846716b1234e46995c4a7b72d0c1d18af08d4f1a9c9c14ff99ff22b1a353c8d30d4d3ffe04993da9e23406c80484b1202131761488c5c9e073ffc7888f02847308e478355eb8c16085a62ec23118b9579e87c827b232d4b269648f352bce3be2964d5eb25923fcaaf5c23d0446431aaf4cf3504763be2af3c23d044a3c1aaf2d5e51e863bf41128f0aabcb579483282311fed5796111823d21c90da642d8368966f0ab459b55e39e6e3be413d8f14abc330646028467182d577e79890c52bbb088c81655dba31209ec87b55d98c024a7a87ed0fd22ba09e481855d79ad614d2aeacb770e9a038c49889708a2f2d6c5ab851716a5574e5ad8b570a462a4a4a3c29f128d57467b28143209901e645c803500f14d4e0f89352ab9f014402790e8ab7b014402790c094bf1b6c52f523f8bba48faa91c27d2a4556c681890fd04f64682878d0f104f6408a5d9d02504f643ca57ecafd16020e5c5d94b0789fa14ba13ec27d21fe09e48194a8b95162c1aa91d0ef22be09ec810526790224f7a57ec3a307162bf271ac5372a4614d2583ce35160d33563db95b107a92b060e983570e0a499a556c34106ae2ab2555cac119aa306c28a8c248817102cade8357155546f63d187a123793f767ee84b11f8d572e5eb95cb17b14e562f293ac85574e541558ac4a93f1eec1ea4985a93e0d5c4c246a78f761a9aae6d147232a1c5c8cc55cb88ce2f3a9b4c7b926d157262918bd6ab8f076c3de859b25b651baae2c7bb0d49570e216845eaa230294a88559da686567499155c19626148c5414a8b9c6a074c0e68a8aab7f14dc2468534ab7b102c5d855a98a1e56a2addc5ed0c2d393e3da85171c9e0a9a584cb09193956e664e95b7833a0daaadac6e50a3a159496955b388d22f3aad8ccad0e4156be95982528403015410054cf824e533ca4d5525863e09625bac51b16e92c26a92882487270e4c1ca8b08ab531c945bd4183820e060aad2c259064a094aaccd5152b0e4cfaa6ac6e70f56075c1a594d52b2f32b4a4d557d943e094a7ecc3031fb155ce0e981c9145554be7d391a705e2410aa29c1db0b354d4ea29802ca01f1e8c3d0900f26a6086a398c25904a200f439841e3831e078a52fc0ff093929361a88ab0949325c42864a298e0e0d049334a1f807a020248ec91d143e0d5c1a28a48923b297c514833f14990ad648e82b5120d01a620780689daf07240838ed6aa571aac58242aba72a0aac2908c16aa3703d426f54eb967e05d427048e98d4223a2a6dc34917b5527e4c2834112493fe67fc8ac4a92b0d7412854538f461e8407b94daa5eb05ac97a543d865e091c19954158a6e46a2a00c52313a546de01d80371f8946b60f880fb0df932063db83d095cf46dc175909895bb41748d682f3243d28d651a8c8115ba2b9a640c5230a36320256ec51715b94fde304841aa777487434b921aa6bb0c7c129535b8da20b7296ec0c508bd)) (q (ReplayFast.packedGroup 6 0x210c42480d3109e226c212856f011605c405848878baa15fc2bc802f1a46394472f88871116213c4368899085611c468b8d9501a605c40444d5b887e356a650d4e11941356e21d8e9f19cf378c6738d5a9b9f15fc2bd853128e24e1c94e8c089b8301149434c4d8afe15f46264dbf8f8e21d47608ea31ced36a632085ce9ac321ac23748899112235a680c5c50c823a3c7388e931a363402215c57f0af6024c31d842a9a9b1f042ce48c18c6e3364460865a918708f434a857f0af211bc4358871118622f4311861d0dce169c32d4d478afe15e466c846f0ae321ac42e4001800215c42f585ef1a9a1acc34a8d469a9b17bc2f58de30d661a846a3c57f0af615e46068c310b5e30aa68bc57b0af2345a691c57d0af252c268bc4b90add218622b89708ae300042f58d570bde3b8444a857f0af615e4022843b1daa3a6c3a78cd910c2217444d886b0ae211c40b880d304f602246d440018002345c73185e71cd234d41408dbe9a2f000444a8e5f19da16dc001843d1cd133b669a8e511b7e339e2bf857b0af21a84237886910e2213c45e84230b4e32da669c86b08e1000e2bf85790d2a1fcc2378e5710d221bc3e3889b1d821a9472684c7097233ec68d8e5a800322540018000994713f46668441085a101a161c57f0af259ca001c5d10afe15ec2bc88d1108621143e3884f10d63b0423782c30d42107421280030116024c6518dc10ba239b40178dcf1ba616dc2da8d1b09fa33349c3826f0612339a666c57b0afa307a651c57f0af21744468884510d611bc3508d2291a3359c1f584c31aa50b0e1618d392c961a846e042c38ba200bc6518ccd11a2334cb2682c31a8d334e01d964b1cda1a846e74ccd9a9a592c3508dd2994734fcb2586a11b8923462bd857d09fa101c2168c1e880f15fc2be8c0685873a8c3e7884907d5069642987c710be210c212800307dd00be2be8579097a1c541f592ff0a49000644a8001034a179c01785d11172334c651803b25f900be424889b005e334c66484c30d4900be42187c70b6e17442bf857d006a39b401784bd098613247628eb51a16346cb308e7c805f212444d85d1005e1a9464f80d71bad00be017965d01ae378a0d2c5d1199a3b542618c9f01ae3772000c001112901262bd8c14800306942e8857f0afa0004024805d05860fac42188490f8e226c20386a51cf90b0e000805d009206942bf857d09860b0c42187c7080e345c69c42c39ace354a000c00128b60b0a3c2c4c31d890b0e0d2857f0af20b0c66f92b1108a21ac237869b1a451a962bd85791ac10b0e0d2964b0d360c2467641a5805e5974b25806b0f0a066c0d2877b05861a9446887e101b139b62588edc805f39b46ab400181a60004024805d0afe15f42bc965d08e221a43e384071a71000606985b70afe15f42bc8ee7097a1324258802f2cba11c4434886b0f8e211497e8001080e34e466f8d471a363532017c0d30ba215fc2bc802f2cb60fba773c0d30ba2327a76ec3f125de3a8e2bd857d0d7a1202017c03b005e39b62f38d5a993f15fc2bc84712b2e0faa017c039005e16ec2dc8577193e343407080df01e202940164e2b81c224c23f9c57b0afa1af42568e2b0fe61202715c57b0af21d3c256856c9c13026c0164de9813200b268bc03b0af615e468b83f31092226c73e8d618e9e15b268bc4c31cf92ace4468854912b2acc71588951a2e0bf46b04d8381362022559d6591cda2acc434884f087e3bac66c843b1d4533662bf857b0c6e108a559cab32cde3b9a559c8951a2e2acc66c80310afe15e4704821d049237a46c180d7009e11c4744c0750fba21ca704cab319b215fc2bc8e0910a621b4b2b84709c13596473685eb0afa56143178d830c0a4adc7444ab3acb239b40208ab310d21f1cb2f8e091dce09340424e09956621a43e3965f10e222f4b2c8e6d0082225468b8ec11d1210fc77586950ba6382430e821d010938262fd8d83048e4bc470482f11ac13b062bf857d2a112ace2bf857908e2034cb378ab31dcd390e4468526912b22547759659087e39b244ad6591cda59c477385eb2cc63a8c02392870afe15ec31b842310c21f3cb368895008e15f42bc84a109a63b74760856f090605c472156738d2a11bab38d6591cda598c751966d10d259be2bf857908de1a846f4566d8afe15ec42784230c6e10fc775566b81ea00b2a77c7c729dd59a62bf85791815599e0d58506accb1f0c2ce5663acb210ec736566180a2101ab2ec57f0af25972b2fc57f0afa012402e84071d1159766b3965bab2e11c2b2ccde91ac215fc2bc8d672c96211443582c308e1592e2bf85792c95595e06b8de8aa3b18dc214545f8bf6013c421951d2512517aa90d3a72a42202270ec2bf1c3959560339654a4cb499410d56558c22105aa2ec70d0a150dde1bb945caca716f42da862eaca31b5416d5545aa8a1bac3738c1a8daf1b5c36987a6ac9f1c243d386d70a19593626184b12139592e6b3959708dd591698f860512e2019c950559790da211a365c6cd0d961e9aac2c249268152460eb87b72b2e0f520bfc1cb075e05fa979c73d2b09387e39d83849c3b075c6f6c3a517451b161c58ba2817b02f4979468f9c3e38740e2459b8f7a076c1ea883911c21c14391883d114e166cb22812729220d5c38287bd03b615e41de84670d421a3c67f83d51072) (q (ReplayFast.packedGroup 6 0x570c27e84550e8101262bd8048880f000c287857b080e30b4024cac306a215ec61680010dbe1e0c0cd81a30ef6012221ac683081a118a203c4a10a6e000a024d51302124e4c58840038006167442d402f87ca17b46d440039772000c216802e8007000402486cf0f36300c33f86830006173a017c0010be217a420382c31ca200bc73142c38586336474d8d3f0d2a592a161c84f1086217443582c31ace355a203c0010bd217b474f8ce71dc101263cd856f0a1211542ab40038af216bc4e94001809210d42ce80010092101c21a88870f1623043c288950afe125460240018092101c21a88870f1623043c28003000222542bf92870022011c2cf81ab0a164c7c2ca8c0491832304a3148878afe15f46038785886a16bc20345959d92130468644958f0a12f444344358afe15e46058407009200042bc859507ce234424a89d30c36273c206873d0b9e10d4a1c49cf8c3611742318435037651742e748d18afa15e46104595880e10b43a084068aaf06cc0dd85950aad214e0da84570aad15be283850503761e6c23144078af2214c2be857b183e15bc024840711871424460c1ab0b3d15be024878b0b39101e42d8049000223042b7859d0b3e1e2c3c681ab07ce15fc2bd857d183e30244e7848b0a16202420684068adf216c02488950af616743e0856e918301240d6859e880f10bc2e74049880e15ec2bc804918511fce22e845f0f3610ae0dd850c809310ac3f98897080e230402484a1160d230621587f30e81225e22e845f0f2a50b23a0c54f0aa21e54a1b45ad8c0a1432215c57f0af2101c44a80490b5a10aa352c16f275d16b620387f30e7252cc2a74049880e1fcc2bf857d0af216b402486a5189230fc9da8c5a8d4b1fcc203804929661a9440481b50aa11a96024840729661fcca8b45ad880e22542bd85790b5a1b9c64545ad880e22542bf85790b5a1b9c62c45ad8fe616b4352880908ba06d427e85508d4b1fcc2d68795271e101c2bc8c168b5b15f42bc8c21080f1a9466687f30b5a101c352c8950d4a000400187f30a5a230c460889711a215fc3a048d1901211740d6840d0b421f0c31448c1912a000400187f30a5a1a9444b95772a561a2c0be8dc51bc6176c460874f1bad230e2bb94bb112e06b446188d108ea2022468c57f0af630223a0c8d1181d1cf639e87410b9d1a96001850f0a5a1a92571c67b10111a9660d87830afe066c3bd8c05157e2f441ab87230d4a239c035883f07aa035c9cf8a648fe715f42bf8049085a301c024842d000222542bf857715c61fcc64f852d1186310c3758c5e993f15fc2bc8049085a302a3f9cae3009210b40018001112a3b543f9857f112e310a571c049085a000c00088950afe2b8c76a87f3112e30123f9c00309121fcc75c4ae380020f9402484310af215fc2168ae313e20fec44a85770dce316c64f86e9187d327e39c8489023e06cc0db850d0c0a18a4acd87bf0f4d2b8e024842d0afe14b460285770002230c44a857f11a31b9460848c3a9761f0439c81af2b1e58f2024c50f112a15ec666885b0a5a012446186e915c5230e00188950af615bc6168bd527f60d5c58881090f06066c0d1877b1cd5012629680488fe7000c44a87f3087a3b8244cc0c508c5225e76a84c3098e398ca708d0c911755dc314860508c5216e2bd85791851214e2bd8c288d4b1e0c0cd81a30ef64aaa2b7cc15185e1b9461644758cf655da237c57f0af615e4628852d187910ae3758c5a8847005c014811687f7180c38485ce834b1efc35a402f8d2a351a001c1a5000600bc34a88950afe15e41fd84230942132c75a8ea31ac221da211c00307f600bc44a85d5000210aa1fdc02f0d2a22542ea80010afe15e41fd88c308de21bc44d86a50942131c943804719bd0fee00088950846128426383fb1941108e44a85d5005e1a543a788c1084615fc2bc86a5112e21ac23a80d3011610ec65f408b80824f62001c895005e022c72f8895005e022c3f98e5700061b6c6f982f31a69108e44a802f01161a542bf85790ade108c726456f805e1a5444a85d5000215fc2bc856f07f611bc43487c71d8232e44618d388adf06940178695112a15fc2bc84a1099636fc434846e88473b04429886d08dd069644a802f01161a542ea80010afe15e40d2846f10de223469184a10972108c215c3fb1992230c6a94423910e348a0d2cec5112a00bc0458e5b0d2a17543a788c108763a4a045c5d5058621ac42288d0805f22546ad808b1cd200bc2618ed8805f1754734802f1d9e0fac42187c710ea3b047518e8319463af2045cd5b0116069421e8cec834b10f428788950baa00042bf857b0af206941f58843109221143e38875113621ac7608ea308de1a2c2118e970ada1d1c3358d01061234fa211c57f0af222542ea81a507d62114435846f0d16212444d8843109e00042bd8423085618d46e7866b1b461d1c2b641a58baa130c26484b11d2e342c75a81a51d8239f468d85bf0b8a541c6e78cc91b4622e442d842a834b15fc2bd81a48117356c44a856f01151e163c28e5a910f12e472f4425807e4f62045c5d5087a022c0178e5f0972221c0218d35061233ea045c5d50afe15ec72d8e931d8a130c02483eb270e210c42784250856022c7118d9e8adf356c44a85d50afe15ec2bc84a1087a13a402188871cb63a4c76283eb193e) (ReplayFast.packedGroup 6 0x18149a34ca180ba55aa64fcc9f1bb6328231fc63d0c7e1e9a685cb811a0b238c680c17d18bd33ee7f38f6505e63e7a676c29d27e6388a645d3110b9e190c9474a8d89d2322c2704a359ed20434546451782c207740e280a325010af651a82bd0a2d339e31e864326f9337e2da8df099b32d8c2348b6e999b03fc9564ccba82e332c7dc84bd1f81332e25f84c12409332693493ba997f09b4134864b070132e60f7805d07c600f46f4409d8c860272656c03907dd00162eb80049947175c2fd8dc69943327c7fa822b20a1327e11b90d699171b3c0174c7f8f161e6c35b409d9c4609ac04e82a898fb19ec9fb4c79a316460c25e916298bf030c1544c59818a2b8a62ac6670d69313e0ec93b6989b199c625c7bf26a1312638890ac988f44e41788f96988717eca944bf38b7e16dc314408580b6092c0424be385e60c141848f9a97c32f84178830323692f867e082eb1f492f3610282a897170494a6b9456970b19ec207846295ff09a406495208fa716d43e9471da61a1bd2342c685170a3b32342c685087e1c7257dc4dd02310e4e57f839315f51a161f486851a9638f45c28ecd079251d413c8d9c970b2e14a808d9c970b09ec6a54b29ac221b2a583c58527c92b6e2df85b70c5d2b3e25081192bd92b36163846b0d4d273e09c8711256a0ccc248c20506c505a60b484910aa123ce078811a91db00fcb3548df897612e47cb48d18f6205642b18cf0919b02dcb0b48c386c60cc21c6c38d270a055ca3c4723845a08c439148c185ea40d244ad61b253d221e67080bb1ac506561ca819490cf09a404e88cc844308841118f28847308e485e485dac8211b46c2485b83a65042417c5c30b7618a2411d20b24321114909481d8b8616ec31547fd8b7a16d431447838f2a0e023bdc7b7024e4aa4b24471d8e3a399c6de82771a5d1c766de871d29fe09d46c9471d9c5e1a161e294fd19c90b160e981d7144d0a9e291883911c222043f7835703b611bc3da9129024e592415382c529421754028929a8a5f139c2974083810635522abc4ed256d152622284ed180d121e1258d0481071a1438e80831996152473085e50f42070c2c2858728ea37641548235269e39fc0288e5d01ae3aaa041c587010639fc2c295308107121c041961100a6089404685491cc217946b38843108a4a243e5925d0c3a0ac46ec40839d56121c2f485491cc200f42ab8edb087a3a642228d67108621143e3886b15ae35f4303805b049618b4041868b01a611ca243c4870e3b36941398dd886d30da46b345499bb20a0421f8eda890f121c76f85490d0b3b6c2abc2811bb1152604c8e2306de0bcc70044879c8209fc6ec43198f620d2c46788391aee20da185c6bd090d0b3e11495dc832b0cec166872f0f561b9c2a4881d11da0c2c3ab8195105e09ec16741958dce1cbc3d582cd0676152438388df0e3a207418595b7032a233c18888270632515c1128a9103f21854a4a419586760b340ca4549904620acadc44958ad2073c969446fac824b6cb23445b8abe1522203d46902c6064c0d1c0432815066e05a87fc83070f2434287a680074cfc35b40018afa1dec0d1819b0af615fc3c180010dbe000c22d8407188e11bc5678c5503062c742ab835717c5060e2bf8407000615ec22d81830afa311c29696210001101e2bf8003179e125442d8406892b060c42e885b000600043c1857f03361dec3e08739297606a45c586f90bda1dc4607834b0929217642d853308b5216e22d8183000615fc2be852d180d1dfe302841288b7000c2bf857b1812060c001857f1a9a1dfc42e81a910b6116c2448c0518222f3c60788f3157921762cf81828eff000c2bf818318f62c2a22dc1831a9a000c00086df0efe15fc0cd877b0afa2f846278acd074e167462687c306ae116c625485b8aa61e242ce4785807a38222abc1090a42544a0c1d6690007060ca1d800288b7116c5698c80830715ec2ab818315860d5c5ea41838af615e40c18c28834317a431441838af615f460f80030f8615ec61580030f82155c0c180010dbe1e0c2bd877b0342143c296871f0de6239c2f685e9107e2f540cd877b08b60f543508ee0834315ec0d0877b0f0a2f5222dc0010dbe1e0c0cd877b0d2a1a6c22d478598f62c445c28ac28e8307842cf45578af630b20c1c0030e821f0400087850dbe1b442ab850f030614b437b41838f0615ec0cd877b0afa31fc5f98c7d10b6060c6a247858aae1e14666485b8af615f41c383a7071e2ca49398bcc90a71d649e08c808f0b000c3a080010d9e1e2c461474190b6155e00086cf00061e343c4842d0aad1b365898107158915be9e08ba28aaf11744298808885710ac23140038aae216c2b78557000615e421687410912305a2cac42d287115be46885578aae167429680030af616bc60a45578b5e33320c1c57b0afa2fcc1ab8ada8007000c0c184a10a66167224ac6df070e32042ce88390a1e219a161c6cd0d9e325a0c1c4a100021bdc00180010af615e42be8c790e72128421690950d9e1d02024c3490305000e2bd82c3185a0b0c2bd85791852000c0d685a30a1e0b0c024445b87aa32b438e44078dee0002161c407085a000c0da938d0b5e07042bb80010d96128415586f30a6e17c42f685e91cb60b0c76744078f36000c0dd845b0a1a142c2d794b28007101c5dc84070006)))) (q (q (ReplayFast.packedGroup 6 0x1dec3918031063a38c422944518f6a15e4a6587eb1216227c0ec892d13ba27444c68987138a218c09287070cde02dc3e88451115d1fae16692f7189e240209ec13d28a51dee0ea8ee28b8307dc2478a0507ae27542e385c10b72172c44881d5059a0f841f284410ca21dec4f684670cde4da416089b08ef70b341f183e508ca4b744bc81eb1229123ead0812287af07dc09187c1139a0f8c1f3852d2cce168a1c4cdd913b90c363da88b0859f020416741f7925a0b341c482cf00d60d441f083e709be138436f81f70206053c3f6881f061a0e744d84389824626c4382812707ae0e241c3848f13321efc39d93e887af074c3db8351059a0f841f383d12a8e20e408188e107ae1c7a247c9b103a61edc1de812706a21c142be84eb02460b341f083e70a6a1f0424786df09ce040caa388fb0ef60e1c1c487eb0fde1dbc41c87270e760f5445786911351123e4d887b706a2074c166949b11ce20fc1ce83d087af1b7c2734123824627a2187d0ed203e09ec8a641eb83b22172091c9b112520eac2dc85cb0dea0b34091893b291620e441e87ef114e0c3c4ad81eb1aaa284c506855b26950c3e01583e100320f9c0b88b3c83d70b341f083e7091e139c2968103140e049c47d41238f620b3409181eb264a239c41f83cf112638741608937131224e20f5c5cb0b72171c2e083e307ce1c1438388911ad62492091c6e70f620b341eb83e107ce522c0e98cf7107220d418c877d0e021c0c38387ef104220ac32a923f09ce040c47d830f061a067409181e504f616c41b6881b03d528063d78e1d25b64c5a4fec355275526ae29f84f8934b0f8c1f387050e0e36724c8c57d0af628024c6c3bd136126269d4890092df4ea4b14495187c60f9496e492786ae47da412c7c30d691a661f183e7131235ac4f6452187c60f9c4b78d6b12f112565008d6b13190c6e166849525a6075449142cd80560f8400c83e70a1e148418d8dbd09c2040c08a83e70a1e0f84290831b1b7a13841668d948637373c29042cd8a1e25441f183e71ad6172c01583e10032046c16e84df28d21b7c557850f07c60f9c4a885071806048437f8d6b104a26444d582cd0d320c6a412c5210a1e0f8c1f389510a0e04846b58523124a209449345218a1e0f8c1f389510a0e06ac601878b0b4604846b5802b07c2006449b8a13131e14841a289fd09be138436f810324ee35dc50b811528d22694412c2cd193a1a66412881f0d320e244d84d7787ce0f84287895107c6141c0d58c030f16168c49b8a130a4227f426f85cb0b72554a566c66f1599254628785cb0b72171c2e08da31b262244501895126ce3654503852113e92546287802b07c200641f38d771b46364c4a885c70b8216e42e5889100560f8400c83e713ea045c08492611f8e128c7e14d938a1e375c6c98dd29baf143c6eb93671b2a374a6ecc3e307ca119c96e89c49baf24dc28d8a129b9f147c6e7497f8cde19c44f9846512fd374e4968515139127f64fe89f89b9f147449d4dc5858e26c26dfc46512ed36f64fe892e9b47273428c892c8eb31cb43d887589abf0afc67849ffa026579c816484ba026548a2b9c1b90f4d0ffe01d85e507fd07de2b982f103ee0f841f283e71f8a13847e88fdb1fc614ec25589fe83ef15cc0fa82eb03ee0bc4425802b00324b2a425c02b07c200641f283e723fe48849098fbd0236128491383ff9abe0ffa2b9c3e107ca0f9c83690872136212c83083a9075615cc850484b90960f9c84d83e5210e0f8483685cb2142368c1ff89ff264e137c98590a29b53058c1be49ff87ca0f9c4fb8d61289235542a789ff03521e242d18d7c9b4b0c141818fe6972f4abc2a7484b87c20f9c83590a09047212c6b342cf93622e5c16783e307ca0afc160890b13ba31644e28823015a0e8c4a54b97972e1a941c382cf057e0b0448589dd015a530c4a5934513a92e5e1678b97129602b415f890a9b470f941f390870a76426a5cbc17106ca0b3c01385c704de0edc16090130cce27724b3d4ef10850b3e81682cf228e0f948bd83e7231a172c01582e522660b7c1b28da4859f3cc416783e522f60f9c8c689670dbe368c89982f1172e261c1668da58d4a14ec8c94b97866a0f8c1f38d6b139a27844d88b971259368e19a85cb00560b7418f825313c226c4496861503a633524b3c3e7231a0f848b391990962137c4e442cf8b72259c81682cf047a43149a091949b3f508410f8f0e993f14eca8142018bfe08023ccd25d0f32359a1a1c3e107ce0d0c91d8fe7096649424afcc9f2c0d250e1f183e51aad24fe4a1895f032a24fa5f1c3a9260d2f865f18be08d4b0f941f389990d4a27426cec98f1ad6280a50ccd9d14261ee450c4d9d8f661ed45084d958b9616e41f083e70dea137a6c9c02b07c200641f38d769b0b19bc9b44d7d9afa15ac2b489f89afb253c2b289569aef04542704d6187ca0f9ca0144658d0e0f8c1f280cf08c9356e92792390962495a6abc67b08b935560b294488cdb0f8c1f2866d0cde11944f549fd8a4627f26a9c3e307ce04940938d4a8eeb033c3ba4d4b931635ac4fa4d47860a40f26a2d47725a934fe9d28ab09a73479c84c82f7243d34d67df9067061248c2697cd2f060a2f82697cd2f1eda0bbc7ab4d2f85da0c1c8204a9ba88e2a6c1544d238bda322a68dd59708e5345e35a86b71a1b) (ReplayFast.packedGroup 6 0x260219bc3e5052a265415681ef2a450c5e1f28295062e2654156831522b50c5e18a83e503de097488a4295871607c40f7837f0f120df40b1817f05260a549b583370ad20c5a14ac1f103de0df40b183e5052a0ab414987b102aa0dfc393831519e20e64328952287334f0c0e98920871707c40f7837d02c6123a19bc9530ab6255218bc56314110a560f881ef06fa058c4a2829302fe26d42b184a7130606a40aa837f0f121c9c18a83e5078607b42d091b1222a438c4db8317052a1ebc3fc4315852607c40f783a5075e0e646d48944852707c40f789bf05260e2c1d189ad1b522572149c3e50b9a07c42dd81ef052626b412e9103200e0bcc37a911a85270f944df82ad03de43bc18a8335137e0f9415681f103de0df40b1895d039a0f3441e817f141e15ec253899302aa26fc4ae81cd07ca0f0c01481ed002e24f408a8125020e069c1498f72862b0f944df82ad03e207bc290825d135a05fc1be84a702c6283c0aa899312ba15ec0e68337062a20f41e64521937e07bc8828a1b06ae24f218ac3e5078607c40f681ef066e469c8669105062a0a4c0d344fb87ca07b40f79021200e0a447fb44ef935a156c4d044bd8b76170c31744a783e207b40f7837f06fa1e4ca4b449587220ea44a0448f804a005c058447f89de244a232c1ed03de3dda22dce1f076511463d88e1c889b0e2c1d18940873326fc1cc899487cf075c56643e592ea0f8e3bb94c903da07bc7bb801f0b7607b400b957707c30204781825312c90efead6906687731fd441b83cc82ff05bc0bf409780320f1c09c8711287a24c404b91ac8737181c1259328872b13f4a12438f87020df43259470871318741f583658b4e39ea1aad2c107dd0d0e61a8b130ac630a218ec5e50bae40c2167c039059d0c6e7c788df1f210b3e98483f0859b49bc8b04239897a129c91a41eb897212dc2519236832f15842b58567191905fe0f881ef0e8a0e1209ec1d32c8623ea08dc7bd0279045e125862c81fb088411c402b909e3ffa013c7af0b2d0086374834b2921006600c894b059a278401389d5022e1a9418688a10fea073c07e89c90ac205645f14019815a009c07e82cd0042006429b82ce804f009c9dc802a804f00ac08b80fd0b72009c00c899901621cec3e083b128d2519c3b7402b93d200ac0bf855f022e1a92015c17f13c21b940bf85cb0b7203f4379802b07c200641f3811b266d06563958729100505fe07e89c882431c1c1a0871e823b1e4c3b7411781fa27240908195022e25bc1f183e7071235ac6aa89e102fe26c4397838f130a04740eb81d31201047637287ab059a0f4442988390abe238418e9574822f278407e8117129e172c2dc81210de60d94166802b00320f8c1f3811d068624fc6b58532832b05fc397811713c203f40ca8957129e35f43728395063506560bf80fd1aaa06544fc8a0b0abe07aa0cacd5502fe278407e839b13ee156c0cb8195131507ae0bf89e1032e06544c7419793c205fc3d5872f077e03f416683e307ce35ac4c883b903d627e44fb89f502b60f944f58197106220f4459867512ee26c41c7889306aa0db419a896904b6509a0cbc8a7110620cc2cb85930a96065c22284fa87cb0b342328951128625dc48889fb2c8219c495c43b987c60f9c6b5899113c205fc3d5872f0b9616e407e81210de60efc1f286e50736280c4d28a0b08b611ec4199245248222cc226897f13e6250c508439b82fe27841ca872f2b6a076c4d8438992de0e220bfc12113d1045e09089e901fa045c2b589c8822f03f408b892f022e07ac1cd89e10f561cbc0ab8365077e03f401385c704de05fc4bb8465136227ac4938d5f0afe20d448888af018619b49b989fa82ff354c0e48157279e20c43fb8d6f02fe27ac4a88910822f0f841cd89e10dca172c2dc80fd02421bcc1f3802b02e2006408b922506ca0ee2090cd6102410f5e3e48076871303f41668021003214cc167412386ae074cb234121824604820f5c9e101fa0f8c1f3847e824356844ee8a19059a0484505838913de11944a8897b03d624621c4c46713620b041669453115620fc0ed86c48243275450c89e101fa0b34090890b12a20e2433789eb10fe15644d8869906824d2c67f88a30d222a121c4ca190242242c4f080fd07c60f9c1c4846707ae114423fc7050e0e352a228c7330af60efc16688af113e514c4d843d794320484485838908ce1ccc2bd83bf13c20b3443f85590b26227c45786ff01fa14dc60189cc871325441df89e101fa0b344f5887f0d321c1c73280ad129904860ad87330af60efc4f080fd059a07642369641113e0484382847f071104861669641113e15ec4f080fd07c60f9c09089f51ad6262c3838389915e19bc3388dbf13d504861669641113e15ec2ac81211b8a0e2438388af0cde19c44f6846512f10e261669641113e076422888af0d521c4c23789b082430b34b2088ab113e07641f183e70712114445786ff0a1a04843fd80b5016e0f5a228c66f0ce20f5e34c84650a410e2616681d913620d04237431d87c60f9c3828707092907de15f93fe8247009c00c93fb277202c207ec9e1091e0f8c1f385c11ad60f5c4ea81f7024635841f287f308a20e2406987b51ac20b3407e92f70b2624d42ae80ad124503f644f8863114623843da82cd125a261c4e28125068a1c1c893951f01fa)) (q (ReplayFast.packedGroup 6 0x11ec639490d8b0e24342ac855b188a11a453c490d8b06161c486846918ad2436539856514f924260d881b9032654e405687970f1e16042c387710ca210f4333843f1212532c486490f8b06161caae8c3c921b160c2c38e391d1a39547538d430a7612ac61e8c6914e609fc6bc4909837206c43cb878f0ee210fc21e81932a7216042c189091d1a3954753853b0956319a484c0ad0f2e1e3c3b886670b02161ca6549079c6e37e40c882f11a0524166a0853b1a91240e76182f31bf920b64168ed291ff38fc6a783051da5221e74a853b1d6521962c285832a72553c24b8886905b0bcc6ff48159d860c246a440bb8176346467082f319e5204e0ed8920817702ec70582f11ac517f627485fd09bd1ffe2c285830a7655a2393cdd51b4209cc6a7439183a60c54514812503f2185479283908d4f1cfc43146758cbe19942e745cd88d211ac637457f980e303c28d8abc891f303c2918abc88ff1ffc099850688a717a430b43e18e4e0e1219bc3091f310a4e94493dd1ac9007e0939546802f2424149801f002d0abe28d93b285270abc1f24199a262462c1799028802f00940f88029002e066481a901d05ea4b2c7aa419983324b2c623419985e60c249658f7e82ff453c80f82f32255007e0bf801f0b7607b42e18017033218a41f041998cf600942e685bb2616069437a417f83322764247817f12124f144e1846913a506660bf890908d6270a0bfc3e5033202d40bf8025070e53344d74199866e05fc345802507ca240c4868453123e0ec4149892d120a09740cc88150e4e1ccc20e9391122d114e345829307ca19c40128387120e195c35381d311fd109e7cb8f7f05e63d5219bc171091d05fe2478337124a00941c383e51026243448d89070afe19d43de95c728de109c41e883510ca4f8c229841d105a247c2b2855b121e245c0b2817f0aa22414244847f29a520b601283e50762583c4829379122d204e01283e5125224b44978a1513e20ec44d1825d102a4f7c20e88132c1e20b4a3f8a08925f0f9401283870f7a35d2496c025070e0f944d989bf0762265412e881527be1074409960f105a4e744da492993a626bc3d78025070e35d41f249278fbe4ffa492c48f278a276237dc5ed0df5248e2f3866a80cb019454b475b8ac61d6a490c2c10d4d246615f8d80922b0284326826c922707e430786072c21244683482f52071242e066802c9203147c1a48ebe91ef549c15f80c3146d23b694e965491d711ac51f48d1846e176401987db80a2035c3ed8cd091971354a7b47ff8a0a32c438482dc88131ffc20448c1a24a00b2459c5cf0e6e18a244fc52d0b4606aca314623a156080208bc607022d188631185a50c411826304963e9123059405793be8033006464545178032145a43fc0191a45218e00c944a90bb0064476478580321e1239ec0190e790fee00c83fa800700640014853803258d2419c019270520c600c93f482c300640b048218032584a40fc0192761206e00c935290070064a8847f9803256623f6c01925e91fae00c8b988fa300648d6461b8032186a3e4c01915a11dee00c94c68eef0064a5e474580324b5a39fc01926211cae00c873e8e5300646c8472380325062389c019267d1bf600c88ea8de7006497646c580324b9a354c01925011a9600c92828d33006437e402d803200b22e7c0190b9d1a46460901c8cdb270cafc89d28c1721ac23945cb8f2a1ada2b9c1b70ae513962db84e4847312e411c43ff89560ffa2e3c3871a5d17061d388d08b7332a45944221843e0882116c22d28bd11be0ed846e81bb0b1c06e444d8f6e11321e9c5cd07a50e662458398871717341c545938f7a514a2bdc0cd170915e60ed82c48a97075cb23452192c20f921bbc09906ed13ee0008dca89ef006414783e5269913be2e689b889cb16fc27244a786763faa24ac3352bfd11361ab8b748093074c02443d38e1626f21ccc5bf2b150e461ab8a4087171c2c47b43698c16403a18bc1cd11950c5619f8fec856f03f47f9901f045a3be215ac1ef0567576c814412f8bba196a012c025015a04ba149c3e505260acc15b89ba85270ad41f24025852600941f281ef066e4f9a14ac0c5101100961ce81f103de00949a18391132904be09780252772123a149c1f103de00949a1899684c31f0496f412f852604bc0f881ef004a4d0c1f2825d134607c40f7802526860f9412e825f04c212540f7952303e200949a184fb087a10fc333915522a2269c8ab846706d10a4e097827504e613ea097c1f103de00949a1812f05262652097c1ef025e0e5c803802507ca0a5415682b1050226ec3339118852b07bc097839721dd04be0f881ef004a4d0c1f2812f12890a4e0f881ef004a4d0c1f2812f855a11348774025804a005c09780b1052a0f9418b93a9052609744cb42938b761724335812f052a0c5414981ef200e44641408657134e25644dd93cd28ee343a18bc12f062e0a5414983e507320f4c12e838a87a725042b489a2873325142b489b687170c541f281ef055a43ba097c0ad07ca04bc12e81ef062a43bc19bc3e5055a0abc483412f87ca0a544ca82ad05261ec418b83150b76172419b866b278a268c1e9856509de20e441e899d02ca22043f080ad120a0f940f881ed087a35d49ff85510aaa162c4cd84890f261e549b2845d133e06ec27b8333025e) (q (ReplayFast.packedGroup 6 0x128409683e924be04ac2fe8d4f1ac617841f588450f961a2c210805304922b6a210c08d24fd04ae1f4812b24be04b40fc81ed0f4a1e5c3c789132c22556c36785e9049233846a785cf0dea4ce442086350cbe1d1c34588471aba2314097412ba4be04b40fc80db0f4a1e5c3c7812b09bd0b3e0fc87a50f2e1e3c095c9132c2209249b840edaabe34ec06d84a10bae0fac42187c70aae35243f480e52ab6338436792b7108a1f2c2c09107059e05c42c680e726161d1c6ae812b01da349220ecd4909da16042c28c210b16350a200cb7b1a9d0f5e5bd8886879b35fc61643ab8c861da4335438980860db6056811481cf16042c1834301ce15742ad8b1886d70bcc1828dee825b1e840e185810b0a0aa492f8b7b025902ee2c18585017654dc40a8d068617162c2768c20801b5474006830a85c3156c610422d8b0216141168c83190e2b7a116c581186a146456541cf8d7a1afc0e78d488457358c02987a10f2e1e3c2c085830b0e10fc6a1876b0d5e3574a65874f0d2a02b4a6f41f781b616042c2853509c5073eaa78d28832f10fc3c787970ed6073c21d81c30b0206c42c394cb0d42038c056955f032e3a84aab8e84832f1e3c3cb876b0b02160c140874f191e065a0e7c5810b0e37346f286950e9e21f20cbc7970f1e1dac6ae86970e9e2cca0adca33145e156c51840dba656036a076c6970711036e07680db2c2207e43d081c3055211ec096cdd51a9e1c9c14094751da104ae11582251a49036e99580ed0bd2519c06d85810b0a04643f888851a11043e2e68c3e820b014cb08822d198903b63c7879701da04143b540ed81b6043c0768b26821f16042c18197021e15642af8b30821f160c2c08197165a1594595410581b616042c18105021e04ac09681970ace199c644412d8b062c42095c5590abe15845988667165d043e08285810b06043c2b085671851043e082810f01b616040958467162504ae2c085830b0e2c7c2ac8b1c821f043c75395391d62131c48d410f895a3ac2082c65101b61e5c3c785810b06161c0768b270ede199c1c3810516462c6c59284670cde204c58141058f2e1e3c06d80ed164e1dbc1c386670ca216042c18587080215740e78c3d121e31a43378921160503b606d85810b0603b45908b2281db16042c185690ac6319a06dc0db020a03b4752849706123502076c10501b6125c21e80ed020a1e3c3cb843d0ed6043c0568d5d1a86358c3a7890d025503b618480ed04f63bb2082c0db092e54ec08284af098a3a4421d8e58820b0eac06d8387020a10f43b48d331a821b4448341058756125c0568587020a04ac48f81f7025a056c7578a5708d22f7a0adc91f0b0e09ec1408bf1070e0ec45da8a5717be1ccc0ad836d29524ffa0fbc0db1a825024ab1412b81b6125c05683ab070e05c42c085830b0e29d461f8c6718e615d41d8889b17962fb4463873302b623340958d411aba558c21d8635025e34da082c3ab01b60e1c3a387d32ac63504750827b1b364b1c48340db81b6219408280db03ee107405685830b0e241461e8a7308d2350a082c0db03ee125c2c0858318ce14ec0828865102907de24b84af08fa043e24b84990891041606d841d2a76241206dc4970b02160c08780db0aca157c0858ae081b7125c08780ad075607dc06d858102162ada06dc581020a0b841c381d7057e0dac05b80db0fbe20ec17e83cc86d70e1c2c085830b0e0f5a082c3870b02160c2c3836b03ae0afc08283d798a2316c1d882fd05e22f1c6a283cc820b16042c1858714ce02dc1ee85770a86108415f81d7077a00dc0f282fd03e6041408583cd107a1f840d380d9009a0f5a1b5c58105c3042c51341f7892e043c25d80ad07560e1c2c085830b0e15640fb82fd14b2299c75b41f78ab2160c2c38c0907560e1c05b84691232156424b858302162ad2087c0ad075616042c18929021e125c05683ab0b02161c2a08543025604b42c2858717d22f7c52b830905fa07642348e4f17dd04b61c382fd05e2224c41e88350fc220ac96a812d03ee29e41d88a50825b31141d88bc482570e1c53a8c7305fa0bc41d88bcb17da0dac15f81d728ee0f32087c497006e07941ee80ad02e216042c285770b06161c2518a75187e319c63184210a862fb42288127025a04ac170810e89471d1c24b80ad0b06156c4868c6114e60c2417e81d91c9e245a24bc909015a0eac2c085830946125c6838ce1124a340c29d8929923e319a492d54d087a33a413d8d12923f0e1c2c18587187a29cc05b846917d624663de8918892f24242c285832a9e125c05d44a3921202bc2c285830946341c24b8d191237247c48d44a399de12b425184ab1a323424aa18cfc922f16042c189168933242448f84c7095e131476184991cdd247e68c84ad0986341c24c8cfc923712e4684491798e231ac2ad8c76921306441d5447b8b0a16043f84451877a02dc22881d71a79007e0e9801e8757242448b847b1c720eac2b285590b060e745fc43ab9212245c23d8e390756156c1ce8bf08757160c1d58c6c88f7245c71c890912360eac23d491b922e06c40dc81932a723a9a48bc909036206e40c99539015a160448689171c76247c48d83ab18e5247e2c085830756323248dc5810abe30d248bc909015a24342c08c17121a11ec2c085830b0e157c533447b8b0216142c18c83191a) (ReplayFast.packedGroup 6 0x163607f86db1b11161e2ea92848427419c1788213236516160c281c48b0700fc16745818b02160c7f084c31f85160e25584ad1f9116067ee8fe88aef181c1cd86ad0e56173c3858244829707341a4814a8aeb07140b082ce8ab3038406f81f7038901960328559029205147ac45599df6051c7774065aba23c02007c00f00c9150e00786088a83003c4594519801e594228bc00f19d9128e007863e8933003c28b4497801e23ca23ec00f10cd060e007818288f7003cb274479801e24ca228c00f2c791126007897c8843003c36b441d801e1b2a200c00f24c90fae00789ca87d3003c65343df801e35c21ebc00f0da90ee600794888757003c3a240f9801e03e21b5c00f0e450d1e00793e08673003c9514317801e23e217ac00f0e6d0b86007860e859f003c35c40f1801e03c2122c00f0f4d071600781c4845f0cd41228cc32bd108b600785e90d6a58f2115c7ab2ab107f60e6839f07720c5a0fbc00f030a1ae20e7d29d281d070e22280511d1211ca0dfc00f00ca105a0dcc00f03da1d743b186610c1e173a041c5bf0da60ccca1e939a801f003c04141b1807a55220cbc3570b3504ee02d824b272d04b62368b6081db16fc07641058bfe2002076c5b70c55039e32f86b481b735cc10040bb84be1f1205cc5ed0755014e008943e801f06fc2c085850f3a036c05c812d001e02ec073961109b607e4198805306720d445d78bb10a3207f2073c5810b0a14d41b540bb81ce02ec0fb40e7825a003c02980b90f3a06fcb0881f90662023619c83511755014e2c085850a6a02e4167400f8172036c0e181bf0b0216140d881b901ce04ec00784d70459003e05c813b01b61284076812d00a6039cb088225011a0bc46f581030bb2160c2c295371c3603a4170879d037e07e419886d105b60dbc6c683df006e041465981e51c221a8caaf8843109a384c944805524ba097c007408d827602e43ce81bf025a039cb0881f90662014c07685d903ca023406d84a10b0a33bc26e8e8724ee384470d8deb07b21a8c1ff86c9108616a470b413b81721e740df812d01ce58440fc833100a603b4112808d01b6073c67784dd09b649dc09d871b05ca37d401d8d9881cf03b407382fd01ce03b40968cef05fe0bdc1728e0b259e392a073c12d01da02e471680e719de065c1798dea832f02e47168305259e383a073c0db0172039c08182f509ce553c6f540e781ce02e4716812d00a61e843c7843f1c321abc0cb40e7825a039c67781cf85fa03b2073c1cf2abe03b409680b901b61364aaa80531a3a08ac17f82f70842039a115c0b9038606fc0d881b91c26386c347843b0ffe385a0e7c0b901da041465982ff19b5039e3cb878f087e039a076c0ed020a04b46528d37045616042c294e5080103b6082812d00a6036c25085d7045e00e465280ed07d6236c0e740ed825a33bc02980db2c22136c0768d4e845f04b402985d701b612841f88849116a073c1179610839f02e4696812d00a6036c25085810b06358c38b81cf185a30cc2ad927485eb02e417382f51c5908be05c8d2d020a329409680530bae036c25083f1108a1f2c4219289011a08bc30f955f1a760cec10041058b02161429a812d020a33bc1a3836b8172070c0df85810b0a06c40dc8b7b0d1e353c17f8ed2868f04b405c80db037e16042c2879d2c22136c0fc833116f607f2082c103068e0414aa781b1037e02e40e185810b0a06e429a8b7b1bfe0b9c3474105817204b406d85810b0a07dc70d81051cb2135c5bd8eb2868f01ac081812d00a611e40fb961104620d1c29d836b025a014c06d87a10f1e16042c2853516f6138421c8ed10d5e3aa434a8ac686d704b405c80db0b02161470b81051ca6135c1eb4347817204b4b0881f90b06095c54c42e185c20d1c67a82f719f10d1e17e83031c1d0b866968ce105f234c2096d25f017206fc3ce812d06620b820fec0b9038606fc0d881b90d1e07f46a742e1838606fc2c08585036206e45bd8aaf0d1d0b3e0e181bf0b0216140d881b9045b2dec34741fda4ee04ee1728dfe825b04ec125812c827704ec9a0413f868e2ac209dc5e9027d04b60d887a103861e3c2c085850b0e038c09686b529962dec754412d8bce070c0d880e30c0e16042c285830b0e18a45bd8667198e3aa46ea80d714ce29a42ad8a6e817302e409681f902761074029412b807e045205cc5810b0a02e41168b7b020604b4167812b24be1e5c3c7882d11fe07f40c880e78ed6039a116c22d025a0c7c1248358845b02e41b59555025a0b3c303824924be04fc31683e9025616042c28583105a240c11684ed05c2307a1b5c12d059e181c124925f027e18b41f480b90256036c26f954f01ce0dac70582eb08430644725436b83220daa09fc0db0b6e04fa20ec12d04920b3c92f80db26822b6c09fc5eb0bf902e692f812d01b602e4029813f025a036c1fa958487d31e5c3c7958e8173497c095812d03f2036c2c085850172138c5bd954f105904fe27485e92b0904ae09681f90f4a1e5c3c7812b027e1b7c4899611251a523a09fc12b24be036c69b813f09c602ee23c80ba827f497c6a7812d03f204fcaaa841c8257036c25083e924be04ac2fe85b71a9e358c2f083eb109222d42e286bb0842112402987150dda35ec3a3866b1ab9112606d812d07d2497c2fe85b70b7e0924316442181b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x347da44818fbe0c4c185824b049a53742508e81087e07941b6843121a617f48f7436d8502473a185c31329ba0c2c26c84dd09a60db4240843f0a920bfc34746bb814a1a62347ce810d1e0a0492d468f8d1e0a0492a468f8502490c21892588a9310fc1b694dd061613741898549050249322a4c2ff06d912061b682ff06da537418584dd06260a0421f843b248d0db6a6e830b09a6137426c84a11d02120421f843b211642348439083210a422483a871909da162c35e836d1af51206a6e830b09a6137426c83130fbe092c2508e8109024204854909f0a924292240c43f07ba1204849907d213a3ff485384450d7a079c02a85ff0c6e176c2044481887e120483d907f20ee41e438c869b0c6e176c3a786bd1af62e5432d4481887e1204847883b2135120624090a31ff6079c2fec5ff0019120635e853b0e3213b4240887710ea214446a8d7b252e3a748004549a13210c6222854886170c4ca6e843109960c2c7b1843f05023f7a185ce8129ba12843ef824b0862135c21d830b1ece3d747a88f6d1ebe079c2ff800d087e3daa185c3130616010421f828104fe3df40448d111f7e06240c78339010110c618988150fbe092c189830b10ae537435d843f09421a3c02085fd08611a3e10e8f671ea23d947b1858b09da155c423862310aa0d1472145498a92162c3478c0a90af1aec18583130fbe01047408fcb0bfb092c2fe88418b3e16740d6878d0f860aa452145fd9d0217f235dce811ab21aec7e782ff1eb91aee18986bb1eca10fc21846bb9ab20c2c189843f0876210435d88470e323fba423d48528d630cc0be882490833d847b68f5f10771c642228c0e86170c4c18588159ec210fc35dc2811fad0f4e352850686170c4c74094dd00820f4caa184d10e8210fc052843b061606cc2a8857f0d763d9c7ae8f631ebe162c222853b18a11aee35d82811f991aee1408f7d1fbe3f4c0f786a50a9115fe2188f648617141c1858b7b08630a047f2430b9ece3d747b2830b1ec50f4e1e9843f08621f7c1898f7d09df038405280df00f6092ca6e85eb008207bca8086990d7632ec3f681c50d4a03dc2bf8c5f09de1cfa2bfd4710b7a14d49d4862888630c4c3ef824b29ba12847408f671ed63d747a88cdd03ce17fc13b8f5303de037c052843b01c21a647af80f9001a3d8a1e9c43f1eda3fbc189c7df0496093474094dd00820f4c10e857f102a20ec1898ff3217a0bfc865436d91121492189c4d309b2087425085eb08620c4c8a3913f229245142c584ed0aae2acc292431389b2134c2d8836d0626201c42b88470aae0bfc815436da04a0bfc8bc4313843a0804189836d203a0bfc89c45b1a05a0bfc8cc44318e821284420885f0b7a17142e486290cea02b4073878b0f7e14145bd9173228e464c2d88201068a10c4544485f8e82217c432820122e61c648bc48658e820c4c432913306db03cc1b648658e322dec89c850503e20fea42fd1472292162ca5389d307f61412420c80710ae211c4209147227e155c8a24847a33245e42ab919090831c64816830505d245649679132907708742bf88151f0220b67aa82ff1f2d2056250954309ba13443a08f8f1ede3e1c7c08f911f1a162c2768ac50aae188c42a8345111a14921e9d4dd0fbe09341e9857e8bfb02045bd80590a0d15fe81491431f16137417f918a87a715fc3ef85892996005c12694dd1d0217ac020808125661fa41e9865f01ce1e2c3df95a90e6e3e3c8cb84dd23261d3c8cc43d38b12532ca358625002e173c2fe83d316f6451c409c91d08d21d141ab8abc8fd353742f584cb0a6a3b943c580e707f515fe3f494dd1d021f7c126857f1026532c312824b0bd60104a65801701024acc02c840b06620f4c3c580e70b9d102e2058bd6902701048a38f81227e134c8a284ed1842141c09b80808aff1f7c1268e8129ba17ac30a804100d6167c2ce868f01024acc0d4878b0f121f0c54a86290b7a15fc2698553086e03748a3913f228a15248a040dda90a24743ff945506ae0d0406e8aa88fff2f3c2358bd88aff52147c78f81123a15fc2358aad17b11fa600b87df049a3a042f5804125163e043f4808125661ffc3148603152a2aba3ffcf810c4a1f0c07385cf07a62aba3f4d28b1f0e302c222843b1f111f7e3ef80868b6345cc86285ff0b611f7e3f48741087e526474080590b9a015c02d87df0036594c5bd826d13fd1fa6a4c8e8100b2173433bc631275214d2073c67701cd1f868a3904d043e434a2e6d4dd0bd6173431784cb0c0614323efd2a12bf60aa23e9c741010d0ace89182b28f4f0c247dd47a5861248aa3d0c3d705b91e765278bbd08d22f023cbca3708d22d3a3c7ca4b08d22e923a2d5b314a51cde5378c1108d230d2393c73d0aa91c8e8168f8f05e244ca2d8d197231a45ec86291932332079c006c5db0c6e0f7429d86bd115a16c442f87cf00191bb6052802c8daf0c0c1828f968dab33ec18482f123711b4e17b82e522591b2e2c583428d7f15a42ad8b108d77029427180f900591ae60b586af82ce00b2307c5eb0d46010430746a38cf655e22e6d45d0b991a5e0a1823f00f11a3e2cf859d03565312337c43d18b118fe97b92db2c1918b60ee83b88c572f844888f5a8c1f2264b0c46098f161e6c301953c8bfb0fec39245cd8bd618ba2d4c36f167d166e031805f0389) (ReplayFast.packedGroup 6 0x1fa62eb8dc68fbf1f7c1a147d3a0ae09d48044691844e09fc13982810fa62914348911928e216f42da95850c5e18a4873821d049a09fc140827322321a2cabf86b50f7e09fc140921d1e8a013c0198273223251c432585bd122a485c04c8e4701a601d43ea87d90f8e21b474e92112baa077423b922d280e1f7a348ca4501a61f4c139827f044e51d421f910b2a4e09341248f190d2242ca30ec5d90fd218723e9c7d328ea204e35993568fa72914140827304fe089c88c83ad222e10fc885952726ae204c129866f0fa5204e12390b30bf632dc3f4c82311791f7e35f8b93055a2f723e9c27304fe0eb488b8f1911a24432348c2352729163e18f950c86ab136c37b4241809e17ec6604227844e549c2c7824e844f0d5448a86910fbe416c5228227048255fca3882950b7a417457a87d320b1163e1aa89150d221f7c82d8a45048241749ab8c592caa163c82c47df948a0d5434882810fbe549c127891528ea485cabf921d052a59549088445170e0ab45e747df850229141aa89150d22089c12094752afe51c490b82950b7a487457a92110fa7111413387de8b1f163c15687d28fc300f402d85248fbf2cdc5a247cf860241a2292d471013216f4292826886ab1a44113952706aa401c13b9067087e415c52280d30f9e093c77e803526ae1a2c82e866f20b210f40e1905a8cdf19bcb2a47cf86aa1a4480382410f9e04ec7fb82910fa72de4550835717211f3e1aa8691200e291482e80e104ee419c21f90572a4e089c83282510a8e1f3ca124547a0b2151c21e905a8f9f595404b950c8eab4acca32402b806a01d401587d48a8f175c6688445005622da1aad5270d22089c01282730502363c88c85470bce10fc88585e5148a0d541278f190c0e4d5c35586ad0eaa5954a12950d18b24ad432083d70b9d0d56522869104e60a0488c854702760eb49ab90b3087e442c01d85e50e32443421e910f06aa3a723aac0d31ce644322a3c69104824d5c139911702fa1adc3e187550a8e2e423aac71b0e2e444c88d853709b60bf47bc472b8e560e0a38cc66f1d011a4612083cb0d1f29345ed467785c2086a2fecb83056230022a4c0250c4a179c35683470b9d1496012802d0436059c168838e84cf02641349471004a00f403d87ed071e099c55744ef81e6064a120c4ef04fe09d4141900528ea414a11fc0f30059089e2778233044e08fc1208ff71dfa04ec83244efa08609cc140910528ea470a225c74f0eaa4582218cb7b13fd0db61b68690845b08b4085810d143908b6512810714590376362876a80ab0bf41809034801b03740068335090e015411693a9061614d2116c0dd008208b49e285fc845b037402a801700821fa4040405580aa040c11680dd2cca112c21f87df001a0cd424385eb008210c495985250a9110c6b32833509de27fc5bd830ba9462aba116c0dd2cca10fc2438e8129ba17ac02084d1045a2dec4ff843101124c14a3885c5061510c621f80dd2cca010474094dd09a208b45bd89ff0132003419a84870bd602b4218444b81ba10fc74094dd0082112caa184d12cca08b45bd8609a49242441409182889710fc15980990fbe003419a848700aa040c2f5804109de10c62928aae84cf0b44133802c81bb17ac31486030b862e8421f800d066a121c02080dd014a112a06ec6290b8616f419a861500d610c450f80dd003a0acc43194708bfb4acc05845e3ac3618a22e6c6250ce91526205881328d5149e39e854e845b141c28281bd0f161e4c3cd822c8a4b005c3548331086212063c5879b0d6910c621880590101112e40f8aae88630cc43018628801b0034204c24d06c50db61848c4686272ecc8bb4141a05e43ec13d919c801b3a04006821d293201642e681410cee021a0a0c00d043a52643e98e8100b217342438b7b0fc103a6304850c801b10ec0a080e9090e0154a6e8e81062600348239141050210fc8ed400d887e00347fa90d9050242f2006c43f088a079c2ff8309209e407c006850f0bf900362509053209e413400684cb20950c4e89f843f062503a6243843b01d10c2e07387bf0de903a60748141a286412421f828123c903a674094dd008203a489f914f22824524aa184d1228e10c48a240e980020154a6e84a11d02010418591dd238e433c70a91d92a8613448eb91d50b1613b42fe80e90aae188c22588550f9e2234241852b0a4a149c29f814117150c2e74094dd087e0c4c1b6830b09ae415414091f886db413c14091f286270db4822430b888a17f48f782812099015674094dd00821f7c126824b06260c2c02a8409087612047d58fb31f6e550c38c448189b2137426991f123a247b48ee843123e910267d684dd23cd015618587df04960934a6e84a11d02015421d91d31f5a43448e484d303ce17fc8f091df001a10fc8f2405586160c4c3ef824d00aa102421f843b0502476a204c43b208d015618587df049a3a04a6e8055208a3d6426c84d3209a413c218904a80ab0f7418587df0496093474094dd03ca178c24085490d7a473486a8445087e01542ff91f30c6e10222a4cfb309a647aa240c30b06261f7c125824d1d02537424085490e32134c8e5868f23d117f62c585fc8e333ec47d4868f8b1611142fecc0b0e8221022a4d28b09963eba240c7df03ca0c2c125824d29ba1284740848125163dc47d485ff087e)) (q (ReplayFast.packedGroup 6 0x2413a82430a7a02bc0da81ad00be0a7401683471e22057c93c4243800a19f464d942f0b8d084e14881c7887e00240e3868b07a23bf482b905d20ca00d406b85d704861f6c82c82132ca90f4600280e7038d0a2e40a83a507462c620e3c651001200140be854d1dfa417483280d704861a845358b5901864df497c80e304b2096c6188bd9038e0cd414587bd26f60f422a6c17d0012001499e843d253a339c056937d25f214c424293870582572c5eb8bd51602157484945478012428c14190608a7f193421b84910a9a193498c84912ada0e021dfc0090a8e0efa29ec67d004a4c4c00c87e702c60d1a277c0250186006433e93730e9a0d1c3f3431781320c5ca17439b8cfa326c01e8853079200943f3851702ce1aa407b839b07021e2435b44918132193498c94bf086d121e0128209048e002c6fd4485962a120e1d18bd888530174b2a8a9a84ff36ec1d183a515ed002e1e4800a846f29bc1d28a528427110c68d8cc481cf31346fb400b8bda21fc13b866a80130014012827f04e60a040049119046e039c061800b21ce0aa410f813104261cfa164c795004a00f4070807b0fda206c1c0421381860aa43ca80991976511c1099203008a00343a680e3070207743688ead1a69084e873944701a60a3c2f282c9275a3d12005c00501ce034c11b828104fe09cc00491190016480c90e84871e8a52d4019843b253a485cb2a9211088a070c1608bce80970034650860e8017084ca5a8f450bca0a7c06180d3243a038c0e384910886118ca1284eb0bca391472484291ace3974916922910862114005804d00960e5443a886b244611c423984ab090612142c886930a7a14fc36092908853359c91688450b16334a073c237050209fc1398009223200140739447243a13bc901800d08763d1490b80d7267a298cb22842889df439c10f9447051e17941648f45009e035c72e42c99d021e6490840e7853a0b24a5a8f450792487406b80e7240610ec94e92172caa298c214c4452421039e06b80990bca039c51b831704923efc34b91c2859300f4125932e846f001411b8d01085108de214828104fe09cc0049119000a48bc2ec823704263d1401982c924063d14917921d0fb6484421d88ec89233974b2a805124210b2610980d3245e08dc90e86a11e8a48bc1478cc5109a211440c87cb059218841a591c309220d72109c29d0792016c07083ab1f7e084c17e91c288530024359933c862f026418b818b00c60eaa073c0b1285e00547df8d3505fa0bc48e1868d2365002600280e70c8610a433e87e7001213bc98292a10a9306d42a482bb857223dc5a142b985720aec52944ef8d5a179c04c87e70cfa190c1e48025053a181c2bb85cf083a0f5c1a381b30e9a0c5c5f0422797a20afc5324009800a10a433e86b70f12039c3f38009254206d41c0843d035a0264982843f0d16190c13f828f0cca16949c3822704a613bc86d92011e7e17649fc44ef8076359c42687dd09de3d0c872921b01ae013c03a44ef8fd217cc2fd956d1e16437c87190dd21c2035c29d8a3c844f009401e946509de218a03fd1c506123e9a004c429000a19f435b87890f52039c345827f051e199421e843f253a169403f80091e86486c90a803301ae070cb2a920e8013176400491fd1e7e00cc3ed965523f500262ec803b0fd2359c2d385f90bee17d4421884d109e2064b2a9209241a481c7198f4101ae397403c82c90012013402581d3044d01fe04c87e70c860f24012803d00b600b40b3838105ae03dc2e785170412038403f45a584fe087415d82370b4a480490d92151942359c9078845088a182a348cb43057e28da214c005267a030c214829101ce02643f38005267a190c01294430412081c39587a70e9a1a423d3c0990fce0f2401280e10fda1a6428b80f726451cae00280e7267a510c1028ab90132009410380ab005a100c2f680c3079203841d5851701ee2f82348d323015619a401682d70b9d17863d3921e8b4b08dc11a8f4289e30eb4214c17d05510eb60658a1e8523179cb1142778ec61072113c4f10851039e139827f000a4c0421e910f01ce4dcc7bb9655221a0eb42228a63057e2f3a0fdc5f90fd1039e002933d02fa4df2002d3570d220014113827505064064a3880990c96291405680e72752429ca0381fa844f1a44002935720ce09dc80394710132192c52280ad01ce4ea4a03906303f71efc3ef4005800a1a441139475087e1f4c0fd8275148a034c4118ef72a4e087412485e11fe107fe012872a83f71a4421f8d2728ea1f4c00293570c2a089c8038a4501a6210477e80352a4e087412486251fee013c148807516f22e443ea928924ba07fc0fd90590b4a5754a9981c703c212841558a28908300141138823849a549a2f0c04f0bc1204e3fe94708bc300d403a87dd109a39741f690150bc21314255901b1ea6232c8084005800a204a2a3c27505064062002c0050d2251d421f87d31a4e29142a38275202e3bdc2eb80352a4e094c34882751dee090c11383ad0e9a1f6c80586112a1a575418f81dd071e2bf22a3d3570d22001477e9475087e1f4c8328a4501a6401c62e8ff704860eb43378546800b291400280ad10450016a3a83ad0d2210fc3e9822720ca401c3509527043a091c7fb8291000920ee82d844520b1208e40a83a3055a2be240ac3a91601) (q (ReplayFast.packedGroup 6 0xfac00441318bce0ac200cc82301860f2400c85210016001441887d303ba028c0c480a910760aa498281309077181c2cd80089063030c2f395d926820aa23e9c823003200143e99442826304c4abc47d38d2e4702160c0df01e21a62156c5e90ebe11420a2c6070801031e0568eba810b179c1a9961b0ece1d842284019801602142f387d3055a001441183c90186339c33587670ed21d841f480190582092c063414380ca0a040a18144810b1f4c156800b0582092c12687d10109208e3e993568fa3029434c80df01c20f1c40194590fa2071240dc85d19ca03e2042c7d3001605f43fe8c5f28e2021436a48198a6e52cc0a9811f076d0f4666692b485831f4c16092f926ad0b060be87d3000a0e1c45483d115464d5c62f820503f20b023efc60528b91f6e32783fa8fa702b40028ebb015a1e9e0be80050d2e1ad23b6c7930ed90f96959815f2a7e33920afc03d257e4acc0af42b1894619aa156c3e505620ab23ccc0a310611db632783148e570294352470b8fda1a940e242ad87ca0ab44dd46b18f7e1ac236ac6d5221209cc82946d585024f1a360c5ed19be19aa350c6690cc20c522e4c167038a03dc1c245bb8b9216ec3354649a56a5092005c00b0c92291234dcbdd0dce2f6a324c0ad0c921acc0028ebb0c911a5e3df83ba8b971e242e5469385a21dda348c537055627fa218c535086119260059356851f0b842004219aa1606b45a685bd0801002e10c800b051e4dcc02d460f862a0912109c01b04250af6838905484330a3c10c86b2851f002ca2142198c1e199c00588e3015a00141d9836f0c1e002c321866711c64ee433480050ed21d843b3828f07ca0f240be8d0b048a0b8418a85cf04322c1c02982bd0a6a0eaa307c00b000a0eec056805a8c17143c5fb421985c2086223fd2d108fd1326264906f098e41ca264c4c5099242a22fec4c50b01090e2c084c9266d002e0058c4d0485084e00882128b232c1c38685ce875733ec36a95612149090e2c88b9d0016090c2c883ab1739169e2e2826e8b4b00141c38391057e2ac45eb8b9f0e8a52da2c8ca6100090e465118a5314da0e44525457783aa28822a6c42109cd051e538846714e9050e0a18ef3028e3d3a2a4c0f9154d145e6ef8440862b1c3c38585ce838f1924122415f8b32057a005d33d02fa317c1028b9d0412347c0fc800b000a0e1c0e38aa31152478c18a42c185820c565d4831517b10b061608517173d151e7d082aa813b0274152453f8c86173a063cc5f0f2a1e6c03d807d01860a3c1f283c9018e038434c881b01f21b721e8cbd7058230c2005c00b26790eae1038a1e82bf0ce450f400b851e0f940be8c5f0412030c673800b040a057c0fc807b26fa0f2400280e10fce0eac1b78005070e22a44b189c70d422ea41e88bd88a7b0a3c1f283c904de1a941ba81c482bf4cf4129820503f24be4649815f05822f5c5cf8ab117b6145e47493d089e33da451a8abe890f1d843b3824487a30c5456343cb90421dc20e0c1af0382038a042c085153d0efe01287ed07050eb601a85d71d8d0d1e056828a868b39e445d433fab7e58220e3c1c729390aee60b8c9116190ae648e82bf154905167da8f3d028a47ba141c099197d08de3df817d0d61050e0a481431fc9064e0fc8ca907ae0ca425185ce810b527416085fd05620d145b9405b85721a42004c21902c21aa40e2400580b60efc04c8005068e064c0049447010a519411b94cb04870eb49504237807a4e4c3c68a1f042700744294085800a00240c9805b077e026406193051ef60aa416494428013016c0c980090d66092c0d84009832600f402d80090426021482f421384260024002944317b208141238ac717520cfc821421380b60024141944317b2091c1e5905283270d1c02d83bf013200240028193288e084c99e867d25421acc0cf86b5057659143df948d0c4a08dc29f82431df90d1e02d80091b5d084e0028193288e016c01280c3260a1d3497c8c931ef60aa43c6879502621cfc1c086d10db61db4a5f805b00120a2c833905d0d36572cb058c31158e2c54024c7bd0091064e02d83bf0012001414f81930d661ad43df8213057208dc77e905d01ae29b45298a37040a09245258341208508de1418f05212e035c11b4213800a324c02d83bf0e9a034c0c9829f0d6a1f0c3df878b033e1a2c004828b1dfa419c82e821304ea415c21d855520c64a741a186bf182109d62ee8d1b1171084e02d83bf0132002401284432caa20ec3268437092202aca5995a90a8d064e99e80051926064c02d8009000a510c10282490426419c82e90430d365272109d44304920814141848520a6071e1608aa48327016c0028c930012417c0afc1f9288612145ec8ac7040a2ea418a8c3680b7001402d8d0109e2001402d815f032619f47bb93052542190c2a487e68327001402d8d012679057e02d800504a6057c98282bb2541057e02d8d050009045e0da81ad0325016e002815f00b6071c2f3811680b7016c50f937301c20e6a0e3c15f00b60024002817d143e030c67381c720ba4194a2184870d4230da0e3cc9b007a214c1e480e126fa1f9c28b816701ee4c8c6fb415f801200140e385e70c0e084c35684ef087a4a74b22815f1dfa4174121c83b01ae298a0afc6ad000a19f41e48607004a19d420e83d70842199c64d85e7087e) (ReplayFast.packedGroup 6 0x54cb22844304ea0eec8a84153801612f4b2994710a624c149a085eb013247043c593a919c602acad486630a6a14dc0a985168cc7002cb299471260a47043df81b119260a2c00283bb22b10e4e005965328e24c140d88c9323821efc1dd83928c3b47043df800b260a06c4649828b000a0eec8ab43eb800a0faa304c00b26e604ec01e878b11de07fa1c9c0051df23cdc1428f2a81cf40a48ab8285231101ce0738392800f1114239886910e6213c3ee800700e516965a195c716ad15365a1811b16ad149689d901f050a453224cc00516862d5c5a78b35073a4baa1f5c54d22d90ebe00295e2805740848ae8f2b047a00aa1d6c53522b10e5e0028d871bc209ec69041ff867a07ee1b0830e81cf0e8c1d783971775031e402820080170eb400586b303f6094c0fc8ca9018e034c345821d087e1d342e580e707062bf40ff81dd0c2257520ffc00503fd039e073947483ff43f40ff8279000a43f478d90f31e2a176476343ad843a031c0fd800b04a61acc002868b01a619bc01541ff9df240941d69022805740848ae8f2b22a617640198ec68017002c0fd80c701a61a2c10e80050c4a092498283eb087e51d43a681c103fe126415c8afd03ba575421e85251fe63be48019025204e408c027844500551496002827921ea43cc78a8f1b038512660029021217e3cac9ca915087d7002c12493050c4a189c0fd80c70d16087400295232a0255fc48a882518b21ad43df8df716ee1d3401280d322ae408485f915f1e56455402780330386454c98f801107d62bb48a8872722b6126436591588933550c9458193a2c20c247c1400b83f6031c012821d04b2093c313862509321ab435584ef0e9a2ddca3a81ff0a4a16940c9865f001516962d28afc8a4b1ab4355843f004a0014810913b1e5645442f2852503261b4a292c0d3011a01e224cc1fb04b2093c063821d000a548c04c89470d6a1efc24c86090416081429280a90515182600284992a4602644a386b50f7e0a2c2d2c74d03f232a40ee8c93028912660699157204244ec8af8f2b0bbe00cc24c915100f20d44a6d449981a61a2c21d8c5922aa59540e1915284e7465c142902c83f701f403d80c7004a1a2c10e800501be07ec35985cb087e1694123930528ea43f41df835d078e126421e8c5904e62bf4810861d22a116960fd86b3087e172c06f80e100fa01ec0638025000a09440fc8ca907360efc2d28499087a3164b2a8afd22ae40848a890ef22aa57f48a945a5800a4dcc0fc8ca90b96506c33b87bf068d0e6e1cd87e083f7031c012824d04961f440fd824b260a51d412680c70aff099c557830a87cb00146c382791a410c2e002901f04f243b215cc005205209e487b4267800a506a0fdc24b260a093406f80e100fa031c01280052a460ae4a80809929e6099ca6191470e162dea063c3e5018e0c2c5bb862703f602b41dd87bf27724a9435a84310d221e6cacd95930e2656aca56454d800a43c2290c4e70a6d0c2e18583e5818e1aca185c0c7049a07ec9b9813b27520c3c1858430861f001418740038f7e198c00142c18bae174c8b642738be617ec2fc8417218107ee13994750d164c149d481fb19263aea0fdd4750412030c04c864329fe07bc10e800500fa092c07082c1087e14f4a828b7b0a6a45cc8ca902d236e07ec8b343ab80723d521bacab72b922ff2005c32f00161e2c3cd927c84e709cc98283752382324c34b437584961aca139c6b329e60dbcabf8273049a09245bb86b50f1638a2139c2730d650afe07082c084e707bc00295012afe0264a79882506de09cc03e824b01c2037c15c86990e1651645bd8aaf228d09cea79836f06ea540412782730f161efc1dd8b7703ba0cbc0a242b980fa07bca80957f013253cc07080df104a1c2c29a4273aafe1ad20a1c4492a7d0016002815e80cb1904404405baade06ec404400b862a0cba002c57f000a050c0058019a78a3aea005c00b000a00640a186ab0a42326ca9f843f0792016c356853703c6050c0058019002e173202dc01900b6050c0058019000a1aac2f380170a42019412485a5013a15347bb4065800a002c00c81430a421aac64d953f07ca093c10283ab05720afc78b827300c90eae002800b0032050c3558521193654fc1e486252cca1ab42f380170c86388c1bb85cf06de2c1c20e8b7b075516960dd92990551050e0a1857f8032016a2a6c26506b913d61b782db0b8a14c2132c26506de089e18a83328287050c0afc0192679050e2908143000a00641e4815e828714840a187c32381078e20e854c8287002c29086270c4a050c12492a1288e3ddc0dd897103c614d429b8227099603a2113c5370a6a00141bb82271932145a1c8c71106b9089e41d853483c7002c29081430492511c31292a112e206ec7bb8335000a00640be8c9b2a7e189c00b81e3008a1ad43d4878b0f7e56a4304822709ea0cca113c019000a0e1c2d280d70721078e0f184e909c21b3c37a87bf2381078e15f80190556089c085857e82871e9c290824f040a050c10381e3155e1b520f1c0050a6a00640f1817d19360f2400b829d015e1bca0a1c005003205f464d953f02860afe00c8ab1057e288a41dc3b306ba0dbc62448318e222dea1f2ca1f07ca017402b84630019208e32785ce8fa70514127452180322912158c09f04dd00260ee81890152)))) (q (q (ReplayFast.packedGroup 6 0x2174818419383264082431cf8b10bf0c248c5485d9f260c248d144278632109a307c3c70c1d215e2b385651631084e1098b8090ab4b0456b485389564942428ca8f1625130646f831b0982467a423c5b70cd5125624a95cd22961c548a7412d9472336451c88eb0259210630d846290771cfc154413f827e4b82157c7b7055d0e4e8a190bd227e43b41c991408a273e4c81882f122690c5ea858316828300140a04313800a0c4a0dcc66903710abe1ab82ae8043144c0104833800a56c2294c0050a51086614e82188b9b207c2e640838db6020a090c7b702410ad600282b4904b5324431446588ca20ca13ec00504f9208e002952289cb171427246fd87c61bf2144c00505110a1e0028286851b001414646758cea207e0038016805707e401548198d7e56a21e0c3c1171520160e99546880f0ec420347e18746357a0cbc51b032d1f6e00295e684234ad4108956c8fa30c0c1828fb684e70014139915881a303440e247a7922a11023ccd025204e3fcc814839320051ca67c2902305e244ba31dc007002e18ea393d16f20460c247c24719865e0cb4354470d9562041c58045fd895e17f491b43998a6a0e6429b470b8a6a56fc6b5432b86560cc40f883148de70d445f746d586960d2456c46d386922b22365c4210a111afe4ef940112551a7e07d81c48d2f3cec875469194ee3ef483082f1235d19de3d88ad3119d19be35285088aa312242a8463b8e26208a316c07d0d321a9407c850c84874cdc121888f0b01177627080f90d3d164698f8e8127450db62c882448633040c1b6423583a608ce1d08318844303f480f8efb04523fd207ec0fd044208d41198f088153028c054802c89df367caef445b877618b41da43cf826e1e621cdc3bb22750d1e20e94f485c32b4c5d142758f6e0f3a0e0c7930fb506c622d83ba827705840d8402b99520b82005cc49289e35aa003c0070cce09d4003802b02760704a3a8df70015070635685e7260a181c277400b84ea001409d8007087e454401591572042002c34580d326e643bc31d85e51e5607040698605289e575485f81e103ba088c02785dd16862d5c54989012a6504ee003802b00160e6c9b9813b068e4d1c301956b00b2230c19e836106150d1e1cd93730276001c13a8005068e10f411243478e32001a112d0ef22ae42fc8a9839322a900ae0038225068e51d46fb930504ea001c002868b01a619bc0154347844a09d400580050d16034c9b990fd1bee4084795802b0bb200cca2781ff217d08961a38007073610fc13a8005007a002c34591512a920892331c34322b508960029021044a43f21cdc0e104ea001ca3a839b260918ee21e915300964552309c38104c61ca2304c58b22b1089611290be86870d0c35f8b190aba30ba2eecb5d16ae15a4578457196ba0e945a142799c1a362c13c8d2a8a2f0e0c0b387a106fd12f61e386a9005a071407d8332869b15a4586422f845e52ba09fc34d027d12669b5853488e71c3430943ffa27a45048a4912b228a0ffc80f4445a2e6460c86290f9072645ea13ac0ad04e90d6e1e281c484eb0eec3338007800e1aca120c00527323fca112c03b0bf608943f441538bb200cc0a941ff846209020d8c6b9076d054e11e8ec680c7179411193ac8097111423985711ffd002600295da800f002c3458adb097a054c9b98009008a1f8c2f5804b015a10ec9d4862f26821c4c30180070362018c80c900120fe0e4c8454063800a07fc05280d304ea0d6c0319125005a03948be803303ca573c1ee80930f8a1f54434807508e6088c22290e886b7207c19e90d9239e0e4c8ed4275806642ec88e911f0446070a0ffd0ff1e263d1c1c98f488363492c7a69121166a2bc45ab825d0ad22d041ef8b5c800f002c00485eb26824ea43f18ce3087602b4025815326e61a2c0698007201a06c413a80051fe60c4c0ff902684eb0014801406390060d82003c27b0bbe018c0198275217242d485b80510c6e111400381c3179e303c585835b1816148c4fe427584f6088c24c40639e423c747918f1f0c6e1114585835b0ad2302a004c005001240cc0a983eb00c6054c00593410bd20024002868b200640d431c8274872718ec0ff435bac0211ca13ac141042b1774261874f2c0507fe0498445252a3a72031c00b02a612041ad8b77118607fa004c27502a64dcc005939700be018c00d944f19c607e465482150c0e0e4c03584bd2ca60014a91874d26be00240f08431196219dc2204275872609d40a9800b01a62b6c00283eb21921794027822316b654cc25086e929ea46921c9c15326e60e4c09d83ae8727054c1d7835b8902002c01e84bd07260d6ca4986a911850d6e005835a872700f40a9800b061e182419e86b50f3623ba13ac1b102a64dcc00584bd2ca61a2c13d83930a2e198c3038215289e4e5c09a8ce30036017c0fc8ca9289e0014069952307d61d34189935f001209d40f08431088a32c487a8677903210da331c68b02a64dcc0d883930a2e034c13d800521620fac30ec04f04462bb228bc153075d0e4e13d800501a604ec85883eb00764bf442188450f8e21ac23b84730b12110c7408313256e13ac21841b18566054e005965328e2054c8e087bf00164c140d88c93051600141dd915e82a7002cb299471260a4d042f5861d23821efc0d88c930516001434580d30726) (ReplayFast.packedGroup 6 0x34e44769048878302d41e0498185fa0bdc17f8fc08f4b1e946d295651ec925fe22e845f0f1a0fba4bec3c70646128a3d2cfbd0f4a418220cc80908be1a0c20c44c186123be218dc4c1063646642639192926f4a74a27893692f7242c30d880880bf117422f805f0f9925e67b783091fe512d68c78f91096a467a4bbc35d255a2dea49dd655253a24ea4bac0f507a525be26795d692d306340c3833892cb0054a1949638bae2f221b9c32306e609124b0c90b08c5257e1e282d892bb00b44858d82925324a452e487390e63e3a4adc25306c51bf620a950c893f137c4a8849e882b4c0437e40cbac6e032c06784148dfb1bf4b2a85b3148d25664e7835c92af14b4a2643ef835a1682114c18b07dd087e114821f1dfd24a64948a5a92ab179c447862892a71d743b1845092a3546c274494fa2ae462c1829028929b13dc151471f8f6a1c7a4a5d2d1084d251625081191995250e8b2916f095a45a24a0cb09095e587249fc31f2a5924f6176886d203924eea1292ad2a1924e6193835c926f117c22e80cd2bd503462cd832501a124d627e934e8dfb4c04b2a86fd2c3e0a8a499ccdf044e0d72498cf4b2052461c11e8f2e925f55148cc4573a05e466c11e8f3286f70c84191837b0ae60712496cbd918720e9c58a492988ce11b452a4925987230d42338c10924349dc96884e0923f28dc5ac846d16ad246e2358be4922f245c122490b8192242a48cc61b123105ce2f0817310c904763c5811c92331034239486590ca2b7248bc02b0d11214e1f4929e8d8b1b143b746d9a8a22aec36c948686f707141bd86ae8d531aa4199462b94de30e42358c1084732db489441eb847207ac42984c30c55214e0f588532475244655f8b5100e2299244ac78b1129231e95687f08473356c11c923d094a494a44ac7930f360db20cdc3c30335145e28b82db1f46146228bc3830a2e06d47d1889490cb2194573484f909e231c1778d46918f46e417590a4909f48ac8d782f320c11fe63c9879b0f3e0db21adc35b05b918ae25692328bc317843159099060e3d822c0cb4316ba2d5c51b8a01169d11e64639370801f003c0e281bf019200b21e5c7bf07950f7e00a8b7087271124a17433d81e611e2110c22104ae04fc11083de825f130c3a7812e8443093c09f833d04421f0c3558d170f86001c21e85a1035a4a842c0947507250f2e003801707950cf6127884f0ff2052419e94a30a65208641092c4909f08843e186b5238255fc18747f9849e08843e196650a5a143c07e8007002e1ad43fc94d48da71c4c35a468f90120dfc066841885c31ec4170454da2c2457c3a7915a80d304dc03443ed8d1e0d2c369412f825e0fca110c24f027e08841efc69704ae001c3458005227a3ca485e914b146e2a4c0378ca2844300141108911228e44f479485370a6a00d425083df21da44f421e83ed22820e4c8a4884309fa213c64f914487bf36dc35685e70d56001c00b86430fce0fec1b683df06ee37dc89d422184421aca034c0cd00d108861278911000e594c1108005061e51c4a2387970a991d163a28bd68fd3245c3f48ab6922f0d441a48bfc92271cec1d947e986962ba21f7c111030a003c016436587de0d943f4412fa57604ba488c50f049e0522487c6ef0de2173a365c7df0b9e0fec365490d8cfa2092484ca65182e11a460249078bd653823bfd6150efd234651b8b43169e0f9c5ac414982922344482cd4d18f60eea481c30b2275240600386308827595420948958d3e0b720a4c8d118f623446a68895045e001413f915d22b23cac89d871b02922a7244ac84711a22254356859c908f04fc29247978f2e2d5a2d2d3db0b490ade9368381108e458207ec2b7044203f477a48ff87d2173a209d4a3082631043068330900f3894403420f841e00b247cc5eb267123de32b8c3491e700146f648ef83a6527a476c305237d23ae217844091d300148c148df8b364e5a46dc56314f5234609f88d12ba62356002914691a30014a2248cf85d24072461c0c3169901fe03f9042908f0bfc81046af8d3e0b7a292c0050a490e06936913a86eb34fc1ba437f8c361172131c37f0702098c35746778b8a211a25ecff9020e21420b5c16b097918ae1828fd88bc3178482e45fd8dca19da2e3c4671b0905ae011816b038915662e3862a86c31d8c3ae860e8427021c003821306c20f1c2fe94d906c355ac02c8087007a15641b04213842655aa1b0c8cf010e001cab582130c6204fc056803d2a92230c1b088d11f01230e043956b00b200f4aa488c30f161c4424c48d192be39d2467c08701c2167c04380072ad6084c04380070c6204fc01e954906c6257cae99146884700940c884228483090486448c78ebe0fa2459c6951f2922b60c78189038922a620184872645224e1e3869f28b11db63cd876c911f16cc9aa486790ce3d5234fc0f70d3d17f619e8db68b03238c950903e8487090c2c084c70bf922363dd94e291131cec1f448878bda128c3ae866a910b1a843ae817d048905ae199816b15d521fe7c284ab1f1921f69c38b3e90ef4d6c368835b81f603dc1ad82da90e70c24816405580aa407c7c08309229d21b618182f1225921ae55f8107161921a680f8f8105e244aa0e3c645038d20b6083814e80ab01544164867860e40d2109c17d042508461088d6a90cb0bbc182903a90bb)) (q (ReplayFast.packedGroup 6 0xd6a0d3c259029105763df85e90eba1974355827711fd054610f92e282471ffc529408f83a6146c3828357197901be109814880db0d5c3d987050a3619c405a81d10786049c2be81231ad220e441e88350fde22040d388af02a213e4047854501d60d9c036806f02b90fee6188cff17b10e5e00395cb1ff22b944288bfb29c5093610980e28277001cae5800706923fe2074c0a501be1264003882f042601f403d802d049a14d435283fb049656fc29b87fd072e3a04074833f01c21e2c3c9879b0f3e4ddc62f81c5027609b441143978932001c417821300fa01ec01685ad049a14d435283fb049614dcadf94471116503c2f48397057e139a2d6c007001a17ac062888a849b16b43428007105e084c03e807b005a1ff4125824d01be038415f88930d3e178c13689ff010a1a422d6c007105e084c03e807b005a12645bd82ab0d4a1f7c31485e90bd625421fdc00706a60fecadf87de87f720bc3fe85e706a60fec2d645e3800e2fcc6b6883a893302941098007093220bc34c4499a772178c0f080df093216843c487910b92208c05683b690271ff4491449983c2084c12581ef113e037c011807b10260f2462f8a9b0f361e3431684991f41204e0038812913f026434c4889810e052228cc489113e168c3c98c84862f09141918518853b0a7418b48878b9e2224298447389fa11ca1f3cc1917a230141f38a6490071f0433486c48f4f2d2c67f8b6e8f07570458b4327864e2662325cc0b27be2e32141c87b110d089e11380070c962ddc05682830bce10f421f811900a6560c4a88783123a0a5498f85e30052001c3fe853507f60cfa3c1c2830c96001c04242838c9602b411380430e9a092475687a70f060a0a3d3c64b0492089c05680431d5a02b41dd83b306ba1cec99a89bc8f07030c62f87831ef51bb67018c068c97192c05686ed04a60d74ab8831f0e9a0e3c0568afd136d1bb64dd83ba8c97089c325835d015a010c756874d2ae200143d386ed05051e9e02180ad022a03d408c8ead09b225dc4c446ed8f4e06c2325c0ad044e010c00393b90e9a04541dd828b01ea4dac14c87890aa600142e0461d84da09a43258dd0888b192c1364227937e26e411385e70492001c05280ab087a10fc48e8c5f28ea2ddc01280070ffa0d4c49186051386230400284448bc7001c2f393b90bc50a0e1418822844f26e44df89a50492271c012835d044e02b43b9861c844f200c00387fd0bd61bb411349c7815a02ac0528025000e14dc29a87730d4a271c30ec0d3051600148af9151217e3cac30e90208ddb001c05585eb1b822ddc31484e30c0a03fc89286ec938f17ac2658629138b181407449a58156078407192e50e9a26941ae49bf9372001c04289b914c22ddc4df89c38a1e4ee400382ab16f613a43ef85eb0c5126fe4dc8b7714c202ac0528249000e20bc4df88c10a22110462f891513fd23069dc85370a6a139c24684fd118126fe00387fd277217ac5d08629266a317c3028e3528e227fa25ec007097926f6199958903de200a4ddc74d04a60ecc1ae92711c3e0814a3a49b997fe1d4a4dbc005059926d65eb83a3162524a63b38761125126ce00394830a463fe22e0cbd9162a30ac2e08c3893630c7c1ad48058f76201204fc321013e07124d6c52d14bd26a627a86fc8ea70014213444b8ea6112c8d24751a33a1d448cf47d787b601443eb421f843e3c3214cccc905311f4e3e98258934f55148b049a5804a208c3bb828305a253ca2d2d5c50b49268e1dd8822868b174c34a834518c9268621e957b1011267e0f680670059244e3b589130ee5169e2d9962c813f027c1bc85a70d5d26763fc850c93371b4407d49999b6a09124cbc005227520561ce8814910f51cc0d847338aba14a22bcc979080513ce3c98789110d0e365898c3118522f5c5e0873307190c3618684f282d70f1c0b541d98af207624cac579132a074452d49958af2076455b4215842a3e520cdc1d103350c7618e90230bb245aa4c9c023091a19ba23fccb108fd26460538110931f0bac7bf498d8ec21984334860f0b9e0994aca498b82fa2f34521495f840a511a4a5c94b09cd24a6330836c923705f452183c9048915de4948be708da246a0ecc1d90aed21b67c1886d2041040600b802d020202c23d0c95f0f4126268cc913305e640b229dd17f233e14ec8c844ab898612ac8c8498790c640a209ac79b18920ccc09a8c7c8e1f1c3c0c1487990f22a024c2c02b0435260e814915706063e2a3bad12b22760bb47c040d983ae4e0406c44b1a31e12c48cf410182c204020fbc1b703ed017e3ba805e91e71f043b7483b87c620ea448c81f1121191e3d888f2843306d410c42a18c8e0a8211fc1f1047d14fe0f7853e9303005c00389d892d7005c003896a903751d43d346138052206a29ec53d04d907063cd81c0889f184c1c142ad8eca0ab2132c1ef04c90b2606f82c883ef06a40fb41478a36533a001c0030d65043e227810f028d2476abd9580821f11b4087440b88162474236949c8223044c088802c92f3190cace93c885730ae48ab47d192f2432a07dc2dd05b603ec98d47cf8f824d22150c2a116990bbe177901c860f0814a5142fb89ee1cfc947407f80fe260417d87cf1eb50bee17d82f91ed901fe03f87d120aa0c1c7ac47f98f161fe2476c8ed1a720bec17f905c91db) (q (ReplayFast.packedGroup 6 0x71409980f90a5d0136a3a80ad0296190c49184030ba217bc1cb850f0792034c328918522d240bc8cf8d67007621343ee82ff2292015c1eb8f330ae610f43d3807900ea0c2494e804d04fe20141f2405780d6015ca2343978fce02b41a194b3297d0e368c59029065b0bfc8a1430784b2179c158d62504b1098e93585cf041a0b720a5c5ed0806052c07480b90bda190c0f787630562173c368826303f216e414f857884c7052c2f681ef0c860ac42e786d10eba084c03d807d017225e406182631ef50ac62f685bf0ec61d74015813b28e90976354835c829f02e42f6835d06c655c45ff8578829717b420180b903de052ca3a87e70e9a568c39f414b8bda100ca7f8277037207bc32183610172317c2bc826d00460b7209dc0c310750236083801e80d70ac4109807b000e01f4336872b0002052c05280e1005a037c309833f0a1e02b44288005066a3fe403595cb060e20e43f7882c80030ac4000871108260cb4658870b0d76084a000c00715ca3fe403595cb17f604ec0e9800507aa20e400087ef0a1e053c05684bc8003001cae5800502762b945fd821300fa01ec1588001082a0232000c0071ff2074c1de83d5228e20e441a88271022001c5728ff900021afc4d99413171a192c3388ba704ba096c3839457178222bc16586b907c1052e0a58041056203a4109838d29561cac1e9965509f10e36109814b00820ac400380e900d62b941c680ad0e560d74a1e8ead072e12f42878977000a35647cb87151f25052e09d82b10e2201ac05680072b963fe44288397136600140a58ba687a738d4285438d800e19b21a2d65504a10cfe28485070c1a105a0a5c12502950ac609d82b0860f23bc96c8c30856302b4003821315ca1bb43828ff9024e2fec5bd853500fa01ec0358851097a0724a5286df000a3e3c4c4887b047d052e0e9839f2be6052a046c0072902084c05688511ff2030c1f183c900fa087407484eb067e0c1c05286990d4a038431680f9095207143cd83d30fda023428795cb229644fc9be825b0562388c1c6863527560d148a6433f800e5204376821307c6091c62f879b014a084c03e86990e4a1a9419f441581860f8c1e484290196105494e80a10c9a084c03e86a504de1fb471544cf97ae11b45ec44118d0611742088295143d11eea23861129010dee21f86b283c700147cb41af85ca1b5a0b1c35d049d006600c805b0a6e173433381630d561ab421f84cf03c60eec1bd41638b9a06bc35686ab00b6058c21f847a82c7001c0b1447b99ca078a133c7f90a6906be00c853700b5006621e93c50d5a16840d581ad035e016c00c85330c4a1aac003880915aa173420b847a8033001c00b86ad0b4206bc26c8793003215349e285e70516197c18a835d04cd153636588f289b31ab42d081af0c4a179c3558007002e128c2e784cf087e078a267c00702e6016a1b5c4db0a6e588408c417380864a4c0b1c4db099e005c0db80430322029c114856902c61dcc330866902e5058e2b481b70316061400b80a70222166c021822903224fbc1b584d90a9a058a0b9c5350d4a26720b1c569036e062c0c28017014e04442cd8043045206449f7836b02c619dc26d853512de01a416e94cb10c9058e26c84410ad206dc0c58185002e029c088859b008608a40c893ef06d6136c267853512de01a43528491299614340b1870902e515a60db818b030a005c05381110b36010c114819127de0dac26c84cf0a1e14b49c993fb278a1e243c68c9712c215a43fe881318a515a66fb95e504a653522a6c22112de0d72225c0a702290e4e2b488da812b005c0db81ad03760254066811107250f3638b83cc85271534225875084f306dc053836a84e3264c3c9879b0c9e1fe20fbc293108506f60da81f6836f06f413881b71a4e00146f382f31b6506f636a81bd09b214da0dec791035e168c34282ab0d0a06f413c46d58f2206bc2d042798f3e134c36a41b7a9e20f1c93b9501078e06dc5578278836f54040db819103611b2e2f6815d12a5171e26b94f88a0b2fd42f486cf0e2504c63d1878d0f361aac09844c582fa44ec02a92cf02fd12fe061824c88bf1f0c9b0437d86fa131425f919286fb3e3c25b8f9082c7058c36c837c8843032ca4042a188ba0a8422f425584aa05221f2c00707ca2a421ebc22704b1087e1eb821e87cb2d2c5a48b4503aa171a043c1eb09be299202dd665087a021c1f286ad0d56179c00380170b9a197c21086cb112a016c28246cb810e1aac35683e50b9a10741eb8b7b000a2622277c8950a09021e00380871a1a2b6c33a8607087a001c6ab966509de052498186ca89df13bc3cb88e88d9759945bd43e5a9fe001421f83e51b723394333955080b718143bf805b0d95222e1e1860701f9219e2f884d71b8120be12488f88fff18140d046f38c624d0411044758ed21b02006c00d08ea4f6400b803f12ca258236bc0052271015e123821280a7014c02b801103ee062c19c419383261b5c43346d58a122dea348cabf0daa1bca2f1c0070bc5197615594148bc74d0404382208b5b1cec97440dd8b7a16d4a0480dc8afb07e4654875f2812245a258d3c5148512ae4a184ab096115160c8877289f3094410943cf804a0f3a24cc4131ad50f0e10e8213045d0a9e153960c86f70f140028afd1b710d9e002805486b7089c1b1421f86f6) (ReplayFast.packedGroup 6 0xc9c3b28cde817708747038f02812744d40698aed0a260bcc8b58191023213748d140638f8e00cc02588c30b7a030c48a8005018a034c11e80750fb21f7446288bf00c645f46d6897122ed018e11e8033118617142da86350186030406f80bf01a61a540ff86210cb60f4c00287470dce1bd41eb8e072195012e00280df0186034c15983af0126018c41980fd289e0c4c028804b006608f42ec815300ea1a7434a87d51c0a1f1c6d6917d1ace10ec1f5404b81be0ebc04980c301fa513c189805107b607b415980631066001400380d32066400c34a85d303d2012c813843b01560fac3bb803511722e3c07280bb108503f606f83af0566018c41980931046001400380d31e0605140f385fb009e03f4819900315da1a542e98cd70c720fac4b6896b03fe22dc02288010eee00c47aa92cf01ea4074364902a81fb013c2fd80d30066176403a87d50fba4a2445f8d650c3e0c4419d81fa80c70f4c04980df075e0acc00280c5018606b40da80d311be051402780630b220c4c21d87990066088c03a87d50f8e3a7487a827b22f9018e1e980df075e024c06181ad036a237c0a2804f03ce001406080c5000e034c1f583d9006a02ac07e80632066400c98f92fd103a0c4c42187770bfe4a2407287c504be552c1014145800a090207ec00501fa4c7cade83e28127087406f83af0566208c00280c3036a034c05580ad028a20cc12981ed0eee039419f831300a20f8c1f5843b0806079401985d90fae3b1c34a90ff012645f219fc25907e6094a0a2c3d3015a02ac06f83af1046030406281bb035a034c1f283eb087617ac0a2824f044e550c1e489ff0b3e0cfc5bd44038566208c00280c5018606b40da90332006409c20185eb028a16443cc414587a6030c05f81ad036a07b412481450eee1db438c82d10765100e41180d31066094c12c869500960c4c1f9c58f03610f9610e800507c6014498f831287c72bb472e85e520650f8642d88fa825704acab9887887a70014a9a94f11b6d0f2ea8c94ec8793134468a42318462161a1e3c0051e710f06662884d0fba210c94485fb0462013c7458d6512c653041e08074878b0fcc95891a4872f4f2c29a410587b604121bac04f0462397214dc67105350d96794913d227e452c4b38cc485b33d547ca828504f60b647c143618da207c42f485410de90d7e49b94ca85b34b1c7ba42bf836606ac0dd869f06424c6c16c4257878e095a0dbc1b7057d0d6625f935e812b031404a4053836e014a18dc3c50b910c5600a8992860f00641e542fb8f824b0a013c565004d0b263e192a4853f14b428c41d9932a16240ec404d800e0132148c0430162062c0db85848507185c499427f8a1e25da068c3c701a109de2e9836484d7186c3474229808608a2132c76508f1095e3b1888484230f8c17d41ef870e24f20a1c1b7028507ae302877e83930844a5141838bda0d820b3c42d0529053e35b80190d69009e0ea851f004d03b6354835e81431ecc3d68c3a80af059c07694ff0c8619a40f787f90f821d7412280570a5a02849fd86f902fa02e43688119029e25e44e78aaf0ee9059e334805703de059ca3a873f01da1bbc2994167a8ea03b40659481014219a49fd94ff009a190c0f7865106c209dc557835d03721a5c12b93db11a1052e4d69536825707240e581cd144103c656783e681db1f0405080ed0cd24fec32181ef01e20c543b783b30ede0dbc1ae8aaf009a0964471817e81e301343e080ed12361dbca5d81ab03524fec1d9836f01e20a0c21340f18ede53fc122838703de060c14f898d06ba2abc26240ed8e761f9a050cb0529fe1f04050829106a60fa439d809c814353fc9e4873b07d20d4a02bcd4d00ad021eab8836280af167c0d4859d0f12015c21e855480af100c2ce87a90b3e077c2f7804d0bda19dc3288057286213a202bd33d010e4cb418d805714c9021e0f5808700af305460e875b1619013602b804d0e81015e07880ed0806059c109807d009a052c074805729fe190c0f780a116f60aac3fc8929000a264c02a825102560ec46d840a184ca02840be85b1228d0286050829500d623a2132c21301d251cc765820f955e23520b3c0ed029603c402b840302ce01ac47641678c86230c4d0405781e2013402b947481db03b40568669077503b602680f1029603b410982470fce51d404c82c918bd03b632188ed00d603b4219826a81e351d407886431186038c0d5845b0cd207741d9827f041e0a7c13240f181e2190c461816704ff53fc026814b049a09fc0a4424d844e0d62078c64304da008c4618167009a03c44bc82dd06ba2fcc0d3416781e2038c0d48166841f0134154820506c605220b3c1ef0d4219a4a7f814b28ea1f9c04c80ab2af622a4168820e81e3001405687e7087a4e1c145866280af084c123807b0186015c62f8a9b02fa460c305835c81db0fb48d48375073a001489d836f02fd0136076804d03c251d406183c9029607bc20185ef25f2093444f87e70156059c07c80f1038a139c395853281db4ee4026c005009901e627f80ca809b01343349475009a052c0f780ad0792030c3f38099087e01e413f8b770e9a143c21e80ab253a0c1c09d80ed1e061692183c1ef0c86099c3f3873b28ea0f2414f9655090e22a4227853525a2267213fc3c90296089c1834079842603843f68699057e))))) (q (q (q (ReplayFast.packedGroup 6 0x14440b680950a3202b49fd80cd09ce2cfc2358987021e1c9c22180cf29e624fc0a28441085e115c16c8313007221541e240cd967e005c022843b130e532c94e80cd12ba117449f843109c60fd41ae8a1f0a6a0b54129840d0ffa173a218d4f90116094a1edc0950ea50c9608981fb07624fec1f4835d02720c947bd94f3086107ee3b9811382da025428c80ad02261d9c08b819313160d72089c0ad02da025408981170ede1cec3f384790325044e05680170ec2044c12286a106b9044e21f863d015a05b40be809527f657b433489872996109c341956d022505b63338519015a005c41086b28227025405693fb09ce07ea04ac0950a8902ce1ee8252812b14640b680b302260254056801706ba0c94105818b07b505b60598667087e02b404a8519002e4fec1ae805304a615245f987eb12de32c4088849f0e7205b2029c05328b50dd6042825281670254021818b06e9025621f80ad0cce4cf433380ad0166194400b93fb008606442a187e70572532c04a80cf121603d40ec84ab09b11526333860506a5146628c819106c6001415b4543808651a49f880f309ee51d22a0c0ad002e1a8219ec73b067914be09f830e8a3300141b180548a2f109c18f80548a1b001448144ff8cce532a07ec91101f913ee4a0887f161113ce06f8252869b0d3461a8b130ad6305a1a6c857069a3072277c3a50e8913761f483b689b32e245df877917a113562f483270b9d131e32486fc884703d40219359084606140c580a90eee04dc0e2423b8e3608ec98a44c5899a53da228c45112a90a7e2f687630cc20f5c2e74287853e1e2c14344bf89aa1b3c37d42878f120a1a25ac5d707e112be00284fa88fb551423e8c12895b075cb1744a98cf6053a251c04b01c5125e113824e890f55140f144518ed20094228447d97a22994a488c1a866f0cdc3e088670b3911ae25a846b1f1a12b40f1447982fa4a3c521445b8c1e1e821f7c3ef10810cde21f845a857b0af419b81e308ef0bc436b433785e60cda22dc7c10ed6116c3b9433192b60cc2235c4b5095e131c8c8445b8e764fec1d943d396be2d9c5a388cd147509361e9824c857f0f4c15f436187a60d821adc3d306b511461e986ca889f0f4c4b4415d87a60572224c3d309dd0f3e1e983ce888f0f4c494422787a6089a222c3d3110d0c5e1e98316813f0f4c04f421f87a6087a214c3d30fa50dce1e98372883b0f4c429422987a608a220dc3d30a2d0cf61e9833c868f0f4c1a3426587a60992007c3d3001d10561e986ae88070f4c34f440187a613ca1f9c3d30a910fa61e988ac838f0f4c0e343e587a617721f1c3d3090d0db61e9836c855b0f4c156408587a60212147c3d3051d0f761e9859a87b70f4c2ba43d987a6160a0dfc3d3037d0f5e1e9854287930f4c2a0438b87a6128a1bac3d3092d0d661e9847c86770f4c228433987a61122193c3d308390c2e1e9840085eb0f4c1f440f987a603e2171c3d306710b3e1e982f4858f0f4c167424587a609120e2c3d303890aee163846d2b8d0a860ac8732850f518c24495ee84d30f4c0038017258a0bd4487425f878602b421e825f11c644ec8a1830b28ea4a742b893fb0259097e0a4850f0cce08849e289370b0109061c585ce847f04fc5788b5b146e2d645a98a931cea072c964423d837629220dcc3d30371088e39f937c843300148188285234106de0db821284070d5c64041ffa66211ec48a40fd81fa1bdcaa28f3881fb3cbc07e8b0d27f602b40fd40fd9e5e07fc5e88d4d0a1e2afc07e888d183107fe0b88c1703f6001c3a695e1271a305415d81590a522f420fdcc1714ca24242368c190cce1efc95241eb843a084c78141e9aa1a4ab49a741e5a90224541504163800a3e0a0a9c0471d5904d617b82e305f23d5a07ec7c30cce03f4acd86b481fb1f0c6a694bb035656341e985330cce207c07e877107d2099462a879b0cf614141b0850d2bee595409a816281fb0f4c3ca834728f50396602846b183102fe33d81eb1aad02ee0b3842d2a2d024e1a88f9c80c7461c2fc91708097001c02588c30ffa012c46185bd0186001406f80bf035a06d40319029206640c434a85d3012632fc05d83592a4a086205dc0df1df240c406080bf01a63fcc0ff80ab006208fc7aa4093817e030c06080bb04b600140628007070e0394143825310162cec9338b6280c7001404981e5017e030c06f80c1009602ec4618635122a09a412d84fb018a001c069806319563cdc79a8f2f1e5a0a1434a83dd1e560dbc0728f2704a63c1c59d8b630bf6370c9ef8447116e22f445d8817100221c446286c70d8611dc32d87af0f0d024e2ef85d92341018e02588c30b7a001406f80c3017e06b40da809301fa018c02790c906b2039412c9271197d018e002804b012603f48c48033017e030c06f80c10176034c03a80630fa903f606180bf04d2001406f80d3050a03f48ab836f01ca44c4861837505e206648b18f8b03222bea07ec2850066230c2de8005018602fc0d681b501a61a540ff815301fa32fc8a990bf06b2163c12c40fd817e030c06080bb000e03941298b5881cb0f4c46185bd018602fc22280c5035a001c1ac821901ca0962049c3d3017e030c06f80c1009602ec46185bd088a09a400280c5035a001c8d0828522ba0dbc0498051009e45d4863841b06b2086495a80e587ae) (ReplayFast.packedGroup 6 0x1bc43bd861b15ea104c19f836281ef1d9407b811b26d609543b2811b26d6001c07b875f0da207c45fa812d0c3614d429b88dd07ae2bd4209965512b504b6378853682371da400140f7a9f60dbc3b48aaf06ba0c3a001c0f700061d9436881f10de21b4a001c0f70da207c4a7a800281ef00e408d83df15aa0dbc165812d24c603dc0ae85e903064c049c48a4314be00dc27d8b89031e55f40f58b69168e0d2c0f58b6516d22d9c5798b4714760fac419814502b21ecc0e580b5048203620c7c0f70072046c1ef836f03064c040ae85e90b661b4416e8ad503e20c7c10b82590f0a11020c1c15d0bd203dc01c811b07be04b493186d105ba0dbc3b2875f070e060c18f83290afa509c48d818f09d6084c0a4822f07a613ec49a813f06c9063e55384fb07860f4a0c1c5e907be498c36882dd06de1d941c381eb0306069415283730e22290c1288aa709f60f4a0c1c5e907be1e6c577894d054600f40dd833082bb04b4a3340f781ee04b6368803902360f7c1b781f10de204b421d8337008a25eca6582b2825b1bc4368803902360f7c16e8ad50eca1d7c0f886df088204b40ae8183121e183cb02860111ba07ac11f418386de19141b9852e82bb1d943af81f100560ca40e3890e825b07c43c286f10da20b743b2812d065208140e38262825b0ab4129411b8da200e41ef82de81a3143c463409d800e005c389403981a2027401c80ad27f6046c1d8818306c605740c78213045e04fc8a1812d061e10cc57f418f98961ac49d3852e830700e404e8265023505764718265046d046e04e836301a2211a07bc5f11b81034604e821300721da4056801701ee034409f843f04bd03de04e836281a31d743b1815d083903367aa8f95050a058a04ec039019a02b49fd80d1013a00143b4866705720d74205850c813b00e407b80cd015a010c21e960f19d603449f88175000a1da400b93fb0cc21a8405387190d52083413f836b121e02748ac40f781ee046c01c80cd0ed2034400285ed015a005c9fd866103060ae4a65861b03131b4404a40f78072033406880f68237199c06640f78ed20d742bf40d1807203342f6875d0ec602b400b94750fce190ca3486d10a7e1114104870f292903369fd811b16f600e406880f7034a208c04c811b0a1e03340568017062a06242928aaf1962528c057899e8313033408d850f01ee02b400b831526fe00e406881a51046062437786f106ba4ab409c8cb119d632e408b818f28d2362412987df0c51063e04c94f3040a32ea07bc11b031e00e406686ef27f61e2c9f685ad03fe09b43888aaf05b603da136d3fb16f6046a133d13720660bc47ca41ff90620d7208dc11b031e062406680d104da00e437786f1015a005c9fd8577014e099c0f2822903fe202494e811707622bfa133c6f1104627fc0d284d711d6099a136c0390566460c089915709ae0ec4a0242558a6a1c440d24241895e0f020cdc4af033507ee257863283df12bc3fd41d9895e1e1a08dc1ef031e062401c80cd01a202b49fd81d90dbe0fb408d880f299632f437f81a5104609cc29284d706ba257c40d41ef80724fec0c4818f015a07643f480d10dbe07bc61994cb197a044c37f81a522ad07be01c80cd27f6063c05681d90fd2034436f8c3319aa32f430a86ff034a208c13985250132133429a835d1ad6257c207861d143e2ffa0d2c7650ebe09120c7c189015a4cf20c4c0d1034903de0c88868819b029c0688039015a03344118189031e1d943af8347048a043c07b40cd819a00e4a04826e819b034401c93f1076216b42038099281209b40669435031b2abc292411d832209ca089c00527f903de12c893904a503460688601007217a43ca878d0f3603dc134833a81ef03dc0688601007217a43c6879b015a005c05381130882071c5b582c30b9d044e2f48dc081f34e8459f40d181a203de01c811d0b6e17c407b8dab01f2064408940f99b56063c0c480ad002e00e4341867f121e1a1c22c83e9237a03e41f9960f027204dc3c2818786ba10a207bc6872afe4fc416f80f71b5611641f44113815a005c01c86830cfe243c0be93fb09f6044a08ec0ad002e00e4341867f121e05f49fd861b0d9e36ac0c8811d1b8213ea0b6c4f904a9047636886cf02fa044e348886906ba14dc95687f10e4503460568731015a36ac0c4818f01a2043c5ce40d19b56063c0c480ad0226094c0688368822736ac0c780ad0312043e1718a1e81a3094cad2833901a100de01b83ab204500de01d80371f0902765db9192812b21b40f7898f1ea900e604a8667021e00e4056809d022502560878039015a027400b85190a220254089ca4300a9043e2a280ad013a00e428c8017021e1d9c0c3818d0ec2044c1288259051e0f74015803f0a820e2c33480a70481044e087816d0109043eabd810f00721464056811d0a92044c08ec43d08b9044e128825900ce516a087c09d015a05b45218039071a02b49fd94ca813b00e428c809d0f1a1a04089810f0a62509a087c09d007205f4343867d015a4fec55794cb2285027628c809d021e047423292c4823b0274333810e82271cec2d5409d80721464a148205266a04741d8809c821f00e405693fb021e0ec45578433299600148a1410f80722abc0028380819b06b488882a8812b20843584039815a05b499e81fb07620f6c59f83250226)) (q (ReplayFast.packedGroup 6 0x35c20f847f0c39035e003942e817f03d401ec043005900c60018019000e005c021809b0062120439240318136001c00b80430d4a189443082908007035c07180310032001c01e82f105fa02fc1838003000a44aa05fc0e3007a0bf417880bf0062189c30b8281225500f6071803d0062189c07c861701ed03e6071803d006200640038307000603de0028f8105ca3dfa071c03d0062189c06b8005203e3d5417382f9203a408407b8616817f00f40188019017e001413340d781f200c201ec36b00630064003800500620504817919d233e0a148ad841f06123e42018c031000a006401e8007002e208406b868b0882026c07188232a7e044408083090c6a0852088c005234a09ec88040e380620064220803d0222193407193188223001414283052349038e00c803d000e005c41080050202458420f80e282030014184954502e60b64213403d800a006400380171042035c01e868b1df240cc81a803509861d3c09786370c72409c80193191bee3074810817301c70dbc21340d7803200c406b800522d9035e00280190062408c06b800707d60a148a8841f017e1ca206bd023000e0fac1429151083e1c9a05fc45301ee0c1a058c42b0a6900c6018928b0b8e00147c8902f0612467a018d28b003200c40718101022202fc08e86df0162035c1849096817f189c6e084cb087600640cf854f000e005c08086df10420b241a18007002e189c6e084cb008a4a2c21d801902021b7c41080be823b04043a786271b8200640888007002e1b7c41080310a1e185461d8c11023a30d43da9317114a0014493411d8a1e4f142968bdd16322b2c61381771581044608e8019000e005c08086df10424a2c31386250876149c0028f8d1f2a2a1c7c44101a9f200c407184d70876040497d90348203135c07180312516006408080b101ae4932080c0190c4a189c00380170996149c26b882107ee4a2c140827b2202022405f810081c74a2c01e85c7078e00142608ef08063171c00c803d0062038c0028f3681c7038c01e80310e9e0f1a071c019000e005c4108a6e806304749458627003218940038017022253e426b882101c64a9426b821d000e005c21d80050a4e00c43a78a6e8063001c34581e3231645fc29d80310386299c85791788203001c9e2810081c700640038017022253e426b882107ee047494586270c4a1f0c21d80050a4e038c0ad80bf020304043a7918b0a76299a080c737130d02fe053803d000e005c05f8ae3253a1a942bd81b5035a045c4858101076a0b440c3411d899653e2088d28b10ce006400280b081c70e4c53e855d14fd02c67ca91a5061240ca01ec0190902092c00392b312ca038c01e8a1f0162243402c805d278a38d440d8822821f00fca2d844f0229008e0b983df24c5003e0078007285e008cac1800f8c4e5614312800f031606141ee8007002e029c088811c801f06140c58043000e005c087812d07a204e4007412d8dfa0a74a86410f831606141ee8007002e32c4087867d0615047600c80071556046e08e943113fd043e0218cb10436326c4ba802c81f71f0c0a740f98492189400c848106c20d741998c4903560e5a063c007081232bc063801901c64acca3293c50a6a528c0c640e3800e037601e92b3257e166408740c7a9ca10242f485e2813f0264a32408783e2021c2f4835d24e20d8c0608323064201ec03e84f301c205aa043c001013e021c368873b2ace04ec16f802327ae208a043c08701c2031c3c5809f010e07840d580c101ba1b4437c84cd06c2271429a40dd810e000406380c10da21e2c04f81e1035607c41e487df16f609ca063c09f00021dc2060d27112b5027e04381a900021b440f887630eba013407d8383063e0c5c3e480e112b5021e00080070da2031c04f87630eba0134043841b057e0c8c18f897d048a57d406081c501be256a060c04d036a105406e80e2813f1b44000809f10ee1054190873b038a0de406080dd877e084a060c0011b5600e404f840310ee0c840e295830da210540b789b101ba001c10f87c106c61be412987ff11ba14d41f2409f8da206d4000809f26360b7c59f817501f60c7c06280c101ba4ee41b186f909e6138498f870a813f1b44063835d0156027a06ec6d1018e000441180450096027c43b40c78276030c4d8409f864207c41ac8693013d021e0f8861b018a087a00ac3230652093a000c0f70da2000400a80870df20d746b640878da2000416e801d29f60dbc07b87650ed21d7c0f886f10006001c156835d02da088c4c24015800253ec36882dd002a0dbc07b87650ed207c404386f91242000c7d08b7b087609c2043c0f70eca1da437885470005000600081a506520c8c07b811b000e0ab40b640018ed2000c04380f70eca3e845bd800106c605f409f91468003037404380f70eca3e845bd8007055a0c443b4821d00020c7c0be9173232e43148ca9183018e3192000c0f900fa1d9404380f71f422dec36881f102fa000430d86f10be2197424d940b09f61a42000c00102fa460a07cc007055a096400382ad26b9037604386d10ed207c45cd861b08aa17c4220408781ee1d943b4875f0da207c438892ad1962069407f8b3f0a0a0f5c07c80dd093a4e1c22a95f10826046c00380870d1103e607b92ad0da21d943af8cb107ae1c440d281f10a0a1da407c85a906e2) (q (ReplayFast.packedGroup 6 0x29bc61a82bb187106be0ed8232834f00b41038824834704641168163073a0ea4515419b855a011201ac03507e102a6054926e830f1d8c0c3401b8cf6006a082c1e7020905d60d5817482a7170c0a9403f807e084a08ec7bb023906660e98202805300a418a41838a5a0a1a0bfc30d0b2505ee4ab84e882eb06ec1e741698cd2111a0adc0251005054e2d9891882a30ba41808f56829b078c36b82e7057904a600b94cb085a225c09485b3029a1e549de854f15aa508a0a6c42d1772589c0da8550825310b40b492f30c3625ec2ca83f70e7a586c2204113914622843f787f5029a06740bd4101813225ca075c3b500720eca063c00306c502e6a658008812305fc08088cf206901de124822701ae0d744478087297101d661a8cff17b9018e4038d64809f1ec42b78758808f516c03f404597e64d8a020c5170fa100fe0f880e1014a056a01dc04101164acc40c4033800a0022017c0c70c6100760b1952f05fa0b9c81c400d82d22e5a004c1bf005e10fc01d81990012460c00691870076462c38a9189005e013c01990290bb2011c2699181230a1af46bd88d70f96369c8b8801d1e5e01740a992cf008a022a00ec009230600348c3803b23161c540199189005e011c8c284d323021af46bd88d70f9640a401f82850462455c159801d2185011e0178047281500fe196918a80775034017c009230a00bc15a81130566455c021819106ee107c3a0838908824b3c0de811901ea124448a864d0332154c23d890f068500be8c29163006640a400680091aa221143e58849116a00ec027918723063724328802f231606cc38a85f50bee23c4310874b0e9207ea017c03322c640a40048d51108621d48c1802f22620bac8ab84bf0ed2460436094e92cca13ac5bd402f805e17b4019902922c6003402791871aa221143e58843251217640f886d1012249dc86183111b86080434591710dea100414f402f8bda00cc8149163001a00240278d51108a1f2c01d91870bb2460c8a181a703061c6c11d82e505ee071c01f90c30c4217cc031913122ae07b434580f30da202e40178174809f08741098930806700248c1803322c612dc8c240338012460ca06918b09724612006c0092306072c8c0800d094212940e1400d806640a40069163039646046a8804f22ae0bac89880f308a600e4ac1404f908621d42f48009230606bc898852b03b900ce0cc81cb0012003426f81a2801b072c8c090290012460c0f4805b281a462c00686bd1e5e00cc17f9143105e430c0a8804f034245c427685570bfe188c47a8859079604a43ee80eb00ee066c03a41a18bd606820f4c1e9281a462a0f4d02923121b7c1429157259e06620eec1a122e100362f5804701d200320e5d0290396232c8c59189050a0bcc13d9157226216a487b41cb8012016c4658085129d071e17f918b097e0bdc8ab41c3920e458a0e0c5e92c7500260e081c32316136c00441c3a0521b7c43186df03324b3c4a741c183863e2c81481c110bd070e81481c12316068c1799130838307041b58f8a8383040c00441bfa052218c004d0291f16260c17891310da200049858cdf258e00220d9c6df22c6460c63c84b50e2a3ba20d7c00108a5068630280e2831f1284af6932d095506363348017031a10f41bf418da902290c0f2876900721bbc367930f087a25fc3f985370fe22bf48ac4187864e06e20c1cc43283e12d20bbc1eb06be24c20bac97b042207a20b6c5e701c505ae08c80e700d301a4435415d85160e6a0adc69901be100a096c12d06a5053e30385eb01c5051601c86f6828316f42da80e2827704640b1412f85ea038a096d6310c6104763db87b11929046e18f89a8822b10043b18327053d040617f81ae81f3179c12c40f7887617ac3f186a308b903be001821300060522073c0051f01038e31480030c5d035e0d0800326e102fe37581e281530c14177406982160434541406196f60eb2022c1dd27de0094054403d80061aca018c04d26f90076079950e8033000c129401382e6139a007c37d1f0a12ec8b340038026000cb32800e802b118c0dd850a8027001400c80030c4a189c00a8007002e120400982ab15560b243e1956f029e141438986db084d004e00c80030c4a189c00a80130902067c27482690e39004e00380171b8210ecb32819f16f6007431d85c5091656440098448803b067c6e0966516f612040038017062a09a402280990cde20644cf802d09a2022c0308069008a005c5bd80990d4a02241f482930e6e039a00ac015000600643138625205a3e3c6e0819f090209a418491990c2e1c8a00ac003205a3e3c00c86270c4a001c00b87db04e600743918003000e037481691670b520dbc27a918d0a62005495684b305fa0b3c23e401da05a3e3c17e91470e4613d4272836f06460f241da401b800e005c4ae400f801e000c00c8b7b000e046a008c0010c2d003e0018019000e046c018800f0022006c98f80c915c500460078007002e007407a803d002202fc155403d800e005c01e401d8556003c3128019000600c400985090f164a9420b801d0022001c00b80bf84520452009c1b3035606ec57181be801f001c00b800f0026010c3524013801e004c077844a801f00c400186270032001c00b850b0382026400c80030a16189c28380f50e12001c00b80310382003c05f80110d4e) (ReplayFast.packedGroup 6 0x18c406386f280c31d3408f405180a2001c07481c080a30144003800b0bd204c401280ab014a01849f68073267203b2039c02501850186003804480a3021c229404d8fde2204470801380ea46ec02880128033046427880e680271ec41de96492252023c38285d52a8217e437088b70f961f1c4008195113a19cc0ec400b887e004c21e83630016000c2e58061009a00e400380170cf6117457180b3015e045c48580eb199e046c16b8019082219d2009c00b009a199400993c5007202cc33c871d00bd004e1ae800b009a4f14332803906c6000c00385350a6e01cc33a809d28c20834239801280e70d7429a81390a6e005c1cc848b04160a0c0094061a8ea002c1b180030cfa01340038017193602bc0d389651739017e00281da80af190c48a8b4d15c501360058667000a002c21e804d06c6000c2e5828b077601848ad8343271e0d32026c3630016000c00387c301f6117c0be8ad50b3a287c011801907761f3418f80948017015c02680170016100499e805f01721b043b4818d053e10940c4405f80be002c026933d00ae02e436081cb0016013499e80b900ae06e40c686ef0d9e14dc49d405f86c6015c0e1825280af013499e8009087a013400594cb00ae4cf494e80731c42109c28b858f00bd01ce02b836306ea013406e8057887e013499e805700a6064a02bc04d267a01cc0c98057059a03cc053958280e7013499e805722c245448ae8f2b198a07dc85f92710151015e40a80391bed01361b18057044e070c21f804d01a6087412980ad0e9a07b436087692636021c57e8005063a3cac8a88e5d012a01441c4811922a6045424981b880af002c1b1807b01be038421e803300d6106404b835c8017002c1b1936b0f1a1e240f080ad277201342dd961b014a10f423080570d82089a02bc24701be1a6457a831b076e01cc00282248017015c19b866100161da49fd87c1080217b400b8d4d29760dac0d4808328ce14cc991836d02fa2bf443640838ed210041b18017043a1284377835d03720a7c1888257037a205485f816322a6036c8a840578d82002e21f835d010a043c09c80e50106015c005933d134d015e041805701ca043c09c8363010a19443e093fb0cd206943e7876f02320834a5c81dd0296090c1f3408380ae043c38880850ca20e1c04187c127f61d8448d80f08107015c072810f02721c44042961b076a0eec0ef83b9047a0eec0ef83b5070e194421e8143270e121c1f39545029611dc264400b851653440ef83b90016045a02bc363021e005c072817b02a6143c042805702b637dc0b64057a67a16bc00b865100ae19dc0c78c1b17a22afc11a8c1c80af04e438893fb0cd21984a5d876102d20ecc2e781a90d0e0b4c36e83850106015a0bdc5e71026062c5f987c107dd05b699e810f06c602140a9815b134d054e2df820d02a503960878085255a03942d78a5f18f6241408c855881cb353463d8905051604640d1894501ca1782087c0850a6624140428aab0a661e940598118810b043c710810f010a19dc27484e7087a05ec2d0878902da4e440a581e882db05b41db417b835606b40ef84dd02db0f7c9c3817a821f021408781e7267a586c0b6828b2882030416641e7801631ea087d33d032502160f3808500ae4acc711836f021e07a699e8426810b079c1ae93fb010a0d8ca5d81a903620c7cad794650181079e3e788f30e6a0cdc9fd83df1a9a05cc0bd41e38f1e2e9a0eecafd0e760a2a024c3490092162c76b41db855624ba0e5c017031a115408a41c780121254a3e400f86fa003c8b441c3800611420ddc56b030101d60e982390fc9006e0dd8a6f186a2f740e58005186a001c61c8bdd06ae148c03a81970386309c00d83430912071a0ddcc350a462f741ab846f1872076c00281bb1632006c0e141db97ba072e002863e837730d429187b5037630bc45888ab107e58345ee41bb986a001c537846918224d940da81bb17ba30d415381c327a6309a0e3c0070176249200dcbdd186a583441a882b1072148c31f81d50f6a071c29a84a7175a072c29a8c35003630e423680ad14dd006e61a800714de11a46088891185e15ec1658df725aa2f0c16880af0035072e5ee960d1072148c0ea87b5094e2eb43888139106a20444708357065e0ccc4e7836303f209245c980ad14de11bc46c80b518721e0414b85cb0e3e096c66780a8838f30d42918bdd06ae23541ae8df7015a30d45ee85230c7e279453781b3054e11a46138c11255a19ec2bd848d015e25720e1cc350a6e30ec60e851d2a8a1bdc0029198837f16d42e2864106fd06f6228847522ba1b0401c8814836f14c4425410f92ca043a0d2c0250d89062e302816c830b30dc1ab8bd882eb001ca0e41518a6a23520a6c2bd029a0bfc0a8413181ae223c30186010349030e124825c81670d8c0c8818b01864fbc012818504f2062c0c281910186029c01280b31321029e05683630072000c01980430322062c06193ef001631ec01280a70452532c4b081e50262208a068d4cb0065030e02194e70086502c0058c7b03220d7406880390dee213a051d1c1272d002e05185330016028e056817280170dac0c88025030a062c021940b037a05d421180a3036e071411380c3001609320dec043281600e41b58191030a06f41c7853729a212c44d341bd8086502c4ac41b397ba)))) (q (q (ReplayFast.packedGroup 6 0x30e446a85330a6e2f641d081df09d6004c60c86e5158e00844c0800504ea074c66a8cbd010a20d441b86150efa2ea440888c904564ad409c94a30abe07e4615874302ca16bc1ee8c0d0826126405e80ff171e0724048820507f2084c1b24021809e2c540028335004230c45ec92d9107a229c0098c19158e009c026404f800a0cd40108c31002630642b3809d158d008602780210776004c01086f7187230640278ac7032201ca010d3fb162a013c0058335002630640028bd9076607f461582fb270e05bc00081b1122a00849dc8a6a804330dc0028bd90026306401089591845013e0278b15002630645638083010e30e40598072810f002c3b940838026013c0a28b14809f120c0098c19021a05c409d404d807230e2009c0830072004c6188bd90f7a013c535804d18562c540ac960b0fc1020e0098c3117b2013461580051872156c1d0941d2665013e5ec80131862013400280ad2c1612140ba93328027013c61c87c10b3a30dc0098b1517b22b1c296844d1845013e5ec8013162a073461b804d185600142b183a70dce013a009c013015a29aa009cac7000a276c4eb8c3717b24fec61c83ed0026308c2968c7a80bb02dc256401383a61f9441c88e111021fbc41f91bb00e2004a026c08300ba30e4496804c80bb020c02e818318460cdc40a8ac7024e2f640028c3707da2ce428d808f03320f8436f88390206567c273404d810e01740c1804d1845020e043808300b9013661b87ab158e07444eb89db000a2f641f69633055e20e441f80710099020e9fd8c39186e1eac56385af181a02dc0028bd907da020c06c405d9302021c01980d300ba532a043ca6b17b2021c61c93b90151021e5358ac7006602b404340a997b202a4056839f162902a65ec8c31015a2c5456381d50f7a00145d1883d0fee20e43f780490065017606992f3085a50ec094889728061ce41eb848900b9021e0e987b1000a1d1c4968ba3107a1fdc41c87ef162a06ec60c8087009230c2043cb15000a1d1c2e081831846113461b408380e2074c323883d0fee20e447088810fde20fc1d2874713ae276c0028083162a17040dd8c190306308c61b81850025020e03880050012074c323883911c222043f7883f074a275c4ed800518f630dc0c2850f0026308c2968c192aea1b943be87010e061c842fe86550cb250ac66b407d897a00ca035c15726de05e4084856c807f01f4056800500d600fc1dd809480d700140048083277201aa041c0c5010e4ee40414087807203841ec4083810602a40438213048e00141ae8c490a6a2dec391407d842601f407080df015a0b1a054c0df01c2084c03e80ad058e00fc3a940838106025e9dc83ed000a02a2041c21307da02bc0028009018601ac03e80e1012e020a061c06b25ba03a410e8443000a0fb4057913f229613ac2fc84050f8e22dc632843d2299029e1f6815c8107031407484f92a1a1bf4070929d0d0e00c404c864d0a7a149203dc589000a14dc304800880ef00148ae40118be2004202fc0570d6501769bb826a807b015c01e405b80b61da401c92a700d201ea02dc00b1a9a029a02bc05700b610f46ab405b80be599402f800b00ae016c65883ed015d016e0038033000a017c02d800b28da125436f84ff00ba1d1439b87ab0ca2078c1a08275106e23243ab872d0e5e299c3ce843d270d017e005866700ee030c003866700ae10f46ab805f0a1e01dc2c08213001608ba03bc03300ae10f46ab86670a1e001c3288077256651949e2946d0e6e1d1403cc233035e0b1202fc003042610fc001866500161bca02ec4ef0e6d015e02b800300b9015e1098057001610fcb2a822080bb015c005834480af001c005805f00ba516c03c8611284a19d402b86d1256a2abc002886880af015c02f82130006001c03c93210a6e10fc1ca805d28b6139a03cc05f0426000c041405f80be01de001807680bf002c02f944f087e088202fc057001601e406594470a02103493d832f08660b4c33a4057800e002c4448057284a034202bc00b01b6104c02d895f00ae017c003801702a64ab495a83d10db603942e7864115c606d49ea82de81cb002c02d8c7f152a001c2f6804701f1036e06896552a1a033c21e8ae280bf036c072805d00b6001c00b800b01a21844a12965500be4c84956893b0872516c54682ab041d039602d807681b7084c005814881a3002c02d825080bf1844b2a867b0a060f8c06887c30cea122c367805e81a312a4b2a40c784b205dc48f40c3a78a0a2c1dd813f132d02fe0e18258803b007409a80e706060bb481b40b1801604b2057cb7b02a102a6056815c814f0aac1f688d4813b30c428f83fa813705040d0899c812313dc0b081c4810b09d441c88e1024101160748045092d020e005825080f720540b1407780160962039c10b017d014602a92cf012101161278015805e17a4071888f1a9a180402886050c0600545bd8045001609ca028c0c700e6014406840738812001c3188b7700ed014602285e901c6223c2d39585001600bc3e093eb0b460d740d594b9066e53aa022c0c7033500be01781c30006171c220809b00e60504022843700f60ab41304045805e000c028801700e62fcc3ff85e907de1f04022407b805e000c0224073800a002406b8603098a00bc00187ff00a217a4abb80b1299500be2e3802f0bd2) (ReplayFast.packedGroup 6 0x77c05083ed002e2f745e88bdb004a1a6c558852d009a389c8fa8bd30b42024c09381472876239447380d517aa220c4d581ee802f143c00f8021002e08d400c401f87da02840b880050a9620dc2d7880d003e30744f389e318762b2c2968c2700da01d45c983fd2901007e0eb80050a1e0e841198c1b159230b4296872d184a0b8400f8309051900762508005001655141f6914e800f015c019803f003a011c2878651011e001c11a823303ae006200ec02927f6011c0118029297606b400e800b00ae053403f805b013a015200ec0290f82002c9fd80470bda1da42d081ab254e0074368866103720124015832b009651d44cd4061801646aa02dc36f0fcd014e03f957b067a1dba024d5bb0cc200e43b18057080217b404080a48057016c015404780523534014800b18f60014053402b80ae58aa014c02900ae204c015804900ae00a4b0d8971019e002c0238067000a096400580ca809300ac014800b00c20944b2a805300ca17b4002804880cb015c335958100c9014e014843f0056002c0308251072a031c029852100cf015c360406180ae0342024c057001602f2023c00500ae00aca2781eb010d00ae002843d001600a402b80b9017e19ac2f6800901960312014c03900ae00a40c5952b000a02e423180c90092015c0588029800a015c05c80292902002c06982510cc219a402387610ece00ac030846300f606d40d6830a80c3002c06982510052015c05c94810cd2002c1f6806116fe02ba030c3ed00c202ba023c057017200a4a40800b01a6094405686610cd200e448e8463036a2d349c6931b15fa457489d9161079a456a014c6610cd2002c0698251284a022401c80ad00ae02e401483e300ce011c063c00b04b2034a014c00b04a218440148067284a015c48e80c7256a0b4c1d940ad8cd2015c00587690372061c368817d01721a1c0568579098d0366267802481a7015c31880d181a2001400580130012030c30c834f2295034602b8005010f021c00440cb80a60152063c6870f99026e7ea809b1f25003643e800c81470414421407195962d7403880208007000c47e80a2813722cc0044007800e048a007c00f013501e60038078818b001c06340c3800e51f205fc00f037d02f600381c68047001c01140bb800e06ca029c00700a502e600380b8808f001c02340b7800e040201dc007007502b6003818c813f001c04f40ab800e0372054c00701f90296007845a813b001c23c4099800e04aa04bc00702e50246007895c811f001c3154089801e1fe2043c007123d020600383de80fb001c3cb407b801e183a035c007288101860078b7c80a3001c710404b801e1dea024c00728c90116003942e807f001ca424031800e0222016c007010100a600785ce804b001c5294021800e29ba00cc0071445005e0038a6c801f005c003c031000e0084018800f03c2002c01f84a2801f001401883350066001c0128ff92b96074c3dd949f107a229c00784670032301c0cb8ae4803300cc0038019124a02b458595cb007e123ca41933b02fe578424480608033001c01980312b960cd40568b0b091e4eaa007c033004a001c05688512b963fe40078c21089a30ca007c03f0e9a2ddc0198025001e00c405689b5000e214400283352b963fe403e81d3293e20f43fb8179033a056409e8c290a1e4f4a007c0310066009401480ad136a001c4288005066a572c7fc81d3293e20f43fb88390fde305c0848019184206040bc8561033a0554614813d26da047c287843b0846003a014c025000e00cc01895cb000a0cd47fc81d3293e20dc40688f7000e00cc01895cb124a0e9400580ad0512096c4d14025800a00c419a8033005200944d7892b13a60e1c96c80ad107220f44a487ef0fee0122014c0c5007e31d402287b900522c04025855d005a2f52025cd3f00622ac45808a8b066a165c3868112805300c40528045018a00140058335005210b40e7802d19fe1e0c2948155271a268a016c1670cfe10b4018800b0066162c9c480bb08822bf41d981b7099601ea014c031066a001402292d9107a229c005804b16222a0c65a8b0d0f0633fc1a1802911325454ac3861a8053011401880a501560314005803f005214d421a835b10ce23ac4874029800a2a0c0148b0f032e2c5a014c031081e00b41c88028809700c419a800525b220f43fb88390fde00cc1d182a100922b0a022c00500620cd45628bd7015a074c4778b13136a20f441a87f71056011461481590d9a05e2022c4430066034c238886f113602b44da8b1317ae2b140e9853927162e349c48bc1279e01aa018c3ed007e021c12c824f029e00c4022800500a100c60188996808b0114043803f017d00c60228087007e0e1c12c8007012e004c0028651010e00cc30a81c30bce10f448e8031052a572c7fc963911a50116047804b000a021c01f8b77008a0c3c29295a707d2181c04c894700a2057498e876509aa21a4465864d07fd023e01f8259010f2404043408b80a20ada043c09707862d5c01980970786001c5ac80ad15e200fc0a4850f0f725714043937516aa52cc05d4087878602b49ed4085807e1d52041c03f011501ce34a8012809f015c0cf401b9876006c565404d83a22ac2013c11900d2058a00cc5152579004e013802100260fb400c4027986e2b1c1a88c370026008456388290072)) (q (ReplayFast.packedGroup 5 0x2f742a5883d0fee20e43f7828b1dad00362c4800d0a1e006a006c021000611b461d8c4f115620fc00283ed25b22f72004c039187600e45ee8005001200e4010803900260d5c002800d042601c4012800f1e51003601c8013000631ec287801f000a074c1ab83d510722384413800d175a049464e8121027a0b2c36f8318801b00e4009800318f6143c4f189e7001a007c00281d306ae0f5441a8811107223840b8895f172601b405a829b184e07e429694a3183a002c37480110d2a1c82006c039003e004c0028021001a0d5c02e8c10802700e4565400f80160044004800f00160044004801d0046002c008828500ee144c42e800119be4b1c41940038006004a00fc003023900760018072801f000c0399030801b000c04740078006007c01c800d0f82244c02380070a5a168421081a928ea4d5c0d892cf0061003601f803500660fdc0149335001a00140178427003a00b400784e32a6e163423f81a112b5003e1fa83f7005214442658535001e04cc09b8090801f14d400780c0805b00ec016808310e6016471a403f806a0d9a01ec00300de01ac158403580a2007a019c03309ce025c26f4033803e00cc07a92cc8067003401995370ea500ce00184e9005200e425084fd000a004401780b90026176c00481e5018602141d783130ca61b8c393894b0082028c01a401f8ee6002c01480610f82014a006c739001a23cc00f400d8006057c028800c8063002c02a400d884e0154006800b05f610b400e402f884e064c02a9035001604441b780ea8057000c0398008804b000c318401d800602e2008c01d229a40cc00882f700a2457a00ec0110166010c02880311045004600e8011234240cc7ca80150055004600e826724e23e540128f3700220b048b68cad10864a2430a801d2192094caa58d6480233e5481983090606099c8d2801122bd00ae18491a4804b40cc7ca83030156457a00ed0331f2a0bf48a64003807a084c01e8363000a000c110805f0c0e035c0454003800600f41fa803300be013c071812f01ee1f0c445807c80070094002803f007a08843e1805f00ae4f14001802b005e57b400e403f8a6e00ae077805e804b53e41bd4023816621ec022401f80521dca00ec213000a02a200cc0050199005e0198005002e011c00595bb06aa0fb44344017803a005c00c80990516015c0098047003e2f745e88ab10e1a1eb42968bd307da2f6c34d8d96803f015c00980470a1e002c32887bb003e08cc60e8b19159614b42268c26803f2b24287834902d614b4612808d162d00661458057008e143c32880d9017601e406140178052007402b8013000e011c287800b0ca2) (q (ReplayFast.packedGroup 3 0x3c3a381f3060644ec8a8800b002a004403b829904ed00060008005001a040c0078869002a144c3b4802b04cd003e17382f905fa4084000901c801b00e400780130232003400386f10079004e007800501ce004c7aa82e505ee3dfc000816280270d9c007c039000a002c0118011001e3d54213801904f64c747ba400f804600140058011002a3e4c01c87471eaa07d40f9827b1eea02dc7c2809b04ed003601c92a7000e0462004cacb00120d245ee400980122c64145800317ba1eec007800d186a30ec1dd851b020e27040138c2702b2060c6174009801a002461a400f801a30d400780091631003e0b880210006) (ReplayFast.packedGroup 2 0x6000400b4003800a004400080090cae000a000c0390002001c034800c800300e4000800b087e02dc411400b800a00340818001012a003c01c8013203e4084811800b002a086413e809f01023be49ad868d0622018c7f94013800a003408180370002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33980 : (runProg 6 (evenMask 217) (s33980,get4 s33980 0) p33980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h70 h76 h82 h88 h90 h96 h100 h102 h104 h110 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33980 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R Z7186 u82 82),(R u1 Z3 1)⟩,⟨Z941,Z4676,Z7694,Z941⟩,⟨Z1783,(R (R Z5750 u96 96) u124 124),Z1783,Z1783⟩,⟨(R u113 Z2621 113),(R Z6436 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3719,(R Z7264 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1089 22),(R (R Z4910 u76 76) u96 96),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2104,Z5857,Z2104,Z2104⟩,⟨(R u127 Z2847 127),Z6592,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z455,(R Z3976 u76 76),(R Z7410 u88 88),Z455⟩,⟨(R u26 Z1304 26),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2224,Z6139,Z2224,Z2224⟩,⟨(R u63 Z3019 63),(R Z6759 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z696 u6 6),Z4422,(R (R Z7546 u88 88) u104 104),(R Z696 u6 6)⟩,⟨Z1496,(R Z5461 u96 96),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6288,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7083 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,(R (R Z7204 u82 82) u88 88),(R u65 Z27 65)⟩,⟨Z972,(R (R Z4740 u76 76) u96 96),Z7718,Z972⟩,⟨Z1886,(R (R Z5775 u36 36) u100 100),Z1886,Z1886⟩,⟨(R Z2672 u36 36),Z6482,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,(R (R Z7283 u82 82) u110 110),(R u65 Z239 65)⟩,⟨Z1171,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1171,Z1171⟩,⟨Z2136,Z5959,Z2136,Z2136⟩,⟨Z2878,Z6624,Z2878,Z2878⟩⟩,⟨⟨Z512,(R Z4050 u76 76),(R Z7472 u104 104),Z512⟩,⟨Z1370,Z5173,Z1370,Z1370⟩,⟨Z2258,(R (R Z6178 u82 82) u88 88),Z2258,Z2258⟩,⟨Z3095,(R Z6786 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z734 15),Z4494,(R Z7564 u88 88),(R u15 Z734 15)⟩,⟨(R u26 Z1513 26),(R Z5604 u96 96),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6332,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u127 Z3260 127),Z7104,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R Z7226 u82 82),(R u65 Z65 65)⟩,⟨Z988,Z4781,Z7786,Z988⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5820,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u113 Z2732 113),(R Z6520 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3810,(R Z7311 u88 88),(R u79 Z331 79)⟩,⟨(R u22 Z1197 22),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2152,(R Z6002 u104 104),Z2152,Z2152⟩,⟨(R u49 Z2926 49),Z6671,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z578,Z4142,(R Z7504 u88 88),Z578⟩,⟨Z1401,(R (R Z5248 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2303,(R Z6204 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3164 127),Z6830,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4552 u96 96),Z7638,(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5668 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6367 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),Z7127,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,(R Z7243 u82 82),(R u65 Z127 65)⟩,⟨(R u22 Z1027 22),(R Z4858 u96 96),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2027 u104 104),Z5838,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u102 Z2787 102),(R Z6556 u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u70 Z390 70),Z3860,Z7347,(R u70 Z390 70)⟩,⟨Z1287,(R Z5047 u76 76),Z1287,Z1287⟩,⟨(R Z2184 u110 110),(R Z6104 u82 82),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2966,Z6703,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z646 79),(R Z4210 u96 96),(R Z7521 u88 88),(R u79 Z646 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z5288,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨Z2355,(R Z6231 u82 82),Z2355,Z2355⟩,⟨Z3212,(R (R Z7046 u82 82) u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4584 u36 36) u100 100) u124 124),(R (R Z7669 u104 104) u110 110),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5726 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6394 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,Z7162,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R Z7192 u82 82),(R u1 Z8 1)⟩,⟨Z950,Z4694,(R Z7698 u104 104),Z950⟩,⟨(R Z1788 u36 36),(R (R Z5763 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2632 113),Z6447,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3726,(R (R Z7268 u82 82) u110 110),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 (R Z1100 u6 6) 22),(R Z4916 u76 76),(R u22 (R Z1100 u6 6) 22),(R u22 (R Z1100 u6 6) 22)⟩,⟨Z2110,Z5863,Z2110,Z2110⟩,⟨Z2855,Z6599,Z2855,Z2855⟩⟩,⟨⟨Z472,(R (R Z4010 u36 36) u100 100),Z7432,Z472⟩,⟨(R u26 Z1308 26),(R Z5147 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2238,Z6152,Z2238,Z2238⟩,⟨(R u127 Z3056 127),Z6767,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u70 Z705 70),Z4440,(R (R Z7550 u88 88) u104 104),(R u70 Z705 70)⟩,⟨(R u26 Z1501 26),(R (R Z5466 u36 36) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2454,Z6298,Z2454,Z2454⟩,⟨(R u127 Z3248 127),(R Z7087 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u65 Z31 65)⟩,⟨Z976,(R (R Z4749 u76 76) u124 124),Z7725,Z976⟩,⟨(R Z1896 u38 38),(R (R Z5779 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6490,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u70 Z284 70),Z3763,(R (R Z7289 u82 82) u110 110),(R u70 Z284 70)⟩,⟨(R Z1180 u88 88),(R Z4983 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2140,Z5970,Z2140,Z2140⟩,⟨Z2884,(R Z6636 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4080 u76 76) u96 96),Z7488,(R u15 Z524 15)⟩,⟨Z1382,Z5178,Z1382,Z1382⟩,⟨(R Z2266 u36 36),(R Z6184 u82 82),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u63 Z3125 63),(R Z6794 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4504,Z7573,(R u79 Z742 79)⟩,⟨(R u26 (R u22 Z1517 22) 26),(R (R Z5614 u36 36) u100 100),(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨(R u49 Z2515 49),Z6339,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z7109,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R (R Z7231 u82 82) u104 104),Z88⟩,⟨Z1005,(R Z4827 u96 96),(R Z7825 u104 104),Z1005⟩,⟨Z1983,Z5824,Z1983,Z1983⟩,⟨(R u113 Z2743 113),Z6527,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3823,(R Z7318 u88 88),(R u79 Z341 79)⟩,⟨Z1207,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z1207,Z1207⟩,⟨Z2156,(R Z6015 u110 110),Z2156,Z2156⟩,⟨(R u49 Z2932 49),Z6679,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z585,(R (R Z4150 u36 36) u100 100),(R (R Z7508 u88 88) u110 110),Z585⟩,⟨(R u26 Z1406 26),(R Z5264 u96 96),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2318,(R Z6212 u82 82),Z2318,Z2318⟩,⟨Z3183,Z6861,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4564 u36 36) u100 100),(R Z7653 u104 104),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5688,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),(R (R Z6373 u88 88) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,Z7136,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3689,(R Z7247 u82 82),Z139⟩,⟨(R Z1070 u86 86),(R (R Z4864 u36 36) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2039,Z5844,Z2039,Z2039⟩,⟨(R u102 Z2796 102),Z6563,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3866,Z7368,(R u1 Z415 1)⟩,⟨(R u26 Z1292 26),(R (R Z5052 u76 76) u124 124),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2188 u110 110),Z6112,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u26 Z2981 26),Z6708,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z657 79),Z4228,(R (R Z7527 u88 88) u110 110),(R u79 Z657 79)⟩,⟨Z1469,(R Z5296 u124 124),Z1469,Z1469⟩,⟨Z2364,Z6244,Z2364,Z2364⟩,⟨Z3221,(R Z7050 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4588 u36 36) u100 100),Z7673,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,(R Z5732 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2569 113),(R Z6399 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,(R Z7169 u110 110),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R Z7196 u82 82),(R u65 Z19 65)⟩,⟨Z961,Z4712,Z7703,Z961⟩,⟨Z1810,(R (R Z5767 u36 36) u100 100),Z1810,Z1810⟩,⟨(R u113 Z2636 113),Z6456,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3735,(R (R Z7273 u82 82) u104 104),(R u1 Z212 1)⟩,⟨Z1130,(R (R Z4926 u76 76) u96 96),Z1130,Z1130⟩,⟨Z2116,(R Z5869 u124 124),Z2116,Z2116⟩,⟨Z2866,Z6608,Z2866,Z2866⟩⟩,⟨⟨Z492,Z4024,(R Z7437 u104 104),Z492⟩,⟨Z1341,(R (R Z5152 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2243,Z6162,Z2243,Z2243⟩,⟨(R u127 Z3063 127),Z6776,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4464 u124 124),(R Z7556 u88 88),(R u70 Z714 70)⟩,⟨(R u26 (R u22 Z1505 22) 26),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨Z2468,Z6308,Z2468,Z2468⟩,⟨(R u127 Z3252 127),(R (R Z7091 u88 88) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R (R Z7212 u82 82) u88 88),(R u1 Z37 1)⟩,⟨Z980,Z4764,Z7732,Z980⟩,⟨(R u102 Z1905 102),(R (R Z5783 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6496,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3769,(R Z7293 u88 88),(R (R u70 Z294 70) u86 86)⟩,⟨(R u22 Z1186 22),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2144,Z5980,Z2144,Z2144⟩,⟨(R Z2907 u88 88),(R Z6652 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4098 u76 76),(R (R Z7494 u88 88) u104 104),(R u79 Z550 79)⟩,⟨Z1392,Z5189,Z1392,Z1392⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6192 u82 82),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u63 Z3136 63),(R Z6801 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z7584 u110 110),(R u79 Z746 79)⟩,⟨Z1536,(R Z5648 u124 124),Z1536,Z1536⟩,⟨(R u49 Z2524 49),Z6348,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),Z7113,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7235 u82 82),(R u1 Z92 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4842,Z7836,(R (R Z1018 u82 82) u88 88)⟩,⟨Z2001,Z5828,Z2001,Z2001⟩,⟨Z2753,Z6539,Z2753,Z2753⟩⟩,⟨⟨Z349,Z3831,(R Z7336 u104 104),Z349⟩,⟨Z1273,(R Z5032 u76 76),Z1273,Z1273⟩,⟨Z2170,Z6022,Z2170,Z2170⟩,⟨(R u113 Z2947 113),Z6684,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z590,Z4168,(R Z7512 u88 88),Z590⟩,⟨(R u26 Z1410 26),(R (R Z5270 u36 36) u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2343 u110 110),(R (R Z6218 u82 82) u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3195,(R Z7037 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4572 u36 36) u100 100),Z7659,(R u15 Z763 15)⟩,⟨Z1629,(R (R (R Z5710 u36 36) u96 96) u100 100),Z1629,Z1629⟩,⟨Z2541,(R Z6380 u88 88),Z2541,Z2541⟩,⟨Z3327,Z7147,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z158,Z3694,(R Z7255 u82 82),Z158⟩,⟨Z1075,Z4876,Z1075,Z1075⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5848 u124 124),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),Z6571,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R Z7401 u88 88),(R u65 Z437 65)⟩,⟨(R u26 Z1296 26),(R (R Z5063 u36 36) u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2198,Z6118,Z2198,Z2198⟩,⟨Z3008,(R Z6734 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z671,(R Z4326 u96 96),(R (R Z7532 u88 88) u104 104),Z671⟩,⟨Z1479,Z5311,Z1479,Z1479⟩,⟨(R Z2372 u38 38),Z6256,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3227 u110 110),Z7056,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4634,Z7681,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1736 u36 36),(R Z5737 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2575 113),Z6410,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,(R Z7173 u82 82),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3551,(R Z7200 u82 82),(R u65 Z23 65)⟩,⟨Z967,(R Z4724 u124 124),(R Z7713 u104 104),Z967⟩,⟨(R Z1815 u100 100),(R (R Z5771 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,(R Z6468 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3745,(R (R Z7277 u82 82) u104 104),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1153,(R Z4932 u76 76),Z1153,Z1153⟩,⟨Z2131,Z5918,Z2131,Z2131⟩,⟨Z2873,(R Z6616 u110 110),Z2873,Z2873⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4032,Z7442,(R (R Z508 u76 76) u90 90)⟩,⟨Z1363,(R (R Z5156 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2249,Z6168,Z2249,Z2249⟩,⟨Z3087,Z6782,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4476 u36 36) u100 100),(R Z7560 u88 88),(R u15 Z728 15)⟩,⟨(R u22 Z1509 22),Z5499,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2478,Z6316,Z2478,Z2478⟩,⟨(R u127 Z3256 127),Z7095,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R Z7216 u82 82),(R u1 Z44 1)⟩,⟨Z984,Z4776,(R Z7759 u110 110),Z984⟩,⟨(R u102 Z1956 102),(R (R Z5787 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2707 49),(R Z6508 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3794,(R Z7300 u104 104),(R u15 Z315 15)⟩,⟨(R u22 Z1193 22),(R (R Z5009 u76 76) u96 96),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2148,Z5995,Z2148,Z2148⟩,⟨(R (R Z2911 u88 88) u104 104),Z6663,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4112 u76 76),(R Z7500 u88 88),(R u79 Z557 79)⟩,⟨(R u26 Z1397 26),Z5218,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2295,(R Z6199 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z6805 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4540 u96 96),Z7626,(R u79 Z750 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5659 u96 96),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2528 113),(R Z6358 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z7118,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R Z7239 u82 82),(R u65 Z116 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4854 u96 96),Z7848,(R (R Z1022 u82 82) u88 88)⟩,⟨Z2019,(R Z5833 u124 124),Z2019,Z2019⟩,⟨(R u22 Z2771 22),Z6548,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R Z374 u6 6),Z3847,Z7341,(R Z374 u6 6)⟩,⟨(R Z1282 u90 90),(R (R Z5040 u76 76) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2177,Z6027,Z2177,Z2177⟩,⟨(R u113 Z2956 113),(R Z6695 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4178,(R Z7517 u88 88),(R u15 Z622 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5274 u36 36) u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2349,(R Z6224 u82 82),Z2349,Z2349⟩,⟨Z3200,(R Z7041 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4578 u36 36) u100 100),(R Z7663 u110 110),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),(R (R Z6388 u88 88) u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3353,(R Z7157 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3701,(R Z7259 u82 82),(R Z167 u36 36)⟩,⟨(R u22 Z1081 22),Z4888,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2083,Z5853,Z2083,Z2083⟩,⟨(R u127 Z2837 127),Z6580,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R Z7406 u88 88),(R u65 Z447 65)⟩,⟨(R u26 Z1300 26),(R (R Z5092 u36 36) u100 100),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2212,Z6128,Z2212,Z2212⟩,⟨(R (R Z3015 u90 90) u124 124),(R (R Z6750 u82 82) u88 88),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R Z692 u6 6),Z4348,(R Z7538 u88 88),(R Z692 u6 6)⟩,⟨Z1490,(R (R (R Z5454 u36 36) u96 96) u100 100),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6272,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),Z7071,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z917,Z4660,Z7687,Z917⟩,⟨(R u102 Z1757 102),(R Z5746 u96 96),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2597 49),Z6420,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R (R Z7181 u82 82) u104 104),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R (R Z7188 u82 82) u88 88),(R u1 Z4 1)⟩,⟨Z943,Z4680,Z7695,Z943⟩,⟨Z1785,(R Z5751 u96 96),Z1785,Z1785⟩,⟨(R u113 Z2622 113),Z6440,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3722,(R (R Z7265 u82 82) u104 104),(R Z190 u100 100)⟩,⟨(R u22 Z1091 22),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2105,Z5859,Z2105,Z2105⟩,⟨(R u127 Z2849 127),Z6595,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z459,Z3978,Z7412,Z459⟩,⟨(R u26 Z1305 26),(R Z5141 u96 96),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2229,Z6140,Z2229,Z2229⟩,⟨(R u63 Z3023 63),(R Z6761 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4426 u96 96),(R (R Z7547 u88 88) u104 104),(R Z697 u6 6)⟩,⟨Z1497,(R (R Z5462 u96 96) u124 124),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6291,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3242 63),(R Z7084 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R (R Z7205 u82 82) u88 88),(R u65 Z28 65)⟩,⟨Z973,(R (R (R Z4741 u36 36) u76 76) u100 100),Z7721,Z973⟩,⟨(R Z1892 u38 38),(R (R Z5776 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2673 u36 36),Z6484,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u70 Z275 70),Z3760,(R Z7285 u82 82),(R u70 Z275 70)⟩,⟨(R Z1176 u88 88),(R Z4963 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2137,(R Z5963 u82 82),Z2137,Z2137⟩,⟨Z2880,Z6627,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z513 15),(R Z4052 u76 76),Z7481,(R u15 Z513 15)⟩,⟨Z1371,Z5174,Z1371,Z1371⟩,⟨Z2261,(R (R Z6179 u82 82) u88 88),Z2261,Z2261⟩,⟨Z3096,(R Z6789 u110 110),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z737 15),Z4498,(R Z7565 u88 88),(R u15 Z737 15)⟩,⟨(R u22 Z1514 22),(R (R Z5606 u96 96) u124 124),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2505 u104 104),(R Z6335 u110 110),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3261 127),Z7105,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3632,(R Z7227 u82 82),(R u70 (R u65 Z66 65) 70)⟩,⟨Z989,(R Z4802 u96 96),Z7796,Z989⟩,⟨Z1977,(R Z5821 u124 124),Z1977,Z1977⟩,⟨(R u113 Z2733 113),Z6524,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3811,(R (R Z7313 u88 88) u104 104),(R u79 Z334 79)⟩,⟨(R u22 Z1198 22),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2153,(R Z6004 u104 104),Z2153,Z2153⟩,⟨(R u49 Z2927 49),Z6672,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z579,Z4144,(R (R Z7505 u88 88) u104 104),Z579⟩,⟨Z1402,(R (R (R Z5258 u36 36) u96 96) u100 100),Z1402,Z1402⟩,⟨Z2304,(R (R Z6208 u82 82) u104 104),Z2304,Z2304⟩,⟨(R u127 Z3165 127),Z6836,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4558 u36 36) u100 100),Z7641,(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5671 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6368 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),Z7131,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R (R Z7244 u82 82) u110 110),(R u65 Z128 65)⟩,⟨Z1063,(R (R Z4860 u36 36) u100 100),Z1063,Z1063⟩,⟨(R Z2028 u104 104),Z5839,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2790,Z6559,Z2790,Z2790⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3861,(R Z7349 u110 110),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1289 26),(R (R Z5049 u76 76) u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2185 u110 110),Z6108,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u26 Z2969 26),Z6704,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4212 u96 96),(R (R Z7524 u88 88) u104 104),(R u79 Z647 79)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),Z5289,(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z2358,(R Z6232 u82 82),Z2358,Z2358⟩,⟨Z3214,(R Z7047 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4585 u36 36) u100 100),(R Z7670 u104 104),(R (R Z810 u76 76) u96 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5727 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6395 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,(R Z7163 u110 110),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3527,(R Z7193 u82 82),(R u1 Z9 1)⟩,⟨Z951,Z4696,Z7700,Z951⟩,⟨(R Z1789 u36 36),(R (R Z5764 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2633 113),Z6448,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z194,Z3727,(R Z7270 u82 82),Z194⟩,⟨(R u22 (R Z1101 u6 6) 22),(R Z4917 u76 76),(R u22 (R Z1101 u6 6) 22),(R u22 (R Z1101 u6 6) 22)⟩,⟨Z2112,(R Z5864 u124 124),Z2112,Z2112⟩,⟨Z2859,Z6600,Z2859,Z2859⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4012 u36 36) u100 100),Z7434,(R u26 Z475 26)⟩,⟨(R u26 Z1310 26),(R (R Z5149 u36 36) u100 100),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2240,(R Z6155 u110 110),Z2240,Z2240⟩,⟨(R u127 Z3057 127),Z6768,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4444,(R (R Z7551 u88 88) u104 104),(R u70 Z708 70)⟩,⟨(R u22 Z1502 22),(R (R Z5467 u36 36) u100 100),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2465,Z6302,Z2465,Z2465⟩,⟨(R u127 Z3249 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R (R Z7209 u82 82) u88 88),(R u65 Z32 65)⟩,⟨Z977,(R Z4757 u96 96),Z7726,Z977⟩,⟨Z1897,(R (R Z5780 u36 36) u100 100),Z1897,Z1897⟩,⟨(R Z2695 u124 124),Z6491,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3764,(R Z7290 u82 82),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u22 Z1183 22),(R Z4987 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2141,(R Z5973 u88 88),Z2141,Z2141⟩,⟨Z2886,(R (R Z6640 u104 104) u110 110),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7489 u88 88),(R u15 Z525 15)⟩,⟨Z1388,Z5183,Z1388,Z1388⟩,⟨(R Z2268 u36 36),(R Z6186 u82 82),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u63 Z3126 63),(R Z6795 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4508 u124 124),Z7577,(R u79 Z743 79)⟩,⟨(R u26 (R u22 Z1518 22) 26),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨(R u49 Z2516 49),Z6340,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3265 63),Z7110,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R Z7232 u82 82),(R u1 Z89 1)⟩,⟨Z1006,(R (R Z4828 u36 36) u100 100),(R (R Z7828 u104 104) u110 110),Z1006⟩,⟨Z1984,Z5825,Z1984,Z1984⟩,⟨(R u113 Z2744 113),Z6532,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3826,(R Z7319 u88 88),(R u79 Z343 79)⟩,⟨Z1235,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1235,Z1235⟩,⟨Z2164,(R Z6016 u110 110),Z2164,Z2164⟩,⟨(R u113 Z2940 113),Z6680,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z586,(R (R Z4152 u36 36) u100 100),(R Z7509 u88 88),Z586⟩,⟨(R u26 Z1407 26),(R Z5265 u96 96),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2319,(R Z6214 u82 82),Z2319,Z2319⟩,⟨Z3189,(R Z6866 u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4566 u36 36) u100 100),Z7654,(R u15 Z760 15)⟩,⟨Z1617,Z5689,Z1617,Z1617⟩,⟨(R u113 Z2537 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z7140,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3690,(R Z7251 u82 82),Z141⟩,⟨(R Z1071 u86 86),(R (R Z4865 u36 36) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2040,(R Z5845 u124 124),Z2040,Z2040⟩,⟨(R Z2801 u86 86),Z6566,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z424 1),Z3868,(R Z7381 u104 104),(R u1 Z424 1)⟩,⟨(R u26 Z1293 26),(R Z5053 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2189,(R Z6114 u88 88),Z2189,Z2189⟩,⟨(R u26 Z2984 26),Z6711,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z658 79),Z4242,(R Z7528 u88 88),(R u79 Z658 79)⟩,⟨Z1470,Z5298,Z1470,Z1470⟩,⟨Z2367,Z6246,Z2367,Z2367⟩,⟨(R Z3224 u110 110),(R Z7051 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4624,(R Z7674 u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5733 u96 96),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2570 113),Z6404,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3432,Z7170,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,(R Z7197 u82 82),(R u65 Z20 65)⟩,⟨Z964,(R Z4716 u124 124),Z7707,Z964⟩,⟨(R Z1812 u100 100),(R (R Z5768 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2645,Z6460,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z213 1),Z3739,(R (R (R Z7274 u82 82) u104 104) u110 110),(R u1 Z213 1)⟩,⟨Z1141,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1141,Z1141⟩,⟨Z2119,Z5870,Z2119,Z2119⟩,⟨Z2869,Z6611,Z2869,Z2869⟩⟩,⟨⟨Z503,Z4026,Z7439,Z503⟩,⟨Z1343,(R (R Z5153 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2245,Z6164,Z2245,Z2245⟩,⟨Z3080,Z6777,Z3080,Z3080⟩⟩,⟨⟨(R Z720 u110 110),Z4466,(R (R Z7557 u88 88) u110 110),(R Z720 u110 110)⟩,⟨(R u26 Z1506 26),(R (R Z5472 u36 36) u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2475,Z6310,Z2475,Z2475⟩,⟨(R u127 Z3253 127),(R Z7092 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R (R Z7213 u82 82) u88 88),(R u1 Z38 1)⟩,⟨Z981,Z4767,Z7754,Z981⟩,⟨(R u102 Z1906 102),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6497,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨Z300,Z3771,Z7296,Z300⟩,⟨Z1190,(R (R Z5005 u76 76) u96 96),Z1190,Z1190⟩,⟨Z2145,Z5984,Z2145,Z2145⟩,⟨(R (R Z2908 u88 88) u104 104),Z6656,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4100 u76 76),(R Z7496 u88 88),(R u79 Z551 79)⟩,⟨Z1393,Z5191,Z1393,Z1393⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z6194 u82 82),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3140 63),(R (R Z6802 u88 88) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4522 u96 96),Z7586,(R u79 Z747 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z5653 u36 36) u96 96) u100 100),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2525 113),(R Z6350 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z7114 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R Z7236 u82 82),(R u1 Z101 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z4849 u36 36) u96 96) u100 100),(R Z7839 u110 110),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2002,Z5829,Z2002,Z2002⟩,⟨(R u22 Z2757 22),Z6540,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z353,Z3832,Z7338,Z353⟩,⟨Z1274,(R (R Z5034 u76 76) u124 124),Z1274,Z1274⟩,⟨Z2171,Z6023,Z2171,Z2171⟩,⟨(R u113 Z2952 113),Z6688,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z591,Z4170,(R Z7513 u88 88),Z591⟩,⟨Z1411,(R (R Z5271 u36 36) u100 100),Z1411,Z1411⟩,⟨(R Z2344 u110 110),(R (R Z6219 u82 82) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3196,(R Z7038 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4574 u36 36) u100 100),(R Z7660 u104 104),(R u15 Z764 15)⟩,⟨Z1630,(R (R (R Z5711 u36 36) u96 96) u100 100),Z1630,Z1630⟩,⟨(R u49 Z2542 49),(R Z6383 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,Z7150,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3696,(R Z7256 u82 82),(R Z163 u36 36)⟩,⟨(R u22 Z1077 22),Z4884,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5849,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z2820 63),Z6572,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R Z7402 u88 88),(R u65 Z440 65)⟩,⟨(R u26 Z1297 26),Z5066,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2203,Z6120,Z2203,Z2203⟩,⟨(R Z3012 u124 124),Z6746,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z678,(R Z4328 u96 96),(R Z7534 u88 88),Z678⟩,⟨Z1480,(R Z5432 u96 96),Z1480,Z1480⟩,⟨(R Z2373 u38 38),Z6260,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3228 u110 110),Z7057,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u26 (R u22 Z875 22) 26),Z4636,(R Z7683 u110 110),(R u26 (R u22 Z875 22) 26)⟩,⟨(R Z1737 u38 38),(R Z5738 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,Z6411,Z2594,Z2594⟩,⟨Z3445,(R (R Z7174 u82 82) u88 88),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,(R Z7201 u82 82),(R u65 Z24 65)⟩,⟨Z969,(R Z4730 u124 124),(R Z7715 u104 104),Z969⟩,⟨Z1817,(R (R (R Z5772 u36 36) u100 100) u124 124),Z1817,Z1817⟩,⟨(R Z2668 u36 36),Z6472,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3746,(R Z7278 u82 82),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1154,(R Z4933 u76 76),Z1154,Z1154⟩,⟨Z2133,Z5934,Z2133,Z2133⟩,⟨Z2875,Z6619,Z2875,Z2875⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4034,Z7443,(R (R Z509 u76 76) u90 90)⟩,⟨Z1364,Z5165,Z1364,Z1364⟩,⟨Z2252,(R Z6172 u82 82),Z2252,Z2252⟩,⟨Z3091,Z6783,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z730 15),Z4482,(R (R Z7561 u88 88) u110 110),(R u15 Z730 15)⟩,⟨Z1510,Z5505,Z1510,Z1510⟩,⟨Z2479,Z6320,Z2479,Z2479⟩,⟨(R u127 Z3257 127),Z7096,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R (R Z7220 u82 82) u104 104),(R u1 Z45 1)⟩,⟨Z985,Z4777,Z7762,Z985⟩,⟨(R u102 (R u70 Z1957 70) 102),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u49 Z2719 49),Z6512,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3795,Z7305,(R u15 Z318 15)⟩,⟨(R u22 Z1194 22),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2149,Z5996,Z2149,Z2149⟩,⟨Z2912,Z6664,Z2912,Z2912⟩⟩,⟨⟨Z567,(R (R Z4116 u76 76) u124 124),(R Z7501 u88 88),Z567⟩,⟨(R u26 Z1398 26),Z5219,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2300,(R Z6200 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6826,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4542 u96 96),Z7631,(R u79 Z751 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5662 u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2529 113),(R Z6360 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R Z7121 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,(R Z7240 u82 82),(R u65 Z117 65)⟩,⟨Z1023,(R Z4855 u96 96),(R Z7851 u110 110),Z1023⟩,⟨Z2022,Z5834,Z2022,Z2022⟩,⟨(R Z2774 u38 38),Z6551,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z377 u6 6),Z3848,Z7343,(R Z377 u6 6)⟩,⟨(R Z1283 u90 90),(R Z5042 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2178,Z6028,Z2178,Z2178⟩,⟨(R u113 Z2958 113),(R Z6696 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4184 u124 124),(R (R Z7518 u88 88) u110 110),(R u15 Z634 15)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z5275 u36 36) u100 100) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨Z2351,(R Z6227 u82 82),Z2351,Z2351⟩,⟨Z3201,(R Z7042 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4579 u36 36) u100 100),Z7665,(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z5715 u36 36) u96 96) u100 100) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6390 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z7158,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z173,Z3703,(R Z7260 u82 82),Z173⟩,⟨(R u22 Z1083 22),Z4894,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2084,Z5854,Z2084,Z2084⟩,⟨(R u127 Z2840 127),Z6584,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R (R Z7407 u88 88) u110 110),(R u65 Z449 65)⟩,⟨(R u26 Z1301 26),(R Z5127 u96 96),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2214,Z6131,Z2214,Z2214⟩,⟨(R Z3016 u90 90),(R Z6752 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z693 u6 6),Z4352,(R Z7541 u88 88),(R Z693 u6 6)⟩,⟨Z1492,(R Z5457 u96 96),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6276,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z7077,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z938,Z4664,Z7688,Z938⟩,⟨(R Z1762 u100 100),(R Z5747 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2598 49),(R Z6424 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R Z7183 u82 82),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R Z7190 u82 82),(R u1 Z6 1)⟩,⟨Z948,Z4684,Z7696,Z948⟩,⟨(R Z1786 u36 36),(R (R Z5761 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2623 113),Z6442,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3724,(R Z7266 u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1094 22),(R Z4913 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2107,(R Z5860 u124 124),Z2107,Z2107⟩,⟨(R u127 Z2850 127),Z6596,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u26 Z469 26),Z4002,Z7423,(R u26 Z469 26)⟩,⟨(R u26 Z1306 26),(R Z5143 u96 96),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2236,(R Z6144 u104 104),Z2236,Z2236⟩,⟨(R u63 Z3024 63),(R Z6762 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4428 u96 96),(R (R (R Z7548 u88 88) u104 104) u110 110),(R u70 Z702 70)⟩,⟨Z1499,(R Z5463 u96 96),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6292,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),(R Z7085 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R (R Z7206 u82 82) u88 88),(R u65 Z29 65)⟩,⟨Z974,(R Z4744 u76 76),Z7722,Z974⟩,⟨(R Z1893 u38 38),(R (R (R Z5777 u36 36) u100 100) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2680,Z6488,Z2680,Z2680⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3761,(R Z7286 u82 82),(R u102 (R u70 Z277 70) 102)⟩,⟨(R Z1177 u88 88),(R (R Z4980 u76 76) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2138,(R Z5964 u82 82),Z2138,Z2138⟩,⟨Z2881,Z6628,Z2881,Z2881⟩⟩,⟨⟨(R u15 Z518 15),(R Z4072 u76 76),Z7482,(R u15 Z518 15)⟩,⟨Z1375,Z5175,Z1375,Z1375⟩,⟨(R Z2263 u36 36),(R (R Z6180 u82 82) u88 88),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3097,Z6791,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z739 15),Z4500,(R Z7566 u88 88),(R u15 Z739 15)⟩,⟨(R u22 Z1515 22),(R (R Z5609 u36 36) u100 100),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2509 49),(R Z6336 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3262 127),Z7106,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3633,(R Z7229 u82 82),(R u70 (R u65 Z68 65) 70)⟩,⟨Z990,(R (R Z4803 u36 36) u100 100),Z7807,Z990⟩,⟨Z1978,Z5822,Z1978,Z1978⟩,⟨(R u113 Z2738 113),Z6525,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3813,(R Z7315 u88 88),(R u79 Z335 79)⟩,⟨Z1199,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1199,Z1199⟩,⟨Z2154,Z6008,Z2154,Z2154⟩,⟨(R u49 Z2929 49),(R Z6675 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z580,(R Z4146 u96 96),(R Z7506 u88 88),Z580⟩,⟨Z1404,(R Z5260 u96 96),Z1404,Z1404⟩,⟨Z2314,(R Z6210 u82 82),Z2314,Z2314⟩,⟨(R u127 Z3166 127),Z6837,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4560 u36 36) u100 100),Z7642,(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5680,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6371 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7132,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,(R Z7245 u82 82),(R u65 Z129 65)⟩,⟨Z1064,(R (R Z4861 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2029,Z5842,Z2029,Z2029⟩,⟨(R u102 Z2791 102),Z6560,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z406,Z3863,Z7350,Z406⟩,⟨(R u26 Z1290 26),(R Z5050 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2186,Z6110,Z2186,Z2186⟩,⟨Z2977,Z6706,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4214 u36 36) u100 100),(R Z7525 u88 88),(R u79 Z648 79)⟩,⟨Z1447,Z5293,Z1447,Z1447⟩,⟨Z2360,Z6236,Z2360,Z2360⟩,⟨Z3216,(R Z7048 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4586 u36 36) u100 100),(R Z7671 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5728 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6396 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,Z7165,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,(R Z7194 u82 82),(R u1 Z12 1)⟩,⟨Z952,(R Z4704 u124 124),(R Z7701 u110 110),Z952⟩,⟨Z1808,(R (R Z5765 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6450,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3729,(R Z7271 u82 82),(R u1 Z206 1)⟩,⟨(R u22 (R Z1102 u6 6) 22),(R Z4918 u76 76),(R u22 (R Z1102 u6 6) 22),(R u22 (R Z1102 u6 6) 22)⟩,⟨Z2113,Z5865,Z2113,Z2113⟩,⟨Z2862,(R Z6604 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u26 Z478 26),Z4018,Z7435,(R u26 Z478 26)⟩,⟨(R u26 Z1311 26),(R (R Z5150 u36 36) u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2241,Z6159,Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R Z6772 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z709,Z4452,(R Z7552 u88 88),Z709⟩,⟨Z1503,(R (R Z5469 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2466,Z6304,Z2466,Z2466⟩,⟨(R u127 Z3250 127),(R Z7089 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R (R Z7210 u82 82) u88 88),(R u65 Z34 65)⟩,⟨Z978,Z4761,(R Z7728 u110 110),Z978⟩,⟨(R u102 Z1899 102),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2696 u100 100),Z6492,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3765,(R Z7291 u82 82),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u22 Z1184 22),(R Z4988 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2142,(R Z5974 u88 88),Z2142,Z2142⟩,⟨Z2896,(R Z6644 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7490 u88 88),(R u15 Z530 15)⟩,⟨Z1389,Z5186,Z1389,Z1389⟩,⟨Z2269,(R Z6188 u82 82),Z2269,Z2269⟩,⟨(R u63 Z3127 63),(R Z6798 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4510,(R Z7581 u104 104),(R u79 Z744 79)⟩,⟨(R u26 Z1519 26),(R (R Z5616 u36 36) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2517 49),Z6342,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3266 63),(R Z7111 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R Z7233 u82 82),(R u1 Z90 1)⟩,⟨Z1016,(R Z4836 u124 124),(R Z7832 u104 104),Z1016⟩,⟨Z1989,(R Z5826 u124 124),Z1989,Z1989⟩,⟨(R u113 Z2745 113),Z6535,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,Z7332,(R u79 Z344 79)⟩,⟨(R u26 Z1236 26),(R Z5030 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2165,Z6019,Z2165,Z2165⟩,⟨(R u113 Z2943 113),Z6682,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z588,Z4160,(R Z7510 u88 88),Z588⟩,⟨(R u26 Z1408 26),(R Z5267 u96 96),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2339,(R Z6215 u82 82),Z2339,Z2339⟩,⟨Z3191,(R Z6867 u104 104),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4568 u36 36) u100 100),(R Z7656 u110 110),(R u15 Z761 15)⟩,⟨Z1627,Z5693,Z1627,Z1627⟩,⟨(R u113 Z2538 113),(R (R Z6376 u88 88) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z7143,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z146,Z3691,(R Z7252 u82 82),Z146⟩,⟨(R Z1072 u86 86),(R (R (R Z4866 u36 36) u100 100) u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2050,Z5846,Z2050,Z2050⟩,⟨Z2806,Z6567,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z426 1),Z3873,(R Z7399 u88 88),(R u1 Z426 1)⟩,⟨(R u26 Z1294 26),(R (R Z5054 u76 76) u124 124),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2191,(R Z6115 u88 88),Z2191,Z2191⟩,⟨Z2986,Z6712,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z659 79),Z4243,(R Z7529 u88 88),(R u79 Z659 79)⟩,⟨Z1471,Z5304,Z1471,Z1471⟩,⟨(R Z2369 u38 38),Z6248,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3225,(R Z7052 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4628,Z7677,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5734 u96 96),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2572 113),Z6406,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3433,Z7171,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,(R (R Z7198 u82 82) u110 110),(R u65 Z21 65)⟩,⟨Z965,Z4718,Z7709,Z965⟩,⟨(R Z1813 u100 100),(R (R Z5769 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,Z6461,Z2647,Z2647⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3742,(R (R Z7275 u82 82) u104 104),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1142,(R Z4929 u76 76),Z1142,Z1142⟩,⟨Z2121,(R Z5872 u124 124),Z2121,Z2121⟩,⟨Z2871,Z6612,Z2871,Z2871⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4028,(R Z7440 u110 110),(R (R Z506 u76 76) u90 90)⟩,⟨Z1355,(R (R Z5154 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2246,Z6166,Z2246,Z2246⟩,⟨Z3085,(R Z6779 u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z726 15),(R Z4470 u96 96),(R Z7558 u88 88),(R u15 Z726 15)⟩,⟨(R u26 Z1507 26),Z5489,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2476,Z6311,Z2476,Z2476⟩,⟨(R u127 Z3254 127),(R Z7093 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R (R Z7214 u82 82) u88 88),(R u1 Z39 1)⟩,⟨Z982,(R Z4773 u96 96),(R Z7755 u110 110),Z982⟩,⟨Z1911,(R (R Z5785 u36 36) u100 100),Z1911,Z1911⟩,⟨Z2700,Z6500,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z308 15),Z3773,Z7298,(R u15 Z308 15)⟩,⟨Z1191,(R (R Z5007 u76 76) u96 96),Z1191,Z1191⟩,⟨Z2146,Z5992,Z2146,Z2146⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6659 u110 110),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4104 u76 76),(R Z7498 u88 88),(R u79 Z555 79)⟩,⟨Z1394,(R (R Z5212 u36 36) u100 100),Z1394,Z1394⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z6195 u82 82),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3151 127),(R Z6803 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4534 u96 96),Z7587,(R u79 Z748 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5656 u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2526 113),(R Z6352 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z7116,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R Z7237 u82 82),(R u1 Z104 1)⟩,⟨(R Z1020 u82 82),(R Z4851 u96 96),Z7842,(R Z1020 u82 82)⟩,⟨Z2015,(R Z5830 u124 124),Z2015,Z2015⟩,⟨(R u22 Z2762 22),(R Z6544 u104 104),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z360,Z3842,(R Z7339 u110 110),Z360⟩,⟨Z1277,(R Z5037 u76 76),Z1277,Z1277⟩,⟨Z2172,Z6024,Z2172,Z2172⟩,⟨(R u113 Z2953 113),(R Z6691 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z618,Z4174,(R Z7514 u88 88),Z618⟩,⟨Z1412,(R (R Z5272 u36 36) u100 100),Z1412,Z1412⟩,⟨(R Z2345 u110 110),(R (R Z6220 u82 82) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3197,(R (R Z7039 u82 82) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4576 u36 36) u100 100),Z7661,(R u15 Z765 15)⟩,⟨Z1631,(R (R (R Z5712 u36 36) u96 96) u100 100),Z1631,Z1631⟩,⟨(R u49 Z2543 49),(R Z6384 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R Z7155 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3697,(R Z7257 u82 82),(R Z164 u36 36)⟩,⟨(R u22 Z1078 22),Z4885,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R Z2054 u38 38),Z5851,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6576 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3880,(R Z7403 u88 88),(R u65 Z441 65)⟩,⟨(R u26 Z1298 26),Z5070,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2204,Z6124,Z2204,Z2204⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6748 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z684,(R (R Z4330 u36 36) u100 100),(R Z7536 u88 88),Z684⟩,⟨Z1481,(R Z5443 u96 96),Z1481,Z1481⟩,⟨(R Z2374 u38 38),Z6264,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R Z3229 u110 110),(R Z7068 u88 88),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u26 (R u22 Z881 22) 26),Z4652,(R Z7684 u110 110),(R u26 (R u22 Z881 22) 26)⟩,⟨(R u102 Z1755 102),(R Z5739 u96 96),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2595 49),Z6412,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,(R Z7176 u82 82),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R (R Z7202 u82 82) u88 88),(R u65 Z25 65)⟩,⟨Z970,(R Z4733 u76 76),(R Z7716 u104 104),Z970⟩,⟨Z1871,(R (R Z5773 u36 36) u100 100),Z1871,Z1871⟩,⟨(R Z2670 u36 36),Z6474,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R (R Z7279 u82 82) u110 110),(R u65 Z232 65)⟩,⟨Z1167,(R (R Z4935 u76 76) u124 124),Z1167,Z1167⟩,⟨Z2134,Z5942,Z2134,Z2134⟩,⟨Z2876,Z6620,Z2876,Z2876⟩⟩,⟨⟨(R Z510 u90 90),Z4038,Z7459,(R Z510 u90 90)⟩,⟨Z1366,Z5167,Z1366,Z1366⟩,⟨Z2254,(R Z6174 u82 82),Z2254,Z2254⟩,⟨Z3093,Z6784,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z731 15),Z4486,(R (R Z7562 u88 88) u110 110),(R u15 Z731 15)⟩,⟨(R u26 (R u22 Z1511 22) 26),(R Z5506 u124 124),(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6330,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u127 Z3258 127),(R Z7100 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3618,(R Z7222 u82 82),(R u70 (R u65 Z62 65) 70)⟩,⟨Z986,Z4779,(R Z7765 u110 110),Z986⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5818,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u113 Z2727 113),Z6514,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3799,(R Z7308 u88 88),(R u15 Z320 15)⟩,⟨(R u22 Z1195 22),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2150,Z5998,Z2150,Z2150⟩,⟨(R u49 Z2920 49),Z6667,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z569,(R Z4118 u76 76),(R Z7502 u88 88),Z569⟩,⟨Z1399,Z5221,Z1399,Z1399⟩,⟨Z2301,(R Z6202 u82 82),Z2301,Z2301⟩,⟨(R u127 Z3162 127),Z6827,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4548 u96 96) u124 124),Z7632,(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5664 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6362 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),Z7123,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R (R Z7241 u82 82) u104 104),(R u65 Z118 65)⟩,⟨(R u22 Z1025 22),(R Z4856 u96 96),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2024 u104 104),Z5836,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2781,Z6552,Z2781,Z2781⟩⟩,⟨⟨Z378,Z3854,Z7345,Z378⟩,⟨(R Z1285 u90 90),(R Z5044 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2182,(R Z6102 u82 82),Z2182,Z2182⟩,⟨Z2961,(R Z6699 u110 110),Z2961,Z2961⟩⟩,⟨⟨Z643,Z4186,(R Z7519 u88 88),Z643⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R Z5276 u36 36) u100 100),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨Z2352,(R Z6228 u82 82),Z2352,Z2352⟩,⟨Z3208,(R Z7044 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4580 u36 36) u100 100),Z7666,(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6391 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R Z7159 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z179,Z3716,(R (R Z7261 u82 82) u110 110),Z179⟩,⟨(R u22 Z1085 22),Z4897,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2095,(R Z5855 u124 124),Z2095,Z2095⟩,⟨(R u127 Z2841 127),(R Z6587 u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R Z7408 u88 88),(R u65 Z450 65)⟩,⟨(R u26 Z1302 26),(R (R Z5128 u36 36) u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2217,Z6132,Z2217,Z2217⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6753 u82 82),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z694,Z4354,(R Z7544 u88 88),Z694⟩,⟨Z1494,(R Z5459 u96 96),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6280 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),Z7080,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z939,(R Z4668 u124 124),(R Z7690 u104 104),Z939⟩,⟨Z1765,(R (R Z5748 u96 96) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2606 49),Z6428,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3463,(R (R Z7184 u82 82) u110 110),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R Z7191 u82 82),(R u1 Z7 1)⟩,⟨Z949,(R Z4688 u124 124),Z7697,Z949⟩,⟨(R Z1787 u36 36),(R (R Z5762 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2624 113),Z6446,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3725,(R Z7267 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 (R Z1097 u6 6) 22),(R Z4914 u76 76),(R u22 (R Z1097 u6 6) 22),(R u22 (R Z1097 u6 6) 22)⟩,⟨Z2108,(R Z5862 u124 124),Z2108,Z2108⟩,⟨(R u127 Z2852 127),Z6598,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4006 u96 96),Z7429,(R u26 Z471 26)⟩,⟨(R u26 Z1307 26),(R Z5144 u96 96),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2237,Z6148,Z2237,Z2237⟩,⟨(R u63 Z3025 63),(R Z6765 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z703,(R (R Z4432 u36 36) u100 100),(R (R Z7549 u88 88) u104 104),Z703⟩,⟨Z1500,(R (R Z5465 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6294 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7086 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R (R Z7207 u82 82) u88 88),(R u65 Z30 65)⟩,⟨Z975,(R Z4747 u76 76),(R Z7723 u110 110),Z975⟩,⟨(R Z1894 u38 38),(R (R Z5778 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2686,Z6489,Z2686,Z2686⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3762,(R (R Z7288 u82 82) u110 110),(R u102 (R u70 Z282 70) 102)⟩,⟨(R Z1179 u88 88),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2139,Z5968,Z2139,Z2139⟩,⟨Z2883,(R Z6632 u104 104),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z519 15),(R Z4076 u76 76),Z7486,(R u15 Z519 15)⟩,⟨Z1376,Z5177,Z1376,Z1376⟩,⟨(R Z2264 u36 36),(R Z6182 u82 82),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3124,(R Z6793 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z741 15),Z4502,Z7567,(R u15 Z741 15)⟩,⟨Z1516,(R (R Z5613 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2514 49),Z6338,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z7107,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R Z7230 u82 82),(R u65 Z70 65)⟩,⟨Z1004,Z4810,Z7817,Z1004⟩,⟨Z1980,Z5823,Z1980,Z1980⟩,⟨(R u113 Z2739 113),Z6526,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3814,(R Z7317 u88 88),(R u79 Z340 79)⟩,⟨Z1202,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1202,Z1202⟩,⟨Z2155,Z6012,Z2155,Z2155⟩,⟨(R u49 Z2930 49),(R Z6676 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z581,(R Z4148 u96 96),(R Z7507 u88 88),Z581⟩,⟨(R u26 Z1405 26),(R Z5261 u96 96),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2315,(R Z6211 u82 82),Z2315,Z2315⟩,⟨Z3177,Z6854,Z3177,Z3177⟩⟩,⟨⟨Z758,(R (R Z4561 u36 36) u100 100),Z7652,Z758⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5683,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6372 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R Z7133 u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,(R Z7246 u82 82),(R u65 Z130 65)⟩,⟨Z1069,(R (R Z4863 u36 36) u100 100),Z1069,Z1069⟩,⟨Z2038,Z5843,Z2038,Z2038⟩,⟨(R u102 Z2793 102),Z6562,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3864,Z7351,(R u1 Z414 1)⟩,⟨(R u26 Z1291 26),(R Z5051 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2187 u110 110),Z6111,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u26 Z2978 26),Z6707,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4216 u36 36) u100 100),(R Z7526 u88 88),(R u79 Z656 79)⟩,⟨Z1467,Z5295,Z1467,Z1467⟩,⟨Z2361,(R Z6240 u88 88),Z2361,Z2361⟩,⟨Z3218,(R (R Z7049 u82 82) u110 110),Z3218,Z3218⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4587 u36 36) u100 100),(R Z7672 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5729 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2568 113),(R Z6398 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3415,Z7166,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R (R Z7195 u82 82) u104 104),(R u1 Z18 1)⟩,⟨Z960,Z4706,Z7702,Z960⟩,⟨Z1809,(R (R (R Z5766 u36 36) u100 100) u124 124),Z1809,Z1809⟩,⟨(R u113 Z2635 113),Z6452,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3733,(R (R Z7272 u82 82) u104 104),(R u1 Z211 1)⟩,⟨Z1129,(R Z4920 u76 76),Z1129,Z1129⟩,⟨Z2115,Z5867,Z2115,Z2115⟩,⟨Z2865,Z6607,Z2865,Z2865⟩⟩,⟨⟨Z481,Z4022,Z7436,Z481⟩,⟨(R u26 Z1314 26),(R (R Z5151 u36 36) u100 100),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2242,Z6160,Z2242,Z2242⟩,⟨(R u127 Z3062 127),Z6774,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4456,(R (R Z7553 u88 88) u110 110),(R u70 Z711 70)⟩,⟨Z1504,(R (R Z5470 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2467,Z6306,Z2467,Z2467⟩,⟨(R u127 Z3251 127),(R Z7090 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z35,Z3593,(R (R (R Z7211 u82 82) u88 88) u110 110),Z35⟩,⟨Z979,Z4763,Z7730,Z979⟩,⟨(R u102 Z1900 102),(R (R Z5782 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6494,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3767,(R Z7292 u82 82),(R u102 (R u70 Z291 70) 102)⟩,⟨(R u22 Z1185 22),(R (R Z4989 u76 76) u124 124),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2143,(R Z5976 u88 88),Z2143,Z2143⟩,⟨(R Z2906 u104 104),(R Z6648 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4096 u76 76),(R Z7491 u88 88),(R u15 Z531 15)⟩,⟨Z1390,Z5187,Z1390,Z1390⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6190 u82 82),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3128 63),(R (R Z6799 u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4514 u36 36) u96 96) u100 100),Z7583,(R u79 Z745 79)⟩,⟨(R u22 Z1520 22),(R Z5641 u124 124),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2518 49),Z6346,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z7112,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R (R Z7234 u82 82) u110 110),(R u1 Z91 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4839 u36 36) u100 100),(R Z7833 u110 110),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1990,Z5827,Z1990,Z1990⟩,⟨Z2750,Z6536,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z346 79),Z3830,Z7335,(R u79 Z346 79)⟩,⟨Z1261,(R Z5031 u76 76),Z1261,Z1261⟩,⟨Z2166,Z6020,Z2166,Z2166⟩,⟨(R u113 Z2946 113),Z6683,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z589,Z4164,(R Z7511 u88 88),Z589⟩,⟨(R u26 Z1409 26),(R (R Z5269 u36 36) u100 100),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2342 u110 110),(R Z6216 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3194,Z6876,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4570 u36 36) u100 100),Z7658,(R u15 Z762 15)⟩,⟨Z1628,(R (R (R Z5709 u36 36) u96 96) u100 100),Z1628,Z1628⟩,⟨(R u113 Z2540 113),(R Z6379 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,Z7144,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z152,Z3692,(R (R Z7253 u82 82) u110 110),Z152⟩,⟨(R Z1074 u86 86),(R (R Z4867 u36 36) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5847,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),Z6568,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R Z7400 u88 88),(R u65 Z434 65)⟩,⟨(R u26 Z1295 26),(R Z5062 u96 96),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2197,(R Z6116 u88 88),Z2197,Z2197⟩,⟨Z2997,(R Z6731 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z660 79),Z4320,(R Z7530 u88 88),(R u79 Z660 79)⟩,⟨Z1478,Z5307,Z1478,Z1478⟩,⟨(R Z2370 u38 38),Z6252,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3226 u110 110),(R Z7054 u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4632,Z7680,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5736 u96 96) u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2573 113),Z6408,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,Z7172,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,(R Z7199 u82 82),(R u65 Z22 65)⟩,⟨Z966,Z4720,Z7710,Z966⟩,⟨(R Z1814 u100 100),(R (R Z5770 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2656,Z6464,Z2656,Z2656⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3743,(R (R Z7276 u82 82) u104 104),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1150,(R Z4931 u76 76),Z1150,Z1150⟩,⟨Z2130,Z5890,Z2130,Z2130⟩,⟨Z2872,(R Z6615 u110 110),Z2872,Z2872⟩⟩,⟨⟨(R Z507 u76 76),Z4030,Z7441,(R Z507 u76 76)⟩,⟨Z1356,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1356,Z1356⟩,⟨Z2248,Z6167,Z2248,Z2248⟩,⟨Z3086,Z6781,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4474 u36 36) u100 100),(R Z7559 u88 88),(R u15 Z727 15)⟩,⟨(R u22 Z1508 22),Z5490,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2477,Z6314,Z2477,Z2477⟩,⟨(R u127 Z3255 127),(R Z7094 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R Z7215 u82 82),(R u1 Z43 1)⟩,⟨Z983,(R (R Z4774 u36 36) u100 100),Z7758,Z983⟩,⟨Z1923,(R (R (R Z5786 u36 36) u100 100) u124 124),Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z6504,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3793,Z7299,(R u15 Z309 15)⟩,⟨Z1192,(R (R Z5008 u76 76) u96 96),Z1192,Z1192⟩,⟨Z2147,Z5994,Z2147,Z2147⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6660 u110 110),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4108 u76 76),(R Z7499 u88 88),(R u79 Z556 79)⟩,⟨(R u26 Z1395 26),Z5214,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6196 u82 82),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3152 127),(R Z6804 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4538 u96 96),(R Z7617 u104 104),(R u79 Z749 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5658 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2527 113),(R Z6354 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z7117,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R Z7238 u82 82),(R u65 Z115 65)⟩,⟨(R Z1021 u88 88),(R Z4852 u96 96),(R Z7845 u110 110),(R Z1021 u88 88)⟩,⟨Z2016,Z5831,Z2016,Z2016⟩,⟨(R u22 Z2768 22),Z6547,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z372,Z3843,Z7340,Z372⟩,⟨Z1280,(R Z5038 u76 76),Z1280,Z1280⟩,⟨Z2176,Z6026,Z2176,Z2176⟩,⟨(R u113 Z2955 113),(R Z6692 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4176,(R (R Z7515 u88 88) u104 104),(R u15 Z621 15)⟩,⟨Z1413,(R (R Z5273 u36 36) u100 100),Z1413,Z1413⟩,⟨Z2347,(R Z6223 u82 82),Z2347,Z2347⟩,⟨Z3199,(R Z7040 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4577 u36 36) u100 100),Z7662,(R u15 Z766 15)⟩,⟨Z1659,(R (R (R Z5713 u36 36) u96 96) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2544 49),(R (R Z6387 u88 88) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R Z7156 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3699,(R (R Z7258 u82 82) u104 104),(R Z165 u36 36)⟩,⟨(R u22 Z1080 22),Z4886,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5852 u124 124),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z6579,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R (R Z7404 u88 88) u104 104),(R u65 Z446 65)⟩,⟨(R u26 Z1299 26),Z5072,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2211,Z6126,Z2211,Z2211⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z6749 u82 82),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z690,Z4344,(R Z7537 u88 88),Z690⟩,⟨Z1482,Z5450,Z1482,Z1482⟩,⟨Z2401,(R Z6268 u104 104),Z2401,Z2401⟩,⟨(R u63 Z3233 63),Z7070,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u26 (R u22 Z882 22) 26),Z4656,Z7685,(R u26 (R u22 Z882 22) 26)⟩,⟨(R u102 Z1756 102),(R Z5743 u96 96),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2596 49),Z6416,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,(R Z7177 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R (R Z7203 u82 82) u88 88),(R u65 Z26 65)⟩,⟨Z971,(R Z4738 u76 76),(R Z7717 u104 104),Z971⟩,⟨Z1885,(R (R Z5774 u36 36) u100 100),Z1885,Z1885⟩,⟨(R Z2671 u36 36),Z6476,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3758,(R Z7282 u82 82),(R u65 Z237 65)⟩,⟨Z1168,(R (R Z4955 u76 76) u96 96),Z1168,Z1168⟩,⟨Z2135,Z5943,Z2135,Z2135⟩,⟨Z2877,Z6623,Z2877,Z2877⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4046,Z7466,(R (R Z511 u76 76) u90 90)⟩,⟨Z1369,Z5168,Z1369,Z1369⟩,⟨Z2255,(R Z6176 u82 82),Z2255,Z2255⟩,⟨Z3094,Z6785,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z732 15),Z4490,(R (R Z7563 u88 88) u110 110),(R u15 Z732 15)⟩,⟨(R u26 Z1512 26),(R (R (R Z5598 u36 36) u96 96) u100 100),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6331,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u127 Z3259 127),Z7102,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R Z7224 u82 82),(R u65 Z63 65)⟩,⟨Z987,Z4780,Z7768,Z987⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5819,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u113 Z2731 113),Z6516,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3800,(R Z7309 u88 88),(R u79 Z328 79)⟩,⟨(R u22 Z1196 22),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2151,Z5999,Z2151,Z2151⟩,⟨(R u49 Z2921 49),Z6668,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z576,Z4140,(R Z7503 u88 88),Z576⟩,⟨Z1400,(R (R Z5237 u36 36) u100 100),Z1400,Z1400⟩,⟨Z2302,(R Z6203 u82 82),Z2302,Z2302⟩,⟨(R u127 Z3163 127),Z6829,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4550 u96 96),(R Z7636 u104 104),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5665 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6363 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z7126,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R Z7242 u82 82),(R u65 Z126 65)⟩,⟨(R u22 Z1026 22),(R (R Z4857 u96 96) u124 124),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z2025 u104 104),(R Z5837 u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u102 Z2782 102),(R Z6555 u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u70 Z380 70),Z3858,(R Z7346 u104 104),(R u70 Z380 70)⟩,⟨(R Z1286 u90 90),(R Z5046 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2183 u110 110),(R Z6103 u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2965,(R Z6700 u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z645 79),Z4188,(R Z7520 u88 88),(R u79 Z645 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z5285,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2354,(R Z6230 u82 82),Z2354,Z2354⟩,⟨Z3210,(R Z7045 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4582 u36 36) u100 100) u124 124),(R Z7667 u104 104),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5725 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6392 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,Z7161,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3718,(R Z7263 u82 82),(R Z188 u76 76)⟩,⟨(R u22 Z1087 22),Z4900,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2096,Z5856,Z2096,Z2096⟩,⟨(R u127 Z2846 127),(R Z6588 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3974 u76 76),(R Z7409 u88 88),(R u65 Z452 65)⟩,⟨(R u26 Z1303 26),Z5137,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2223,Z6136,Z2223,Z2223⟩,⟨Z3018,(R (R Z6757 u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z695 u6 6),Z4356,(R Z7545 u88 88),(R Z695 u6 6)⟩,⟨Z1495,(R Z5460 u96 96),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6284,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7082 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z940,Z4672,Z7692,Z940⟩,⟨Z1782,(R Z5749 u96 96),Z1782,Z1782⟩,⟨(R u49 Z2610 49),Z6432,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,(R Z7185 u82 82),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33980 ok33980)
