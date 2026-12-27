import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s26656 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 909834883848290372) (lf 57349)) (node (lf 31338833174565) (lf 123159127523406) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315529741) (lf 105014500917286) (lf 7315529741) (lf 7315529741)) (node (lf 7852679219) (lf 6125057704176870785044) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 1008919579315667022) (lf 2885787659) (lf 2885787659)) (node (lf 133603213631667) (lf 8265069192104676802624) (lf 133603213631667) (lf 133603213631667)) (node (lf 120960574849172) (lf 122607492825138) (lf 120960574849172) (lf 120960574849172)) (node (lf 139105067049149) (lf 747687703466000420) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 116558702747794) (lf 92369446043676) (lf 116558702747794) (lf 116558702747794)) (node (lf 35737953443865) (lf 122604673695752) (lf 35737953443865) (lf 35737953443865)) (node (lf 9298167940976811344028) (lf 122609103437898) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3211529) (lf 1062940778772693030) (lf 3211529) (lf 3211529))) (node (node (lf 778255) (lf 8265006128515753967656) (lf 778255) (lf 778255)) (node (lf 141300197728441) (lf 1004393986301149204) (lf 141300197728441) (lf 141300197728441)) (node (lf 15503777959) (lf 1062924286098276360) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 909834881834975280) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 3539327) (lf 115455700910160) (lf 1335443)) (node (lf 57728186064937) (lf 131956428636256) (lf 57728186064937) (lf 57728186064937)) (node (lf 62128917192783) (lf 1004418176765280294) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 747678909788897300) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246853) (lf 819747494782369816) (lf 10537246853) (lf 10537246853)) (node (lf 64324987412501) (lf 8265105228598277226574) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120868889) (lf 1004418178241675324) (lf 8120868889) (lf 8120868889)) (node (lf 909407) (lf 882795691481890852) (lf 909407) (lf 909407))) (node (node (lf 3825410069) (lf 136349911810076) (lf 3825410069) (lf 3825410069)) (node (lf 67623924949035) (lf 122604674252808) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564941984) (lf 1062964968028889170) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490077) (lf 882796794214907942) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 9150548923247225389096) (lf 1318945) (lf 1318945)) (node (lf 15369674949) (lf 122605479264276) (lf 15369674949) (lf 15369674949)) (node (lf 16040943819) (lf 1062924286635638792) (lf 16040943819) (lf 16040943819)) (node (lf 3293521) (lf 7785283632) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221568645) (lf 864783498371137576) (lf 13221568645) (lf 13221568645)) (node (lf 837765199679471754) (lf 8855364992568851546158) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605092909203) (lf 945860936517435434) (lf 133605092909203) (lf 133605092909203)) (node (lf 17181909238) (lf 801722102901522452) (lf 17181909238) (lf 17181909238))) (node (node (lf 9530605704) (lf 14630469656) (lf 9530605704) (lf 9530605704)) (node (lf 93694038668630720082395158) (lf 9150548947436481200212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191345281055680184474) (lf 1004423676336767044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1827007) (lf 828752498369429540) (lf 1827007) (lf 1827007))) (node (node (lf 14698373275) (lf 8043744272225569259548) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 1004400582834143244) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 129750157590623) (lf 1892547) (lf 1892547)) (node (lf 3244337) (lf 846770196219133994) (lf 3244337) (lf 3244337))) (node (node (lf 417827) (lf 123156980039726) (lf 417827) (lf 417827)) (node (lf 13289160840) (lf 860280998322323492) (lf 13289160840) (lf 13289160840)) (node (lf 138554573168868) (lf 747674511742386188) (lf 138554573168868) (lf 138554573168868)) (node (lf 3539291) (lf 97864320352306) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208351879) (lf 14631067738) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 1080977167783411764) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820693) (lf 129749620613168) (lf 6241820693) (lf 6241820693)) (node (lf 16846250171) (lf 8707773011286746021908) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 1116998268757737496) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 8855446081551400173658) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 108858631249990) (lf 8389369941) (lf 8389369941)) (node (lf 17249018097) (lf 90166933454884) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719730837) (lf 783718697629237288) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551150198940) (lf 1004418175020449804) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564517) (lf 6567779555349635563528) (lf 7852564517) (lf 7852564517)) (node (lf 3440955) (lf 97864319909936) (lf 3440955) (lf 3440955))) (node (node (lf 30239724216359) (lf 131953610063926) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 1004413778584485924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946281) (lf 7453367388276404027404) (lf 62129856946281) (lf 62129856946281)) (node (lf 3228009) (lf 101162855235640) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 90119) (lf 3424633) (lf 1062957271447371844) (lf 90119)) (node (lf 26940786663433) (lf 117661971955796) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315628045) (lf 860288695038050342) (lf 7315628045) (lf 7315628045)) (node (lf 16577880243) (lf 6789140490831622602772) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403029131) (lf 1117010363385823267) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376620322978) (lf 8043744292016778559552) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 999917328870719638) (lf 1004411580903374904) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104127525053) (lf 8707610890496253411364) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1237015) (lf 8264898035527627112476) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 1004410478170505224) (lf 106115288719529) (lf 106115288719529)) (node (lf 778331) (lf 122610311200848) (lf 778331) (lf 778331)) (node (lf 3244301) (lf 801732000922091558) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 8043708250025619996712) (lf 1319055) (lf 1319055)) (node (lf 1153027620231151776) (lf 1004400583371014164) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282160193960349040680) (lf 801715508247674888) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3342663) (lf 1062957271447273520) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 10939170840) (lf 129749620686928) (lf 1409359877)) (node (lf 92919941079177) (lf 138554572243056) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020456222141603906) (lf 122606687420454) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 801722100888240148) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171591) (lf 1008898681950502936) (lf 1171591) (lf 1171591)) (node (lf 31339638464533) (lf 8265123242996786741326) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549304248956272664) (lf 1062952873400983612) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2105583) (lf 1062939679261065252) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 864776894657495068) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 860277698176778252) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 122609640308818) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 91266445082662) (lf 3195173) (lf 3195173))) (node (node (lf 4362346521) (lf 8855446054063609479208) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 990873288258060308) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 6125057699778824273932) (lf 15772246187) (lf 15772246187)) (node (lf 3227987) (lf 7785480240) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11074183301) (lf 1080956280485314600) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 8855446057362144362542) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206032956583854226) (lf 122607492284464) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140754200477880) (lf 828743700665794580) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1204243) (lf 16912449560) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 8855446078252865290324) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1062957271447494724) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 846766896878944292) (lf 8658067553) (lf 8658067553))) (node (node (lf 85835946946058649289785356) (lf 11274715176) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860061) (lf 846753702135431180) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 6124949611188743929864) (lf 1990851) (lf 1990851)) (node (lf 3309875) (lf 8707746001783609655338) (lf 3309875) (lf 3309875))) (node (node (lf 1466531) (lf 12482723892) (lf 1466531) (lf 1466531)) (node (lf 1605768) (lf 860285396368900132) (lf 1605768) (lf 1605768)) (node (lf 7449731119) (lf 828739301008605196) (lf 7449731119) (lf 7449731119)) (node (lf 3408225) (lf 7453367412465659838520) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 16107462768) (lf 1122313) (lf 1122313)) (node (lf 62125695688745) (lf 1008923970718318644) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327672045637) (lf 1004403883919212594) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732084829) (lf 81371645739028) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 46731190542357) (lf 1080977167783411736) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558569) (lf 9298276029010826690656) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890978005) (lf 108859436556358) (lf 123709890978005) (lf 123709890978005)) (node (lf 17248952513) (lf 990882084955062308) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414157133615939732) (lf 9150368779262130241576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516151) (lf 76972794044428) (lf 516151) (lf 516151)) (node (lf 15369543845) (lf 8707601867903835865096) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 909828284765110320) (lf 3375425) (lf 3375425))) (node (node (lf 100617059377319) (lf 131953878499386) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436432397) (lf 945846088077295652) (lf 5436432397) (lf 5436432397)) (node (lf 62129722499121) (lf 882782500563746828) (lf 62129722499121) (lf 62129722499121)) (node (lf 3244397) (lf 8707746011679214305340) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 108858631127110) (lf 1106053)) (node (lf 57727112241161) (lf 136353669906516) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 882810541465698342) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 738671708118220820) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624270987) (lf 756690501989793816) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 9298239982621621616704) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510272597) (lf 101162049855544) (lf 6510272597) (lf 6510272597)) (node (lf 9445872513899808129212) (lf 7231889378995314442276) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12282159251) (lf 10469408796) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897448) (lf 945830694914506760) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827035) (lf 129757338239056) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 7453331373773036159014) (lf 3293461) (lf 3293461))) (node (node (lf 1269903) (lf 7896161319033439420456) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 882810540257738772) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 846751502105542664) (lf 1925227) (lf 1925227)) (node (lf 3260747) (lf 111056043720752) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483134469) (lf 136350381572120) (lf 1062970465587101788) (lf 2483134469)) (node (lf 92919873962120) (lf 864786790262145070) (lf 92919873962120) (lf 92919873962120)) (node (lf 102158438020456222074355730) (lf 122606687518758) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577650871) (lf 81369229557780) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 11677319192) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299813) (lf 8855446074954330406990) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357895706) (lf 1004411581708681284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 7305712384087305895972) (lf 2056431) (lf 2056431))) (node (node (lf 6107389979) (lf 8855274910680699322396) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393259) (lf 1004393985764278284) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 1062972122370768988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 990883184466690086) (lf 3326245) (lf 3326245))) (node (node (lf 12953329821) (lf 9298239969427482083368) (lf 12953329821) (lf 12953329821)) (node (lf 14430101703) (lf 122605479460884) (lf 14430101703) (lf 14430101703)) (node (lf 13429788193594314408036) (lf 738667311682322444) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178841) (lf 8707709977384637136946) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2617319431) (lf 12215148598) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 1116992771199516724) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433491) (lf 122608834625584) (lf 7852433491) (lf 7852433491)) (node (lf 8255135803) (lf 7453331363877431509012) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 117653515960344) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 8855419057754612645974) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 909835982755938374) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034753) (lf 882795692287361060) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736230924) (lf 113260972589096) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570810909) (lf 1004410478438940684) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315726437) (lf 6051198663690790535176) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 1062942977796210730) (lf 3359031) (lf 3359031))) (node (node (lf 88255274414891845003001860) (lf 14362001460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291233317385788735498) (lf 1004406082002976804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 76972793659404) (lf 16175194287) (lf 16175194287)) (node (lf 3514795) (lf 8707746009480191049784) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188972293469052934) (lf 1080959579020197934) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11216124835161333678120) (lf 8265123229802647207990) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510330785989) (lf 891810589130145842) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329235005) (lf 1062930883705405460) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 83418980840616371656237074) (lf 1117009263874179096) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524279136297) (lf 860264503768612872) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733455517) (lf 1004418179181199434) (lf 121510733455517) (lf 121510733455517)) (node (lf 3187075) (lf 1062939679798427684) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 927833887449972776) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 1062972117002059788) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 747672311913824264) (lf 7986815079) (lf 7986815079)) (node (lf 3522881) (lf 101162049536048) (lf 3522881) (lf 3522881))) (node (node (lf 100617059360903) (lf 116561118134336) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315628107) (lf 1004423674189283364) (lf 7315628107) (lf 7315628107)) (node (lf 111225898279995991998988336) (lf 990868890010124300) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3457393) (lf 103361072988220) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1062960569982255178) (lf 1138823)) (node (lf 31338833158153) (lf 123159932829786) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998050958) (lf 1004413778718703654) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434676557187077582389332) (lf 747678905225494548) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7453250302387237781643) (lf 1116978477548142616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661834773) (lf 8855392031758801862734) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510272537) (lf 1004410481660166204) (lf 6510272537) (lf 6510272537)) (node (lf 1007735) (lf 765702104391434276) (lf 1007735) (lf 1007735))) (node (node (lf 14429905047) (lf 116558702215196) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120780456) (lf 74773770788872) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106390194929471084095471648) (lf 1004423677276291154) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490073) (lf 7453367402570055188518) (lf 3490073) (lf 3490073))) (node (node (lf 1826967) (lf 9298113868637915480104) (lf 1826967) (lf 1826967)) (node (lf 1663171) (lf 1004411578487455764) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 882780301540491272) (lf 16040960235) (lf 16040960235)) (node (lf 3490127) (lf 115454224498736) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630814725) (lf 11275624488) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 8265006131814288850990) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 882810541734133802) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306077753) (lf 81371645476884) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9597722761) (lf 12885426200) (lf 9597722761) (lf 9597722761)) (node (lf 93091568025198314593337364) (lf 9298276019115222040654) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003542139083) (lf 945863686705791044) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023647) (lf 801730901410463780) (lf 2023647) (lf 2023647))) (node (node (lf 14698127515) (lf 8043708243428550230044) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 105012756086796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 129757338239080) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 93465468076074) (lf 3326251) (lf 3326251))) (node (node (lf 15101075617) (lf 105564793733166) (lf 15101075617) (lf 15101075617)) (node (lf 14430036103) (lf 81371645861908) (lf 14430036103) (lf 14430036103)) (node (lf 1135039063399416036) (lf 7231871351402665394188) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293529) (lf 97863514849330) (lf 3293529) (lf 3293529)))) (node (node (node (lf 9597689991) (lf 13825761358) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 1116998268757737524) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 115455096930352) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 8707709960891962720276) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 864791188308672536) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 9150593984532266614870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 945864779774967878) (lf 6510321749) (lf 6510321749)) (node (lf 17249050873) (lf 891802893958037540) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914654638229) (lf 123156577386536) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472861) (lf 1004413776973873164) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852630117) (lf 8707529810309797806088) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 846774590507466800) (lf 3506487) (lf 3506487))) (node (node (lf 125355601207458) (lf 16643981364) (lf 125355601207458) (lf 125355601207458)) (node (lf 1053962173398212802) (lf 891802892548751396) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 7453313345080875483148) (lf 16040911023) (lf 16040911023)) (node (lf 3309923) (lf 1062950674377605176) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11342520453) (lf 1080969474624847936) (lf 11342520453) (lf 11342520453)) (node (lf 32439284441139) (lf 8265105217603160948794) (lf 32439284441139) (lf 32439284441139)) (node (lf 120960574963908) (lf 122607492530226) (lf 120960574963908) (lf 120960574963908)) (node (lf 114852675792889672121417788) (lf 6789149506826970382372) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 117108525670547) (lf 1117010363385823256) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023605) (lf 738665112055087112) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218653) (lf 1062960569982378058) (lf 139103322218653) (lf 139103322218653)) (node (lf 3318163) (lf 846767993437683750) (lf 3318163) (lf 3318163))) (node (node (lf 221207) (lf 1080956277062271016) (lf 221207) (lf 221207)) (node (lf 96718788228421268288241696) (lf 860277698713649172) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 882780298319101960) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 103359462211632) (lf 3260741) (lf 3260741))) (node (node (lf 8486322021408760414342) (lf 131954281152576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315529797) (lf 90167738884132) (lf 7315529797) (lf 7315529797)) (node (lf 17181843694) (lf 8707809035685718540300) (lf 17181843694) (lf 17181843694)) (node (lf 3539315) (lf 1062952873401057340) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 90117) (lf 3342709) (lf 8707773037675025088580) (lf 90117)) (node (lf 22542605918217) (lf 131955220676686) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315628101) (lf 122606686961702) (lf 7315628101) (lf 7315628101)) (node (lf 7718199347) (lf 6272631656766815633428) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033271307) (lf 1008922875703066708) (lf 5033271307) (lf 5033271307)) (node (lf 133602945163411) (lf 8855365002464456196160) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 1004406083345154104) (lf 1761367) (lf 1761367)) (node (lf 141304224653533) (lf 7748380198661611896868) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 116558232961156) (lf 7822176177757792567324) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023593) (lf 1004400582565707784) (lf 66524816023593) (lf 66524816023593)) (node (lf 1135030266232520860) (lf 115455096930384) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293449) (lf 91267250126886) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614215221262) (lf 8855301938875533361192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 869299194305118368) (lf 1004396185324437524) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1108016365720617126) (lf 6936777487219280986120) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227975) (lf 107757508788272) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 92369915805720) (lf 1062964968028782672) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 136354475212896) (lf 57727649128457) (lf 57727649128457)) (node (lf 7584096337) (lf 1004423674323501094) (lf 7584096337) (lf 7584096337)) (node (lf 7986667575) (lf 6567806583544469602324) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771370446980) (lf 864783491727163416) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538930286629) (lf 8855401038958056620110) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120967193) (lf 1004423675799896124) (lf 8120967193) (lf 8120967193)) (node (lf 115457138689183988937637950) (lf 90165322580004) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3825410057) (lf 138548935098396) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550665770) (lf 860268902083624972) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564941984) (lf 1062972121699680338) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522845) (lf 909818389563260966) (lf 3522845) (lf 3522845))) (node (node (lf 2214830105) (lf 9298122875837170237480) (lf 2214830105) (lf 2214830105)) (node (lf 14295801989) (lf 945860935041040404) (lf 14295801989) (lf 14295801989)) (node (lf 16040943787) (lf 6051198665889813790732) (lf 16040943787) (lf 16040943787)) (node (lf 3342673) (lf 120953259130928) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 954855490918711336) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064422562) (lf 9150512897748741242926) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206034056162730178) (lf 1004423674591936554) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140754200477880) (lf 801722104512135188) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10738581644) (lf 15033171992) (lf 10738581644) (lf 10738581644)) (node (lf 93696104730989123407855654) (lf 9298122900026426048596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 107759119622212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445859000902036996286) (lf 8707691955289546227748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 8265105201110486532124) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 860288693293219852) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 129757338304620) (lf 1892515) (lf 1892515)) (node (lf 3326257) (lf 7453367404769078444074) (lf 3326257) (lf 3326257))) (node (node (lf 1351843) (lf 131953073193006) (lf 1351843) (lf 1351843)) (node (lf 13289160840) (lf 1004396186398179364) (lf 13289160840) (lf 13289160840)) (node (lf 1957999) (lf 7231889365801174908940) (lf 1957999) (lf 1957999)) (node (lf 3244381) (lf 846777891995222072) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 1135020364117164084) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433477) (lf 12818743344) (lf 7852433477) (lf 7852433477)) (node (lf 16846119099) (lf 909808496374530068) (lf 16846119099) (lf 16846119099))) (node (node (lf 7748434236364146507923) (lf 963883575726948376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 9150593986731289870426) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820701) (lf 122608834904134) (lf 6241820701) (lf 6241820701)) (node (lf 17249018081) (lf 1062939679261327396) (lf 17249018081) (lf 17249018081))) (node (node (lf 121508719730829) (lf 7895990182247599030312) (lf 121508719730829) (lf 121508719730829)) (node (lf 138551351550108) (lf 990868890211549196) (lf 138551351550108) (lf 138551351550108)) (node (lf 6778560549) (lf 6789140484234552836104) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 846777889042399280) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120685952419553314) (lf 136351656640566) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5436432453) (lf 90166329475108) (lf 5436432453) (lf 5436432453)) (node (lf 62129722695761) (lf 882782498147827724) (lf 62129722695761) (lf 62129722695761)) (node (lf 3260777) (lf 1062950674914705464) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 155655) (lf 3449251) (lf 107759924805700) (lf 155655)) (node (lf 57727649128487) (lf 119860995244116) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285802430476) (lf 1004403883113906214) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16846315699) (lf 6936714443421567451156) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476770955) (lf 1117010366271782998) (lf 11476770955) (lf 11476770955)) (node (lf 1089971177395601554) (lf 8265123235300205346880) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553951382) (lf 1004413779926663224) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606910172) (lf 747687705881919524) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3691192343) (lf 9150341751067296202780) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 1004411577682149384) (lf 136902151184567) (lf 136902151184567)) (node (lf 778327) (lf 6980100176) (lf 778327) (lf 778327)) (node (lf 3178773) (lf 8117396146029278461990) (lf 3178773) (lf 3178773))) (node (node (lf 1564833) (lf 8855364989270316662824) (lf 1564833) (lf 1564833)) (node (lf 1153027620231119008) (lf 860288693830090772) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196222757368004648) (lf 828737105206640648) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162443) (lf 107759924707376) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 117658683621400) (lf 7785480272) (lf 2483101701)) (node (lf 101716168335497) (lf 138555109113976) (lf 101716168335497) (lf 101716168335497)) (node (lf 102157552558725185994768402) (lf 1062954526560845862) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 828743699055116308) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433743) (lf 1080956277062172696) (lf 1433743) (lf 1433743)) (node (lf 64325255864357) (lf 8855419053356566134862) (lf 64325255864357) (lf 64325255864357)) (node (lf 1794139) (lf 1062972120223285308) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 90167738499108) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 954848888547082268) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648923) (lf 738667311078342668) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 120953259155548) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 1062940778772955174) (lf 3227941) (lf 3227941))) (node (node (lf 6509830169) (lf 9150593959243499175976) (lf 6509830169) (lf 6509830169)) (node (lf 12027736550504854511682) (lf 1004423673115541524) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 738667307924226060) (lf 1941613) (lf 1941613)) (node (lf 3277139) (lf 129750157590576) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221666949) (lf 1116985077504344104) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 9150593962542034059310) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 105015708942384) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17181909176) (lf 828743702276407316) (lf 17181909176) (lf 17181909176))) (node (node (lf 3422724115) (lf 100059182432280) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 9150593983432754987092) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321755) (lf 107764958265412) (lf 6510321755) (lf 6510321755)) (node (lf 8658067521) (lf 8707709969688055742500) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280084) (lf 100066832859176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221977629) (lf 1004406080392364044) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990819) (lf 630578717843881992) (lf 1990819) (lf 1990819)) (node (lf 3326259) (lf 909820588586516522) (lf 3326259) (lf 3326259))) (node (node (lf 1351717) (lf 12885426228) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1004400584444756004) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 882782497342357516) (lf 16175194347) (lf 16175194347)) (node (lf 3440993) (lf 882806687403638840) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188963496369373188) (lf 16644333688) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 62126769446959) (lf 1080981565829988404) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995510293) (lf 1004406082942500914) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926889558109) (lf 8707854076080038838292) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 46732801155093) (lf 1117005965339246616) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558553) (lf 105012756471820) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218715) (lf 122608835002438) (lf 139103322218715) (lf 139103322218715)) (node (lf 17248821441) (lf 8707854084876131860516) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414157133615939724) (lf 819747494782468136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516143) (lf 122604942589964) (lf 516143) (lf 516143)) (node (lf 129757741613220) (lf 738665113464373256) (lf 129757741613220) (lf 129757741613220)) (node (lf 3408193) (lf 101160438923312) (lf 3408193) (lf 3408193))) (node (node (lf 96218610196615) (lf 136351925076026) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241738821) (lf 1004418176631062564) (lf 6241738821) (lf 6241738821)) (node (lf 62129454063665) (lf 909804095912099852) (lf 62129454063665) (lf 62129454063665)) (node (lf 3285391) (lf 891816085681651772) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1062958370958999622) (lf 1138821)) (node (lf 31339370061861) (lf 123159664394326) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405532717199) (lf 882796792805621798) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867061) (lf 738671709728833556) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476885643) (lf 10469212184) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 7896161339924160348238) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120885333) (lf 1062972119954849848) (lf 8120885333) (lf 8120885333)) (node (lf 1139548160517701820) (lf 765702101975515172) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14429642899) (lf 100066027552796) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780456) (lf 1004418174752014344) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827031) (lf 7785406544) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 846767994779959334) (lf 3326229) (lf 3326229))) (node (node (lf 1564827) (lf 8265096200508301541416) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 882786897200971796) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 8707709954294892953608) (lf 7315742795) (lf 7315742795)) (node (lf 3391821) (lf 990902974870536240) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630618117) (lf 10940022812) (lf 1062970466124005468) (lf 4630618117)) (node (lf 828755251310133384) (lf 954858784151732270) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410953392339) (lf 1004400584847409194) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 990873288056373268) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 426008) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299797) (lf 9150593980134220103758) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825607806998102042) (lf 909834889686761540) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056415) (lf 801730898994544676) (lf 2056415) (lf 2056415))) (node (node (lf 10537361555) (lf 8265006121918684200988) (lf 10537361555) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 860280996711710732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 120954064461916) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 1062940778773151782) (lf 3162407) (lf 3162407))) (node (node (lf 15100813469) (lf 9298275998224501112872) (lf 15100813469) (lf 15100813469)) (node (lf 15503843527) (lf 1062930883168428052) (lf 15503843527) (lf 15503843527)) (node (lf 139104396091627) (lf 8707601870102859120652) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211609) (lf 846774594265645106) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4764803079) (lf 12483584058) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122137102) (lf 1080966172666970164) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5704933397) (lf 111057050353712) (lf 5704933397) (lf 5704933397)) (node (lf 16980599027) (lf 846758099175309332) (lf 16980599027) (lf 16980599027))) (node (node (lf 10403094675) (lf 123151745187864) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 9150566962934502342742) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369947) (lf 1004413780866187334) (lf 8389369947) (lf 8389369947)) (node (lf 8657969249) (lf 882795693897973796) (lf 8657969249) (lf 8657969249))) (node (node (lf 86322065875085) (lf 116559507521576) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187741) (lf 891789698409218060) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852597349) (lf 6567707497755597504520) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 93466273644586) (lf 3408183) (lf 3408183))) (node (node (lf 10773348927598900822020) (lf 14630469684) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314800843) (lf 882810541331480612) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 1062926485121531916) (lf 16040943823) (lf 16040943823)) (node (lf 3539297) (lf 8707773031077955321912) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1188972293469052932) (lf 927841589735833654) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11216124835161333678120) (lf 9150666024534118629430) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510330785941) (lf 1004411580500721714) (lf 121510330785941) (lf 121510330785941)) (node (lf 68726792364093) (lf 6272640672762163413028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 83418980840614172431630340) (lf 981902372551442456) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136281) (lf 630578720997998600) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 1004423676739420234) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 765703199339659302) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 954855485616848936) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 105012756643852) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 8707610875103090622472) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 1062950674377408560) (lf 3547567) (lf 3547567))) (node (node (lf 6715398561535624495238) (lf 117660629778496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241738765) (lf 90166933577764) (lf 6241738765) (lf 6241738765)) (node (lf 140753663541484) (lf 76972793921548) (lf 140753663541484) (lf 140753663541484)) (node (lf 3482023) (lf 1062952873400860732) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 8707809069770579001418) (lf 1204359)) (node (lf 57728185999397) (lf 131956025983066) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998018190) (lf 91265841102886) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434528969722038816768052) (lf 6567788569145960087572) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1155085) (lf 11274616856) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 9150539936938691559502) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120885273) (lf 1004411581171810364) (lf 8120885273) (lf 8120885273)) (node (lf 1007727) (lf 801730896981262372) (lf 1007727) (lf 1007727))) (node (node (lf 963870385950048390) (lf 117658213859356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136352328261800) (lf 122604674154504) (lf 136352328261800) (lf 136352328261800)) (node (lf 141302345474209) (lf 115461539561554) (lf 141302345474209) (lf 141302345474209)) (node (lf 3375389) (lf 882796791798988838) (lf 3375389) (lf 3375389))) (node (node (lf 1564815) (lf 8043744278822639026216) (lf 1564815) (lf 1564815)) (node (lf 1728707) (lf 909808494965243924) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 74773770665992) (lf 16846266603) (lf 16846266603)) (node (lf 3178833) (lf 120952453726256) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 9150449847353957941294) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410819158163) (lf 882798991828877354) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121131065) (lf 6936777493816350752788) (lf 8121131065) (lf 8121131065))) (node (node (lf 10805682313) (lf 13825064984) (lf 10805682313) (lf 10805682313)) (node (lf 93091568025198314593222676) (lf 8043744303011894837332) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733373595) (lf 945863680263340100) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023615) (lf 6936804524210208047140) (lf 2023615) (lf 2023615))) (node (node (lf 12550627475) (lf 9150512887853136592924) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 76972189679628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 12818743400) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 6936777505910978658346) (lf 3359023) (lf 3359023))) (node (node (lf 303139) (lf 113261375242286) (lf 303139) (lf 303139)) (node (lf 8486466157489704943750) (lf 122605479559188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957302051044) (lf 747674509326467084) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342681) (lf 1062947375842721842) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10134560903) (lf 14228414548) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 1135012667535654964) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 120952655151152) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 846758101591228436) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 1080963973643681816) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 9298167937122211463254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 1004418178912763974) (lf 8389402717) (lf 8389402717)) (node (lf 17249050865) (lf 909817291662245924) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914654638221) (lf 131952670539816) (lf 103914654638221) (lf 103914654638221)) (node (lf 105565801365660) (lf 76972189941772) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315693637) (lf 666607519426314248) (lf 7315693637) (lf 7315693637)) (node (lf 3522871) (lf 97861903990832) (lf 3522871) (lf 3522871))) (node (node (lf 1026913085091496068) (lf 16912449588) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 981897982089117834) (lf 1004411579561197604) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 8707691942095406694412) (lf 16040714415) (lf 16040714415)) (node (lf 3342691) (lf 101162855039032) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1122437) (lf 1080969471201927232) (lf 1122437) (lf 1122437)) (node (lf 92487031301390908245950482) (lf 9150593969139103825978) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120960574963860) (lf 1004418177570586674) (lf 120960574963860) (lf 120960574963860)) (node (lf 114852675792886373586534460) (lf 6936723459416915230756) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 117108525670533) (lf 1080987063388209176) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638497305) (lf 1004392885984198664) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103053717661) (lf 1062972121162809418) (lf 139103053717661) (lf 139103053717661)) (node (lf 3326211) (lf 882796790993518630) (lf 3326211) (lf 3326211))) (node (node (lf 221199) (lf 7084369471799921393704) (lf 221199) (lf 221199)) (node (lf 96718788228421268288176160) (lf 738671709124853780) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911015) (lf 74772159791112) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 103361072824368) (lf 3293509) (lf 3293509))) (node (node (lf 8486322024707295297670) (lf 136352327729216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436383245) (lf 122606553301028) (lf 5436383245) (lf 5436383245)) (node (lf 17181843692) (lf 8707854071681992327180) (lf 17181843692) (lf 17181843692)) (node (lf 3178869) (lf 103361878491196) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 990899676335702084) (lf 155653)) (node (lf 57727112241189) (lf 136353267253326) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241689613) (lf 860285396503117862) (lf 6241689613) (lf 6241689613)) (node (lf 111830139851395719213236274) (lf 738671705970737172) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5033517067) (lf 1117009263874179107) (lf 5033517067) (lf 5033517067)) (node (lf 133603213598867) (lf 9150512907644345892928) (lf 133603213598867) (lf 133603213598867)) (node (lf 5839151175) (lf 882806688410271800) (lf 5839151175) (lf 5839151175)) (node (lf 141304224653501) (lf 8117315080136474017828) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 954848892909928580) (lf 7895963154052764991516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023577) (lf 1004406080123928584) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 122609640030288) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 6936777503711955402790) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 9150449844055423057960) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151800) (lf 105013292957716) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642281) (lf 801715507442368520) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260743) (lf 990899676335603760) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 1335320) (lf 120953259130960) (lf 1089541)) (node (lf 57728185999369) (lf 138553498501216) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513271053890756686) (lf 105014501376038) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712130803) (lf 6936741465019331723284) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301985295) (lf 954855485616750616) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286613) (lf 9150548944137946316878) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549304248956272724) (lf 103361073111100) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2105595) (lf 990882084149395492) (lf 2105595) (lf 2105595))) (node (node (lf 84626873552489231146975240) (lf 783712100559470620) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 666609717040283660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668512) (lf 115461539659858) (lf 140752589668512) (lf 140752589668512)) (node (lf 3490079) (lf 909818391173873702) (lf 3490079) (lf 3490079))) (node (node (lf 4362346525) (lf 8265123222106065813544) (lf 4362346525) (lf 4362346525)) (node (lf 15369543813) (lf 945837291984273428) (lf 15369543813) (lf 15369543813)) (node (lf 16846250187) (lf 6936642381429482881036) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 120954064437296) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11074117765) (lf 963862690173468712) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981793255562) (lf 9298086850338686091310) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8043744303020015894674) (lf 105014769909802) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200477880) (lf 801722105317441556) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10738581640) (lf 16107044888) (lf 10738581640) (lf 10738581640)) (node (lf 93696104730989123407855638) (lf 8265123246295321624660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 122608700686404) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 828752499174735908) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 9150593952646429409308) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 1004403881369075724) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 5460866824533992112136) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 882798990822244394) (lf 3162419) (lf 3162419))) (node (node (lf 1368227) (lf 136351119769646) (lf 1368227) (lf 1368227)) (node (lf 13289160840) (lf 105014366699556) (lf 13289160840) (lf 13289160840)) (node (lf 7584211023) (lf 765688907835981836) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 8707709980683172020280) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 15033172035) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 1008922871206674484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704818709) (lf 7785406512) (lf 5704818709) (lf 5704818709)) (node (lf 9298289549712696230074) (lf 81370840432660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1220629) (lf 981897974504865816) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 9298276025712291807322) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369885) (lf 1062958370959122502) (lf 8389369885) (lf 8389369885)) (node (lf 17249018049) (lf 90167738761252) (lf 17249018049) (lf 17249018049))) (node (node (lf 6936696433977169445004) (lf 8264925063722461151272) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 532543) (lf 1004423672578670604) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 738665111048454152) (lf 15906676933) (lf 15906676933)) (node (lf 3522875) (lf 882806686598234160) (lf 3522875) (lf 3522875))) (node (node (lf 88859811084653856798556166) (lf 105565599039546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241787979) (lf 122606553006116) (lf 6241787979) (lf 6241787979)) (node (lf 62129722695729) (lf 882782499758440460) (lf 62129722695729) (lf 62129722695729)) (node (lf 3309929) (lf 7453367414664683094076) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 1062957271447568452) (lf 286739)) (node (lf 31338833174537) (lf 123159530176596) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 860290894061338662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 7231862348601457147924) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 1008926174237950042) (lf 13624254603) (lf 13624254603)) (node (lf 1089973376418857106) (lf 9150566950839874437184) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108007568553853078) (lf 101161445752888) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153060609606910140) (lf 6567806592340562624548) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3691175955) (lf 9297915703657241051164) (lf 3691175955) (lf 3691175955)) (node (lf 136901614297257) (lf 1004413776705437704) (lf 136901614297257) (lf 136901614297257)) (node (lf 778319) (lf 14966128720) (lf 778319) (lf 778319)) (node (lf 3195157) (lf 828753597881057318) (lf 3195157) (lf 3195157))) (node (node (lf 1826977) (lf 9150512894450206359592) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 1004403881905946644) (lf 565315) (lf 565315)) (node (lf 13282196226605860044840) (lf 828737106011947016) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195211) (lf 108857020432432) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630585349) (lf 117660831105048) (lf 129750157590608) (lf 4630585349)) (node (lf 101716168319113) (lf 819750793317351470) (lf 101716168319113) (lf 101716168319113)) (node (lf 102158438002440724053245970) (lf 1062972118746890278) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 846758097833033748) (lf 16577880279) (lf 16577880279))) (node (node (lf 1695887) (lf 1116985074618007576) (lf 1695887) (lf 1695887)) (node (lf 64325255864341) (lf 9150566958536455831630) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 122608163913788) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 6936777502612443775012) (lf 2105535) (lf 2105535))) (node (node (lf 3959644179) (lf 1080949679992504348) (lf 3959644179) (lf 3959644179)) (node (lf 138001394393267) (lf 1004392886252634124) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 122610311299164) (lf 942183) (lf 942183)) (node (lf 3260709) (lf 91267250389030) (lf 3260709) (lf 3260709))) (node (node (lf 6510092321) (lf 9298167911833444024360) (lf 6510092321) (lf 6510092321)) (node (lf 12027664488512300269574) (lf 105013293416468) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930667) (lf 7231862344203410636812) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293523) (lf 828760194950823986) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13221798021) (lf 11678277678) (lf 13221798021) (lf 13221798021)) (node (lf 26941189349415) (lf 864791188308672564) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 107764957872176) (lf 1744981) (lf 1744981)) (node (lf 8389615707) (lf 828743703081713684) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570207763) (lf 105557411659800) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669491) (lf 9150666041026793046100) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 107759924928580) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 846766897684250660) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280076) (lf 102265856147496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311925) (lf 882810539720867852) (lf 68723839311925) (lf 68723839311925)) (node (lf 8929278100447367282850) (lf 630578721601978376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375413) (lf 8707773023381373927466) (lf 3375413) (lf 3375413))) (node (node (lf 10773348927599102173218) (lf 13825065012) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 6107553867) (lf 1004403882979688484) (lf 6107553867) (lf 6107553867)) (node (lf 16175194343) (lf 909804095509233676) (lf 16175194343) (lf 16175194343)) (node (lf 3473761) (lf 8117450199120411656248) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1188972292462395396) (lf 16644595832) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62126769446953) (lf 1080987063388209204) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045589) (lf 882803389875388466) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329366109) (lf 1062930883168501780) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46732801187861) (lf 1135020364117164056) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023607) (lf 105014367084580) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977949) (lf 111057050402890) (lf 123709890977949) (lf 123709890977949)) (node (lf 9482761497348356702400) (lf 1062939679261524004) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8117414155484147122316) (lf 837761893560385576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581247) (lf 1062954524816015372) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 747672308155727880) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 945857082320945200) (lf 3440961) (lf 3440961))) (node (node (lf 127005338443943) (lf 138550948364346) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315480645) (lf 990896932388569124) (lf 7315480645) (lf 7315480645)) (node (lf 111225898279995991999184976) (lf 8707773006888699510796) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3375473) (lf 7748542341442337062972) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 990902974870585418) (lf 1204357)) (node (lf 26940786647049) (lf 131955757547606) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071978770998051014) (lf 1004410480183771174) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528305913909) (lf 8707601874500905631764) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624369291) (lf 864776894657298456) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 8043735292514105196622) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167513) (lf 122607895478328) (lf 5839167513) (lf 5839167513)) (node (lf 1153060608667254972) (lf 765702103586127908) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 12282159239) (lf 105563585773596) (lf 12282159239) (lf 12282159239)) (node (lf 136352328261814) (lf 990866691188293640) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827023) (lf 14966227024) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 8707709970787567370278) (lf 3375385) (lf 3375385))) (node (node (lf 1826971) (lf 8855392010868080934952) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 1004410478975811604) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 846751504521461768) (lf 7315742763) (lf 7315742763)) (node (lf 3408207) (lf 111057654333488) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483200005) (lf 89620667072540) (lf 129750157590632) (lf 2483200005)) (node (lf 101166412513416) (lf 1135002771930906670) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092925651) (lf 1004403883382341674) (lf 133605092925651) (lf 133605092925651)) (node (lf 70926621122665) (lf 81370840170516) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706439) (lf 12214255640) (lf 13892706439) (lf 13892706439)) (node (lf 64324987297813) (lf 9150666037728258162766) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 909834883244310596) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056383) (lf 801730900605157412) (lf 2056383) (lf 2056383))) (node (node (lf 10537361547) (lf 8855301932278463594524) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 765688908842614796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 122610311397468) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 91267250585638) (lf 3162411) (lf 3162411))) (node (node (lf 1581217) (lf 11677368366) (lf 1581217) (lf 1581217)) (node (lf 13893165191) (lf 1062972117538930708) (lf 13893165191) (lf 13893165191)) (node (lf 139104396091621) (lf 738667312487628812) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227993) (lf 882803391284674610) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943849737030778894) (lf 1135009369000722484) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045651) (lf 5369225264) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599019) (lf 7748479269057321205780) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013707411) (lf 131948911951896) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 9298140915524447191126) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 108858027147334) (lf 6241869853) (lf 6241869853)) (node (lf 8657969217) (lf 8707745998485074772004) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386186381) (lf 117659019165736) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472891) (lf 1004411577950584844) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258181) (lf 6936642379230459625480) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 1062942977796407338) (lf 3424567) (lf 3424567))) (node (node (lf 125905424130181) (lf 15033172020) (lf 125905424130181) (lf 125905424130181)) (node (lf 120410416439435) (lf 882795693293994020) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 8707664920497642422284) (lf 16040943791) (lf 16040943791)) (node (lf 3162467) (lf 990893079265935416) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11342520455) (lf 1008906383028650038) (lf 11342520455) (lf 11342520455)) (node (lf 1369155863667154984) (lf 8855301948771138011194) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 117112149942421) (lf 1004413779524010034) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672658419772) (lf 747687701318516772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 83418980840616371454885892) (lf 1008923970718318616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953542185) (lf 1004379691844468744) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103322218709) (lf 111057654505546) (lf 139103322218709) (lf 139103322218709)) (node (lf 3285391) (lf 801731996492890150) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 981877083783725096) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 76973599350796) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 828737101985349640) (lf 7047274535) (lf 7047274535)) (node (lf 3178821) (lf 101162854842416) (lf 3178821) (lf 3178821))) (node (node (lf 8486322024707362447522) (lf 119859653066816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315480589) (lf 1062939679261450276) (lf 7315480589) (lf 7315480589)) (node (lf 140753663541484) (lf 1062926485121794060) (lf 140753663541484) (lf 140753663541484)) (node (lf 3506545) (lf 103361878294588) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 8707854105766852788298) (lf 1204363)) (node (lf 57727112224777) (lf 136354072559706) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510223439) (lf 122606687223846) (lf 6510223439) (lf 6510223439)) (node (lf 112434676543674628493180980) (lf 6936723450620822208532) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1206980094170578948) (lf 783718697226534936) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 29140480991253) (lf 9298113889528636407886) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967253) (lf 1004413780195098684) (lf 8120967253) (lf 8120967253)) (node (lf 1007711) (lf 828752495148138532) (lf 1007711) (lf 1007711))) (node (node (lf 31337759285257) (lf 123155772080156) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 1062924286098661384) (lf 1531963) (lf 1531963)) (node (lf 140752589668572) (lf 115455701016658) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391773) (lf 882796793409601574) (lf 3391773) (lf 3391773))) (node (node (lf 1826959) (lf 8265105207707556298792) (lf 1826959) (lf 1826959)) (node (lf 1613893) (lf 1004413777510744084) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 1062924286098538504) (lf 15906726091) (lf 15906726091)) (node (lf 3211601) (lf 6979977264) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 783718705078321192) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 7822347324439237607470) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361377491) (lf 1004411579963850794) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121032761) (lf 7231925398996240449556) (lf 8121032761) (lf 8121032761))) (node (node (lf 87970460827784) (lf 14227767320) (lf 87970460827784) (lf 87970460827784)) (node (lf 1499191) (lf 8265105231896812109908) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1004418178778546244) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958111) (lf 7231952429390097743908) (lf 1958111) (lf 1958111))) (node (node (lf 14698111123) (lf 8855392004271011168284) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 122604942131212) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 7785480287) (lf 1925351) (lf 1925351)) (node (lf 3506479) (lf 801734199945347114) (lf 3506479) (lf 3506479))) (node (node (lf 319523) (lf 116559910174766) (lf 319523) (lf 319523)) (node (lf 13356277897) (lf 860278799299035172) (lf 13356277897) (lf 13356277897)) (node (lf 138554573168874) (lf 747674510937079820) (lf 138554573168874) (lf 138554573168874)) (node (lf 3391835) (lf 97864320155698) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 981897974504865844) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820741) (lf 122610311200816) (lf 6241820741) (lf 6241820741)) (node (lf 16846315707) (lf 882786898610257940) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 1116992771199516696) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 9150666042126304673878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 990900776048754758) (lf 6510321693) (lf 6510321693)) (node (lf 17249050849) (lf 8707773020082839044132) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386137229) (lf 136350717116456) (lf 103914386137229) (lf 103914386137229)) (node (lf 138551351550138) (lf 945860934504169484) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315693605) (lf 6125057697579801018376) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 97863514603568) (lf 3359035) (lf 3359035))) (node (node (lf 125355399856260) (lf 105565330604086) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053955576127045770) (lf 909832139095752740) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8855513644349823500462) (lf 7231970430594467725324) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178857) (lf 8707854095871248138296) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1384585) (lf 981897979403911246) (lf 1384585) (lf 1384585)) (node (lf 92487031319405306755432466) (lf 7822347334334842257472) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 117112082825364) (lf 1062972119552196658) (lf 117112082825364) (lf 117112082825364)) (node (lf 139105067180253) (lf 7231871364596804927524) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85771907383428) (lf 1117015860944044056) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279119913) (lf 1004393985495842824) (lf 66524279119913) (lf 66524279119913)) (node (lf 1135030266232520916) (lf 111063493148746) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3457287) (lf 91264834207782) (lf 3457287) (lf 3457287))) (node (node (lf 778267) (lf 9150404808059149271080) (lf 778267) (lf 778267)) (node (lf 96718788228421268019740704) (lf 1004392886789505044) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577781959) (lf 990866690986606600) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 1062952873400696880) (lf 3342661) (lf 3342661))) (node (node (lf 1384489) (lf 138551351017536) (lf 1384489) (lf 1384489)) (node (lf 7315628113) (lf 860280998456541222) (lf 7315628113) (lf 7315628113)) (node (lf 1990771) (lf 1062926485121990668) (lf 1990771) (lf 1990771)) (node (lf 3195253) (lf 1062952873937961020) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 107759119499332) (lf 286725)) (node (lf 31339370061863) (lf 138552290541646) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315431437) (lf 1004400584578973734) (lf 7315431437) (lf 7315431437)) (node (lf 16577880275) (lf 6567779561946705330196) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 1008923975214694486) (lf 9597722763) (lf 9597722763)) (node (lf 837769598262853778) (lf 9298086860234290741312) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553951430) (lf 1004410481391730744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224522429) (lf 747687705076613156) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 116558702747780) (lf 8043537106642709839900) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279021593) (lf 882780300131205128) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 120952655151184) (lf 794719) (lf 794719)) (node (lf 3178765) (lf 801732000116785190) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 7822347321140702724136) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595545760) (lf 122605479002132) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196226605860044900) (lf 8707664918298619166728) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293511) (lf 107759119401008) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 1597464) (lf 1062970465587003472) (lf 872488965)) (node (lf 101716168335525) (lf 136355548954736) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728595) (lf 91266445205542) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 765693308298412052) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171595) (lf 963862685005709336) (lf 1171595) (lf 1171595)) (node (lf 64325524332597) (lf 9298122896727891165262) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549291054145634328) (lf 1062952873400721468) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2105591) (lf 90166933192740) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 837755296490618908) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 1004384090159480844) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 115456506323026) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 8707773021182350671910) (lf 3178789) (lf 3178789))) (node (node (lf 6509830173) (lf 9298140890235679752232) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276495052932) (lf 1004418175557320724) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250155) (lf 666609718449569804) (lf 16846250155) (lf 16846250155)) (node (lf 3195219) (lf 129749620686896) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13221601413) (lf 1008898686447255592) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578863022218) (lf 8265123225404600696878) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929188018558074372242) (lf 122606955954218) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712122552) (lf 6936804515414115024916) (lf 16712122552) (lf 16712122552))) (node (node (lf 10738565256) (lf 16643981336) (lf 10738565256) (lf 10738565256)) (node (lf 93696104730989123407757334) (lf 9150566961834990714964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1062957277017636932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 846766895268331556) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 95668786282536) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 860290892316508172) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925283) (lf 6051162634893771505672) (lf 1925283) (lf 1925283)) (node (lf 3227955) (lf 882798992432857130) (lf 3227955) (lf 3227955))) (node (node (lf 1400995) (lf 138550143057966) (lf 1400995) (lf 1400995)) (node (lf 1622152) (lf 122606552743972) (lf 1622152) (lf 1622152)) (node (lf 7584210991) (lf 8707628891700623392780) (lf 7584210991) (lf 7584210991)) (node (lf 3375457) (lf 846777892800528440) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 1080980466318344244) (lf 35737416622121) (lf 35737416622121)) (node (lf 7852433429) (lf 14966226992) (lf 7852433429) (lf 7852433429)) (node (lf 2072701) (lf 1062930883168305172) (lf 2072701) (lf 2072701))) (node (node (lf 29139004497941) (lf 1008919572671741976) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136309) (lf 9150666047623862812768) (lf 66524279136309) (lf 66524279136309)) (node (lf 105181121531399715726983196) (lf 1062972120894373958) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17248952545) (lf 8707809048879858073636) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117288054694580748428) (lf 8855220874082240544808) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516155) (lf 105012756545548) (lf 516155) (lf 516155)) (node (lf 15906676901) (lf 738665112659066888) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 891813885987192880) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 123157785346106) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315529803) (lf 945860936114782244) (lf 7315529803) (lf 7315529803)) (node (lf 70926084186161) (lf 8707745985290935238668) (lf 70926084186161) (lf 70926084186161)) (node (lf 3342697) (lf 882808888037507132) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 1062957271984472132) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 131955623329876) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 1004406082137194534) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1126035163082014898) (lf 7305649324896429572116) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 11476787339) (lf 1117015863829921888) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 8855446067257749012544) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 1004418177973239864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606779068) (lf 6936741473815424745508) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5838921751) (lf 95667980976156) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184553) (lf 74773166686216) (lf 136902151184553) (lf 136902151184553)) (node (lf 1843423) (lf 129749620613200) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 7231970444888118886438) (lf 3277077) (lf 3277077))) (node (node (lf 1269911) (lf 9298086847040151207976) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 1004406080929234964) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 7231970428395444469768) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3244363) (lf 108858631045168) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 123156241842200) (lf 1062964968028962898) (lf 1409392645)) (node (lf 101166412513444) (lf 837765192095268910) (lf 101166412513444) (lf 101166412513444)) (node (lf 102158438020455122562727954) (lf 105014501474342) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 882786895388868628) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 1134999473395925016) (lf 11745222795) (lf 11745222795)) (node (lf 33538661720085) (lf 9298140911126400680014) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 891820484734795844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 7231925407792333471780) (lf 2056439) (lf 2056439))) (node (node (lf 3959644171) (lf 1134992876326256668) (lf 3959644171) (lf 3959644171)) (node (lf 103916399583387) (lf 860278797688422412) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 1062970465587028060) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 945847188192903206) (lf 3309861) (lf 3309861))) (node (node (lf 1319069) (lf 9150666016837537234984) (lf 1319069) (lf 1319069)) (node (lf 12027736550504384708614) (lf 81370840555540) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389533805) (lf 738667310071709708) (lf 8389533805) (lf 8389533805)) (node (lf 3342675) (lf 846774591849726002) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1105927) (lf 1335348) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 1080963973643681844) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933445) (lf 107758515421232) (lf 5704933445) (lf 5704933445)) (node (lf 8389615675) (lf 7231970434992514236436) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 116553870114840) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 8265123247394833252438) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 122608700784708) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 7453367401470543560740) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663780156267462668) (lf 105564391079976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 882782499154460684) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 630578722407284744) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 93465468338218) (lf 3424565) (lf 3424565))) (node (node (lf 10773348921001831055364) (lf 14227767348) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829979639883) (lf 860290893927120932) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 76971183046668) (lf 16175194319) (lf 16175194319)) (node (lf 3490145) (lf 882806689014251576) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740061028098481635332) (lf 16912769148) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369129474381430824) (lf 9150449851752004452406) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 64327135043605) (lf 1004410480989077554) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366077) (lf 81371645935636) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 83418980732527781374738436) (lf 1080980466318344216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772715033) (lf 129755190755423) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766869) (lf 122609103142986) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162371) (lf 90167738957860) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615890572) (lf 864783491727261736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564859) (lf 1062926485121916940) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 7231871349203642138632) (lf 7449944167) (lf 7449944167)) (node (lf 3506497) (lf 990893079265738800) (lf 3506497) (lf 3506497))) (node (node (lf 127005875314855) (lf 113262583201856) (lf 127005875314855) (lf 127005875314855)) (node (lf 5033730061) (lf 990882084351082532) (lf 5033730061) (lf 5033730061)) (node (lf 111225898279995991999184944) (lf 909804098328018956) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3441009) (lf 909830485801779260) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 111057654382666) (lf 1335429)) (node (lf 57727649128485) (lf 136353804124246) (lf 57727649128485) (lf 57727649128485)) (node (lf 999912930287337614) (lf 1004411579695415334) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329169461) (lf 738671710534139924) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624500363) (lf 1008892084880637976) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 8265096221399022469198) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120967255) (lf 882808887433527356) (lf 8120967255) (lf 8120967255)) (node (lf 1056863) (lf 8707628904894762926116) (lf 1056863) (lf 1056863))) (node (node (lf 14429642887) (lf 113260167282716) (lf 14429642887) (lf 14429642887)) (node (lf 136351858475176) (lf 1004423672310235144) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843297) (lf 990907373118521426) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 846767997195878438) (lf 3424537) (lf 3424537))) (node (node (lf 1237135) (lf 9150539916047970631720) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 891794096455729172) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 882780300735184904) (lf 7181262891) (lf 7181262891)) (node (lf 3457359) (lf 1062960569982206000) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630683653) (lf 864776894858919964) (lf 4630683653) (lf 4630683653)) (node (lf 101166412497032) (lf 7600923345159537033262) (lf 101166412497032) (lf 101166412497032)) (node (lf 118211795902611) (lf 1004406082405629994) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121131113) (lf 1062930883168043028) (lf 8121131113) (lf 8121131113))) (node (node (lf 13892968591) (lf 12482723864) (lf 13892968591) (lf 13892968591)) (node (lf 93091568025198314593337380) (lf 9298239990318203011150) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510733439131) (lf 107758515519556) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 8707664933691781955620) (lf 2023663) (lf 2023663))) (node (node (lf 12550643867) (lf 7822347314543632957468) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 1004396184787566604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 129749620686943) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 1062940779310055462) (lf 3244331) (lf 3244331))) (node (node (lf 1843361) (lf 102266258800686) (lf 1843361) (lf 1843361)) (node (lf 15503909063) (lf 105013293514772) (lf 15503909063) (lf 15503909063)) (node (lf 1135039063399416036) (lf 747674507178983436) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277145) (lf 891810590539431986) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79187223900077411688054791) (lf 13087801408) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 96218744414351) (lf 1080969471201902644) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 6375997488) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599003) (lf 8117414150532183326740) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161191059) (lf 136347495333912) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 8855446079352376918102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 122608834707526) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657838145) (lf 882795694703280164) (lf 8657838145) (lf 8657838145))) (node (node (lf 88521223348365) (lf 119858042454056) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021021) (lf 909804096918732812) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 666607518621007880) (lf 7047258149) (lf 7047258149)) (node (lf 3473719) (lf 828760191729549360) (lf 3473719) (lf 3473719))) (node (node (lf 92370051022980) (lf 16107044916) (lf 92370051022980) (lf 92370051022980)) (node (lf 129207314768011) (lf 1004410480049553444) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 7231952416195958210572) (lf 16040911055) (lf 16040911055)) (node (lf 3195235) (lf 101162049732664) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1122439) (lf 1080963977066709046) (lf 1122439) (lf 1122439)) (node (lf 1466419) (lf 9150449853951027707962) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 97862910869554) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672658288700) (lf 6567788577942053109796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83418980840616371656237060) (lf 1080981565829988376) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737953542169) (lf 1004384089891045384) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890928797) (lf 122609103339594) (lf 123709890928797) (lf 123709890928797)) (node (lf 3293443) (lf 828753594659766310) (lf 3293443) (lf 3293443))) (node (node (lf 778273) (lf 1008898681950601256) (lf 778273) (lf 778273)) (node (lf 35738222010417) (lf 122604942688268) (lf 35738222010417) (lf 35738222010417)) (node (lf 6912794663) (lf 846751500763267080) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 909830483788398640) (lf 3195205) (lf 3195205))) (node (node (lf 8486285992611741450374) (lf 123158187999296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241787973) (lf 105014367256612) (lf 6241787973) (lf 6241787973)) (node (lf 16175186156) (lf 76973599227916) (lf 16175186156) (lf 16175186156)) (node (lf 3539313) (lf 990895279899902012) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1062960569982451786) (lf 1335435)) (node (lf 31339370061833) (lf 138553095848026) (lf 31339370061833) (lf 31339370061833)) (node (lf 7583965263) (lf 945860936248999974) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 8707610881700160389140) (lf 2023543) (lf 2023543))) (node (node (lf 10537246859) (lf 92362466721816) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412517) (lf 8043744299713359953998) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510256153) (lf 103360469008444) (lf 6510256153) (lf 6510256153)) (node (lf 974943) (lf 846766893926055972) (lf 974943) (lf 974943))) (node (node (lf 1677893641) (lf 131951865233436) (lf 1677893641) (lf 1677893641)) (node (lf 33539064487979) (lf 74774576095240) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709958095008) (lf 122609640210514) (lf 123709958095008) (lf 123709958095008)) (node (lf 3440925) (lf 8707745999584586399782) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627507527822) (lf 8855401018067335692328) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 81370236452884) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 1062924286098735112) (lf 15906726059) (lf 15906726059)) (node (lf 3244369) (lf 129749620490288) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 92369915904040) (lf 11074084997) (lf 11074084997)) (node (lf 102816082649227) (lf 8043708253324154880046) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953375891) (lf 93464864358442) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950943288) (lf 7305712375291212873748) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 87970460827784) (lf 14362001432) (lf 87970460827784) (lf 87970460827784)) (node (lf 31339772796967) (lf 8855401042256591503444) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 990899676537126980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 828752496758816804) (lf 1958079) (lf 1958079))) (node (node (lf 12550627467) (lf 9150539909450900865052) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026805) (lf 801717705861644300) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990887) (lf 129755190820972) (lf 1990887) (lf 1990887)) (node (lf 3211569) (lf 7453331375972059414570) (lf 3211569) (lf 3211569))) (node (node (lf 352291) (lf 117659421818926) (lf 352291) (lf 352291)) (node (lf 1622212) (lf 1004393987374891044) (lf 1622212) (lf 1622212)) (node (lf 138554371817700) (lf 8707610877302113878028) (lf 138554371817700) (lf 138554371817700)) (node (lf 3490139) (lf 1062947375842918450) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355786375) (lf 14362894422) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 1008919572671742004) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852499029) (lf 6980100144) (lf 7852499029) (lf 7852499029)) (node (lf 16846250203) (lf 891794097865015316) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 1008911876090232856) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 9298276023513268551766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 1004423676470984774) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050817) (lf 909817292467552292) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572181645) (lf 138549740404776) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135012671898730652) (lf 945832893937762316) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564549) (lf 738665108900970504) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 1062947375842476080) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 909817291058266148) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 846753702739410956) (lf 1974385) (lf 1974385)) (node (lf 3211625) (lf 1062950674377801784) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1138699) (lf 1008919577168183374) (lf 1138699) (lf 1138699)) (node (lf 102816619585683) (lf 8043708263219759530048) (lf 102816619585683) (lf 102816619585683)) (node (lf 990909030104334484) (lf 97864320278578) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139105067180221) (lf 7453232293481722200100) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 954848892909928580) (lf 1117024657037197336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279119897) (lf 1004396184519131144) (lf 66524279119897) (lf 66524279119897)) (node (lf 1008927827197329564) (lf 111058459811914) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178761) (lf 91266444820518) (lf 3178761) (lf 3178761))) (node (node (lf 778263) (lf 7896071247040891846696) (lf 778263) (lf 778263)) (node (lf 106115557171361) (lf 860278798225293332) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781927) (lf 74773770403848) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 103361878130736) (lf 3162439) (lf 3162439))) (node (node (lf 26940786663461) (lf 116562057658446) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241787917) (lf 1004396186532397094) (lf 6241787917) (lf 6241787917)) (node (lf 7852679251) (lf 1062926485658894348) (lf 7852679251) (lf 7852679251)) (node (lf 3277173) (lf 909834882237677636) (lf 3277173) (lf 3277173)))))))
set_option maxRecDepth 524288 in
private def p26656 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3a144c1c905110a360e4828c8493071c12443bb872e0eea1eec39907b90f7e1cc83de88930e6c22444878a26121a244c51309110e161b68384870f0db41c3438386da0e0a263c511098d130e28884c28983144426044c58a22131228fc50f0a3d1476287851c8a47143c291511d872e44728a1c567218d44161cd9104a1ef071c87b50df8362437a839c51320e542760e4909ca0ff0dc483f51418ba217e289fc0c500c207da89ec09b01791c5e405871684c707cc0fc857b04c544ee82583c4a273035c08251378156097a89ac037073d44ce07a9131a1d20e7a3aac80b0ea944be030819ea25b417c13d512b8c3644a61cf877b1001449e0d88388a24b1c4440051238aca0e9a890c05d00ce0f1288fc6c304ba067a88ec0670b020eea059c0b3015e008a1cfc38d073d148627a8520a2370dcc055906ea233070c01f91070a66076a88bc14b0e471dcc39151158cb20cd24bdc49d0926267247ac4a1093a124c47a48d98b9a172c2a6480990162022450c8d912f6228c17688a092f70c14179897a91b30c1c178830311b1439e2b490e692fb0e3401b80f321d20e7a46ec97d11b929be5378920a227144c82591070c5e1232888cbbb1a521164667510f873216a42a64a6f93f60d044f5433786de0cda39cc7670e7125f6537830105d625f2537c98505de29ba886c04d074d237646e88ad05d22382885c0d708914426881910780ba07e2882c5110a26110a881c57f0af61b0a13dc1c104f5440632c8336888f0e6c22350ff8ae6014c87ec58b00de43ee3f287038f8a1c0a19cc36f067143e61b78659067143de2d48097048d43d636286130ced09961b98264a1e715542c54a598bb217542a645258dce14921c5c6eb071529462aa839e91af0b8c46b8a59149a0c145284a5985d60bcc52c48d785c6235c46582ed119943c602480fca1df088c1048dbca1db35cc6c0820b1b3d3bee77d82111f0d07760e181dc8ef71f143bd47118f8a1c42875c04503ad077602281dca1d31df4389c7670e25439e02681da8ccb14f429f8664a097160482550e581da052a20cc50f015a1062871c6eb03720e22870c0ab0185437e1ac90dd8dbe0e2286dc6cb06f143660da8388a1af180423380cb01e609ec3a2870aa1ab194c36c86c2a1a70e5c28a8513077542ee0db90baa1a3021411d4745901a1d12063c5af1449030606381890181433e05680bea19b3b542ac8ed6a197038422542c586d20b12380c7010eed42961b290a480c70e5c03180b707754326164904aa18f01140ed50c5811a0f6a861c139026a0f6a860c5130b82008c099819ea17f1da439dc81d0e751c763e48655902a1c72329c6550ca6153285ec1b5217702ac06241f7838a07da85cc08d07b9412e0e2904aa16f3e7c1f68f90a1670db4372830b0715406680c900921663ffa80cd01907de0fb46fa5019a032101c6f550b586da0e2a859c3f507da378a832c515016e4192858c08d07bd42be1cb82650832019c1dd50ad8cb610e42615005a00a40242028df4a00b100c2048de29b773cac2038dba9be337c48138407200942ae28381ad214a1464854c76f0f9f1f443e750a7836a0312852c1ad06f9428e02190690045428632881310649427e28784f70a41427630680e1051505be05581b5017905b60b6818502dd426e150846f019603d22bbc55703a101562bb8055075d42661019097839e425603687290e03203c3805093808603f2848c0d52119423e0db86eb20d94236021864b82ba03f2323c64b0d4e191a845c1630145422610e81cea10f085c0e7508583760ac40e95083865e067a3f4c8050fd14206337861ca0ff18c408c82daa0fb14ec29b8329051941ee0af80fea0f3152429b83a6a0ef116c06680f4a0eb158415a81d2a0e718c408c848aa0e303d4387c72d0fd61c3a837c5d104c9041e32b84c28203041c00a8100a0db143c292506b873241aa2fdd06901f917de2fb86a90bf541ae2d4809707b91be67e282271e291bce2a987010e061bcc37c87fd0fca186c296858aa0d3034c068819ea0cf070c11381d6a0bf1d1440687fa8e67417c39950658bb61062831c3730bb6099234ac37304c51a4e34986a50d291e2e28a84188f0f1f143c3477f901a1e2a378c6f10efd076e0e181daa0c318dc2c54007800e00042ba81e4a0bf20343ee4735901a1cd282ec0070006165411d47ab8b2a164c7a146f58dea1eaa3efc6f30fbd416e2c5852d0c311e063798780a0b315a482a50578ad2159c806425f86e6097a3a3c80d0e651cde3a388050e6d41560e181dca0a715d42c545c18226045c01145bd8b8214d42de5051822a0444011504f8a2202b405480230876130c26085a507b90e261b68388a09b195c09c84c2a097019c0fc504986a606c41c4437b86ca0dea03cc0d5051501d603a807900450b8e171904905fe0b9c46c504985c629bc17288e085c70be417182f711b9411e24f849d092223e2822c5eb0bd23f7a7e9c187031e05aa7e4d0451fa6101c7e4504587ea0fbc7e8504385920c520e7c1bb039d410635686a5026e0cda81fce9f053e3d6281ed03d0bd2178c7bd503d9efa17ac7fc503ba0763d7c2f58fbea07717a42f18f5ca0730184032819e9b47011c1d34d47808604126a2cd471a8a009c0158da29a8b351c6a880311a89351e014802f006a351a81bc1ad06f1) (q (ReplayFast.packedGroup 6 0x4836045859f0489482e20e8a04a3770d5c8dd5163835a458a904c13722011fb63ea87eca40f10cc245520580a2079a8f9c5db23e5480e2d38246a403069c21191a8a3ff193433c47638ec6052a4a2c4db09ca25123cbc7970f9947f613c90a0a3ef043c8fb51fb81aa0a1a8fcc119091947de28583670c4609e416291f58eb61a8a855c6c9215547ce05b8264a3e3419487b90daa3df006c07e51ed851a0b6a375c6eb0a4547ae0c8878aa3d303b40a847638e421d8a8f3c7670ec547960c884c4a3c710cc83950db816e436a8f0c7df0eed477e0239122a3bb00f402c8022a3b7064406251d98b521e2a8afc1ad22bd475e06a8102a3ab01f485d50b7a16e3e0a8e9c56720a947461da841aa39f414418b51cd8f7a1f228e5c37b029a4726390876ea38f17448e2c6db0bf1463e8c7839ea387062483651c183e209fc01151bf8f9e14628dec6e921b1459636e9164a18302848604135826604d401150dd836a43723cac7bd0f291fb63f685f0a37704dc87c51b9826603e40b451b7879a10362e4840ca36b182436151b3809241528d8c58b235f1f7c39451ad8cae13ac34851ab869e1b2c1bd51a989be1b2428c51a78b3e090a8d2c6cb2341468e37485f8a10f1b9c84351a186f6467e33c919d8fb61daa8cdc6db206d466637581b30a46058c8a4519789da148a8cac1df0461464e03e80c4a323097c13285d5048d463e398877c896319441e684b0a31b1b748a7518ba0a20b728c4c663098d461e03e917ea30b01f485e42858cba0a1240cc0a901890a1609d828506751c8e3918818a30701f40605181836e45fe05680c4864f1944193517d826212c28bdc05d03ed45e6122833aa15742ac28c51778dce453a8bac56703b145ce09c84c4817f064405f51718256135c32684b0a2df08746ce516d8762105a8b5c6b7091945a636a837aa2cf02ac34a516589f245328b1c6d706f5458601f81daa21302ac884515f8dae0dec854d0a90a31447e36b911ea2bb00ec8adc08d014545661fc8dcaa2af053438e8518a2ab195c26247f78ee21fda8a9c6ef0ee94546264851ca29f06dc836514d8366148a88fc3010ee5444e28c87cf0fe944262e88694a1b7176c34a50d78b92094a868c6f50ef142be32684aea15719e484dc7db0f9142661088ea687170db41c55087836641b2842c77b0df5016602c805b033d41d62e7841aa0b7157c895504f8762123281bc5cf0bf1401601f81d69be31d741924a5181c2183414648dd8fb619ea450c373215d2086053904e903f0dcc88f481d8aa6416a131c1c504c5206e0e29108902b070486b481380564262407c1c522250d961b290aa901b40146f845218a1e1482405c02d14a10e9e1cc83a6900b228446e47ff86ca436a3fcc59721a11fce01a90748fe315848424577837615da3e8c03721351f1636c868e8f7f155c843437d86ca0df211ec1bf047908ee0df823a87a30e441e845198a0e14621d5c38f07550ebe1c783ae858f0da416341e7837a079a0f1c1bd03c507960de81e484a70dac12942c386d20b0a160c36905810c8e1b3832284ab0dac12a41d1837607420e6c1bb0399074e0dd81d284fb070413e477386ca40da1bcc36506f110b61c9842c875b0e3c1d64429872610a2218c393086110ae1c9842a89631424258440d8a1a10323b8c7730ee11d963b987648eb71dcc3ad41838fa2060a390c7d10e411e663e887988ecf1f443df47198fa21c62007c767001d1d0e3b387428e631d9c39847058ece1c123a5c7670e951bde3e286f68f731f143dc47a18f8a1e823d6c7c50f59015e3f980568fd71fcc3f847978fe61e5a3a7c80b0e9d1f6e40a88128f7b20543de4793902a1e4a3afc8150ebd1f5640e87d48ebb20743ae4751903a1d423ecc7eb0ffd1ede3f587b68f8720143e1479f900a1e7a3c7c8050f1d1d0640287408e13201438447b3901e1eca3cec80f0f391cfe407873e8e4b203439246ef901a1bba3d2c80d0f491a8e41086a28faf207c35147d590361a8a302c7f90c0914c63eb85308e4b1f5429846fd8fb614c237dc7d90a61060e392818280af1bf402b400f8df6003a37bc6f7001d1bbe377800ea297012c23b9144864b0d9c192432786ce0c9a259c509096512be28484ae881f1434207442f872610ba891c395224544661149118a22b0dbc88a41078a22041a292c50f0a490e2e0dc838aa20f07148834da3872a368a886c3952219443e0e3910ea2030dbc880510b8736442a864c581219143ae0e190eaa14b1b5c8525149836a4382861c399218543161cc90c4a197183486550b1873242c284fc1b3213d42861b390a0a1730e6485c4055871e015283cc04720f142b628890aca0df0dcc837504d89e64132833c04920cd09861b9826083af070c0eb41d983860762120c1c7048109160e382448487071c12151478732368a25fc511097d45161ca83a687c30e641f043db87320f6a1ecc39907b101e60e48078882f145420b44158a2a105220dc51508350b661b882d885bb0dc416e42df86e20b7a221c39b08850cee1b7833a866b0dbc19a433386de0cca0fcc1c503f107d60e281f483f707140fd4247838e091a143c1c9050d0a2e0e4828a88970e6c2254445873611120f9c1c503e5123e289848e891b144c246448b8a26122a16bc37105ad0b6e1b882daa0930dbc824428f8392) (ReplayFast.packedGroup 6 0x310624d842c98730dbc1b891fa970b0dbc1b891fb187224a46208ba3089e00e41cf877d0e621efc5c24c41987200e40c98205188a15dc397877b250e2dcc01c8193040a15dc397877b18c631041b7837106e6022c1248545051131064948c4108b20e7a631c039032608142bb89291a4a064c2ba836f06e2033422c82890bfa32ca622cc390072064c2ba892906de0dc41b982b5050e0a24064801d0bfa15141248b73188a349422c8cb30f7e318a659c38d032606f439387a50e4a10bc2ca8597095634fc5de8cfc98730dbc1b88c3923f6332c15a8b90987324a465c8393169a064c2ba8205037a0dbc1b88373050e47ec1448ccb019200745c885fd0a8a00d422d82490aee30e439387a50e4a10bc2ca85970956331c5de8cb2a52315cc2f18588a51f17ac2c4528d8ae616225c5c2ab056a2e2a945c15d01454a26091927ca50f11bc1cf518f8072463c0e74701805a0e7c380806ca50b00e493a52838a7a16fa5fec36f06e20dcc1218bfd04814a062ef8588a4ff167485c527d80a601ba93dc64324f318e44ec47078dde1c1c04e5277890a0eba93ad18f03a149ce029811d00dd49c614482870a7e49be00d81faa4db1f7c2c4526b8efa1cc40e7526980a64252933c5e50b114996015829f0aed49868d78588a4bf16543924c05802a45120c9cc05032549762518ace984b154c1508c24a363155c8d88576a4b3154c2c587e30fb2186426d84d315c5494e24c8ae2a3a7121447c51a78a1a02940c14c2f8336062c05e4c2b823e01ba612c601125d30166028c0d86e20dcc604c58100ce07ea602c3c700fa4922600c63d0c7634ea5fec53d003207ea5dec59d21612dfe8c781d2965f15cc1d54a55896a42c2497c63708ce186a494c36f06e20384306828e8e6f16742db40038006001411e873704f9249e1b7837324951aee1b78373234d0bb617682eb01e6449430d431382ba0d6a0c9c6bf0d5a24bc5bf819318560c4c6068a55180230942fa85e513ad0c4e497819312520c4c35a836f0d5a0db41ad81630d150c4e5bf86bb177a0c4c0cd818b17fa249c5978c0897fb064c5fe8c09180230ac35f86ad06e20db461285f50bca293c52b82eb11a92ff635d8bbd0626066c0c58b2f845a02f2494c36f06da0d72493c2ad185d064e1b7836d12520d7449486bb177a296c5978b7f06de062c0c9836d181a05940a38a55124d24a65bf86bb177a059c606892914ab0acc61749298d762ef452d8b2f16fe059c60681470316064c0b2836d14aa24a20b3ca5b06de062c0c9836d0d12059a52ac6bb177a296c0c58193181a29540b2891094b7159c0ee4a5586de0d044e4492f8d762ef4024892f23a630aa497cbfd185e0dc41b791fb180a1ad4356836d0b56494c606868d053619bc52d892f06822952929cbfd06de0db41ad4bfd86e20dbc8fd8c050d762ef402486b50d5a0dcc1b690550a6a159c1218c2b17fa494c0b0868b06b9494e2d58c2f0d6a0dbc3568c0d0d1a0a6c337831f14a9235e00e81028d77235c60286bb053e30ba384c7090e55493e1b8836d0629059e0b3835a924f24a44938343125d1aee61286ad0d7630bc926c6410c6e2762925c08b048143ce2b98053075d1c3e01a80f30e1e074260fc57321e5304606b810292df1ab435d864491af0c4c0fe836f06e20db484e91fb183e2dfc617845b056a00d42b081d10e5a1f6492c8633062a235c604431392de30149258312949b074c30d87d90e5925be4b78bbd06e20db4927831292df498c60290e7182249744b7837106da30bc92f8b7f24a600dc2379261149a180413d87490e8a1c443fd80f30c360c14926526386de0dc414482870a6e00540ed5261a4960a84602525f985e0dbc1b8836d23f60c4c60282952499497661285570aaa2ef48738c1092df0dc41b6831112dd496e300861aa4b30dbc1b882890bfa186c617525386de0dc406480cb050e30124b7d25306da30244b782e905de23324b7c89f05d625ba92bc37106da0c42189cc2f06e20db4612925513b20c4c31c8c08a4ab1ab435d8640a4a71ab41b886bb06da492c6028c2f052a3024928c6410625493e148924d86223022925c36f06e20a2414391fb0a6e00545bf81db185e0ad45de524986e20dcc923c05d03e549163a88768a487071c0e28260a36b182c8da46798c9e19e2724ce491fb60ad475f52418dce147291fc6a920d948f60c4878a881b0294206523b8282198c2615239814e02a4011514d89ee1b8c8a652378252193c19246eb83721baa80ac6c9099a1462311c4cb079a107480a410f8c46043c1635235836a362e1878d8aa46709948c886a9209148c61a489e88faf1d7c3eb522f84323a9a916c563073d426e84d867a9b171b9485a4d759aea08841098eec9aeb3aa410d8fa69ac7358c6ba8ec1042a3dc26bac223043a3a726b1cd751b16085c6b150a38116071c851522b8116028a063c0c7144148a6179810b0c420b1a7f1cfe31fbe18ec81a4fe38c6e18f47f152278936128455e448f8232123a912c64d2155037e06f80db033d488e2d7895ea44316bc515521f919216bc462521d8866121a90dc0110032028a90bc1a9242d48660d984f70a3d485e1a686cb05ee0de290ac6cb0c9a134c8d0521386de04dc0cf51d1816a173c8e85211826e0ce2907c6a50bf1476612285d323b102de2ed80b70835))) (q (ReplayFast.packedGroup 6 0x17945144a1f8a1e144428a83d9143e4a6c26580c6a53733ec2568d22a5332b9493a85110a2a2c9c5da8bab218a0fc45ce4ae5a4ea2f0452d8b2685db132c57240cf819e180c17652978bf216f294ac1fd21cd4a4e231839e8b5b16b42c3528782c2140a941c66d0c3149d604d9267833a06340615263803a03f2409c051102549860b580fca4bb49840e7525392b2255424c889aa44f035407e4acb80621efa478cacb11e147862b4910ca3971a242815133a3c20e7a844c3e71a2941de2ba80510422079269cc557211134b62ab81ce985b339c88e8c2c9a3f167c1234bed88e62fb2686c5970e4933de2ba857317332efc88e8bda9703144c28a85750ae62e0488e8b9899d718dc31e8c9499c7144c28a85750ae6306488e8cd296db14bc2958b6c9963305488e8cb0998b144c28a8c31223a33aa5e9c5130a222f4a65cc5130a22145456983cd1549313602591229883144c28a85750ae6308c88e8cde987303541464bb18a2214548624acb9762143c2898ac109322b2a5d8c50f0a262dae2519226963717fc65c90768be717cc6628c4d19ee0f8c68645f39a1a17cc5b583e9080231022f9c5f30d56144c35c85110a2a431467b83e707ca34e469691df08e22ec432091331a3e2c6c1e683bd19c6121461c91a189462a925d8c5f308ee2ec28cec445220a006c29f90d29763047c5d84c41988233da899c5f30d56143c28986b90a221904899925315a544ce28785130a22126c92e512580be434a27ec6b30d56143c28884fd09fe058c34650818a6e30126b0c5332505354e2b2914a9aa311d45f64d3f809a415269dc5130a2214541ed83d9003a15142254d258a22145404b85a907c131065d68d388be731042f98d0c99fb144428a83db07b2004c29a91448be71af4355850f0be633f420e841f11f533f6287851511ce23a621188e898832eb467b8c410d56143c35c85150c8233f41e688e7092e23aa68dc5130a222f9a67ec5111181332e194835a998f0b7c18a4cb9a24a1872171d0b505c530e628985110a1e2b3c28a8c39154132ce3d98776989b144428a90c5175a2dac2038d388faf19443eb91fc9883144c45f4c39a18a0f3467b4c1fa33a19da5c8cb6b16ee118c31b8b909803144c28885fd0bfe2d845e9c0d708952f163ec87e2972315545e98b910fca1dec5e2839e97ef126c5344bed8a26144406b844497cf0e6c8654bdd8ace45825e9c1fd22ea2cb410b8b3c979f0ad40e84bc996aa44745984bc5807200dc5968b271783159c8d94bad8a2214545d1c59d07b12e462aa85130a2a307c5aa911d20a62cc25c2c66302820ce25bfc6cb0c9a46825bcc22324cd02fe0c280be8e230c7412340f38e221eb462080f28ebf1d7c1924b7396e60a7c1508d5096e7354c15a8d6096db10b400583ae96cf18dc2524b5d8cae12fa5a6c59f0b7d2d1e2cf85ba968716741ee4b398c3216bc2c34b338c6e161a594c5a907bd2c8e8d781ce95e304e42634a358e5a1f644974a33859207e2518c5730b1528be164828a945b025404b8338891f18c424746bb819e0a5c13e86bb03a5282e00e80a2925312d48854927807248b2492c5630fa300e45bf474b8ac218040e8827b0d771d1439346b5834a472a356c0cf0c0610ba1afc9c913960d0448843138b3a16fa124c3431395059e0b38249179e2f24189829b17ed0c4e1b78249179e059c5e48b29124e2f0418f819306e61aec51742ed84fa1d2c37e424982ce2f245e98b2906de0db4124831316f10926594824901960d7c4008bf70c020a84176435f8e222fdc1b7836d0fa205141ad42ed8abe00dc1b7836d0c3a199c1af8145226509261b7836d08ba2fb40b1835a82cf2e140b38b2912520dbc1b8836d050e47ec144801d04920d745f38bd316f2116435a836f0d821ab41b6835b02c641345f6847f0d162ef45ee84ad141509261b7854506e609245e08bf717ce2f4c5bc845903262f3c15982ed0d7709345e242ed86de0dcc1b68a33145e28c423f8343068228d427d892482cf0dbc1b882890a6e059c0ee8b7282cf0dbc1b88287051214dc2a28373003a09242fe80c918722e8c0c981670d7607745a68b33167209342378037055a0dc41b9836d145a0bb4518416786de0dc414485371872059c35dc1dd1645059e1b78371050e0a2429b854506e6007412485fd24c6059c5d186bb03ba2d3235dc46f03ba0e340c981bd16862ccc116859515e22d9c40585752109059e5c28b91175a059c5b6836f06e20a2429b81dc82cf0e3461c892903261aec52d8b5d1666115c0b38b4324c607f41168af116ce2ce4028880b0aea09343ba874703c9059e1b7836d168e059c1ae4b4796460ab435d8b3303260dcc1b68b47167209341bb8a3097472e145d1855f0ab22f4c5d6cb4d14b6331a5d1cb851996156c5c8cbf716e6296c69f4b85970a158c2b08cca97170e7c868842c970b2e4401c8c391252064c5c282e1040230045d18bb71716115c2ff81d10e5a1f645d64c01970a2e442328193007208041549274975b300430d4b85972230e45c28c4d175a00e44948d1b1a760ad465981d098c701443804c4d832607fc0fe837106da0c446254b91987224a40c98cb9172200d46318ccb196607440ff8c4c996717fc22d80cd0e4e1cbc39687a50e221f6421680f30936186a631c2b51995311622d85ff2101) (q (ReplayFast.packedGroup 6 0x8f416480788e23305c001853304524582001c6ab0d7244940018b0b16da08f43888bdb111233143218b87855a49e2388c00316162db411e871105563312388c00316162db4388492f88b6186a001d125182e01740cc86b904ee000c11e82db03f208a45ed82910e2324bc66243919a4a334c1c8808b0e8a0704392827d0b221c42497c23d0d561ae493d4003a24a305c5ca822b22f6000c66282a1198a154c60b8601176a1d143fd892e9667085c62840038d7a067493a84550d2a335c0018d2519ce0f9c66947278ada15d42b9872717c2274c8928b3311122e1c5ce8bf716152e762b685750ae62f844e98b9d16db44945b64b338aea15cc5f089d30e4e15b460b8b33170e08a48b08537198a0ab415982a1047a2f245854b33853a0aa45858b3304792fde14f8cc4973b08f45ce8cc497c301a40ce818d01892f2635e819d182e326c164828b0512006c194869503f52c2e289851516152e7639382ab055a2e725e1c21d03a12ed615e82c918e6032c13d497d806e0e7c3ba8745019609ec914897c973b22245c34b6d982e2cce115805d14651c9e2ba85730e4e3312585cc73223a301a57ec5130a2a308488e8cda93a7144c28a8b0b223a2bf2393c6ab0d72493211ec5130a2a322488e8c0a800714445de8b270086000c0f586b3032a08f42f98cc50aa6222428985150e4e44745ed8cd318e630f40dd83910c02165c29887df18a2419c66b47278be6222466286ab0d722efc603829f2499152610e9264800707ac593888924ea17cc2b685750ae62e1c66284550006305c60390d3009e017c3398afd005642549324003808617cc3598513032a145488e8003047b167c045824725160cda001c57318e60a7c2888bbd19c614b429586b3032a0cec61e80850a92326c18f823d00061cd439387f08a93143c288815d06c21a2462089d313aa133c48844558a2614545e441eba4ea17cc289851508aa15d42b98bc90be611542ba8573198a15b42a48b2701aa010c0f5864b0aae1acc0ca833923f60b2460b8c0f21a60ac4027805f0ce612b457e41eb8be615d42b98cc50ada155c2cf81eb0116305c12390d30652013c02f8c0f0ce62bf415884ad805642540e844558be615242ab8b2701aa346c93a86bd033a144422a8b771a52010c5de8d01166630c410280fd020605740af844d1a6a12b45b6826524192db668d8d29072606ec3598195188e0ce42cb828d0bfa1c9437d87270f5a073c002842e9667010c06a86b3032a0b240f58b3323f511565938455059201e429f8b6d172b08ac8834b6d8a2a144c88e83c683d70b2403c854503d648325acc7470dfd19ce102821d15f911562a48b6d1a362c9c22a86731729115659392750be61aac28786b90a222d845ac8c011662115410286410c6e49625cac0d50d661aac0ca804301fa057c0ae83390d1e0a345c1c5450a6e16fa339cb2701aa49d40c681950b3e483412182450ce60ca400992608a932c9c44492750be61af40ce8b2d17f62e1c5c1859f241a09940f5c08b048e0ca402180d503921aac0c686b9059201e41c48549004607ac9284b878a26145467b4b838a222ef45f08bc30b2e06fc2a98d1b17d617fc1c980d50e4a1bf43ee87fb0e722e0c0ae8d47089a18dc2c386190bbe199c2de4b83978614445de8be10d66065419c91fb05922efc5e387f9837e09343fc4b81811609125b6c6bd033a09925accb2724ea19cc5b24b338c960ce2468c8d117ee234a468c49709462342593cbbb16b2144493a8b2716662ed45de8b9d072217cc4448b7d0aae06ec5c08ba116da2e542b28b830a621f7c5c390678aae085c9474b8396662ed435e86ab0b2217e42dd4b6d8a222ef41f18b9c966749d459385110a2a2db44448b7d037617cc2ab8ba117062e045dd8b59072214c43ef85e31665328e2888515011a0f825c1c5930b2a2e746928b8296db43145ce4889857e22245b68a5b17692db615f8ca316da2e52651c889172315a40ee4b6d857e14544448511218a0fb45ce4b598a2614442ff8601174e2f9c5c44b3da4c6028a59bc7dd0b0d0afe15f888902be143c28884ff057e22240af8045166e077405185330032434a59bc477077d222615f92750be61aac35c8b270ce62dc42a88b3716aa2ddc6008b590c8218dc44485e516792d665bb85f3166e2d545f68b610d56144c35c86410c6e1214560c45115812cde3398b710be62ddc28a8513223a2cc45ac855117da2d841c98c0108a22cdc3fd8b6d0c6e18625b6c50f0a22199c337850102c22d2a5acc5750aa22fb45b08393089a2ddc31b8c01166e1f7459cc7fb16712cde2ba81bd0aa21c943388593166e34945ac4ae58b261c9250fc6f100a922262b98bed16c20e4c289844d090a161c44487dd0de21e945b687248ce72e446a98b508ce306fc2a8925e857f1acc3558ae50d1619c20f1c575049a0afc0f14671a5322b9493a8a1f19464a7483386ab031a19cc1c48670a0cf1af4359819d032a05740ee90eb20ce09941b183610a6a14dc18490f100f200748bc529d96ca2dc43368b768ce7350c69a86731959328e65186ab031a2ddc6a18d350ce632b40ae90b506c5328e355818d216a19c6651866d0ce22dc494e8caa99472d94698866f19464a760ae8362a5370a2c19d4a1fa5322b9435e86ab0bea17cc8d985350a6e2f4c50f8d3118ba) (ReplayFast.packedGroup 6 0x18dc5134b5984f62d642f58d4496b309ec7714745805a014483b8b5900d905960d7816484f71ac435485690d1a329c2f5827b12b6082c11183f90e8a28a4450866f1ad23c823a2c5350a660fe420083e71b1e3c3c6ee87451fc909ee65385eb04f6256c10586b10d521a346a38e1e84f717ac6a385690a9e3fa47fe8e59006e11bc13d839f1e2a1ddc2ba820b24d9329e35886a90d1a15a472185e5194e38fc51488a1041619bc6b48f21080e43ac6e04ca79c8617944ad820b04463c4c6a38d69051e075c4eb803f1b2a35541508d828e8b45ec2ed90b884f715a47f48d471cb200dc2a78ffd08de0e7c3bc87d90eea1d146548ca70b86077c6b4828f1f62180415080cb04f5390e35886a90d1a351c7f98e3f0416390c70fc8a11ad23cdc70f82b313ad390e7f986b10d521a3471f826d0b0a1adc86c8e418c8227ea71fc6a912be25241a68351129e449c480497d8fbe18d631b858e84fb185c4eb427ba0b609f413d861d0c6a18844be864f23e9351676586b10d52256c10582231d121a346a24d698a6e14d43588d391a6a0ce416480dd051534fe35886a90d1a228469f8a289a7314d42998d389a8f01240eb4d458a6a14cc3548d6900ba45ec51982591a6a3adc74b88a121b20c7c13689e4946b032c51a4d3f93ae0d341a889f92092247a450ca2913d222841a1912713f134e612c81f70032091269ac6b1066a0cdc12c80930489348e164881a9143247c9188a28851f14dc29982c91466006c147482180c6228235dc1911041033e1c980ce8c07180c35d4d0d8d62483a682c1c92381078e10581e299fb15649414c45856631123a5c29f0e9533de26692249037492440d48158542205247ec463182d23d647a88fc9663133c5984bc38aae2f0a27ec03509f933c62aa913489270a842494ce78aa24a42671c36b234d336e05291b6896304c42584cd7a332438a669c02b1a7132e61a49236836706cc8cb4cb1834a46aa644c1a72351202e36e8520871b0e3440547f383761fca3b9c6d70ee50afe07282be98a302b483a4c298a22413222ac455185131067a7824d1e5130f60c28191018530b642a826710713086023915a9617116c5854c1d9ac6084c1108d66983302042ca823a982f157c1cf4c15896a0f7a607c63123f130162788c04981718841624c078116021c34a47978a321e5c2074c0588663002601c6d30b5e426c9004c018272130a5ffc1b30a3d2fde35b86b10c1e23625e9c21f044a48ba5e4c1af0152067a0f2c57503c92efe5df829d056a3ef25dfce69053e39025dacbb5053e0a7472f4bb59c7e0ad47db493f927e3f0415a8e42927f0a7c14e8e6e905b1454056819e905720ac416854c911f222c24c888e91332264075893e91fb411c47e9047092a2b6215cc27905712e762fc82310b9a07ea5ccca5b0bed2e2e2e9854c86cb1b5c1b24b798116091a5b6c6a90d621a2a599c6d90c812cc6095814c9637069c0a5414d834e0532222d08108892c2e01a82b516352bf66808d25188d2b1e1139174946b180413d48f1856a0a845e5488580722e2a388c991092e264a37fc03520e2074207ad0e901e913f615481d088ab115400183a9077d11564428c1900061aac35c927516621bfc611864108aa1c448ef84fc8dff221437f8c188e2311c43888cb8910b2ec493a8b308e23121461046ff87ca3072249c0cb0c0244b461244558c6e30c21c8c2c9146614fc1c841eb83d611942338cce83d707ac2268537220a159467e845308a907ae22681eb0082448c67e84671a0242246a1445599e234141f38d2283d7113400185130a2207ac6d18455180a111222ac4551626116c590445581ca351422a845317d5115602987270aae087408f927d21fe1bfc3788493075d0f3e014927283d71134886400380061554478854f03d634fc11e400383d608f4001804d809a4162001c1eb047a1c4428a8513223a23c41e7800316d90f3e52d8bad08aa0fbc60c40038a2a144c388911d11e20e341e7844d0006274c40587770fbe1c9c5bc8c02879f07ac11e91e1079e1c4600183c4879f33143888afd03d608f4444845b0e222bf428a8513223a000c4e983cf0446300a388c5130a2246721e7c3930c6e0e5c38885150a26447435586b90c821c9c2c585151536144456388850006274c39387dd0fca1c943bd83cf1016306467e88f0847b144c28a8b9883d7331451a800313a600ac2ab872716662db45ce8bc30a920ad41558b0b03d608f25ceccc50006274c10e85570e4e1ca43ef9060966700ac2ab8b7916661f9a5b6c5130a2a30b2599c7311a7128d6289851518a2447460148f18a261454658454181aa04121c8c2890652098a001c0030a86150429e87270d56144c35c8515198a154c3888391223a0ef402f8641182a18dc23188f1166603944448a35177e2c2c01c829f22552cce66284630e22144c2888b2708fa00dc865912b05422c2a51ac38d24ea22245938455177e00f406a8ca3037600e40118c19073e022c3ba8d0d17fd1c4628985110bfe180457e90cb16150e463888bdb0376305c02e8cc50aa6000c2a185410a7e14f43938b33146a49d45938455007a2f4c5b68ca315fa334c1c987250b2e30f40458023019203541c88b0a946b1c445ed8cc5056a00d42a98c51042e28d40e84b338fba2ccc2a9872720c12db614f82ab1616)))) (q (q (ReplayFast.packedGroup 6 0x9b44a34377929e09a44dc415b809201e419e85e502b636642f286b70d52190c51389d706ee36d42f283770c6e01f46c64db58bca23146da89f90716331a6dac6d103520de43b6874f0c6e047c15d4d99918a1adc3548643144e256c1108e4313f21b44105833d03520de43b6874f0eaa48a44f08d9904ee275c31b82b69b3341fc24d8a149b1f288425188c482b701246c7815a9a9f18543098a0f13da28a269cc2e1067a27e451386d103520de43b7872113ae14e429a85330d621af4354809b1b8217740568d550d1613240b1891f0c97039c0a8415b8bca15a44ad81d721d6088c01f8d87144e18dc6a784071b31012603c815b00910dde17f88c480930ddc7ef86b70d52190c81a8539009207547218701052a0ab47df8e6d01aa48e432580fd035e030a380c9d913960c1445940499fbe075c024803f1cda367c156821f12910dde1bb822d01820ddc1168d9f044e3ccc028903520ae07f42a78701089a11bc736815d020118e635f86bd02ba17ea1bbc6a90d6e075c875803f1b4206d41bb427b8a661ac469c8a330675056e31c815b0d6e1aa43218fe3144d056e31c853304f608b40ad80c09b4336d46b9c1970179056e03c86390a6609ec116853502b60dfc6acd0bd1bb934fe05685dc998f128c510415b813601e431c853304f60754116822713ae0b8419e85390a6a1ac435e86a90d6e27e46c38a270da2331c2ee80ad1aaa031434581a102b613241bc891f118a1dbc073872102a1331e0559137018a2de41948187198d01b687d806c93db13d4345427b93ae351c4ad81d70416088c008803f1b4235cc13d8d588c7301e44f68639187300fc03e81d68c73030435b86a90c86390c2f58537008a43ac11a86390d621aa44fd826b138a07a412c8c390d16058c1ad8d3f0145390e0da90b49c7f27ec136895c9c3f2564251889a8c733f6431c902c9a7f0074044929a9873096435886bd0d521adc1ae8363026e056c69f881e93db01e44f6822d187203026efc637205930e603c8c3913da0dfc0ea822d044e332e29a8533199637768bf85dc999714d489b8b7901160d4c0514c63a26e02ac05e8315030e06bc66582de987301e44f6822d044e07f42f585690a9e361c6ee8c3904d6272c4fd861520123cac6318d9c9bbb17ac8164d5586ba0d8c04f8d549b8314e429a86bd226e02ac5bc808b014635560ad921320a20c5269fcd55067527b687581d7007e27b41bf8d3f21d6075c01f816f13d9361e35486b70c8134fe29a8533219e1772691c22321d927b635486b706ef190418d427b854228cc6c3407984f601e469f86a9070a1ac435b868d0c8627b44fc8a29144e348c1bb866f1fc127b635b86a90c860e1429c86b11b8216bc6a289fd06ee09ac4ed89ed1fc2271c1a582b30536248c7258fad2422035412c823f00ea08d26e0c3851f8616bc4fe8a2b05f2276a48cc0eb123136d629a85330d7e02fc05e882d015617726cac4a3123934fe35886a90d1a34fc6ca8dc11b6a28a26e0cd3f0bd23b826dac66f1ddd365669f8ec89a8b257c13690d913f934fe35886a90d1a35141168d951a7e37043378db513b627f4135834b1bba364c4914dc18bd240aa6dac30f21c628ac46484a3144936567fd86a90d6e365451489d70c2636be3208a269b2b17a47f84d458ad214d46e08d451b2a38fc1368dae9b2b3f9c6ca895b07da099c7f789c30bb642e42038dde9b2b09b49114d4593f2104e2d789fc80f309ec7fc80790d520e147ef83770d6e1aa43218d9480f309ec7fc84131dda1ac4354868d206a08b411385370d7e1ac435e86a91a7e37044f68db504d6377470f825b1a8a276c1a582b30536248c7368fbf026e06bc03c82cb033d35161a6834f1a8a244270fc3390322097a6eec9b5069a271a6e0c6a921b136d64fe89cb05660a6c3098e6d1f7e27ec1868078882709ec7fc84131dd936b61a689d69ad31f343f585ec88271ac4354868d1a8e40d473682b313ae38fc13684131e6608248028d9e88271aa469c8d691eaa0a3c86c89e5063e3efa13dc27b1b5a104a6d7c9d7069a28a26d6c5e50d520e144fc86b10d6e1a343218a29144e34fc2f28d2393ae184c17c8fc6882709ec35483850d6e190c2098d3f0bd6348a6cacfe313f5348e7ec902d06ee0a9c4e549ed9a461be637c834d067e27b237cc9e5068e27f2209cffd1f8a18e44fd89d905ee231a13dc27b08261be26c9c0ab1a8b06bc06244138bca363c2094ca987f210046d64a2d9da2101c6d74413995214d435886a90d1a15ac5148d450cde1ac477283e708023b7c6da8a2d008e42e42098d3499531ac435486b70d1a22846544d8f8ad2360e11683c88827176c20991d8987340246ce87451e551be613d86f91d961ac4354868d1de230e4653c5eb1dc530e64eb8a29194e0d3418789f896b3243c13589148df307f43588569044e08b40ea86f91a7e17ac7958c390a6a367480480c116b234d261cc6b10d521a3429b8d23205a0a6c1598fbb1872399a6aac0d9051534d619c9211027e028a691c9db13920d0c1a489cb224e244237cc6b10d521a34116856903fa0b842a78fe90df23ff46c980511fe617ac514827d0e012d66045824504961d1213dc27b16b217944ad820b044614d46a286b10d7a1aa43468a29114219bc7458d6b1a4634d26a2c6a90d6e32a67668641194f) (q (ReplayFast.packedGroup 6 0x1b5c0d68a290d7a1aa40d7809f014204cc4f0841d09b614643e587d30eaa1dc40878773142a22842e09212857707fc10b82130a7209b44fb89fd02ea24542e183770bb627bc21086d303e332243e687eb03e105d61bb85db13de108436980ab0b861adc0d7809f014204cc15d85af09b617b43f787f50eaa1f3c3cc810f0a3227cc0ba85c1081d04e6024895b0d5204e47218a7306ee176c4a8894f0daa026c4ac81ad08162024480826f20b21f243e986550ee21a3419e814f0ee60aa476f480986ee02ac29c85330d7e1af40d7809f014204cc346815506ae067c3c9cff923211a3635886a90d19102e4ac81cb12be0ddc2ed89510842253c0d686d5013616bc26d85190f921e4c205839d0ad504e66a28139211e25620a7c14f02e2054239fc6130d8e1c7c3908809102e43d433d869911fd04e604d8d450092256c6f889010d5206d41c4833d0da6069c09c8355129a04a4137814d0caa1f24211851884df1ac435484c90d1504e604d890112921aa40da8389067a0dd44ad85370a6a153c299836112be137c13785dd170202b409c895d0c26300a09cc95f09be069c36989490d520e2419e86b1061626e444d833b01ce049c09c814f0e3a255c39085e9102e47fa137c1a70496176c13789510e7e1084394871d006a073a6f8c6a9036a0e2419e904921be058c0ae894d12be252452786798b5e1b1c327842309b642ac33c8e6b02e2204414e8df09a8b0b844ad809b129e0ddc36a85db12a241846a2833d20e20d8c48081a506f21dbc3e7872120b225645b689ed20f941c6055853920e13516830895b129e1b541bb82e10136012429c86b10d5241d448081a506960de43b7876b0e421f6c83b868d1a8941f626491e912a541de2d784e50cf60ad40a85075815641c60d7809f014204cc18850619dbe256a82cc4210a3232242648b6d12bd29ce0db923e83e316bc2f641338d7e1af48289213033e464409981f10045103e539840ea0af10cc91d4d85853a3612826c49d12a5411e251895ca08b137c6014d3f88e6122a573c4a312b129ce1d4848c903f1ac435e86a90d6e34e440f471d89be322438e8150949f1bac4ac48ff8bca18fa46dcae711fe126456e42ffa1c234fa103c221040e3a1a172c2e513b2293c17988d485cb0b9417f82e711b50b9653982e511fd3fee8228fd90bca3f5a4c5c98b083a26a27fcc06503f13b6629a8533229234fe69f80c29d630a847014e0f9db2383c1508eb09fdf13a437548ef91ea23ba566ca5105bd23be4778acc9fd322ac4d7849b133d3f9e4558995093e26a27f1c22d20093f8621b80229f8b2b3424f8ae695072a3c20e8a829e273c4c6d04fc3808e331a6b3c4a3135d019e03381f69abb35741058d669a73019469c4e4b815e392a399c57520ee1ccc2c44d6b96e635aa380c6d103521c024f6c6b10d5227b2477cac911f612744774ac9894612845644fc194da128c46a4079832201e412f4139828204e41b04fbf86560a327ddc4a313b13ede2f290089cdb3edc2f585e91cd93ede73385e51cc93ec673785e51ce13d562518a2699971aa435b86428093332c0248f549e2b231478a8a269f5b47dc50a4f559b0e289c46284a1141e0e842b54f4f8d7e1adc8e7802305be03744164f158946423c5104f1383f600440328cc710593c3e507849f14413b7e4a4826d13953b2e17f89489d9336346e088c31bbb125c45f4dc18946126c5094db5854239da6c6c8c71446126450b4d59916209a444d4d55929209a44da4d4f8a6a14cc6ac4d39859e07e2665c049194d331e04481550145329e65385e9198d329e6538eec998f17947704c63823222fa4eec8b904d622c217cc2f913f51c06914924506f10be613589c484f706dc29a8533217637720adc4a3229e27da03cc32f01264642024c0790d521adc13d804902b6190c1c581d59b1e289a0adc5350a660dfc0ad822d1ab1056e1bf8d8c809309ec0ad80490ad201e419e86b10d521adc4fc89d703aa190c51382f90da23f847e786130e0228a4510868b035a1dcc264876f07f246fa0eac27b00f2361c18d8227045a07544628a271a7236840db8cc68e031ac43548d4e84f71aa413d8e4304f601242f4815b13ba1c044598fd705f222e2380c70105fe17a47eb47018d6e1aa432185e90e023f5a4eec6b70d52190c2f488c70d6e1aa432189d913f60bdc7eb494b913609b445c42bb93ba09b44a5427b80f209ec15d49b98d7e1af41458289065603640cf427b84f608b40ea822706fe332c6d0464b8b5e276a2f3c16102010aee03c827b03aa08b411386b718c618cc15d88b904d626e445842bb80f2012413d8227045a075463186331b6a0b842f385e9067a0aec13581a906f21dbc390864b01811d3e25189c08c970cf429c85350a661ac435e86a9013637042ee80ad1aaa1a2c26481630c96243a15dc2e105760302209c4a313ed0aee19e86b10d52026c2098363122a1a2c0d180e70992054438f86550e9e1f2415d85190c2a27dc27a89f09c97022c12f4db58d6e272c13589b91369318e13d81d5045a089c35486b70c821adc4fd826b138a26e66e08c628827058c5b6841284f7075c875803f137209ea6ccc3550519363687581d7007e36824dcc37f1b4109ee0eb803f002a004487586b7062202fc6d08187035e0d6c13d82df20fa44dc1bbc37704d6) (ReplayFast.packedGroup 6 0x17740568d4f1db201dc03d917b02663d3c663801d011a067c2628119089611fc477481f81560124354815b036a0e242de868906aa0d64721830b113215942b38535159236840998b79090244dc164840f103e26bc250899495931afc35e807b0bf612045648fc4903f088c10a881e9133056c0da889900fa353a6a2ca23093e28425dfc4a10946283244cc6a90d6e190444c493f927e207e40f8d451ddd2dae5df8ee51c220a8475948998d52056c0da83891c8601242b285670a6a14cc35f86bd062e16f41ac86891ad617740568d4f1db201ec0998cc7033e046416584811aaa2dac44c881f0bd62efc7084b6b89022daa6b5c15b1b0a42f24d0c4991341103e2078d6a9b0b02ac02486a902b606d41c485bd06b214cc0f880c29acb1adc354815b1c86355e32083169a8b0a8415a8eb4980727543098a24976b1aa435b830f0c852dce2de86890dd522660738898966306142614817835e20b20adc15b00921aa435b88c50c82289c25184a114422cc4507415b8d521adc40b8b7302b6205c4a5826d14e62b9a0adc8170d521adc4a5815b16e7190471f415b8d52056a598c8ff0b7926de18a822e91ff13d428e481780fa205a450c8a10446085c6b248dd8216302a450cee1042a366a3b9c6d721521dca40fc93f1c250dde5da8e0e829b05341bb89f904ce270a40bc0490feb15941e44639917222c413588c484f701e40cf406d80da4a32099c0430c71043e29a85330bba1aa40da838906121afc1158f128093012413d88c480931aa435b86410a76043c02481cb00fa08c411b813304d609ec3fa837506291fd60f488b084f71aa435b864102660dd429d80490396043c03e8237046209ec20587f50629202624f84a3142104ce29d810f00fa202409988b890131aa435b86410a76043c03e827b101204cc4fb48098a76043c03e84a3026627ea3fac5350a6607a460783b10bb91fbe82882db0f7b03740cf479391ba1daa3a7cfc91bb6375c1f68dd88e3f27dc13589c08d9f00ac9348cd28cf3046416e41398e9e22c2087c10f027206d476c45ed9bba231a205cdc11b190aee70d829f1c41068670f895c8273043c09c89f912b6099c4e185db0156280c06181a1035e06dc462891f1442137436b841d0a321f4c3b8911f067a0d3c3468a2884df06941a787fe8273043c02485c306ee176c0558139042e09b445c89ef083e14d406181a1035e06dc48a89f709ba1b4c28c849f0f9a27c43f583a10bda406440685af07b213bc4fe4139821e04e44ac8377015605d60db80c28273252c1bb80ab0186253c0d683770bb6254420f86d5035e240426e85190fa61dc409c41558f7a1daa09cc901129e06b4369815502720de20aac94f05ee3b7a0a6c37712b5050e210895882730d2c76f4133836a353a087c10f211e1aa408781b507120cf40248139042a084c04d85350a661afc35e81431442275c099835906aa247c4f481a704de04a40a6871f0e2e05542ee80ad1a9e00ec663819f02122314073812482ab1aa40da838906b2247c19e809b04de0d544f48129029a19543e481a70a6a2de472185330bb644dc501881f198e1074008851903f21b3c1858a268267050c0248139021e1aa47218a21036a0e2410985370a6a14cc35f86b10d7a28a4364813302aa17745c080ad06c2353c01d8cc70676067c16589b882ab050c51080490272084c0878a290d9204cc48f81a70d5206d41c4833d0136176c50189d7083a1c7407388c482671aa40da83890a7214d429986bf0b86412404f80a102aa27a44eb81330c9e177441690510b823eb44f041438d52043c0da8389067a012409c8215042e026c134817506b20d540a1890f138226dc36981a7084613740949156828714d435481b507120d545bc83591c8614cc0f89137103e0a3c0448cc7002a011c02181430576102a207c1cb16e6356c14e8d888817102c277848088172754459849f139d0aee6c28d5682eb04e4134810f0092085c29985c302ea0aec48789c713821b1c2d79201084635a215dc1b50a66353c0f8c6a9036a0e24721803b0146331c045881f226d05d635481b507120cf4824809f02aa058c0ae81331aaa26dc4e38679138104ce0da86a91c8602ac40f9232821f29cc15d80490272084c0ba89f91442099c0d686d71386176c501840b13f2099c4e185db140607fc1098a29021e0cf43b9876f0f9e103c05585390a661afc35e81af013e02840aa8163033e04cc7fc84db1e1505d60ff82170426026c136837713ee176c36989ef084207c419e81750f2624540d384dd0a323f543e486551662053c3f789f48f2702ac29c85330d7e1af40d7809f014205541ab819f02661e4a0bac53913fa05d41b141f184da0ddc2ed89ef08421b4c0ff8217042614e42e1868d13fa05d40f88914857729cc024813904260aec3fa89f91442099c0d686d71386176c501840b8d1a0cf41bc876f0f9e09bc20547f5813614d4358826d06ee27dc2ed86d313de1084346833d20e224540d390b909ba14643e48655029e0534598812713ea13143f7c4ef1dbe03b44f842bb809204e40ff8213057627e45108a2904ce06b436b89c30bb6280c087833d06f21dbc3e79071081f247c20e8c88821f099c4e185db14061b5c0d68a290a72043c48f834f09be0de43b787cf0817107428c410f84ce270c2ed8a030156))) (q (q (ReplayFast.packedGroup 6 0xcf417085df00921adc5128c030936284c03e8809018e132439f814b029e04ac04d8a19017a065c90340c7944a247406384e5206520262cc85b884e727044f389df13aa2894601836b04f2193c085862118fe09ca290cd45101226ea075c6a901d6148484f8d3e92ab128c17c45218092177c35480eb1a7e353c03c8955036e14846ab8b5905f20d8c6c2861306a216bc7fe4d3f80f2255417c84a30e3d2db603e823493db07140e482d8938f168c5c0495581d601e43548cdb183a25546b2909f00f2128c6b8495581d601e43548cdb1aaa039c60e81b50092177c35b84a31ae2353c4f689c70c26363424d8955023234fc29149bf9a9e2db24aac9bf04d225526b2c90104d2243a4e3c95f04d2271a075c07901d60be42508d64976b0e741e240eb80f21aa40da8cdb07122ed460e88091ae2355407586151b1a179c2914d8d9cde36262f58e689b0b27f413589c68ec732e41a481290ec535c64ac8269138135ae135890e9acb26f413589f09aaf272c13589b49a9f16642dd4cdb8612390a60ec9c504d225725dac9bd04d2254a5c5c3b10ca9175e2eb8b8a973b247c1a78a288bb30d4448a41b98372362a03cc5d923aa01e22f6d0e3067a1aa42e1904909da22dc12e88c08bb31aa435b86410bda230c20585ed14461adc02485d90baa01e440f807d015612845ce8a0c90bf07a418682348bdb361c42f85ed10be01e42ea85d9009202ac42b86b700fa231c4a58b9d886a122c0c380c490bf361c42f49f387360e5c243485f881601e42ea85d900921adc4f980ab19ae01f4404885f0a9a10d42458237030e2ed24f9c9f3173a0c525dac1dd01792e76205807903d217542ec80490d6e299e08c82df20e607241cd860d0a99281e0c3916a93e7461403c49bb94ce28324a5ca67101222f242bc825104e153241dc86b10da153240fc86310ce153203cca730ba21aa435b8079118a28842518dae80f301e435486b71296207c41d826d13ee128c720483b8d521adc4ac8b9d0622191240fc0791296207c66b8049107609b442b89f714b20f0c24c89f29077207c024883b0786494a40fc5d1176a26ec03c894b04da207c4fb48f591ea281a0f8c3bb078901e6354914f03e21aa40da83891c861adc60e88c30c8201240558317118e01e46ee4c1d8d521adc3208c1c90bf0e6c1cb8867090e126442f4cd7838e071489b4c1d8d5206d41c48e43009202ac18b840b00f31afc35e8119181e41cc0cf8397086a01e40e28a58973b411c44d41f1973a06d405585d903e111fe23f88b3117a03b444941f1a292335c0f880c4976b3c3c4624b9d9b0e2b225b9c2770c1d2b265038a67118e127c5114a67894212744614a07917a202450649bb9136256424f89529373126450a483b907220ec52c4655886a121a1e1c43520e5087e60e821f1ac509d613a8958821f45dc4fb40498786043c024865511911e56047824487870f0c08780490ba217dc2b285b51376271c4af826713f90f0e02491770d521adc32086a9021e01242e785d10bee159c2da87950786289420e8a0687870f0c4d684a313651e567218309137112c6258879519b526e603e80c1173a26e44ffc011003206bc0514797883a1e5a4dcc0c501522e7233dc4e10c2e19ea087c04922ee043a1e1c5f70ace1744299893d22f60f0a209c95d13f6099c4e242759382099c4fb415b842e07fc6b8410f809217dc2b289bb009217dc2b28567021e173c2e8853304ea056c4dc893d08251e4e3629217069a184c3c949cf869e247249ec93d139d043e02485f70aca043c4ddc07d0791043e02491770092174408787410946256413389c0937326ec13389b88e83226c13388b084eb01242fb810f04ea1aa435b8641144509d602485cf0d521adc13a841d0c82281213ac533009217442b2815b0ace177c2a782751dc23ca40ff841284eb24f413a858f0e821f82209c6a90d6e19044ae410f821e17dc024410f821e104c45c49cf9dc207fc79449bb92b210744a84919a2f644fa087c0490ace173c48c889b1176230c20e810f0c2622ca48cc0490ace15948de86a91c8614cc2e8815b036a18cc2e78919079201ec18b853b0a721afc35e86b7081641cc08c843705be48e4528832b033d26e64dd841d138124f610b820b1d01246648c84a1141a27fc20e810f0c26273a48cd04d12b123be1118209042a3a1a44cc6d70352136c8549216903f127c4f847c989e645ca160c7510eba0b0412683228cab16d42fb44c582320b7a1e1c5671141056e8bd80670785043e81582171dc9012608788c502b61314354815b036a0e2419e810f0092159440f90df06aa1a2446188b3112622dc36981a70846137409485190f92195458d90e501ca120445e481f8b7a01223ebc81f0fae24b240fc0e701d2299a3ebc0eb127913168718b73009111fe23f8919122111fe07380e9139d0da6267895684e747d4605425d86d21f5a099cd671351043e0ad80490d5206d41c48b731132056c0878a6d026635945da8fba82671aa4721830b1f822762087c8990d52056c0da83891c860dd402485650ace14dc2a7847f03fa0c2403e82311b42043c12e81330b7a092c4dc868904e61d0c3f3893f0b1e12045df447f82b61aa472186b71aae2264354815b036a0e2472180490aca14ec29c85370a6a14cc35f86b10d7a0c2c2de8689103e) (ReplayFast.packedGroup 6 0x155c2ae8563201926fe2bd81f68e8b08148d844b384221d12101c203096526ee7c584671c5d25960218473227125164b28d7f128a357a4b2c965213239d24b2c21d04063bfa4aacd7f0436357a4a5c0151415251610e82051ad924d65478269147124ce4d4826b12c9174e2e990b10e3512ce02884ac84b309642594931806e11bc82d48678c1a219a363c55d03a117761f383f91f0106960d286c70bb924b600b801f01451d2e36a837c8197032c3a548f78daa17c23b2c765123917be36a85ee912f1b542f787f722d11d961a089e6834b1b1c0d481a5112d1d4e326812b09ae12ba351c75318150d9e1b3862105ce09e4351875b0eca236e605875f82f20c923a9c75f0ea5230627a868e8e271c4c3f340bd86a202f20a8c0e702a122de2f585e9206922561578e6890db3f5c31b8fda8d7f1afc35e86d1225e07ea433c0e1089120ae35b8b8b0bad209e165833a901342d40c382dc8f7b1afc35e86b705be067c7df86bf0d7a03643de47c7836e02b40614759845a08a416e42ed85da251457442ed928a0bb23a0cfbd052e3b9239fcec71f5e0a7c7fa412791b61cfc09388fa8e7f128c24d8ad68e4715e41dd47219fe617947f8471f9de238541508eb68e3b1c742f585e51b391c766cd85e91b3d1c6e056841689f313e452b8a75068a24d238cc02b212d1b46032840a869313e41a446cd886e122a363c1ad034e06ac44a44ff88fa13fa2f6c1871ae50d265488935069229d2140c1870501177646f81a3126505461a580ed23920542290ca830846107c54044f989f224b41a08a5289f30d2c19f893088171afc35886bd0d52102a266c5a107b909ee0448087033d096e35f86bd04b2096c13d41498d7e1af40a4879521050cae06e832b050d12ce2d18244886b02ac0a644138126067a205d10303f50fce0a980a28787125c41542f9830a476a160c5cb0b7d09d61cd8fe084e713e4920425d89ea49020a5c18704b9042608482de817b193426b812b017905262d182428263108451b405b80b6046a093c49711ed01e66c3807881db06941a5837880f329cc03c40bd82961c8c87a4079817a01e402486b704e6049c4628825104e231c46188b911b21d0456480ed030e1332093c273017a01e402486b7024e289c435886d08262364564840b058210d40c3848a824f09cc05e807900921ac43548275094628844fb89c110c6219c2e786d1060a06a446c8a01024e247456484fb0d1e0cf41ab837913ce1dbc3b487670eba04c450c8439185104c61e681310ca242840a484b2824f218c43388d9060a1b4409389d48293109c13b8bf6824f173c50081a90696039c1bc876f0e421e645648149024e04ac50c84ef215905260a5814907fe0fcc206427584e602f403c80490946288413a89f7060a28944ea834d05f2277c18a870103be2db217cc86310ce0be208ac2db05b204540fb427384e6230c0248827017a231441288d907862b2446386a91c8606d435b8317099b133407643c384e602f44628049104e209446c88c3118e1adc564849718c603b2139c2730d52390c05e8a2714460f0c24f8a11009221b443588d9036a1adc18b82c18582102a266c07d05010f0e13980bd144e0124436886b05f3236456483c3081509ce05e804909462884139886710c623643548e43036a2b2435b83170936284c160c43500fa122c140c197018909ce3548cdb094602f4510804900f217342e581b50d6e2464533840a84bb065c06141c1883a2732063c6b10d6e0a0406382de81db125c45f80eb886a122a05ec079017a2774354914f01d601e405e86a91c8607040da8389067a0b8435885c301da437c824827319b6230c45a88c71166232445b85070da61884327825d23ee230460288be81db03ac03c80bd0d5207040da8389067a170c35b827319b6230c45a8893118e22cc28386d30c4203b44648355116e097446084ef092e22fc2199207020f063c08340ed8c264112075c079017a1aa40e085df009203ac07690df101209cc66d88b5117a232446388b30c42185436384e10b5e40cc6a085ec81db01e405e81c10bbe01246a788bd1126231c45981010c2a03b47d840eb80f202f40e080ea84e701e405e8d58838348d46ac40eb9186252c46340cf8382033a05ecd870179031e0c7833a817b1aa48a78079017a1c7c03c8955017b03ac3548079036a02f429f85df0a8a177435b906d1446127c0638a10829f0ec424340eb836a1aa48368079017a14fc2ef85450bba1adc5df80c79716102a05ec079017a0be42518a730e3d02f653986a9036a0e2419e8e4305c203ac03c86b10b86148405e90df20920a2406389c51446278c51589eb13b21b4c0d5810b0c9e09e48fb82c1142e1f1c4088c05143a13348ff85e92029031e354904921be390c17080790b861b342518272817b148435481b507120cf407585df00f2012435b80bd1446248460e89e313b2039c063835513d626fc09484c909de2c6c50e871b0eba47f2063c92113b2039c51181ab067a0d84515840b00fa031c2818423240e1c740cb913c818f28ac910842319ee415c50e40bd8d5206d41c4833d1c860b8407580790946270448e89df13aa068c08580e7017a0d544f3812904f2302c3ac87210e32338c0a481251402026c03490ce817b03ac29086a91c860c5c251891d13aa039c0d181b50712)) (q (ReplayFast.packedGroup 6 0x16f42ef84250f421f9462782170c691cae2b38bd51986153c1588c4f0a1a141c2f582170e5610924bec97d0e511cae39581cc98a30ec46284c658b821222494c50b0a0e18dc252844d08ce11445c9892919752dee1d68cc3075a32fc3c183fd1992159c5ea854f0a16141c31b845f094a1edc3f18c4f0bd6085c2c743ad8f0633341d68b7b07ee3192659c7a5085131961fc8d2e96f7153c2b383f717de00e4577c50b0a0e118c31b8cb3073d2bb615a8a8e875b0fec6a08ccd0f0614ec29c85350a9e14146b48d7308ae349c2148025005a00dc3d3878109fa0fe41f18aed0ace2ecc6728aef163a33e41d68c6495db14ec29c85350a0a2bb457c8b7b17b22f7c02f8c65811a42e401180d118c935ce6a08d690a6a35cc2b38be914aa0f8c5ef4d73899214d41fc83e319fd32ce65984a49ad32cac2b383f916dd35066668783039615ac1fd8d410b7a177c2a780390a1a141c212879d0eee4a4a6a0c3e30072153c28685070d1235042f58217084a1e8c3ce87a10e621ddc3f28577073e18542c74d418a9e00e4693853718a635045af8b49096a0ac46998aa3164935062a780391a4e14d452a8c58999b33343c14d3388e6442a1d6c50d0a16013c02f83ad19c9349e22b8d32999b118c2a783fb07ee0f8c6668d271a670e7c86884289a4f14d45b48d2b19ea295468e4cff9a5e2dbc67c8a551a4110a6284850b0bfe10a2666c03917e6159c1fc8d3698db02ec4164c65a162104425d80bb033d2ee62ff85090a162ee2614cc6d2192304a5fcc08d00452ee6228842896eb022c0114b1f8bd2313a3c1cc29177214242858783199a00dc1fd83f707f20f8c5ba8d331a8233fc2ce8a551a4e033422c842b0dea1de41cf856314b62fe23c1c783163e30a45dc8c651a4e34f62858507023e114c2538d6919d31e943d84c6598ca14d42b28d4108020ff41f38b751a66295467f4c658f062c7c69e8c291772142c2838c6519d22dd40239145089a047c25387b50f3e35ca674c40107d20ffc6a08cff1a6616742388c15002645123c1cd3d077a33a427e87830f3e31946b9c50d0a0e10926b6c7b70f092cbe043808d0f1513f6286850b165d086e10d84fc9ad3142428580cd085531962f58c649abf035c0114c299abe30a467f4d5f9ad233341f383e51ad930a66c28b751ad2333402583950a16141c0468c291abe34cc1fe8d41189a2d0c1d883b5014603e490c8d729abf36145ba8d69199a012c6af4d859ad2333420083ff1adb35046a98d32985335a4666804b072a142c283808d1ada057c0a98d3307fa35042b28c4d177a16745a180f908ea30a426192190b6e1abc8e884871ae7221c0114d718f3e1f826b6cd69199a012c0514d6987f60fdc1f18b751a6633fc0218d5e9acb1094395c79f0e55357e0af915a8da71b4c28c440d814a10323b9c1ad0ee535761b8862b0d8535562e880f09653025c5944d45a47a147a321c6290c8534fe02485f899ef40e40fd4c7f98fe0ad414f8e3c99c718bc2464cdb8662480a63fce0d05423aba631d1b5051129362b08a4c815f006405781f920dd311627284d31281198e32c833a8cbb0cdc07186630cba110a60fc0a521ad307631386250a99300e314864097ef0ec48278bc3832e106a5dfc6e70bf12e2e1d883c696b31b947214b1b8d5e2cca585cea50bce3812345c6d90d151a8e7588e8c80e718a4246407180e60004038420f8dc61472100c6a30402086c1078e74939308b4873488fa486008c059805d04c91cf60ff82131e19134630b84d11fed10362e4840d0e7a094a235c46b1f0a3e942378e328d473dc44478e9c8493272412489da82e70d343658c1f242d05c60b981710d451d7e3b687690eaa1d743af82c4959b0464607907300ce2b32574c6a50d5e19023ccd03d1ef11cf63cc873c81ef1b8c83640f18dc217e2002c0f7000a03c2036c0530bca1544111806c926b050c20f8a83131904c61348130926724d44994aa388de24924c2c96904d62612548c561161525962ac8c448ab7158c2ad462d82be2592075c62d01d5237617988dc8cab18b432a48fd805a23f2547c02b17852a0e371914e8f93195c3e446798c6219e2033c58100cd295e1ab920881e7033407942019dfe0804753488f840a3bda418d01914ae0fe420083e71bc120be31d863d1f510f0e1e1888f10610f0e1e1882f0936221a1e1c4a307852a061fb83e51f0129d61028f00941322f45068499141126ee4dd846308ca38e245fc491093e22fa40fc54d10ae207c24c885c94cf38dc7d38f5f09263eaa52bca5707d20fec8014a579bce0f8c6f64a39927a28e24cec9ab133a126c4544a5380ba26fa524c18f098529066e882051b6d28de51b8f7a9317159c0ed41438286262a235c46b1c7211a4717446b88da11ac7c54a399d463e741028efc946f3a7c1028ef8942f099c5204a11836e433a3a5c57b03e917be2f7874a926b24d4133826d1491251636991130be1056e0ad8944926724cc4c0489d9156228c135889c934326844568497114d268625189a091df23bc3a54a0b8932267a4f5c495133923de3698d690a3112b62ab805309591fde4a7889b060a25720a1c14312a11d963b289f68bdf1fdc2f748ef8fee23da301c31f0c0512ce12684b282b723bc0ad8d5c93cf126455148479046211424c88468ab7156c2aa8eec93bb) (ReplayFast.packedGroup 6 0x10c4264914b08e21a7c33787b10f4a10a45af83bd0aee296c2c844318f06113421880ff077a182402083950c6e19bc3d887b30de218d43fe84fd08ea2d4c5cb8c2518e20724070860d0e2a1cac2198bbd07ca334238ac5d7082a106c0468603816a008a218c44d072a03fc3c186370cde1ec43d284290e2a11ec5af863500961c5c3018743076a0ec41d984310a9a196c85684bf01a6025401147438e5642e425f84c10d5e063c24547158f06113433787b10de213f43d987fd0c6e0e5407f84750e2a2d8c5928b53184a2cfc1f281c90c1a2d5c2ce854d076e0ecc3954715872a011c1e387150e2e10ec21c84330e560ed42eb8b2f00451cae286850b0a0e2a941078aa08e2f14342848bbd058a147435486e31a8a2ab238ac50d0a1210c41d8843310f910c62858507110e083c445427184361e0c38a843123c2113433787170f6a1e7c13883ff18b51c5e8f0844d0f0611c433787b10f6a1e943cf842904e2316238ac0ff0f0601048a283bd089a0ffc30484710d3f2a4431ac6f10f4a13f42148cd88c133374303c4fd1ada19ba218c21b073203fc3c1843122963134226847507fe14aa301c59b0b3a12fa295c52b1a2d16c667484288863086c3c183ff086211342bb866f0b2311343d887bb0f4a1cc4214859108e22ea45768bee8b232e945768be88aef113458a866f08e21ec46598b108863086c1cc83c7013603fc3c191450862142c28385770762284455e45778a1a141c54b8a830a7318dc54d443187d2004c2188b4308ce2e6a218c09b0a16141c1d88a1114250f2e2338ba887330f2c697821b0f06142c283863708be12943d886f109fa33941cc83bd16390e663c1850b0a0e0f2c697845f0c6e129410d87b10f4a10a469080ff0f761cc437884fd19ca0e6423a8bb30e0a047c5768bf5252a01c21ccd14523c20ef4012804b17ea2c741cc8bb28797086c07f87830a16141c8a58bb30c6e119c25287b10f761bc43d2873109fa10c4672914523c20ef40128bf5163a0e6610e82b50aed086e10d83fb04360e643c18b6f0796115c21487a70f661caa1e5c3cb07c633e21e5c3f7079634842a98d2f19fe12d42a28d33176600dc577452b88521e9c3d9866e87331e0c2a980ff07f60fdc1f183990a56154c5778039006e2f7c8d98b9a8a5716742dd852b0b7d0e662828b5715d62d8c2ce85bb0b7e1b6c33386890cfa2d2429c83990b221b0c03c8b3a8b2317f4303860916be2cfc22b829b085218743d688008a731b6c57585050a16141c2e686c30afa18bc29c841b01220f7c60a84eb09de2d7c22b8abc8a731434285850707b213ac55043998732443c2a68b35003e070c0e48c1516562cfc5af80390c0514ae8cd90b8843703fc664821b169e313c1f48cb50b3a16ec254c5bf0db6109603c85f884e3143428385eb0849086e07f8783043609c42dd85bf0db612a481b850d0a12141c85c87c9155112a62ef850d0a0e10943cd87a30efe1cc48a0920d18760eb465a915b007601140218b0717aa2bb45c943ad8a1a1424042859707a109c628685090b2216742cf8cb5187602141e8878d0f0213f41388cae858b1434284850b0a0e2b3c1d88aa884e31434283827107622802138c50b0a0e284a10dc0ff0a1a142410d85910b3a167c65a8c3b010a0f443c6879d0a1a141c21285df04ab46342de421ba2ee16ea0f3c55308ce00d415a866f0f621eec3d986f10e621ff427e821b03a230946578c8503fa081461441cd8a7a16ea07fc3ad0aca17dc07f41258dc2300a07fc0ff0f0618dc1d6897d0bc614342858507024a073456b8b8b15610736541850d0a162ad45c58adc83031b8c60141258f06153c29a83ad0ad203fc31a897d024a178c29d853907fa0f9c6298c5b216202340238a55030213b48ae41818a16141c56b83bd18c904962f18af9163e085c350869f02ee05fc0c086970a16141c31b858f0fba1f943f387e10e8e1ee439887430fd219bc25487f3039e073400082ab05620a7c30b81250b621c5438b852b0b2a1cec3a8876d058a0de40f3825504e12be62f1850d0a0e18dc59b8af9084a1e6c37884fd077a2f6259bc50d0a0e088c2128d710b1d2c7e28685071aca334a4bec6350aca15a42a78bf518c217ac10b86370e56163c3db87e28e5719bc22f845108ce34bc690862d176519be285850716cd18d62b286350bc617ac63046358c6a15942b4854f0cde10041fe8b2b0d8e2d8c15882b516920584592466f97ea2dbc3958c608c6b15942b4863517ea100459546358aca153c31a8b6f0bc60e84337804b00822c9457982b5043a25f45474a918a16141c3d88b668cdf2dbc2f1866f0d8f2a44579802b043a25f4363466f856a19bc5924a91877a2d4c3d0c57309fa18dc3788b368cdf0a7c08280d5167d18d62b2872b08023182218c44d08e210a469040ff875a03fc5b48565080234da07fc3ad0ad22fcc2b28d370a6a1e0c07f814507fa0f9c6958cf514aa057c0b18d1d175e32943378a9081ff0eb4023856917e6159469b85350f061434284850b0a0e317c2f484250f361e8c3d287310fe62ebc1fe83e71a5633d423b8a551a3a17fc21880c901fd0eb629a87830a1a141c1d68b7b0c6a332420083e7169e32d452a8cbb17721e9c3ce8b1f08491cae28685070bd6359456546358ace2f54661854f0a1a141c3958c970d12))))) (q (q (q (ReplayFast.packedGroup 6 0x47541a7893504da225a1d3cab70c222ad21cdc21b02821b74371908f03ce1e0c350850d02ee47541bc8a87157229141cd826b0bdd0e6e18288ec86f31a8428681770c2216bc5428a43127609ac1a78896858b13a490381870a3d086e07f814f8d521a9c5fb40ff828203dc07f87830a1a142c0a7821b0d521b8c37386dd154a2b7c56e85af036e106428f84b50e6e13a45608d208437453c0a0414f828203dc07f87830a1a142c0a7821b0c220de428e906d09d6062455382c50f150de63c1821b0c22053c0a080f701fe143428586dd154e1064162c379098d086e0a080f70a1a142c10d82c51525086e0a080f704360b1627485d2843705040a781e701fe142c8a786e70dba2afc56185af08321cdc69b414f94e605060f387830796161c1e582c501ee03fc3c1850b0a0e086c1cd839707620ed41d98887157a0e9c23c847d029e132427784f101ca2b6c4a1814107a60f542a683c10c1e307428d8ad88783141c285888701aa008c01e83c88283142c283888702ee05043c58a790d6e175c5b9876287370f2c1df421b87960b1407b80ff0a0a142c283839b07ae0f0410d8887157a10ec21c85d7082a106c1ea84bd096a06240cd91dd09010f5e1cd83cb058a03dc0f380ff0a16141c1d883b3110e2af421c854d07a610c21e5c2c501ee03fc2858507072a0f2c1eb843d07620ed44438abd087610e41d180230bae0f54058878a887b0e5428585070436221c55e843b08720e8c23885d70a5a106c1ea8602843710f4219888304350f5e16280ff03ce03dc1e5878307ae12fa28dc61314d112fe1ca850b0a0e0f1c58c8d1d1a7a0ec41da83b3175e221c55e83a708ee012c29584c307aa14921ebc50d0a16141c1de80b719c2347421487a70f021ecc1d58055094a15b4613863b22f608ac64843cb8f0603fc0f384be86f311348a2804b08be0f2c25a846708a22e92162c50d0a0e03fc0f380f70a162a8443f888106f2146c1eb82c5152e1e0c25fc45f08ce34ac8a58bae858b10cc1d182c5076e0e9c58c8d1d097e34f423b8bae87af146c1bc850d0a0e220443f850b154203dc0f380ff07ae2a5c21983a3058a0ee41db83a71632347469e8baf2296130c04a8525827a008a1ebc51b06f21434283888110fe142c55080f703ce03fc3c183c708a20ee41db8d1d087e10f425a854d07ae008c025845f0795146e1bc83c8898f118c22f8451197e12d465d448784da17ba1bcc0f703ce03fc1bc8cc308620fe41fd8d3724fe2da21bcc50d0a0e220443f850b15420ef40209145058b10cc32a921d09121abc317818f0b8215341eb84c68437175c20a841b07a6065c671854c829f064420884c681ef1434284850b0a0e149407b8acf15520b142448487032e1adc20d40f78a12142c07b814f15062b4a0a7c50b0a1215dc07b8ad50f06184455d850b0a122b548a7908f151248640db8c450a36147a07bc577211e14943c1869d0a1a14240bb86970b22122c24381870a3e03dc83684c90dce086c27b814f14fe24e44728aad155e2aac182834f0b5e467c1bc414f8b2214940a7421b8762086a2c8c6a7229d15de29287830bda459436e906d030e15dc2c8848b0c520ec428685090b6115de0f385090a162aec4a088f301d204045d745258a12142c2bb85250c12463456a46098aee182431ac4c90ba5182628585250a121e0c2bb914f0dc62b4c3088abb211e2a2428d85d3836e147a28dc50b0a1248644a0834f0dce2b442868a9f0d3a05dc28d85af234a09b48c3899a8a4b15dc3c1850d0a12174c1d88525152a1824557861714b918268c685768bdb1b7447f45258f0615dc2e981b70a1a0ec428492191272423c53f869d02ee147c292880b09922aac55785af069e4694135826d147e47544c445d38b2206dc28f8471077d164628685090b22061c0c4848d00e61adc20d85b1952a2ab425088e48b2303dc83686a70d521b742468bc304371434284821b1529161e2318cc28aef141c284888d0a1a2aa42858acf073603fc1628577158a20ac1cc45778a0e14242868aa9058a02dc523850b159e303c53880ff0f06113438d80ad08361adc2d085d3091a0f7c2f686d1002601f48a289a503c2118c609452d882a105c35891e48a5712fc26086b123d505060a09188886333d41f18cc284371434284821a874f196c32f854c873302b420d42718abe349a10dcaad0c222aba0f3c78304360fe42f1855301fe079c1f3827107fa0e643d08caf19a211c41d38041078d0e662a987a119b909c60f3878304360fe42958431073209c2218c45f0d3d079e3c1821b07f2079c295843107fa09c2295c50b0a0e32ec31b84510b621292218c1e7073303fc3c1839908ce11448a58ba487331e0c31b821b0bc6154c07f866f0f621edc3d987a50fc61ff421485870b1e14b40fe914b0c362e9415a90e717d109c668b84510a55079e10d85e307ce1e0c31b83f90aa603fc1fe840104e232d465f8b4f096a29542a289291a661edc5c987e303ce163c5ea81fd218d09c610d840107fa178c1f387830aa609c45b18b5708e212d48f0886716562cfc14f86c684e3086c1fe87830c6e178c2a980ff008e45141de84710aee2cdc62d421b8f06154c07f821b073209c4218914523c2477c626802500822cac5928af3056a087431b8467023e1bcc037800b0e1d10c63c180ff089a) (q (ReplayFast.packedGroup 6 0x544011808b1e8500962a885c31596073c6dc8de3004a15d483387dd0e8e001c1f3824d1bc2161c6e145c38bca154439487df0b1215d478d852b880236e228fc3bd05720ef429589dd021a017c1cb803b0b86008c28f918f19ae178228fccd70a96071c2f0851f0bde0fe4620884c8bdf1134227845d205e10ac81845e1838e17dc8038f1d201a3d1c2f4824d10e1170e046851f0b86401a28fc5e10a3e0f8c80f45e1a0520fb480b45c38a3e4032295cc390a5502ce05985b180f2099215cc2b91bfa16b615c85ad1be5147e1fc851e8b5b0ae41fc8de48a570ef47698ee107f23bb2086c3bd021a14ac49e852d07f215da2c3c1c7012e008a1f0c3bb0a7a0f822bbc5770416085c74445779dda07fc7994531a2521872295c1fd200912ee25d8317063610f40da882d0775147e1f39000897711ac1dd882d036a0c44208c62b05bd04361de810d082214b423184bb041607fc77744bb9d16085c79a441183fa2f72086c1fd17ba043218fc6371e41059e3708d870bf1023e2cf808e821b0ef4296893d00be0e5c1fd83f707c614ac292859d021a158c01c821703fe0e7c79881931b7a1dd452a803b011a42c43d28f2f095612ec3568f070392008c06c8c6c821b24f41de852d07c614942ce852b0822418c28a83f707f6017c1cb851f02ce00ec04690b1241a12ac2988e871d0a155452a8e83021a008c84581c91cee39cc5c28e7b063e214a086c0c90a7e380401b839f0eea1e940868e8a8a7f02ec8344531927a0ef429683e30a4a167428f90b10a561044831920d011a00ec1fb820b1d2a3ba412689bd09e2028a296c52d1cfa082c769452d842e07fc78e452b927a0fec1f1852524fe147c10b81ff1b791496292821703fe3c92292cedb041639fa28fc93d07f636a428dc20b1b61110605680a707b90ede1cb83b70226122c220854c8a0b133c73c820b1d8112a625485f6899f085c39e44c7980e028a229c6a70d6e17e2079c45301e5023e68f8243011e0992262cc07111d12fe10984bd8ac64a1225cd09d1eb512be3718642894f3e842318f82890f02ac132446b8c52122a230c59f16f10f5e32883d6800b44c4002443d8c62131221dcf61053a38e20bfc17f1dad10e625a886688630ec41cc417d82fa4472217d0fb0b15009e013806c875f169425c83de871f2ca486d83da801b12142b9838f0c6e11442ff842f001a002c1d787850de21e043ec87dd0a6216b430c442f8bfe15cc2ac84850c6e10b43d387a50fbe2ce2215c4b50891106614f82b1056a38ea20ac415053a0abc7d944159cb60a5c722441383d209921ebc1a7099e1b4c8e684ae87ab01f444f43d3843a1b3a1e5c24d18310f068ad80c2876b1134080846a876716bc4a243ab8902305423e4169835e05a21d3c03d1abd0e7600e8019051a0a1c528853f20e641941dd439b873623ec20f88e68737107447443838d9604ac26b86b486f30c6c16e436785423aaa192cb9901810c8e02e826285cf1d2c2fc4057868e015a120c241011e104a162c30b0c561922161c2c31bfe37a41fc8df685870b0c1fd840720590b0e807840120150ae615c83fb080e40a215cd00d0802401a15bc6b714a60b72114c5470a7616fa10dc9f30916067c06b923882ff072c63f8fb5053a397204ec03103a61c2404e417da0e6412a0bdcc0f00ce19e209ec39d101a0fec1fb8dfa80032f8458b807d02f604f46988d0900022fc4863853519460f9c679417b9a1217cc62e85eb0d7a1aac2fc800117e22f8458b803f033a262c1148c2304ca499c9068c43049a270a09ecd311a1210045b240018be6155c09e80011a1217ac62e417988462802000c17919821c9c2c487dd0fce1bc439881cf19a6000401a8b1717560ef46a88cdf24ee34620bcc1790a2214548628d0907c633ca0bcd27516c905c624290f2827b17cc10b8c5c825f108c369412d819a116c086c5ff085d03be2b2873681c704f4071405785ce09e4310864f0d8a184c3af821b02e21d3440388110ffe0ae415b863f0cee19d401a81bb08c21544264810d0ec232e48508325064605ec0bc817d025a04bc2ca8c0b06ce1d5c3ad85e10ade05fc10e8205058a03bc385870d0f66136c25382c30e4a1bbc302848500ad0b16251849b05860b143c287810dea0de429842c390ca1bac16142c5858a1ebc37e837988561812162c739001e08ec02b85c907550b0e41b908710f505fe01a925c821b184c32786c504f20b9c10d88110cea16ac33b84c90c42201c31f85510e9a0ae415b80350ebe05c43ff82bd0c661d5416188dd181608142ba817f021a0d9c2e185e107060de41cd88df058a23ea1cdc1df03961bac4db437986f21bac451438388c2137c07787130b110de64d48981058b1ba42fa417185ce09e40b8421b8ea21d7446d41e791b217e20bbc1b52325054601d8bf8828306d41c140ff85ee054207bc141229e05042e980f7028203fc35382c504361b7437386e3211e079c350850d02ee13b41bc8a7d153a2a6c54c89370b5e0ecc1a78987112e47541358a3c86f3050410d86dd0dce1b8c3c1850d074e0de42d78ab90c2a298a1bcc50d0f06050437186dd043603dc37383a709da423c0f38379150e2ae41d9839b131d0ece35081770606121a1bcc50d0f06050437186dd043603dc37383a709da423c0f386a102ee18441bc8a851276) (ReplayFast.packedGroup 6 0x178402f8397057211340808103026a06bc06b80d1105a05f402442b984260ef461c855b0012044403e8ca70b8602ac1b9918f021a085c86485f30a5640ec14b82c30a3e0ae2295cc39194e0ef42e1855b231e085c03e8009021a43247dc829f2055147e0ae853f2125084e1de85c31872329c03e8009042639b4086821708ca4324492829d20763ee21eac15f17fd0ede66d83810d85084e2ad8ca70b8639b4232918e809304442f0805f000e47cc13286b70e46175402483b6822330e40888ca7077a170c01c80090426001c00e8015021a17842ad805f072e463c0e7844d089e119422e872f1cda1dec1d3813d0bd617ba088c009042604342fb811100fa0f544d4908f15060c621eac5f70012084c086807d1156282c0048213021a17dc03e8111000e044c1ea89af0b5a07921eac633062d0eee089851301be147c836411180fa00241098007021a17dc088422f887a038483941119156044411780e120e6267c7f48499150626a2117c2df087a18ac7f442138456019a004c07d04260ec4004817d209641fc070806714a2178402f839700f6008c11f822180f2459a004c2130c8e0f5408680070cf2044c2fb88051ff626bc00484a3094214aa109c64707aa178461c85f700be0e5c109810d000e08bc00a801d0442462c2be83bb23e60532110c5f7100a3fec7f44213a23a084c832807d00cd084e88e807d00ce436c04b83bd1872161c10982211d863af41fc8ebe8443085c7e78fd707f23f7a109cc39077a35d411082131da60fe47704587a096017c32385e1187217dc1de83971fd2329c7fd85870b86008c82885e91cda035416d8591047517be81783f9204117a61548465097917860e28021000d11ae089846a8b5b18a4366455b93ba156c866413d8b8604f42f285ad204a18b4810413da04640a4813913902be04f22e1c5c30bd63eda2e1d0070bd24032162c6e50589161e01e8c39194e3fec73682130552048444f43d5a11e0db41cb807b00fa06d472186a70d521aac37283d5038a019c82580ab2292459c60387ef00fd0f5603e8c390bee04340038551194e3fec11d81130916035c73682a902420f522a8c07d02660022295c9a9132a453c21b851f8d4e122a21cc3b120d620c21e5c9091216128c448431f81be01fc06142c3a07a1c8212fc99f12c609ac4bf423b93422672059c0e71cd902463148631062d00962d38336801301f44554007804a00241fc851f001217ac04880250aaa043402f839701663a242ba85890fba1f943a3877b07f636cc03f8e97049a001c1f183f7073e3b74775844f02a202347738547182902ce28f8009004a1554086803901660e7c2318f370aea2c8c83340b38efa1cc43df40098122147c0128555021a0024771803924d6155409e839f00761134232845d1cce41ec81340098aaa04341de85e501663a042ba85890fba1cd43a380091d2601fc51640b38bca155401c81cf0e5e1ca43bd87df073e162423185751e590246048802507f202ca0f2ca831fcd078e2be8629077502ce28f80b303c618dc79641e38166147c04885e5072e017c0e1803f004600942aa810d0aea16243ee87350e8e002431b8f53077a01fc2f040b3804a147c04885e5021a15542c780b308c61f743a38735077a3cb40048f5300fe0b0a059c7e50ef61f743a38091072e017c0e1803f0046147c0128555021a101c1cf83ed016636ec6f58007012e09346e240b3872e017c0e1803f004605440458f231e9609340034091872e017c0e1803f0046147c0128555021a024479585751bbe162c3ee87e50e8e1dec09e808b1ea2093400380b2827b15546fa803301670e7c231902c81230e5c02f81c3004a02441fd8dbf02a20f8c79340918a3e17ac1cb805f038600fc01180250bee04341de83fb0122054404585eb0aaa15d42c487e50ef61f743a383e307ee3d3480e824d000e0e7c2278465203618b473040918aaa15d42c487e50ef61f743a38831027a025c0488dc704be09344b38007045a0e7c6ed844d089e078c6fc84391ba9009628f83bd00be0e5c0128f1f201215d40598f49038e01fc6f3823b03ca3b5211dd067235e2b2a059c51f077a009478f85752012043412680b31daa277483387dd0fce1d1c3988007039d02ce1de80251e3e093428f90090bd617dc0868397038600fc059807d12cd079601f85e1004501fe0e3805f072e00ec5ba4025804a0ef40f281c700fe3b441e583e71d9d0796086851f0bca009418f85510aea16243ee87350e8e00241de807f1d210026126859503ca002411d43cb877a3b4402f839702a232a203fc51f021a17942a88025063e15d42c487dd0e6a0ef402f8397038600fc011807f0796054404587ab0a560f9c2e185868a573ffc3fc8f44879717942a885750b121f7439a852b1bc60f2c2f08f448a5701fc29585e1812e20c2295c5e50aa215d42c487dd0e6a14ac2008dc30b87093411d452b8b2a10046e1431f877a017c1cb8f1b1cfa070c1f38f1902a214aa012c51f0bca154408683bd004a073c39487df0b1e16242ba831e804b0e5c02f83bd021a147c012803b0bca15442fb85c31e3615d4434858900461f7404587351e8a093482e45c3872e017c1de810d0a3e00942f285f70b8621a40a883e71e31170e2f285f7077a15d483387dd0e8e001c1f3824d10d2161e01d805f072e))) (q (q (ReplayFast.packedGroup 6 0xe522c3c3510ab607240e181c5038e40fc14f8e8f049a39ea2c1c55b038a071c7168e25049a38721cec2d910a90e567bf8f17049a3d021a8c55b039207140e38f3b1eb20934782434381ee327a19ac34310a9042630f810885b3156c0e48021038a071c00b82d9066a20e443781e1073a0e544198587109e0d4407380fd1c390e762ad833505b220e40f081c9038a214c2c1884f04f23c1219ac8510392071421e882510ba0cd424d886a866b07240e2839c85b306d40e481c705b248d41c486a5066a2144437884f10d6015c42942d98392071418482d905ae1a9c0c383868b230da42a581c90a76151c0e28543087a207a1cec30b0739161e2a5853b0a8e150c42b4345909e214c1a288328b07213c437834710a50cfe19f884e8afb198c1ad43438686214a1a0c8330682214a2bcc64f09a60f348be455b99ae21322a8c53b0a8e16ea29fc62b062109fe13f833a8a570cdc19985a71701147e4bd8710856f174415b451b8aea155c102858a8a0b189c2c144cf899e2a047c983e31f09133e7c88f9b07d63e0a25dc29f149911e6358868e88bb0fec22b8dee889f1abc347438f883a0e3a21cc55519e215cc84244258dbe390a20cce031c460a7c713439586a60e5220ac2fb060e2762209c0ab08250f5e372838887831b9489343b38c9a1b2c33b417d8c5605f21d3d05f0c350e7631582d8872f191c4ec4395826e0cca0e7c563039d08060bd8200871f132c2584369872a0e5c1df42db86a60b6a193c41908290c7e16881f8836306c46c542dba082449a15cc4230765081e82591f283ff07fc158841483ff07fc70b829b1c0d07fe14c82b31d71078e341867d0d8505fe18b8e4282fb1b8c324417b899e081c2824133826607fc28d41339b7a085c6d4410d89b613644cc405f98fe05fa004c849107a09ac4204007800e00243708424801300240a6817d000e017c86f807b036a2ccc35b81e3015a0f043c54009800e05f4004805f23e6078c59940078012043415c817b000e423c2a84007801204340bd82b913060ae40bd8009021a26bc45581331362001c2d589790aa218d43c94133801204340bd82b900f604cc16d82138426053216dc8ab135e21241cb81b50dbe390c06183172472126c117899e8573001c15c85b30b6a12a215cd177001204344ac8009021a226c25191770012446c08683a9135622b44d9896903561b2426d82b9131a0ec411d42b9814a17243cb4133801202e42d8810d0266053412fd177034104ce03c817b0012043484791a3026505ee004821302f600240868d59211e038a0bdc00904260024086898505720c6c2ef8009021a22740bd849b04bd0ae62ef8009021a22744c28007077a201418c84a117ba21b42f58fcf1d820a362b1918e842701e42434133826622aa0bec5bd000d01fe52c854d0b3e1a52004c39700be0714606858121a601ec03e904b00ce02ac0f2800900fe06d472191490d52456c8b39065063e05f20f2c135035e067c061809f20a101fe03e8067015607940db80790186459c4a5807e83cb079408081e500fa412c033807b038a001c1de805f072e0a3403c91670426025c87b915b074e341432c8c3d066e1a2423c428d800e01e494b807d00ce002403d807922ce412c0e283970d4e084c04b90f720a2341416d42138012017c03d807d00ce01e40f2904b0b02434c410922720fd0796004800700fa019c055904b00f6017c2c090d3181a07141de839703ca084c23e807922ce0c7c0c392970d4e0b6c0708023047e025c1ce4213822201e48b38213051a1b0c3188821012e0eaa146c67d0901084e341848083cb002403e904b00f6017c0f28ac90c561b6432441e5a096019c0e2839700f2459c0f2907f20e618340708023047e0a320f2d1670b02434c0e28397223a20848f8809722b634140119051187a084a004c00700fa019c055805f0b02434c6068d390012007403c91671a3e04ec0cf81b503c9084e1b1865c83cb019c82582d10636355409ecb330b7904462cc859f22cd034e599831a801301f4033807b00be160486981c5072e008c03c9167180e025c410914900fa412c8398067072e017c03d81c500460b442c08d390156434c6069167047208fc18f81b7035e41cc21383b105c2034c0048d550635038e823895881a7034c136889b12b225444a68901093e10841a089530ee6481c1b440d3922a27dc4f789e51172127c210812913e2481c1eb89f48013256c46289e9123e27e451083410252127c88f8a0f0ed2481c3ae83271435001e1de805f072e1784088807b0012001c011858121a601e48b38c07012e04f2024d06502f9002600e80d300fa044400481e50b02432469c804901c605f41c79064809307942c0805f21a6012408880ab06e617dc06f81b7118a288424c849f142a10dc50741e580920444055807d001217dc02f810d23e6099435b8723022608bc2458317086e0792069c111015601f41b980091872017c10980d701aa034406982b904ca15e425d42b980fa0dcc1de8581172a05f4168906521b631b48a4831b0c8215ac352860f221d084e08880ab00fa01ec1b980090bc2017c1cb800701fa160469c8135035e434c0cf413d88722082024c07b077a30e42ad8ca70b8600e410980490fa2074c226845d08c6113c397877b116e04f2024c213022202ac03e807b06e6) (ReplayFast.packedGroup 6 0x1c149448b210ce700f4913462f8a1e144c47a4295852a19cc64042e385c62fec1568b7c85c70aa41558bba85bb0b8435c86ab0c8a0b8435c819903be0b74171410588ee0412171c2e10d56063417143cf8086057c9134225844a00a403783cf0c5d047664a811d177519d63338618823b0474590467385562f2a14ac29505222fea32fc65f195a0a5c640466f8a7a45ea002c0370009197e14f82b118d5188628885130c3e2f9c3108ba68cbb17fc3008beb1a362f2a32dcccf07da3402329c5f3041608145e3451f8a1e144c28f89968ca3077c339821115f5193e93a8b608c8700d43a2463f98f61214639463597463272317c0510005189663e82a11a85188669482b517d5187e3088bbb16fa0a7c5c4461191e2320414e8bfa8c07151429b85ba87cb0f942888515175a180c1ec43e58c220f9428785130d7216f45998ec88c3b143c28a811f073518562b285ba8c231af435585f88c1f014402980028c1b0ad44ec46098aa6155c5fd4605997a346c63743e587ca0ff41f88cee87cb33ec1f28d108c0714f428885151a7643141ed801921a6180c2048b5516ee2d842ac800d0be5180e93a8b708bdf136c1b244eb89d614722f4c91913fe07da2f0c4db0ee5125e2f088eb092e238a2f0c4992341175e2b491b28a63158c01c84570a61175660186a5180917267ad8fa1053e3a8a2e1c5af11dd170626b81548b6738e4714829f1c0916c650488bf11861254509412f89b604ba2d6c0970b5209122d1cbbd07be1694348426f9d9a0a8475640b5816a008a095cb1b0f89041e219920709de041a090c12b069e42bc0aa87c10242445a0aac12b215e05541374599a17214d48a390c50cbe308486184f102d211d4600458f8aca16742df919b0b750fce04483f2851f089c14781da8b1b13a42918187240d0ae626d82b88a9b17ac03887050fce149e2c785270b190da60148c2a80ff0da403f41e586d207920a8c36902a1079e1b481e68a970da4447454386d2430209ac369026913161b48c1c89770da42eb449386d248e2208c369214510161b48a5887870da468243a786d243521c1c3690ca50bfe1b4905085af0da435d42bb86d2170203ac36900e9008e1b48022838f0da42a6415986d201ec26280c280ab005c22681c301e23aac233845f1615005e0e180f10042005c02a82bb013a381407e816102ba04dc7528dab080a3a8408181c3038a056c00b85470a8603c401080fd02ba056417f83bd073228e40e3921905ad071e0e281c9087a03c400b802101fa057490c814b02520f0a04ec1c301e207240108017038e0e0c20882051eba3ea407e829f0ac205140ae809d1ba10e0e0e381c501e2072401080171dfe3bd470c8f030aae0a7c07e814502ba36dc04ec08101390aee0e181c50ab607240f08e751dea3c0c14f884e80ab0aec0e181c502b6156c0e4838303c2124c01a8205074e3d747d48a350ac21d243c3877b00aa0e7c7c783bd1f0d124e0e481c31d4e3a6c2498eaa874f00d41028f5d1f52180440a8a350ac2126c1d343838392070c0e28e751dfe3bd478180350c6e0e0a15dc0e50392070c15d893f040a0d9e1b38e9a838f07140e38f39040a3bca1e1c54b0a76151c2a183c2882338141028e348707180425d42bb8392070c0e282bb1d160a7478442bb8392070c0e282b51b69092e15d8e00822b156c12581c9038a150c0e3811485af21d4439842110ed045616b8115031e1abc19d4137826e08a42fb4129839207142084009825200220ffc33d03fd096e1a783828293096c0a4427f827609fa0e7c039039d161e01887f08b071894599457b985a156a256c08b19b503de07b8b9e88bb03dc62b43cd81ee32da1cec0f7161d0e5607b8d0a86d703dc683435181ee306a1a2c0f718ed0d0607b8c8c867f03dc61f433581ee2f8a190c0f716b50b6607b8d0e84f303dc676427381ee340a12ec0f71a25094e07b8cd481ff06a407f41498b460522127c21d095906b62bd86be834f0bac380413781e20cf42ad835904e6466c42a886310b21724052810903c2164442840f1835a04dc8cd813701e2151c00f83dd0f92069c2ad81c5038e216443083cd1e7e3c441268f76835b21a412981a705b22154127886322c61dbc3e781ad0a76151c2dd812f09962184078813709e61a4a129c0f1026e156c13590df10a90946056878a849f04dc8b280f0834f03c409b90df0392071c09b911510a60cfc42a41838c522cca078c0f1106504a62ad826704d221e2078c12901e207240e38137222a156c2a580210a76007c2a38017125a214c42a83410f8e21641ee818304ba490442d9145099213ac4308449079a12c47f2845d1fd9060e0e481c7026e4454429855b0a76151c2dd88690306107c43084d50961060e36e91ac8253438c0784109a2c642fc12940f1866a07240e38137222a156c0e280f110a620cc4318129034e060c1a88ef906420944127827910a2042486e885484f309e442741838392071c09b911506890426283855b06d607240e286d722c61dbc3b4818302121f52078c55b026e218c03c90dd10aa09ac434854b0a76151c2a18825094603c441d4335826e43740e481c7026e44540e1885506823cec7478021002e213c14e80fd0b050b6686e813785b207240e3839d10de0e5419a834f066604dc4194395909e161c2ad81c5038e)) (q (ReplayFast.packedGroup 6 0xbc15f8b2703322c0c3128b41004e3122017c085005e01ac040804f019a2fec57d823d16fa00a408f85f30e4e1824108863721f90206035802f010a0204066c08500d6065401585f3164e1c9c304821d0c1e047c03787050fce0474940861c81032fec5ed8afb047a2df4869856d0be618241088637085e0202035c00f033201ac5e5909101f901ae042802f001e0f9400085e708ee11340358b21161205842b08039226501ae042802f0d56143c28986b90be6190410e8003232a08ea017c02f001e06640358c7b0c424244327406b810a0334035818d02e1065659082b515ed05c61f280010d56143c28986b90be619040b888f516422c2415a847715ed047608e8ba0831b0ea45da406b819a003c1f280010de21dd403585e7031a1134493406b8f121c140668085032a2eec590811f0052014c0354195856a2c9a0c6c00f03320f9400085e708ee31bc848927516a10336017800f07ca00045fd865d17d61214228819517ae06343c286f5085a03345be84770bcd06360428afb005e06345f54195810a2bec0178beb17f623f43ba86f1031b05c42f9416193a617cc31b851a81fb49d45964085831a0214593802f001e06641f2800102c200f42f380fd244e113423b80c919022f2c63d8c6f0bfe1584442418d805e003c0cc83e50002144c2888515031a058401e85e701fa489c1068477003a31bc31f83e118ea0f8c63c418d964e021603e86ab0d721904042850f0a2608ea08ecd15056a2f92042c611001e0414360819d03fa194c22a805d072102063288afb0c1e0da2007c00f01022fec65682af033232045dd83e5000249d41e78b76810302140cc8c6b001e2f4415a8b8f01aa0f94000927501022d2a042c00f03320f9400082b105662f2c5be80d524ea2cb4040c15f212500be1f28001084e2fb4310400f8332003c0178d1b190100be007819919020214007811d009a222401781470be60afc6948c471642333c8888393019a06fc040860f22a60e320a3cfe30209047600781050a2a047411690e722c22f745bb85351a8642e432d411d8d6606540428339001e01342f98727020a0afc6948b77188e2c8466791110726011452d838d051e350c3ba8c310e8e19c410892050bfa0af41444085823a003c2f98889010a08e40828afd16ee051c7f18b20828f051c01780831a5203341c981050c1e06341138c31037a1c1a0c6d0e707de333a08eccad001f2224159818d1696021461b81bf001d021602281050d7a067482a90eb0a6a089c1328b80801f144428982bf023a2f9c44482b3031a2d2c65080cd0bfe0e4c2f985530e4e06ec37e81eb160a00a4307800f010a2ec464e41eb8a22144c08282bf023a2f9c44482b31942116c2ff83930be608b48739161193214cc21c9125193506362888513020a0afc08e8be711120acc65080cd0bfe0e4c2f985530e4e00bc0c68c37037e02040dd86fb0dee183c582822d21ce2f7464c8407195506ee28885150b2a165c31a8caa831b2224159818d009a32620c6c889056634941f78c9c823b066463582b31711041608e8c95020a320c15882b30449041608e8511033231a428a85f3020a06ec0f58bcd03ba2d140c68c350432324c5d18c8b009a0fbc6434219823a32542a987270a22144c0cc8c6917ce323c2ff83930ce21f742038c8721ce07f4675858a831b1aac0c68329216a0d720f5c1bb023a325428883e50002143c15a9287171906ee08e8c950be6154c39385110a2606646348be7191e17fc1c983e5000214543338689192607ac643845704322f340dd9275168a33ac862861919162b943fd4219823a07ac64383e500021a24649810503ba0a520f5c11d020a32540f582b5009a2f320f5c3e50002452c5c64105823a32540cc8c6907ca000410c868903d62f342b582b5074a2e3406a8161020907ae1f280010d12324c29a8569190e144428a83d903d50a562038b44843314d41f280010432159c2b4829502c60474288851507b21d3a14ac51107ca000428785028433047464a83e50002143c2888bcd056a2e340b08501043211dc2b541eb87da322a0ccc19905360a6414b81ea844b22245e641eb97760afc5fd4199833207ac08e82a1192907ae0cc80e504ee187c7f181990be60a8413b8b2103d607f41138c3118ce08940ee8b77052a0134667429589660fbc57e42258a9e159c2b48625199e1794399824d07da2bf20f5c2a104ee439c8759175199e2ddc2038624833309dc0cc81eb164d083600891ee83d707ac14f83e500020584106821987ca000428785112395083663386ab0d7219042f986bd0a1e144c6a185f50bca049a0f5c6ab0d72190415f85f30d7a143c2898bc717ca17e42f581268333197c4448bd0823b08342f982bf11120ab416e845503d6066435c804d199e33c43be8705023a44643ac9004823b0b8408e8225164108361718295041a00f4170856305f60bd417e86b90d56191491383e500021aac0c68161070e2382106c56304322bec106823d07ca00041718bed17d60bf417d82e10d56144c35c864523a5086615582191641158e17183e50002158c5fd82a717a2058416e823d17da2fac14a82e10d56144c35c8645090a18ec3398afb024623e22b1c2e3052a0f9400082dd05c21aac35c82ab0546331465681610c8a18bc2268477199e158c01c839f0efa) (ReplayFast.packedGroup 6 0x7f48bd91090bee02bc686807b0222024c11f8167076e14dc0a584530bee347c00e831b23d9078603d807706e245ec05581bb23460d8a0d3c1fd0af6209400b849f10c504e60fe8167234604e20bfc16703fa04e618d8160821f0d8c11e835c815f059c05781fd02fd02be0b380af117227ec251810e822f045c28a40af815e07f41ba84ff06321b6c0fe91c705ce0582057d177015e13fc17481fd1d922b24628813905da099c0f989c48273446c82586550156335c2fb83bf1ac201fa057c4ff015e16e40d340afa2ee07f427f80af223607f41ba831905d23b2462881e104ce04e44e241f3894622c20f0d11b0bba3bdc4ef81e1138105860fe85f722ea0802057c1af0a6207cc2fb8d61035e4424055911b015e3fe40b08d1e89ff0dd427f42e986020ba445a41a79186288c4ef81a703be078488d89c08a87150c2df87728bbb3dac90584a30b7d13fe0fe86e109fe17e21a7c34f122116fe20e88ba8a87136c46442eda14a1da439d82ed0946150c45842ed938a278c0f082ec8b73273c51245b5869a0d2c49145439176150c45a413f86e204fa2bec57d06c50bb64e28c1f140905564fd8a2b1242287417681548b4f077c0fa848f832604721e1c43d00ce123a19bd1771d9108fe19b823f0785165e26584dd120d165604f80a10b290e3e26d838e8b2b0dc417f80230102037416f4593802e210a29fc53f0c810ea64d188af093226b202cc0590751150e0f08c1e89b3137426c890280d701ac6b1417f8dd205fa1c7c4e512110c0e4b6897112ee25841c7897485eb105418182f505fa2382181c30313b1044e089854286070c1c18188cc899f1a242674109948236aa052c0a50211152e1dc8022848b06d448c4165a1860592049c093048e091409d85d10a95163e74f8ef91ef63dfc7168575056a190a2b4c171070d158e5718ab314f612c4525455f8db616d40f3454f84f60fec1f18dcc8a37158437f43d98176146a15fc3d9057e0aac734432986520a242a28b788a8710dc244453180ee206228fc15d0921146e05c80cd00e90fce02183f28a2b027c2a142438b4e090a08dc1990145006600c811a817b039c05e4331a24207ea121c33104850b0637491a31a7e0b02289c309046d0f161e282308a2304740ca445b8d02116a130cbfd03120982287cc09078d140e2e986ec84c31e5429e819480c30dcc130869500c207e2280d04b078d004600c8010837b0dfc0de44ff8622332a278c047079112ce36c818c8923252c8494485800e0efa0fcc11d03f110461688084802300442084285850a0cec33081c688b71a1c042445593b2233c2518a648877023c130411b803a046a197c32f0126347a0cdc67f0d0a02120c5c18b0336031204ac09516850c7e2bf831e81fb03f42dc43c598120f121d2c567074910e602683c8885f296c060442d83f204d417f80808823006c2a543e5808e17446038d9301450f86088861487b30afc70843cf8c562cca1dbc5bb238e16fa1d4c11b01010e9e7e382b51c8d01c608f807085230a447fa40fd898a03f21d2c1110b750e4e0da80c287230b24604438d855a3b321c3c11d03f50d9e06a802285330a641b343279aae275a17dc2a9055a3aaa171c2a91d450b760c5819b01850afe15482ad1dc90a6615a843a852f158401a8bce852b1edc2524291856a394a067c593019d0a3e1478f63055e38aa147c2a305223d620b8c171243509ee6e58f8307d23e02137d0b70bba3e5c1f18f88848313c416b423d835e058211cc32704de382a03fc56500fd089603280610101086e2a9905282f3107c0bc42198abe44d2106c48b0226040a0f5c03d01e906f61b682d1059e06f4049808083cb0ad455141e387ba0f6c2d284c2827f18c408c8acd045e008c249813f010100060008c62837f00040f141bd80020eda0ddc00103c9067e0008240833b000410d4199800209ea0cac00119ed06360008d5c82e300045e441618002484a0a3c0010821037e00080de80b3000402c411d8002440a082c001103503f600083a681eb00042fd40cd800241a2042c0010d850206000819e80d70b845e9821f12a9013e046858f168500be017804f132612644c8404f893e27aa017c8a5114e124445440278aa6186c5e2858a801f03d4916400d8aa60032001c5ff0a61000600086ab0a1e144c35c88d10c822762000c001028e00ba000c105005e000435586b90be6190422a8003044e2b1c87583170592009a000c105005e00040078fe31601003e2888513033200046248be7005e0afc5938c6708ce047c027847d117900060178001009a00bc15f820900a22c9c0cc86ab0a1e144c35c806b0be6190447a836908fa1c14213877d071a1812000c04f00d6013c0178105001e3f8c01782bf03320f94000850f0a2614445818be709fd013e026802e801f077c0ce86bd04ca00bc026800f07ca00040b18105005e0afc0cc86ab0a261ae4288804f15ea2ddc5a0822d17ce17cc320847d0c6e082c4cb404f820a00bc02780811a4a3f8c58683ef16110206082802f057e066435585130d7214446198aff17ce08b423e85f30c82082c28f404f820a00bc15f8b27033209344de847d084e346c302804f080e08b48ba862480d700bc15f81990a2614440358c8117ce4442035c02f057e2c9c0cc845b08de1812027c5130a222c0c5f38b12804f)))) (q (q (ReplayFast.packedGroup 6 0xa6e1b68079069d09ee056839283f301e40fbd1670299073e6c3841a834b0bec70282ab1c7105fe14d82b11d6505d62ab8b22821f29b420e8a6081870b8c7184011866e3a9a003c00702ea423c055801101260532008c32d01260954003c14b000e069487383bd00e605fc0fb817f000e0b7400880c281fb12cc18840118db2024c03c814d0022121c574818c818703f40bf814b000e06941de80730e36439c049814d0156030c08781af04c2494c0aa82c3039e288417688c481fb05fc0a58007034a0ef403990e701fa07de8a482c5248e0d84929417f82fe0cb20c6c18d03f105fe0a58007034a0ef403990e7012603f48a481b5058a1b941c492470b7a1a24929810914720fa41ff8f9281fb06942b2814b000e024c0bf8d4f01f905fe09481f681fb06941de800701260b742b2817f0a0a03f42cd85bd096607de188864682ff0714192817f0b6d069624281f6800f001c13d81a521ce06841b0c93d0a4a0fa40994007800e06921a7c19b21b9001e0a580071d92303c407427b890a0696802834f03ee0ef438d814b012609ec607848d062e1a9c0d28e4310090d3e0fb8093065a0d262b283250b7504fe09f81c90879097e372862b04bd0d1e71882b51f410bc617888ca866f38d415a8fa881cb03942d9427582963b240ea848d04ea1adc20f842308622802196c337068e0cb46e9434788020f9c6e643379b9e3e441fa8f9e865b0fa47cb43258a7a04448bd42f58b1e494c27c8765084628e2176c41d13cd09ee11d812714720bb413d841f0b0a2aca176cdd107d23e52174c5770a5a101c0994207840e02da098c93302861484098841d142d0b9e21a8174857f3dcc7b58f71057e3d8a160c39b0a420c040a142bf8bc60d2215bce3108da3e82157c8c5142a1254507429994ea3aa2144c4930725044e764811315910a0e7b28e2b08b23db2004ccd7001109ee210849684ef20bc7b886371ee909d651c81a0839b14cc0e64263a492017492380ab04c5099e71a8ea7053a3d72130c9d513a21264459425f8616202203fccd700fd095e04983a4848b088c2a6423f84ae0982063c60b018d08f62ce8440813b1b742754055813a0152115c4b508e214d41ef801d0a6e1122114c1df091d04c61368130840b15d432141a5834a3daa0fbc54f04f63e441f78dce83cf0abc1588e4c82cf0bd43fb416182ce05820f0c2bf1c9102f60d180bc839f3de476382171fe1071e0e38dd322b2373a0e3c1c71f06101c7cf41c788020fec7c4416782ce0fdc1fe8fd0834b3da41f48dc882cf3f647e584031fa905867ee8fcd07f23f5206ec0dd010103fe07f897682433d941fd8dc8823b28e429283e30a59016e04080db00b503ae604823081c30aec245409381c2024c2fb807d085e08da049c1670126097a070c0e103be064c07586e9036a047411582270a26450417c8d0d0a2104760da86e901c2450408e40eb81c245dc0e2812102c208ac2fb81c70502157c19b80eb159104760ef81931232343408e412181c20b840b0822b01820a0422981c7062a073c0f081a50242079a0f0c5cf08620cda0e7c09f014207820e3c0e11a1a08ac14082f90182077c0c986e11aaa0c342b4416181c20c6c3708d550bf2173452985e9018104e64ed834f139504de37c824881cb039414c40e1827203840b086db0bee17e46c381f681c304e40b08093113604e409b80e112922404073895f01820a0422982df038e0c6c4ae91bd2346184c84880791c71071e09b830b038d038609b813902c2024c4af8949012606bc8bf89511072446c06082810bee343422980c50142483493f82df092609dc13f80e1129a2bc41a389570af2479c8504137827204dc0b0c325046105562da85d913f9048619b8ac9240e122c2138155094627dc512891d14321394090413982c217dc0e7813900fa07de049889b12ba0c6c8de868924822b9a09cc16100fa04e20f9c371018606ec08d41e7917222cc46488c3069a150a09cc5f704522e0c0e780930bbe2f744ae895f12920c6c30986e905823c0c7d48eab03ce15d42ab85650b1204e47c541cf8bee024c185830d1072071c2c1855e838f024c37085f900f225244a785f70b56257c049889b242e1dac3ed86cb069a06a490a867b12ae254c8bb91e324a505fe2628b3282c301f409b4139a35e073a09bc167062d031e1968288815f08940fb409383fa04e48bb81fd0126401406385d114a6173c03c86b7017202ec01d80af06e201dc09b80f5015e0dc40b08a39034e046c1658299127e38141028e188127471404940c78126059c05781fd00f6052c0638393014e0782063c6db0bf20c6c15b40938126031c0bf85d1018217340fe824521d6056a0bfc0930ba2031c06082810b9a059c05781fd0bd21adc0fe8378818f01dc04985d103fa294c03c86b10d521adc057817f237a390c0da81c70172271c09b8361018e1ef40c78826826f04dc2ca41c782fe024c3548e431fc602bc03d80770ba207f452985cf00f217342e586b702960e4c16f80a70392008c14181c70bee28e45a185650a9d05fe04985d103fa294c0bf41e18b220cdc5648c0f077209d483941c1813e028401141a783822752049c1fd012604e62fb80c12286056c1e383c907ca019a049c5f71ac22efc8d181a71a1a17dc05781fd00f604e48bd91090222024c0f0823f08c2) (q (ReplayFast.packedGroup 6 0x5e004836d000e02e405d807700760c5c0e281bb059e005a004c093003e084c924801f000e02e405d80770126003c01d814d00f2059c0ac83e100123fec4628a271b1e126c1dd8a148013024c004823d0631007e00380b900ee003c1de803b0636015404990e70402007c4028f711ed63d9c77b80b301123dca059c5e319ce3fa43ee8483143d02268ef804f0b7a105c2f68142803f303c8738201003e024c05980cf0112022c04f823b0126453c35286dd06c60ce40b382be819f088405140b3a3be16f42f6823a80ab071418d801f000e02e405d80770126003c01d90e700aa20149238263220e3dc474e820700e6022c29e856d0aae008c1f082472172037c06c8f73063a3da47b68f5701de033a02ac00f077a303c764800f00aa001c0e28077007602e418d801f0376028c04580bb03e60b540c78093229e1b74352833b06c604cc15f405581260d2200bc3710235003e00380b300ee003c00b83171c861aa40a090eb071600ec0d0817b248e098c8838c07065214f412382db098d005e18b800721d60db405c80bb002e03440f5801113b2052c02a40d181260b9418b8007028243ac212836d017202ec01d809f06a605742de81f7040220e40a380d900aa030c13385e320760a4c71b405593b225ac179889e802f0c5c72186a9000e43ac212836d017202ec7b2805503d6005c068814701be036414180ef039d034601d84c7248d015621281410126058c2de8160801f12140b3800701660c5c7b580b9017601dc01d90eb1d3a01540a880f11eca00e46258145026a070404080c901a2037c06c8e2b05060a3c0074055800e00ec02a83630146023408e826e80ab001c0b380b3062e3dac7b2816307ee3dba00bc1c901ca20fc414883500aa03a400b40b3890a02cc0038371007601dc05c81151c86109435389ed04f606ec4a58274822b001c05c90eb06e200ec0d381c501e20454100822106b5069e00381671ed602e41b8803b037605460a8915b1ed105461f18f64823b001c01d915b099d02ce14480930166156c41c826910d102ce144800706e20c6c05c8077007606ec0a890dd04f6252c1b88007017202ec03b803b037607ac049807921d6056408e80b304fd05461b8800706360a2405c80bb00ee00ec0dd81eb012601e487581a704fe0a64059894b023b02ec1b8803b004605440cc82cf023902ce48089490166256a14cc03b01720dc40dd80bb0146024c1b8819905a60d3c2de428986e2001c03b80bb01720a24066c0cd03d6057407881c08513001c8758289039203944274289800e0c6c05c807706e200ec0dd828921ba09ec4a58275000d0a2603b8007007602e41b881bb129601dc003809302a209bc26785bc828f001c04981510b7a09ba039c0b901760dcc0a3807284ff356446240dd883a280a06cc0d901b909ee04985bc84eb05441374261838a08f616781f2844319e40dd884b1046126c42241f7838a10b40dd853d048e098a0e7c201097a3a720e3c0cd020506f66c38486834f01e411081bd090d06963518e9882970c1c178413193aa3eec4594129981e3b22093c9b91189042653688d5093229aa04bc44d002e211a03dcc150a8a10aa039c263226d0106226847d0c8e495c06f80230386072400b80e5107d007e0b38c4a8023069474e8e2b056a3dd2006c31104c2494c0aa8a371c5a3a7c164829d1eb1001e049800700f601040068011003a007c04b828903f10046084807b211e001c8a490e704f6052c00683bd0022024c1ee853d22f624f4929807304e90426049800700f6003408483bd07ba01e41cc400d824e00447cf807b077a3e747c68dcf0082001c2048f9b1f4200347cc847104564512093c07b000e04860498164816f2574765889a80f712140e380b70726029c13d807a816f121405b816705c2191a05bc0111ed6071c18d83110c56024c09e4011800e024c008812121ce02dc1c59149072609ec220866f025102de04981a705ce024c008812121ce0ef40d38127016e0e6449986b70d52294c211864902f6359c45541278126001c008812121ce0ef40d382dd20d6050c290813102f609b4055916706461adc3548c0f0c92049a0d3c12121ce004404981cf0266069c5ac827b028610541cd41a7877a069c16041cf9b923a741ff84011ede3dcc6a98e2b0c8e09dc3068f74834f0e64665816682cb167430a413387162a0c0b34121890a004400381c70b3a11041c981210c8e059a094c201028504262d085a903ed03be74e8e2b053a3d5a03dcb43000d0046003809305c601ec1b6908f061603bc87383bd008230f40a59149036a0e4c0399247105a029c220823d02860f6c2a385b1034e0b5c23b8011026610042bb401182120044200829881df0b8c03d830b211e0db40038093187a052c8a481b50726491c41680a70882050c5a18535038e4584174407b85c6001c04983110c5601dc03d82fb21ce0ef40778129015a073a094ca83000e024c8358129044204c2094ca83034e024c1cd8311181e052c094862b06e2059405381bb16660d8c0aa903d05da2882077cb3301dd0596003906b0622303c0a58129150618ac3198093004613341ee91670a7a1694599917b04fe0b7c1ae80d502ca0bd217dc31105c6024c24281c70c5604f2171c00706360c5c847807700f645240da8393088214f48bd813f1d91) (ReplayFast.packedGroup 6 0x3146c9828105f2078c118809306120b240048029004a0ccc124401980be364c0f1801900ff04541e3401980be364c0f1807f00320c241e2401983c6024c02f85bd00fe15ac0b180a1046207140d780c509260a046c9831506ba410c16881ef0032140c0a4407f80be058c05081e3046207140d780c505f208946c98281012616f403f8309070201b41a9838703e61994120914480ff0cf441681df0126410c2e9819f02f6029202fc1e3021204a4186923500be0f244a5921b05020be411880f10126011c051811b0926022c0db90f9050e00240d0807f1812102c1cc813080ff011c0f684c70d1a180c03f412980be04240f181288263003c0bc4129812608c417c90dd20860c54880800906be00a202fc10900be48d41ad86590db20c340f18231045204a419485831b0e0a2c8b3926e8253017c084923506b613c466380a30116198a02fc10903c6017c17c82310d0a19fc114806d06b60c54821866303d24832036c2f9036a42f4094405f83c608c417c81090126017c18482c903d20b441ad857d0cb2022c12c85ad010a094436e80a3033e011c137405f85f2078c1188109062a06d485e806d025203ac2bf81590502046c023805f0261056617c81b7027642ec0d6845a8213078c08481f903d606d41848389217a429c11882f90d4a49c40ac833883d707e408481e304620b240f5904283f304240f18363046201b616481b5217a01b2084c1e30212078c0fc8139012608c4014831503d72a0c5748d870792024c610804704a2028c263808b03d507e60f18363021342f407583c680530af400481fd02120c9c7ac8d771c5a3dfc0148e9e8293090c0a4808483ef024c06e8b8b1d91031e238914480db0e04063405f881e039402f802d00d907ce299856b1f8606520f5c1df1a6a49c409b8009014b0c9c05241e7973a27e2052c9cb136a275c4ea80a5139901b6207893f06ee0f4c036871e834f069c48a41e381822e446c141d9812618e20e7c32701ba00ea0cfc32701ba2daa012c795004a067a0e4c2c30f3105e601d8178837b024c0fc41bb808a046a0d3cd6b123d068609c8009034102962e380a4834b14cc8a241a1a22a0d7a0bfd0131b3a3b8c127902882f33b1c7f88d91049e3faa0aacfa71b3e0824799413982aa04e2087c045014503864e5894904da275a007c00f021d03760bc80dd1441007600e843701c105ee113904301c905ae0f184c082cf001c1e441619a9608446db406f928e25344a884b112ad00861c7890d09ba26b2005c703001601ba00cc021003105660c8823e82a307241b3414b811a168a068c18f032e034209ac13502d503e63539126804703ec07c80228007000c751406b80d6115202cc059029605441c68e0a82a30a9c1528e1680b301640f38ec5056638220a5c2a905460aac72d41479cc60fa46d34141856e3e6a063c0c706561442065c4270b8100a601480ca827f1b741c188c0827b01f4003413b8dba1472001cfa11f06000c7cc41339ef23e841588ea282530db41848195046103ae18480ea823b281c836411584620c346044113859249c2084c1e9046104164508ea31f3a08746bd40b59d4a3e8c10e8d7c816302c405a40ef8d5211e2074c6a7089d0106020873e81b3004c46b40d181320aea067c2ff05bd006e00d8a32819b138c270890c818741cc47a404182fe1d0201dc03b00823b941598e10816f08cc02e40b391260bac48940898d121202035c9d9093a1284469405d80ba0224323805d0bee0f24873806b0716257485d814d04ed025e11480ae8113024c12a40778ef218dc14a405d8c8e017456481a100d6439c0eb90eb03b2351c00985350ace0eac3a740738976094202ec0b7082a231c17e88b280b702ac3ca4059874e3aea02ac419034a0a7415a8f3c80933ee414e8ee080830ac444a403b85223b1a00bca8514762a342588a76801f108c20f8a5e801b36941f48e50801307fc11c4007800e005c004800d01761b941c4836d001e097c54180b90076331c32086290092016200bc00f0012003412f86e506da001c05d803b0082300c00b4041800e02ec004800d0dca0e2401d8cc700ee0db4020800f04be02e40b1847b1806016a006c00f001a007e0498212801b00245418077000e024c0078633001a0ef400f8ccb12de0e64873820102863e7477e8f6b00823a8c71880c30409007e0038077003e0c441b88040803f00340048007017202ec03b800f00762a0c188801f00aa14ec04b914480ab0c443158093027a007c15e90e703e60b2c59980e514ce192c084404981be11ac2d84041817202ec066401982760a12006c00d0c8e0022006c007017202ec03b800f00120c441b8862b001a07ac2ca815d01e100360048007017202ec03b800f00760034188862b01260064188862b014604f4046826e803f10f409f822f0392392c01140198b2a26ec2c9400da1d60c443158a83037a2ccc09f801906c6003200cc09f0081005e05180190235003e00480070176003c37290b307120414256826280230124033400f8012191c003803b00ba02e405d8261062100260078009211e004400b90e70402068200bc317001e0ef46078009211e3b22008c00f0012423c00380b901760ef400880790252491c08981588023003c8738009211e001c03b8017003e491c039801104ee276200fc3bd0251))) (q (q (ReplayFast.packedGroup 6 0x8ac23891450026005403d40dd8aba1ebc39881d28117024c06e404b81aa012c08140358116422a005c035052e1c3c005872e81df157407487f281d704b43d787310fe503a639687d90e5e00d415a85ff01e60472069c093243d034602e83d8812f024c04b40c981d608da059c0f1026901ce04986030b7a477c03985ed01b9027e0018310812f04f43fa8b4680e715940b2807280d31594189400980d239c4004809f1cb901a609e80971c9a01a46ad4097812638e405980971c2e39bc10b8d8912b502ce5db807c813343740de40978ace002472e809314b6369c1f785bb0b3a398a048d1df00ca16f2004c009027a356a034c2e10121002671c8e691cde02646d38069001239c42f2822301262edc08b8e4d0006256a004c06901262edc2b291df0166397c73481171c9a019400485b72286044470b8067012d02ce1e98a5b1c2d026604d80990166048473840b3880239a204fc3f91cd102660a38e68812f00ac7348e21042215d40858e38812339bc091863d0c8e231a044c15f0d250176044837106da001c92a831900b9022692a924f027a064c0ef8234807b02ac04f401f8996134c4d6401d80060c6a000c065027a02fc00e8017000204ac078813d01261fd40e6813f1d91007600b800101de03a40788065027a024c21881070fea2e8c5a380610746034400e8493091a02642a54001800204f40328c2f01ce2f04026808880030294032813d0fea042492b8093027a180c342914f00ca005c2dd8d4f0a8e167400c915522ea1a1433f80c906fe0d540b780970002056c00f8303007a0392032c017027a024c059868501a615941d181651a9e331c30191550a3e0194064847b06da0d640cd80031296024422540d3802e02cc28f8480816704f4032818b0006437400b80e901a5019652d80b28033024c00c40178252191c09281df032619f4341822909ea04f400b8079014e3b240df82570c620cc40fd8c0908e201942444017802e04f427a81290c8e07da00bc1290c8e1a24341838509f613bc27a84c90126180c078813d0126029c13b856704ae2d1c2dd812f0b3a29bc039801722be158a094c12503be064c33e8683045213ec09e80030252361c259818d03ea486c0b780c8825f0dbc87c8185031e06ec05f41298d12437418d4125824a2db405281258d0604f409281b5019104963418689027a0e24064411d8bfe24ba08dc46f0431045e091863d048904563238b868227085438c410b82ea419a073c003046d023e0268061827a0f22002c11f08ca001202ac22d0005010603c91a2803f43741aa80791136010421d808f003e251c1b690dd084a437c36f894922ea19fc01e807f01ce000402a824d049501060038079014a01040de859f16f20302020c1df0326437414d81b50dbe19fc16880410b4e0cbc03040b1816245b2061c0c306290426617800281af03c408b8fd281930324001853f063501f603e800281930dc492a8314816704f4053401b8a6e14cc00d8a2e814f08dc02e40a3814e042a03fc89300fe028c08a89208147028c91a891500fa046c06b81a710be02cc48a81131246032448e81390bc1035e0519235122a01f408d891f0226248c064891d03560ae42f785c701ae217c48740a38236247c064891d0226248c36481ab1202028c48a81090ede1f3c09740a3822a248408989230192028c48e411b822a248408d81251235046e0648499123904560648d948227032448e84a3093224840c1891a80ff032403f410984da0c041be40d7922602cc1778915246a2402064c0c912362a0c24d89208193032454189208193423c48a80d7123e03245df40d78192042c48b80d70211042e1d8814f2386106a084c305035204248c689228213171420f85c281af03245df908f123e24540d3826d23aa2402064c89314e636546c38920814f0ec4354811c80ff01fc48e40a5800e0172051c6c909b61b9403f8093036a48d448f8893120216bc0d585190f961f343aa87eb16b242cc1c482e112260cf408590ab0d321a6c16385f1041623da03fc4230126247a036d18300fd00f600380c10a3e06d404f80f100da145c01e81b5014e02a4055849302a2035c1c486e501460c5a036c06d149d028e1e1823a813f001c062406d80da179c0038477079101fe00380c080db06d403f803d00da41cc18590e3047501fe1eb8316807b010c01e80c080db11cc608406b827a45fa02fc4e90866163429186af1661000604282cd00010106112831e805347cc2ed8410804b011c26340239a460552001c3c90012000c01185d71b2601fa011c3c9018200240258b3c8007030401280f10012010c049802914b612441f985bd035e027c0af866702760a046c9823121ba03140b8882d2086124c01180d723be03740208327000500a601280f10012010c24883f3035e027c0af82811b2603140b8882d0926054401180d70a5605ac01485d71b0500a63498093005204dc184806d034a0f12014c6930392275c5078a1b09a228a2012c51f001100662dd859d00e5002600480c0801f3cac6ce82031dc5002602f800922ca02840d781e303fa024c11882f90502364c06290df038a20b424980c9001e05a427d807f0126073c118817b00d5003e86f9165028a058c1ab8113033e03940078fa1028238c428d8ea28013017c0f182311b26143c00c805f035e) (ReplayFast.packedGroup 6 0x1d413489c10946271203ad08f0049010603a80250082256a03ac0750082009203ac02500be3c52012c0070182001c049814d00f2364c012816680df001c1e3405f80be0c2c035c1fd000e1404011405f80be07f4003821e80cf1804150893080bf07f4873800700460b1489d405b835e46e407881c102da03ec0594051812e459a005c553043a002a026c21100a1011e26d89a4808b033c188402f804600ba002c0050fd900ee1e7831a807301b401d90df008a06f402d805f017202ac01c8093025a000c033804d008d019e0ae8088808b016c02f80b90156011401c8d7b025a01ac349815d00cd01ae02f805b007202e46bd803b237602ac02284c909e613ec8f08ea31f3a039c10e806e80cf3e847cf8559009a3e6c7518347102626d44e683f10819016e02f80b90791011e0f083268077017c05581910142024c01c8045008e124c86f809700b6492c835853514ae0d5c06a816920aa13ec6d1826f00760c9a02fc1af027a0312023d1650a8e03c485c81630f922184431862310b101160d7806a807306bc0359165011500d6049807901c2104c193403380be1a9c35280d0805b15541cf400584ba001423380f701060c84002806704ba11443168272800b019c041832100660b6412e8005079a011c016827308521ea43d2878f0ff600e423b80f712ca0d0c01a8163067e0eb46108278807310a43d387810f5e1cc4023850923c20cd4075839509fa03dc129815f077a15041ce8549068900b60338083064200141e680470a1a14242858507002611c4063853b005a2a5c5628abd087e02c2016c005079a019c0418321072a11c412e850d0a1600b454981810a7100b62389079014604ac22384b701b606dc085400580ce097401982d901060c840028335005a09cc1f68279096a29542a28d3303ca03da016c0390a1210a407580dd01ee0a7c158834521220d0a002c06701060c8401982d904ba01141ce802d000a09c41394005873a0014284850707da040c13c84b514aa431407985a1012602b48b38a4715c21174853826b151500162ac814502be058c07b834305660012022c0830642019c12e803305b201dc07b804504e6070c1f68279011a02e405d800701be01d2022c04508521e941f687fb04f22594046908b068501de0418321008a019c0af80a9017603d2033c03305b20dac03384030799019e1b5807700660b6412e866d01060c8403391e101dd019e1d0839500ce0ef4303825280cf0e741ca866d0a12142c28383c70c6e027425283350f6a1edc3d981c30f861f8c3fe84e7021233f440e814506a217f40fe810300f6019a077c395066a181c04e8253077a0e7204ec6370a16141c10e84a50f6e1ecc3f187fd1039020e01982d9010610241b5408384ba00cc16c8083080e0f32041c08304e6004c1fa82788107142c2838407079a10241b5845108521e9c3d9808308ee03dc07783351a7a12941ce863b13920d02041c407079a10241b5845108521ebc39891e1066a1fcc2c380f70bce0d0a03bc45f04b900ce12e809d01060f341908033072a118c03b4083813a0c842b2825d023609e4041812f026218dc1ca41318a1a14242858507094a1ec43d9877f0ffa0eb41e8833f0a5214bc33a8b4c825f11342338c4d01ed046e2ce856502ca12a422e40778a16141c03b8c16813b024c2de80650236024c5de825d0b7a04b428383cd013a118c506411b812616f4096827902360f32096c06523bd046e12e811b08d2115c237836b04e618b407b411b812e0cfc1d6877f0eea1e4437a825d085209cc1f5836b0c5a046c07b412b888a110a04fc4270ea5017602e809e825301740e340e780ba039a00ec05d0039015602e805481af017406b400380ba000a014c05d005102be02e80ae824b01740ce412180ba0662085c05d1059037e02e80de81eb017407a408580ba0212040c05d010103469038433149101f603389bf073101ee202916680e7034400340698c52481a02cc6d900ba18a403e8644804707f4003815b00b201a403981fd22ea101c011407380b2056c0fe8073044608248738f1c80e701640ad81fd00e6082c8738d6e80e7056c0fe90e71b2d01a6034805902b607f4039820b21d63522039c06902b607f48758d4c80d301640ad81fd21d643ba02cc15b03fa01a402c90eb1ba10166034805903fa056c8738efb22ea101c7d3406980b207f40ad821100d243ac6db406980b207f40ad90e71df6084420391751e0101660fe815b1afe439c6bc8059008a058403484071b0101a60ad81fd22e901660fe81d702b5006e113801b03b5013e60490732239003609e805d001a396472980c105020be41f383f91ca2393c61088170b31003600680f11ca6013c72883e300e6393a027c00d1c5a16740278e4f00f60fdc7238e5714aa3954004845700b212fc52d8e0a80b3296c02c400d80ba38b403c8da51ca600341fd83ff1c9e395c0b2806908a606fa03dc05d027a000c03d8e2c8153017405c80a90006351a054c10b0156070c022849301aa02a405c80ad0312064402e804d03ba14cc0ca907f03e104767ce8f6b1f422e1c71841179f3a15cc7c64111817210e2085c0b921d6017402a823480170ad4005405180a20da431b90fb0213084410d4103808a48aa079d1812189026608f8d76801b0034729407b812e024c04c85bc8027)) (q (ReplayFast.packedGroup 6 0x16f400b8603027a1fd41e385bb1a9e00641e4859d00a201048a291e1017e005405b91550892013a010c27b00424374036827b0d1204ec01080930c06009c09e800322ea0094032812d129612441da8d9901ca2994495897309ba02d2010c27b004204f4001803a804304f402e40098042002450a88c51506012a010ca21024e00264628009005e00b40024009a11e002490c89f9001245945148a0f1b5a00248b28a290d9606a4017837b0ed61f6c01084a1144e1b8c0d98a1b04fa0eca010c00922ca1384514400980fe068c01b8a29001227e40f3803313c20bac0108a210072283c2508a83144d00e60108a2100720132010c4df004100e60178cb10ede1d9c12d84d716fe0fd48b84033806e28a403f802f001227e4658876f0ece04640198a27007201a40214039806e00240f38363008d00ce01b8a2900fe00244fc84a3060a12845108a0f006641cc0658a1a801300dc514807f007e275c02280390616289c30980bd14363fbc0044039808a015401c8a2680ab275c01f8037145201fc25080bd141e01360198a1a80730c3c01c4045871600fa021d073013e286a01fca210946289c31486e50c920c3c185803980d6256a01bd18d03060752017c079004a00bc510804313ae00fc18488c513f2013450a8631007200dc02286dd010a19641ad85ed008d01164eb8025008600fc18489f9007200dc03f804d142a23140228a2714520d8c05e804723c6286a01cc04d142a0094021803f061227e446289d7008a289c01c8a29242e0d34309876b0fb6128450791e31436134c1d9404d918a0114025c49b144d01160178a21004a010c186817c808700bc510918d008a010c01786eb1441010e51489e1005e28840128043009627e40dc90e3144e0d4c4eb805713d1012e514802f1442010c2768a1b0c9a13dc50788c50992275c30b817280872314514807f0086011601f802f14422a0c18a4043805e288401281b9144e275c25080bd141e13a450d403f805e288401f8025036e04f406080c5010e043c11b403f805e28840218a27229a00fa021c02f144223142509219141d00fe25782ae805f23144eb803f13f20bdc017403f807e01fc01281b11ea900fe4628517004a075424c8a150c5200b45998a290d92137c644803f0fa619243b886e513ae27e417b80ec807f0b84187802113f100be010802f09ba01fa017c03909b628a2010c1270042145c1b2802d827a0f1c1d8808a8043275c462851703aa01e40128059086228a40458898803f008401c8021005a01dc00f802f135a22bc25183a90baa2572017c02d09b62562016c4c917fe0086021803f00421324016890d09a600bc483402d808600fc27284d5005a269a021c03f019a240c2728998805b00fc01084c9005a00be448820f005d00b601f80210992139445784ab005a126c107895c807f00fc4ac86dd22a100be255802f0936257201fc4c90a2e13742cb84d90cae00fc34583ca807f224432b8499120a10cc08384c316ba1adc2188094805f24140198906805b269c01989a2800f001c0ae815f02ae14c402d4007807e001c0ae83c0800f012c01f804323ae05740788157000e189c016812100de1604022402d832e04a2003c03f02ba057c0a981570086001c31480f1005a0492003c15702a6012c1ea8007015e00ba003c03f1b0e055c0a9804b000e013403183c6809b020469c8264809703640ae80f100e6000a01fc04318220f5406183d511ea057402180f9041900de1a5807e805b061c016403180360762016c19701ad009e049805e801311fc004401b804a461400d802500f2104c18a813d0182364c03c802522ce040c11b401b804a04f4001864680270154875400b804a00167d0800b004e3e7431b8007000a38c40098ea3056a27642b0846703fa0c3414b872d01d21f647cc925b0971002e6bd80051c62004c7518f9d023e119c0054013800a38c400990e7003635ec01382271f3a013477e4027800a38c47b5863b055a0e5a00dc005139201ea009c0051c62119c7c18037079200fc7ce8637005a019c3bb8f5b0fbe020c00d8efd0046086a002c0050bae0182002cf9d000a18dc7d04005811a012c6a98f9b0b5602240098ea31f3a155c62a8fa10062477c23a8f99000a17fc0488a8f004e35ec1de8116812300c40488f5b01aa42340994031811a012c7d08d531f3616ac04480131d463e742ab8c55000a3a8c6e78031011234b47ce40058e5a1ca43ec87df103a149c2c5866b0cd20012048c08d0112004c7518f9d1f42155c14f80908097023404480131d463e742ab8fa10c6e012c7ad85c90123496c40187fd0e621f7c5478a311af60ef47c6404b9f3a3e8431b8f9f011a02240098ea30aae012c23a84771f323e6c2ff8cfd0ffa1f7c5188f8d01220ef46bd40919f3a3e8431b80131f3e023402584771f3611d47cc85ff19fa200c3988cd31d45012e025808d8112004c751828d1f0502260fe80070209004e2538fa108be11447cd8f990026354c316832c800b15bc2b88004810704547b5407b8c8e047200bc017027a0f248f080a6806713a401940478fae0404006401f803e011c4d34077821a26b4270899280eb03f418d405f807216f2020c093012100f611b8024801304040044025804a00f402f86e500ea300c929403d804a06d401e80411ab201d407180411ab2) (ReplayFast.packedGroup 4 0x1e00040d780048003002409e80030012001c18d800b027a001c012806d00021244009801102720032008c00900021b64346807504a22cbc32b83af0295002e0048007062201b4008835b06c6196436c921b002600a403e8022800b001409e800a800f001c009c00f01160012008c01f000a024c4ad8423000a024c0078143015a04f4853806d12b6026c4c088a912121b5407f400fa11e2a0c00a800880170a0417c810b0115002609e80a5011e08da003c0ad027a429a002c00500020024010801d027a004c0604005800e157403681cb003a0004004813d0126003c008800b000a006c38e80170226014c80883911812032401680348023072c09e800504620092003c001000e01b40078e67056a40b2007c0270039001e036801d000200647338007027a072c0bf90290aae003c0308c21005611d400180108057007400381008033000409e8d9d00560064814855703a21cbc3818070803b00c40178123003900c6002813d004a00c40608177022204f401e8004805f002400280011ff5007609e8001003a00260498008805b01247324027800e1242006cf7d001a02640694021994e001200ec71d000900668b79028802f17940174015827a0072000c0930b7a000404985510042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26656 : (runProg 6 (evenMask 217) (s26656,get4 s26656 0) p26656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h72 h76 h86 h88 h90 h100 h102 h104 h108 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26656 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,(R Z7745 u116 116),(R u1 Z3 1)⟩,⟨Z972,(R (R Z5393 u22 22) u86 86),Z972,Z972⟩,⟨(R u38 Z1940 38),(R Z6238 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2921 49),Z7037,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4636,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1274,Z5728,Z1274,Z1274⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6448 u122 122),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3213,(R Z7181 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5057 u22 22) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1411,(R Z5976 u88 88),Z1411,Z1411⟩,⟨Z2397,(R Z6628 u122 122),Z2397,Z2397⟩,⟨Z3352,(R Z7318 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z739 15),Z5264,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1645,Z6108,Z1645,Z1645⟩,⟨(R u113 Z2636 113),(R Z6804 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3644,(R Z7523 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R (R Z7820 u104 104) u116 116),(R u65 Z31 65)⟩,⟨Z988,(R (R Z5412 u22 22) u86 86),Z988,Z988⟩,⟨Z2038,Z6272,Z2038,Z2038⟩,⟨(R u63 Z3025 63),(R Z7067 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4924 u76 76),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1298,Z5824,Z1298,Z1298⟩,⟨(R u44 Z2258 44),Z6512,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3244 63),(R Z7205 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5086 u22 22) u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1465,(R Z6028 u122 122),Z1465,Z1465⟩,⟨(R Z2503 u108 108),Z6667,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3456,(R Z7361 u122 122),Z3456,Z3456⟩⟩,⟨⟨Z758,Z5301,Z758,Z758⟩,⟨(R u100 Z1752 100),(R Z6144 u104 104),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2738 113),(R Z6883 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3694,(R (R (R Z7551 u88 88) u104 104) u122 122),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4210,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1070 u86 86),Z5485,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2125,Z6326,Z2125,Z2125⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7100 u104 104),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R Z4947 u22 22) u76 76) u86 86),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1362,Z5841,Z1362,Z1362⟩,⟨Z2343,Z6556,Z2343,Z2343⟩,⟨(R u127 Z3262 127),(R Z7235 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5178,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,Z6052,Z1503,Z1503⟩,⟨(R u113 Z2532 113),(R Z6711 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3547,(R Z7443 u122 122),Z3547,Z3547⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5323 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6174,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6931 u122 122),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3741,(R (R Z7631 u116 116) u122 122),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4294 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R Z5563 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2149 44),(R Z6395 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3165 127),Z7150,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5010 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,Z5863,Z1394,Z1394⟩,⟨(R u38 Z2365 38),(R Z6591 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3295 127),(R (R Z7275 u104 104) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z716,(R Z5208 u90 90),Z716,Z716⟩,⟨(R (R Z1551 u86 86) u90 90),Z6080,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2550 49),Z6751,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3593,(R (R Z7500 u88 88) u122 122),Z3593,Z3593⟩⟩,⟨⟨Z922,(R (R Z5349 u22 22) u86 86),Z922,Z922⟩,⟨Z1923,Z6204,Z1923,Z1923⟩,⟨Z2860,Z6993,Z2860,Z2860⟩,⟨Z3795,(R (R Z7686 u116 116) u122 122),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R Z7752 u104 104),(R u1 Z8 1)⟩,⟨Z976,(R (R Z5397 u22 22) u86 86),Z976,Z976⟩,⟨(R u38 Z1944 38),Z6246,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2953 113),Z7041,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4685,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1283 u90 90),Z5738,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2237 u108 108),Z6460,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3223,Z7186,Z3223,Z3223⟩⟩,⟨⟨Z512,Z5069,Z512,Z512⟩,⟨Z1425,Z5992,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6640 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3375,(R Z7331 u122 122),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),Z5287,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),Z6120,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2670 u36 36),(R Z6817 u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3651,(R Z7529 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4066 u76 76) u90 90),(R (R Z7830 u104 104) u116 116),(R u1 Z37 1)⟩,⟨Z999,(R (R Z5416 u22 22) u86 86),Z999,Z999⟩,⟨Z2104,(R Z6284 u116 116),Z2104,Z2104⟩,⟨(R u127 Z3050 127),(R Z7082 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4933 u76 76),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1302,Z5828,Z1302,Z1302⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6527,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3250 127),(R Z7213 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5104 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,Z6034,Z1478,Z1478⟩,⟨(R u49 Z2510 49),(R Z6672 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3489,(R (R Z7380 u104 104) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z764 15),Z5307,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1765,Z6155,Z1765,Z1765⟩,⟨(R u113 Z2745 113),Z6901,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3701,(R (R (R Z7565 u88 88) u116 116) u122 122),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4242,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,Z5503,Z1075,Z1075⟩,⟨Z2134,(R Z6352 u88 88),Z2134,Z2134⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7111 u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z406,(R (R (R Z4951 u22 22) u76 76) u86 86),Z406,Z406⟩,⟨Z1369,Z5847,Z1369,Z1369⟩,⟨Z2348,Z6563,Z2348,Z2348⟩,⟨(R u63 Z3267 63),(R Z7245 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z692,(R (R (R Z5194 u22 22) u86 86) u90 90),Z692,Z692⟩,⟨Z1510,Z6059,Z1510,Z1510⟩,⟨(R u113 Z2537 113),Z6715,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3560,Z7451,Z3560,Z3560⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z6182,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2826 63),(R Z6947 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3759,Z7644,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4302 u22 22) u86 86),Z141,Z141⟩,⟨Z1189,(R Z5573 u90 90),Z1189,Z1189⟩,⟨Z2153,Z6404,Z2153,Z2153⟩,⟨Z3183,(R (R Z7157 u104 104) u122 122),Z3183,Z3183⟩⟩,⟨⟨Z472,(R Z5033 u76 76),Z472,Z472⟩,⟨Z1399,Z5871,Z1399,Z1399⟩,⟨Z2375,(R Z6599 u122 122),Z2375,Z2375⟩,⟨(R u127 Z3299 127),(R Z7287 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z720,Z5220,Z720,Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6091 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2577 113),Z6762,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3614,(R Z7504 u88 88),Z3614,Z3614⟩⟩,⟨⟨Z948,(R (R Z5360 u22 22) u86 86),Z948,Z948⟩,⟨(R u38 Z1928 38),Z6211,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2875,(R Z7000 u122 122),Z2875,Z2875⟩,⟨Z3813,Z7695,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R (R Z7779 u104 104) u116 116),(R u65 Z19 65)⟩,⟨Z980,(R (R Z5401 u22 22) u86 86),Z980,Z980⟩,⟨Z2016,Z6254,Z2016,Z2016⟩,⟨Z2977,(R Z7046 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z233 65),(R Z4904 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1290,Z5751,Z1290,Z1290⟩,⟨(R u44 Z2243 44),(R Z6483 u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3227,Z7192,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6007,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6648 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,Z7345,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z748 79),Z5292,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6130,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R Z6832 u104 104),Z2700,Z2700⟩,⟨Z3666,(R (R Z7539 u88 88) u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4114 u76 76),(R Z7849 u116 116),(R u1 Z41 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5420 u90 90),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2109,(R Z6292 u122 122),Z2109,Z2109⟩,⟨(R u127 Z3063 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1306,Z5832,Z1306,Z1306⟩,⟨Z2319,Z6536,Z2319,Z2319⟩,⟨(R u127 Z3254 127),Z7218,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5135,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1482,Z6040,Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,(R Z7392 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z787 79),Z5311,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1796 100),(R Z6160 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2775 u22 22),(R Z6914 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3725,Z7586,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4262 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,(R Z5519 u90 90),Z1142,Z1142⟩,⟨(R u44 Z2139 44),(R Z6368 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3140 63),Z7120,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4973 u76 76) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,Z5854,Z1376,Z1376⟩,⟨Z2354,Z6571,Z2354,Z2354⟩,⟨(R u63 Z3271 63),(R Z7250 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z697,(R (R Z5200 u22 22) u86 86),Z697,Z697⟩,⟨Z1519,Z6064,Z1519,Z1519⟩,⟨(R u49 Z2542 49),Z6731,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3572,(R Z7472 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z888,(R (R (R Z5334 u22 22) u86 86) u90 90),Z888,Z888⟩,⟨Z1897,Z6192,Z1897,Z1897⟩,⟨(R u127 Z2841 127),(R (R Z6956 u88 88) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3763,Z7650,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4358,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1204 u22 22),Z5643,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2167,Z6415,Z2167,Z2167⟩,⟨Z3196,(R Z7172 u122 122),Z3196,Z3196⟩⟩,⟨⟨Z482,(R Z5040 u76 76),Z482,Z482⟩,⟨Z1403,Z5954,Z1403,Z1403⟩,⟨Z2381,Z6608,Z2381,Z2381⟩,⟨Z3318,(R Z7292 u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z726 15),(R Z5227 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6096,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),(R Z6776 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3619,(R (R Z7509 u88 88) u116 116),Z3619,Z3619⟩⟩,⟨⟨Z960,(R (R Z5366 u22 22) u86 86),Z960,Z960⟩,⟨(R u38 Z1932 38),Z6220,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2883,(R Z7018 u104 104),Z2883,Z2883⟩,⟨Z3829,(R (R Z7715 u104 104) u116 116),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R Z7801 u104 104),(R u65 Z24 65)⟩,⟨Z984,(R (R Z5408 u22 22) u86 86),Z984,Z984⟩,⟨(R Z2027 u104 104),Z6264,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2986,(R Z7054 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z244,(R Z4919 u76 76),Z244,Z244⟩,⟨Z1294,Z5820,Z1294,Z1294⟩,⟨(R u44 Z2249 44),Z6496,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3237 63),(R Z7201 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5081 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1445 u76 76),(R Z6019 u116 116),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2478,Z6660,Z2478,Z2478⟩,⟨Z3437,Z7354,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z753 79),Z5297,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6136,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6847 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3686,(R (R Z7546 u88 88) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4190 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z5460,Z1023,Z1023⟩,⟨Z2115,Z6310,Z2115,Z2115⟩,⟨Z3086,(R (R Z7094 u88 88) u122 122),Z3086,Z3086⟩⟩,⟨⟨(R u72 Z380 72),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1311,Z5837,Z1311,Z1311⟩,⟨Z2329,Z6546,Z2329,Z2329⟩,⟨(R u127 Z3258 127),(R Z7226 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5167,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1497,(R Z6046 u88 88),Z1497,Z1497⟩,⟨(R u113 Z2528 113),(R Z6704 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3525,(R (R Z7408 u88 88) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5316 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1800 100),(R Z6167 u122 122),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2801 u86 86),Z6922,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3730,(R (R Z7615 u104 104) u116 116),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4282 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R Z5540 u90 90),Z1168,Z1168⟩,⟨Z2145,(R Z6379 u88 88),Z2145,Z2145⟩,⟨(R u127 Z3154 127),Z7126,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4980 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z5858,Z1389,Z1389⟩,⟨(R u38 Z2359 38),Z6579,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3291 127),(R Z7264 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z709,(R (R Z5204 u22 22) u86 86),Z709,Z709⟩,⟨Z1542,Z6072,Z1542,Z1542⟩,⟨(R u49 Z2546 49),Z6746,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3578,(R Z7490 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R (R Z5338 u22 22) u86 86) u90 90),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R Z1918 u102 102),Z6199,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2850 127),Z6974,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3773,(R Z7671 u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4542,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1236,Z5694,Z1236,Z1236⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6424 u104 104),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3201,Z7176,Z3201,Z3201⟩⟩,⟨⟨Z492,(R Z5045 u76 76),Z492,Z492⟩,⟨Z1407,Z5963,Z1407,Z1407⟩,⟨Z2390,Z6623,Z2390,Z2390⟩,⟨Z3326,(R Z7309 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z731 15),(R Z5232 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1629,Z6102,Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z6796 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,(R (R Z7515 u88 88) u104 104),Z3637,Z3637⟩⟩,⟨⟨Z967,(R (R Z5370 u22 22) u86 86),Z967,Z967⟩,⟨(R u38 Z1936 38),(R Z6231 u122 122),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z7025,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3841,(R Z7730 u116 116),Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,Z7746,(R u1 Z4 1)⟩,⟨Z973,(R (R Z5394 u22 22) u86 86),Z973,Z973⟩,⟨(R u38 Z1941 38),(R Z6240 u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2932 49),Z7038,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4658,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1277,Z5729,Z1277,Z1277⟩,⟨Z2189,Z6452,Z2189,Z2189⟩,⟨Z3217,Z7182,Z3217,Z3217⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5066,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1412,Z5980,Z1412,Z1412⟩,⟨(R Z2398 u102 102),(R Z6631 u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3357,(R (R Z7319 u88 88) u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z741 15),Z5265,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1653 u88 88),Z6112,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2645 u116 116),Z6807,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3645,(R (R Z7524 u88 88) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4054 u76 76),(R Z7821 u104 104),(R u65 Z34 65)⟩,⟨Z989,(R (R Z5413 u22 22) u86 86),Z989,Z989⟩,⟨(R u38 Z2044 38),Z6280,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3037 63),Z7069,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4926 u76 76),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1299,Z5825,Z1299,Z1299⟩,⟨(R u44 Z2261 44),Z6520,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3247 63),(R (R Z7208 u88 88) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5087 u22 22) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1469,Z6030,Z1469,Z1469⟩,⟨(R Z2504 u104 104),Z6668,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3458,(R Z7370 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z759 15),Z5302,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1753 100),Z6146,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2739 113),Z6884,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3696,(R (R Z7561 u88 88) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4226,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1071 u86 86),Z5486,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2130,Z6336,Z2130,Z2130⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7104 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R Z4948 u22 22) u76 76) u86 86),(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1363,Z5842,Z1363,Z1363⟩,⟨Z2344,(R Z6559 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3263 127),Z7236,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,Z5179,Z669,Z669⟩,⟨Z1504,Z6054,Z1504,Z1504⟩,⟨(R u113 Z2533 113),(R Z6712 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3551,Z7445,Z3551,Z3551⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5324 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6176,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2806,Z6936,Z2806,Z2806⟩,⟨Z3745,(R Z7640 u116 116),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4298 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),(R Z5565 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2150 44),(R (R Z6398 u88 88) u122 122),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3166 127),(R Z7151 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z455,(R Z5030 u76 76),Z455,Z455⟩,⟨Z1395,Z5864,Z1395,Z1395⟩,⟨(R u38 Z2366 38),(R Z6592 u116 116),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3296 127),(R Z7276 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z717,Z5216,Z717,Z717⟩,⟨(R (R Z1552 u86 86) u90 90),Z6087,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),Z6752,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3595,(R Z7501 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z939,(R (R Z5350 u22 22) u86 86),Z939,Z939⟩,⟨(R u38 Z1925 38),(R Z6207 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2871,(R Z6994 u104 104),Z2871,Z2871⟩,⟨Z3797,(R Z7687 u122 122),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R (R Z7753 u104 104) u122 122),(R u1 Z9 1)⟩,⟨Z977,(R (R Z5398 u22 22) u86 86),Z977,Z977⟩,⟨(R u38 Z1950 38),Z6248,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2956 113),Z7042,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4686,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1285 u90 90),Z5743,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2238 u108 108),Z6464,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3224 u122 122),(R Z7187 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z518 15),Z5071,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1427,Z5996,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6643 u104 104) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3412,Z7339,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z745 79),Z5289,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),Z6122,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2671 u36 36),(R Z6826 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3661,(R (R Z7530 u88 88) u122 122),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4098 u76 76),(R (R (R Z7831 u104 104) u116 116) u122 122),(R u1 Z38 1)⟩,⟨Z1004,(R (R Z5417 u22 22) u86 86),Z1004,Z1004⟩,⟨Z2105,Z6286,Z2105,Z2105⟩,⟨(R u127 Z3051 127),(R Z7083 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4934 u76 76),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1303,Z5829,Z1303,Z1303⟩,⟨Z2295,Z6528,Z2295,Z2295⟩,⟨(R u127 Z3251 127),(R (R Z7214 u88 88) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5108 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1479,Z6035,Z1479,Z1479⟩,⟨(R u49 Z2514 49),(R Z6691 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,(R Z7381 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z765 15),Z5308,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1786 u36 36),Z6156,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,(R Z6903 u88 88),Z2753,Z2753⟩,⟨Z3703,(R (R Z7566 u88 88) u122 122),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4246,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z5504,Z1129,Z1129⟩,⟨Z2135,(R Z6354 u88 88),Z2135,Z2135⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z7115 u116 116),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4966 u76 76) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1370,Z5848,Z1370,Z1370⟩,⟨(R u38 Z2350 38),(R Z6566 u122 122),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3268 63),Z7246,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z694,(R (R Z5195 u22 22) u86 86),Z694,Z694⟩,⟨Z1512,Z6060,Z1512,Z1512⟩,⟨(R u113 Z2538 113),(R Z6717 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3561,(R Z7461 u104 104),Z3561,Z3561⟩⟩,⟨⟨Z864,(R (R (R Z5329 u22 22) u86 86) u90 90),Z864,Z864⟩,⟨Z1871,Z6184,Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R Z6949 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3760,(R Z7645 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4306 u22 22) u86 86),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1191,(R Z5574 u90 90),Z1191,Z1191⟩,⟨Z2154,Z6408,Z2154,Z2154⟩,⟨Z3189,Z7168,Z3189,Z3189⟩⟩,⟨⟨Z475,(R Z5034 u76 76),Z475,Z475⟩,⟨Z1400,Z5879,Z1400,Z1400⟩,⟨Z2377,(R Z6600 u122 122),Z2377,Z2377⟩,⟨(R u127 Z3300 127),Z7288,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z721,(R Z5222 u90 90),Z721,Z721⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6092 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2593 u116 116) u122 122),(R Z6763 u122 122),(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3615,(R (R Z7505 u88 88) u104 104),Z3615,Z3615⟩⟩,⟨⟨Z949,(R (R Z5361 u22 22) u86 86),Z949,Z949⟩,⟨(R u38 Z1929 38),Z6212,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2878,(R Z7009 u104 104),Z2878,Z2878⟩,⟨Z3823,(R Z7698 u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R Z7780 u104 104),(R u65 Z20 65)⟩,⟨Z981,(R (R Z5404 u22 22) u86 86),Z981,Z981⟩,⟨Z2019,Z6255,Z2019,Z2019⟩,⟨Z2978,(R Z7050 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1291,Z5817,Z1291,Z1291⟩,⟨(R u44 Z2245 44),Z6488,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3228 u122 122),(R Z7195 u104 104),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5075 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1442 u90 90),Z6008,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6651 u104 104) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,(R Z7346 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z749 79),Z5294,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6131,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6837,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3672,(R Z7542 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4126 u22 22) u86 86),(R Z7851 u122 122),(R u1 Z42 1)⟩,⟨(R Z1020 u116 116),(R Z5424 u90 90),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2110,Z6300,Z2110,Z2110⟩,⟨Z3071,(R Z7091 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1307,Z5833,Z1307,Z1307⟩,⟨Z2321,Z6538,Z2321,Z2321⟩,⟨(R u127 Z3255 127),(R Z7220 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5144,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1494,Z6042,Z1494,Z1494⟩,⟨(R u113 Z2525 113),(R Z6699 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3498,(R Z7395 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z788 79),Z5312,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1797 100),Z6163,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2781,Z6915,Z2781,Z2781⟩,⟨Z3726,(R Z7587 u122 122),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4266 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,(R Z5529 u90 90),Z1154,Z1154⟩,⟨(R u44 Z2140 44),(R Z6371 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3151 127),(R Z7121 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4975 u76 76) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1377,Z5855,Z1377,Z1377⟩,⟨(R u38 Z2356 38),Z6572,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3272 63),(R Z7254 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z702,(R (R Z5201 u22 22) u86 86),Z702,Z702⟩,⟨Z1529,Z6067,Z1529,Z1529⟩,⟨(R u49 Z2543 49),Z6735,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3574,(R (R Z7473 u104 104) u122 122),Z3574,Z3574⟩⟩,⟨⟨(R Z889 u22 22),(R (R (R Z5335 u22 22) u86 86) u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1911,Z6194,Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R Z6957 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3764,Z7665,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4438,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1207 u8 8),Z5650,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2169,Z6416,Z2169,Z2169⟩,⟨Z3197,Z7173,Z3197,Z3197⟩⟩,⟨⟨Z483,(R Z5042 u76 76),Z483,Z483⟩,⟨Z1404,Z5955,Z1404,Z1404⟩,⟨Z2384,Z6616,Z2384,Z2384⟩,⟨Z3320,(R Z7293 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),(R Z5228 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6098 u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z6777,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3620,(R Z7510 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z964,(R (R Z5367 u22 22) u86 86),Z964,Z964⟩,⟨(R u38 Z1933 38),(R Z6223 u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7019 u104 104) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3830,(R Z7716 u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,Z7806,(R u65 Z25 65)⟩,⟨Z985,(R (R Z5409 u22 22) u86 86),Z985,Z985⟩,⟨(R Z2028 u104 104),(R Z6267 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2989,Z7055,Z2989,Z2989⟩⟩,⟨⟨Z247,(R (R (R Z4921 u22 22) u76 76) u86 86),Z247,Z247⟩,⟨Z1295,Z5821,Z1295,Z1295⟩,⟨(R u44 Z2252 44),Z6500,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3238 63),(R Z7202 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5082 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6020 u116 116),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2496,(R Z6662 u116 116),Z2496,Z2496⟩,⟨Z3451,(R Z7355 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z754 79),Z5298,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6139,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z6866 u104 104) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3689,(R (R Z7548 u88 88) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4192 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),Z5462,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2116,Z6311,Z2116,Z2116⟩,⟨(R u44 Z3087 44),Z7096,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u72 Z390 72),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1314,Z5838,Z1314,Z1314⟩,⟨Z2330,Z6547,Z2330,Z2330⟩,⟨(R u127 Z3259 127),Z7227,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5170,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,(R Z6047 u88 88),Z1499,Z1499⟩,⟨(R u113 Z2529 113),(R (R Z6706 u116 116) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3536,Z7412,Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5319 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,(R Z6168 u122 122),Z1817,Z1817⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6925 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3732,(R Z7616 u104 104),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4286 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1171,(R Z5541 u90 90),Z1171,Z1171⟩,⟨Z2146,(R Z6387 u88 88),Z2146,Z2146⟩,⟨(R u127 Z3162 127),(R Z7127 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4988 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,Z5859,Z1390,Z1390⟩,⟨(R u38 Z2362 38),Z6580,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3292 127),(R Z7269 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z711,(R (R Z5205 u22 22) u86 86),Z711,Z711⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6075 u104 104),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),(R Z6747 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3579,(R (R Z7494 u88 88) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R Z914 u90 90),(R (R (R Z5339 u22 22) u86 86) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1919 u102 102),Z6200,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),Z6980,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3774,(R (R Z7672 u104 104) u122 122),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u100 (R u72 Z180 72) 100),Z4543,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1259,Z5703,Z1259,Z1259⟩,⟨(R (R Z2185 u108 108) u122 122),Z6428,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3203,Z7177,Z3203,Z3203⟩⟩,⟨⟨Z503,(R Z5051 u76 76),Z503,Z503⟩,⟨Z1408,Z5964,Z1408,Z1408⟩,⟨Z2393,Z6624,Z2393,Z2393⟩,⟨Z3327,(R Z7310 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z732 15),Z5236,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1630,Z6103,Z1630,Z1630⟩,⟨(R u113 Z2633 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,(R (R Z7519 u88 88) u116 116),Z3639,Z3639⟩⟩,⟨⟨Z969,(R (R Z5371 u22 22) u86 86),Z969,Z969⟩,⟨(R u38 Z1937 38),(R Z6232 u122 122),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z7032,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨Z3842,(R (R Z7731 u116 116) u122 122),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R Z7750 u104 104),(R u1 Z5 1)⟩,⟨Z974,(R (R Z5395 u22 22) u86 86),Z974,Z974⟩,⟨(R u38 Z1942 38),Z6242,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2935,(R Z7039 u88 88),Z2935,Z2935⟩⟩,⟨⟨(R u1 Z213 1),Z4665,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1280,Z5730,Z1280,Z1280⟩,⟨(R u44 Z2191 44),Z6455,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3218,Z7184,Z3218,Z3218⟩⟩,⟨⟨(R Z510 u90 90),Z5067,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1413,Z5988,Z1413,Z1413⟩,⟨Z2401,(R Z6632 u104 104),Z2401,Z2401⟩,⟨Z3359,Z7321,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),Z5266,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1654 u88 88),(R Z6114 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2665,(R Z6815 u116 116),Z2665,Z2665⟩,⟨Z3647,(R Z7527 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4058 u22 22) u76 76) u86 86),(R (R Z7827 u104 104) u116 116),Z35⟩,⟨Z990,(R (R Z5414 u22 22) u86 86),Z990,Z990⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z6282 u116 116),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u127 Z3045 127),Z7071,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4930 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1300,Z5826,Z1300,Z1300⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6523 u116 116),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3248 127),(R Z7211 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z586,(R Z5088 u90 90),Z586,Z586⟩,⟨Z1470,Z6031,Z1470,Z1470⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6670 u122 122),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3465,(R Z7374 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z761 15),Z5303,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1754 100),Z6147,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2743 113),Z6890,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3697,(R (R Z7563 u88 88) u122 122),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4230,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u86 86),Z5487,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2131,(R Z6346 u122 122),Z2131,Z2131⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7106 u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R Z4949 u22 22) u76 76) u86 86),(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1364,Z5843,Z1364,Z1364⟩,⟨Z2345,(R Z6560 u116 116),Z2345,Z2345⟩,⟨(R u63 Z3265 63),(R Z7237 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,Z5188,Z671,Z671⟩,⟨Z1506,Z6056,Z1506,Z1506⟩,⟨(R u113 Z2534 113),Z6713,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3553,(R Z7446 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5325 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6178 u88 88),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u63 Z2814 63),(R Z6939 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3756,Z7641,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4299 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R Z5568 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2151 44),(R (R Z6399 u88 88) u122 122),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3175,(R (R Z7155 u104 104) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z459,(R Z5031 u76 76),Z459,Z459⟩,⟨Z1397,Z5868,Z1397,Z1397⟩,⟨(R u38 Z2368 38),Z6595,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3297 127),(R (R Z7277 u104 104) u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z718,Z5218,Z718,Z718⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6088,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6757 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3596,(R Z7502 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z940,(R (R Z5352 u22 22) u86 86),Z940,Z940⟩,⟨(R u38 Z1926 38),(R Z6208 u104 104),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2872,(R Z6998 u116 116),Z2872,Z2872⟩,⟨Z3799,Z7689,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R Z7766 u116 116),(R u1 Z15 1)⟩,⟨Z978,(R (R Z5399 u22 22) u86 86),Z978,Z978⟩,⟨Z2001,Z6250,Z2001,Z2001⟩,⟨(R u113 Z2958 113),Z7043,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4694,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1286 u90 90),Z5745,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2240 u108 108),(R Z6467 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3225 u122 122),Z7189,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z524 15),Z5072,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1429,Z6000,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6644 u104 104) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3413,(R Z7340 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z746 79),Z5290,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6124,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2672 u36 36),(R Z6828 u122 122),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3663,(R (R Z7532 u88 88) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4100 u76 76),(R (R Z7832 u104 104) u122 122),(R u1 Z39 1)⟩,⟨Z1010,(R Z5418 u90 90),Z1010,Z1010⟩,⟨Z2107,Z6288,Z2107,Z2107⟩,⟨(R u127 Z3056 127),(R Z7084 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4935 u76 76),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1304,Z5830,Z1304,Z1304⟩,⟨Z2300,(R Z6532 u122 122),Z2300,Z2300⟩,⟨(R u127 Z3252 127),Z7216,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z5112 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1480,Z6036,Z1480,Z1480⟩,⟨(R u49 Z2515 49),(R Z6692 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3493,(R (R Z7382 u104 104) u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z768 15),Z5309,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1787 u36 36),(R Z6158 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2755,Z6907,Z2755,Z2755⟩,⟨Z3704,(R Z7575 u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4254 u22 22) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1130,(R Z5510 u90 90),Z1130,Z1130⟩,⟨Z2136,(R Z6362 u88 88),Z2136,Z2136⟩,⟨(R u63 Z3127 63),(R Z7117 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4968 u76 76) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1371,Z5850,Z1371,Z1371⟩,⟨Z2351,(R Z6567 u122 122),Z2351,Z2351⟩,⟨(R u63 Z3269 63),(R Z7247 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z695,(R (R Z5196 u22 22) u86 86),Z695,Z695⟩,⟨Z1513,Z6062,Z1513,Z1513⟩,⟨(R u113 Z2540 113),(R Z6728 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3563,Z7466,Z3563,Z3563⟩⟩,⟨⟨(R Z886 u22 22),(R (R (R Z5332 u22 22) u86 86) u90 90),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u38 Z1873 38),Z6188,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2837 127),(R Z6951 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3761,Z7648,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4308 u22 22) u86 86),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1200,(R Z5581 u90 90),Z1200,Z1200⟩,⟨Z2155,Z6411,Z2155,Z2155⟩,⟨Z3194,(R Z7170 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z478,(R Z5035 u76 76),Z478,Z478⟩,⟨Z1401,Z5887,Z1401,Z1401⟩,⟨Z2378,(R Z6603 u104 104),Z2378,Z2378⟩,⟨Z3316,(R Z7290 u116 116),Z3316,Z3316⟩⟩,⟨⟨Z722,(R Z5223 u90 90),Z722,Z722⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6094,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R Z6765 u88 88),Z2594,Z2594⟩,⟨Z3616,(R Z7506 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z950,(R (R Z5362 u22 22) u86 86),Z950,Z950⟩,⟨(R u38 Z1930 38),Z6218,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2880,Z7014,Z2880,Z2880⟩,⟨Z3826,Z7706,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R Z7799 u104 104),(R u65 Z21 65)⟩,⟨Z982,(R (R Z5405 u22 22) u86 86),Z982,Z982⟩,⟨(R Z2024 u104 104),Z6256,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2981,Z7051,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z238 65),(R Z4910 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,Z5818,Z1292,Z1292⟩,⟨(R u44 Z2246 44),(R Z6492 u122 122),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3229 u122 122),(R Z7199 u116 116),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5077 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6015,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6652 u104 104) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,Z7351,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z750 79),Z5295,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6132,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6838 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3682,(R (R Z7543 u88 88) u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4134 u90 90),(R (R Z7852 u116 116) u122 122),(R u1 Z43 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5430 u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2112,Z6304,Z2112,Z2112⟩,⟨Z3082,(R (R Z7092 u88 88) u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1308,Z5835,Z1308,Z1308⟩,⟨Z2326,Z6539,Z2326,Z2326⟩,⟨(R u127 Z3256 127),(R Z7224 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5145,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1495,Z6043,Z1495,Z1495⟩,⟨(R u113 Z2526 113),(R Z6700 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3517,(R (R Z7396 u116 116) u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨(R u100 Z1798 100),Z6164,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2790,(R Z6916 u122 122),Z2790,Z2790⟩,⟨Z3727,(R Z7596 u122 122),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4270 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,(R Z5531 u90 90),Z1155,Z1155⟩,⟨Z2142,(R (R Z6373 u88 88) u104 104),Z2142,Z2142⟩,⟨(R u127 Z3152 127),Z7122,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4976 u76 76) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z5856,Z1381,Z1381⟩,⟨(R u38 Z2357 38),(R Z6575 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3273 63),Z7255,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z705,(R (R Z5202 u22 22) u86 86),Z705,Z705⟩,⟨Z1530,Z6068,Z1530,Z1530⟩,⟨(R u49 Z2544 49),Z6737,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3575,(R Z7486 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z906,(R (R (R Z5336 u22 22) u86 86) u90 90),Z906,Z906⟩,⟨Z1912,Z6195,Z1912,Z1912⟩,⟨(R u127 Z2847 127),Z6969,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3765,(R Z7669 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4454,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1208 u8 8) u22 22),Z5660,(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,⟨Z2171,Z6420,Z2171,Z2171⟩,⟨Z3199,(R Z7174 u88 88),Z3199,Z3199⟩⟩,⟨⟨Z484,(R Z5043 u76 76),Z484,Z484⟩,⟨Z1405,Z5956,Z1405,Z1405⟩,⟨Z2386,(R Z6619 u116 116),Z2386,Z2386⟩,⟨Z3324,(R Z7307 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),(R Z5230 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,(R Z6099 u122 122),Z1606,Z1606⟩,⟨(R u49 Z2598 49),(R Z6794 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3632,(R (R Z7511 u88 88) u122 122),Z3632,Z3632⟩⟩,⟨⟨Z965,(R (R Z5368 u22 22) u86 86),Z965,Z965⟩,⟨(R u38 Z1934 38),Z6227,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7020 u104 104),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3831,(R (R Z7717 u104 104) u122 122),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,Z7813,(R u65 Z28 65)⟩,⟨Z986,(R (R Z5410 u22 22) u86 86),Z986,Z986⟩,⟨(R u38 Z2032 38),(R Z6268 u104 104),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2990,Z7057,Z2990,Z2990⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z4922 u76 76),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1296,Z5822,Z1296,Z1296⟩,⟨(R u44 Z2254 44),Z6504,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3239 63),(R Z7203 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z579,(R (R Z5084 u22 22) u86 86),Z579,Z579⟩,⟨Z1447,Z6023,Z1447,Z1447⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6663 u116 116),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3452,(R Z7359 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z755 79),Z5299,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1712,Z6140,Z1712,Z1712⟩,⟨(R u113 Z2732 113),(R Z6867 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3690,(R (R (R Z7549 u88 88) u104 104) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4194,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1048 u22 22),Z5481,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2121,Z6316,Z2121,Z2121⟩,⟨(R u44 Z3091 44),Z7097,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R (R Z4945 u22 22) u76 76) u86 86),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1341,Z5839,Z1341,Z1341⟩,⟨Z2339,Z6548,Z2339,Z2339⟩,⟨(R u127 Z3260 127),Z7228,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5175,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,(R Z6048 u88 88),Z1500,Z1500⟩,⟨(R u113 Z2530 113),(R (R Z6707 u116 116) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3542,(R Z7422 u122 122),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5320 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1848 100),Z6170,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6929 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3735,(R (R Z7617 u104 104) u122 122),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4290 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1174,(R Z5561 u90 90),Z1174,Z1174⟩,⟨(R u44 Z2147 44),(R Z6388 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3163 127),(R Z7136 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4989 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,Z5860,Z1392,Z1392⟩,⟨(R u38 Z2363 38),Z6587,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3293 127),Z7270,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z714,(R (R Z5206 u22 22) u86 86),Z714,Z714⟩,⟨(R (R Z1548 u86 86) u90 90),Z6078,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2548 49),Z6748,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3589,(R (R Z7498 u88 88) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5341 u22 22) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1920 u102 102),Z6202,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2855,Z6982,Z2855,Z2855⟩,⟨Z3793,Z7683,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u100 (R u72 Z186 72) 100),Z4630,(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨Z1260,Z5725,Z1260,Z1260⟩,⟨(R (R Z2186 u108 108) u122 122),Z6444,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3211,Z7178,Z3211,Z3211⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5052 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1409,Z5968,Z1409,Z1409⟩,⟨(R Z2395 u102 102),(R Z6626 u122 122),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3345,(R (R Z7313 u88 88) u104 104),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z734 15),Z5245,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1631,Z6104,Z1631,Z1631⟩,⟨(R u113 Z2634 113),(R Z6802 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,(R Z7520 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z970,(R (R Z5372 u22 22) u86 86),Z970,Z970⟩,⟨(R u38 Z1938 38),Z6234,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2912,(R Z7034 u116 116),Z2912,Z2912⟩,⟨Z3843,(R Z7732 u122 122),Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R (R Z7751 u104 104) u116 116),(R u1 Z6 1)⟩,⟨Z975,(R (R Z5396 u22 22) u86 86),Z975,Z975⟩,⟨(R u38 Z1943 38),Z6244,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2952 113),Z7040,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4678,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1282 u90 90),Z5731,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2236 u108 108),Z6456,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3219,(R Z7185 u116 116),Z3219,Z3219⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5068,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1414,Z5991,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6639 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3372,(R Z7329 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),Z5285,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1655,(R Z6116 u88 88),Z1655,Z1655⟩,⟨(R Z2668 u36 36),Z6816,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3649,(R (R Z7528 u88 88) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7828 u104 104),(R u1 Z36 1)⟩,⟨Z998,(R (R Z5415 u22 22) u86 86),Z998,Z998⟩,⟨Z2083,(R Z6283 u116 116),Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z7081 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4931 u76 76),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1301,Z5827,Z1301,Z1301⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6525,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3249 127),(R (R Z7212 u88 88) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,(R Z5103 u90 90),Z618,Z618⟩,⟨Z1471,Z6032,Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R Z6671 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,Z7375,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z762 15),Z5306,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1763 u102 102),Z6148,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2744 113),(R Z6900 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3699,(R (R Z7564 u88 88) u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4238,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u86 86),Z5499,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2133,(R Z6348 u122 122),Z2133,Z2133⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z7107,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R Z4950 u22 22) u76 76) u86 86),(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1366,Z5845,Z1366,Z1366⟩,⟨Z2347,Z6562,Z2347,Z2347⟩,⟨(R u63 Z3266 63),(R Z7241 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,(R (R Z5193 u22 22) u86 86),Z688,Z688⟩,⟨Z1507,Z6058,Z1507,Z1507⟩,⟨(R u113 Z2536 113),Z6714,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3557,(R Z7450 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5326 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R Z6180 u88 88),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2815 63),Z6944,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3758,(R Z7642 u122 122),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4300 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,(R Z5569 u90 90),Z1187,Z1187⟩,⟨(R u44 Z2152 44),(R (R Z6400 u88 88) u122 122),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3177,(R Z7156 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z471,(R Z5032 u76 76),Z471,Z471⟩,⟨Z1398,Z5869,Z1398,Z1398⟩,⟨Z2371,Z6596,Z2371,Z2371⟩,⟨(R u127 Z3298 127),Z7281,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z719,Z5219,Z719,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6090 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2574 113),(R Z6761 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3613,(R Z7503 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z941,(R (R Z5359 u22 22) u86 86),Z941,Z941⟩,⟨(R u38 Z1927 38),Z6210,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2874,Z6999,Z2874,Z2874⟩,⟨Z3800,(R Z7694 u116 116),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R Z7768 u122 122),(R u1 Z18 1)⟩,⟨Z979,(R (R Z5400 u22 22) u86 86),Z979,Z979⟩,⟨Z2002,Z6252,Z2002,Z2002⟩,⟨(R Z2961 u122 122),Z7044,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z232 65),Z4714,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1287,Z5747,Z1287,Z1287⟩,⟨Z2241,Z6472,Z2241,Z2241⟩,⟨(R Z3226 u122 122),Z7191,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5073 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1438,(R Z6003 u104 104),Z1438,Z1438⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6647 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3417,Z7343,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z747 79),Z5291,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6128,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2673 u36 36),Z6829,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3665,(R (R Z7536 u88 88) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4106 u76 76),(R Z7840 u116 116),(R u1 Z40 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5419 u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2108,(R Z6290 u122 122),Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R Z7085 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4936 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1305,Z5831,Z1305,Z1305⟩,⟨Z2318,Z6535,Z2318,Z2318⟩,⟨(R u127 Z3253 127),Z7217,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z5114 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1481,Z6038,Z1481,Z1481⟩,⟨(R u49 Z2518 49),Z6695,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3495,(R Z7385 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5310,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R Z1789 u36 36),(R Z6159 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u38 Z2767 38),(R Z6910 u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3706,(R Z7581 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4258 u22 22) u86 86) u90 90),Z88,Z88⟩,⟨Z1141,(R Z5518 u90 90),Z1141,Z1141⟩,⟨(R u44 Z2138 44),(R Z6363 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3128 63),Z7118,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4972 u76 76) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,Z5853,Z1375,Z1375⟩,⟨Z2352,(R Z6568 u122 122),Z2352,Z2352⟩,⟨(R u63 Z3270 63),Z7249,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z696,(R (R Z5197 u22 22) u86 86),Z696,Z696⟩,⟨Z1516,Z6063,Z1516,Z1516⟩,⟨Z2541,(R Z6730 u122 122),Z2541,Z2541⟩,⟨Z3566,(R (R Z7471 u104 104) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5333 u22 22) u86 86) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1885,Z6190,Z1885,Z1885⟩,⟨(R u127 Z2840 127),(R (R Z6952 u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3762,(R Z7649 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4310 u22 22) u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1203 u8 8) u22 22),Z5606,(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,⟨Z2156,Z6412,Z2156,Z2156⟩,⟨Z3195,(R (R Z7171 u116 116) u122 122),Z3195,Z3195⟩⟩,⟨⟨Z481,(R Z5039 u76 76),Z481,Z481⟩,⟨Z1402,Z5947,Z1402,Z1402⟩,⟨Z2380,(R Z6604 u104 104),Z2380,Z2380⟩,⟨Z3317,(R (R Z7291 u116 116) u122 122),Z3317,Z3317⟩⟩,⟨⟨Z723,(R Z5224 u90 90),Z723,Z723⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6095,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),Z6769,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3618,(R Z7508 u88 88),Z3618,Z3618⟩⟩,⟨⟨Z952,(R (R Z5365 u22 22) u86 86),Z952,Z952⟩,⟨(R u38 Z1931 38),Z6219,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2881,(R Z7015 u122 122),Z2881,Z2881⟩,⟨Z3828,(R Z7709 u116 116),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R (R Z7800 u104 104) u116 116),(R u65 Z22 65)⟩,⟨Z983,(R (R Z5406 u22 22) u86 86),Z983,Z983⟩,⟨(R Z2025 u104 104),Z6260,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2984,(R Z7052 u122 122),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z239 65),(R Z4917 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,Z5819,Z1293,Z1293⟩,⟨(R u44 Z2248 44),Z6495,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3235 63),Z7200,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5080 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6016,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2454,Z6659,Z2454,Z2454⟩,⟨Z3434,(R Z7352 u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z751 79),Z5296,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6135,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6845 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3684,(R Z7544 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4147,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5456,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2113,Z6308,Z2113,Z2113⟩,⟨(R u44 Z3085 44),(R Z7093 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1310,Z5836,Z1310,Z1310⟩,⟨Z2328,(R Z6543 u104 104),Z2328,Z2328⟩,⟨(R u127 Z3257 127),Z7225,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5165,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1496,Z6044,Z1496,Z1496⟩,⟨(R u113 Z2527 113),(R Z6703 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,(R Z7397 u122 122),Z3521,Z3521⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R (R Z5315 u22 22) u86 86),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u100 Z1799 100),(R Z6166 u122 122),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2800 u102 102),(R Z6918 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3729,(R Z7604 u122 122),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z113,(R (R Z4272 u22 22) u86 86),Z113,Z113⟩,⟨Z1167,(R Z5539 u90 90),Z1167,Z1167⟩,⟨Z2144,(R (R Z6375 u88 88) u104 104),Z2144,Z2144⟩,⟨(R u127 Z3153 127),Z7124,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4977 u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,Z5857,Z1388,Z1388⟩,⟨Z2358,(R Z6576 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3274 63),(R Z7256 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z708,(R (R Z5203 u22 22) u86 86),Z708,Z708⟩,⟨Z1536,Z6071,Z1536,Z1536⟩,⟨(R u49 Z2545 49),(R Z6745 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3577,(R Z7489 u88 88),Z3577,Z3577⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R (R Z5337 u22 22) u86 86) u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1917,Z6196,Z1917,Z1917⟩,⟨(R u127 Z2849 127),Z6972,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3767,(R (R Z7670 u104 104) u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),Z4458,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1235,Z5661,Z1235,Z1235⟩,⟨Z2180,(R Z6423 u104 104),Z2180,Z2180⟩,⟨Z3200,Z7175,Z3200,Z3200⟩⟩,⟨⟨Z485,(R Z5044 u76 76),Z485,Z485⟩,⟨Z1406,Z5960,Z1406,Z1406⟩,⟨Z2387,(R Z6620 u116 116),Z2387,Z2387⟩,⟨Z3325,(R Z7308 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z730 15),(R Z5231 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1617,(R Z6100 u122 122),Z1617,Z1617⟩,⟨(R u49 Z2610 49),(R Z6795 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3633,(R Z7514 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z966,(R (R Z5369 u22 22) u86 86),Z966,Z966⟩,⟨(R u38 Z1935 38),(R Z6230 u122 122),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z7021 u104 104) u122 122),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3832,(R Z7729 u122 122),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R Z7815 u116 116),(R u65 Z29 65)⟩,⟨Z987,(R (R Z5411 u22 22) u86 86),Z987,Z987⟩,⟨(R u38 Z2033 38),Z6270,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3018,Z7066,Z3018,Z3018⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4923 u76 76) u90 90),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1297,Z5823,Z1297,Z1297⟩,⟨(R u44 Z2255 44),(R Z6507 u104 104),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3242 63),(R Z7204 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z5085 u22 22) u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1452,(R Z6027 u122 122),Z1452,Z1452⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6664 u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3454,Z7360,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z757 79),Z5300,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1736 u36 36),(R Z6143 u104 104),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2733 113),(R Z6881 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3691,(R (R Z7550 u88 88) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4198 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1063,Z5483,Z1063,Z1063⟩,⟨Z2122,(R Z6323 u104 104),Z2122,Z2122⟩,⟨Z3093,Z7098,Z3093,Z3093⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R (R (R Z4946 u22 22) u76 76) u86 86),(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨Z1343,Z5840,Z1343,Z1343⟩,⟨Z2342,Z6555,Z2342,Z2342⟩,⟨(R u127 Z3261 127),(R Z7231 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5176,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1501,Z6051,Z1501,Z1501⟩,⟨(R u113 Z2531 113),(R Z6710 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3546,Z7436,Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5321 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z6172,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6930,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3739,(R Z7630 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4292 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),(R Z5562 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2148 44),(R (R Z6391 u88 88) u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3164 127),(R Z7144 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5008 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,Z5862,Z1393,Z1393⟩,⟨Z2364,Z6588,Z2364,Z2364⟩,⟨(R u127 Z3294 127),(R Z7271 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z715,(R (R Z5207 u22 22) u86 86),Z715,Z715⟩,⟨(R Z1550 u86 86),Z6079,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2549 49),(R Z6750 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3591,(R Z7499 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z917,(R (R Z5348 u22 22) u86 86),Z917,Z917⟩,⟨(R Z1922 u102 102),Z6203,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,(R Z6989 u116 116),Z2859,Z2859⟩,⟨Z3794,(R Z7685 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z194,Z4634,Z194,Z194⟩,⟨Z1273,Z5727,Z1273,Z1273⟩,⟨(R Z2187 u122 122),(R Z6447 u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3212,Z7180,Z3212,Z3212⟩⟩,⟨⟨(R Z507 u76 76),(R Z5054 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1410,Z5972,Z1410,Z1410⟩,⟨(R Z2396 u102 102),(R Z6627 u122 122),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3351,(R (R Z7317 u88 88) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z737 15),Z5262,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1644,Z6106,Z1644,Z1644⟩,⟨(R u113 Z2635 113),(R (R Z6803 u88 88) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,(R (R Z7521 u88 88) u122 122),Z3642,Z3642⟩⟩,⟨⟨Z971,(R (R Z5390 u22 22) u86 86),Z971,Z971⟩,⟨(R u38 Z1939 38),Z6236,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2920 49),(R Z7036 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3847,(R Z7741 u104 104),Z3847,Z3847⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26656 ok26656)
