import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33199 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 134152767569976) (lf 57349)) (node (lf 1564815) (lf 981884785264377910) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 102265856147496) (lf 1630403) (lf 1630403)) (node (lf 1974441) (lf 105015708942372) (lf 1974441) (lf 1974441))) (node (node (lf 11342520455) (lf 3342663) (lf 11342520455) (lf 11342520455)) (node (lf 11342766217) (lf 702640708586242064) (lf 11342766217) (lf 11342766217)) (node (lf 999912930287337614) (lf 9150593961442522431532) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723052) (lf 1098986074036666436) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10035172900632860393480) (lf 3383707) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 63225878470707) (lf 85767544340504) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120967255) (lf 7600923351756606799930) (lf 8120967255) (lf 8120967255)) (node (lf 16712114361) (lf 765688907835981836) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107389979) (lf 1080953531236483100) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 1117015860944044056) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709958095008) (lf 9298276037806919712880) (lf 123709958095008) (lf 123709958095008)) (node (lf 2056383) (lf 13556596772) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204363) (lf 3457321) (lf 13288210502) (lf 1204363)) (node (lf 15100813469) (lf 927847087293972544) (lf 15100813469) (lf 15100813469)) (node (lf 14430101703) (lf 8265006128515753967656) (lf 14430101703) (lf 14430101703)) (node (lf 16846250155) (lf 14966669354) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3277145) (lf 11476787339) (lf 11476787339)) (node (lf 129205167038635) (lf 8264843985735028801552) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438002440724053245970) (lf 12214501430) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 1062964968028889170) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 981874338628845584) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 927836086473162776) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 981890277923520576) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 1062926485121794060) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 11544059948) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 117658213859356) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 945860934235734024) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 93469628776486) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 134155183489116) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 1117005970372755534) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698537163) (lf 8855446054063609479208) (lf 14698537163) (lf 14698537163)) (node (lf 16980484331) (lf 14966898758) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940491) (lf 3539297) (lf 9731940491) (lf 9731940491)) (node (lf 59926403964941) (lf 119856431841296) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045651) (lf 13825114190) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 91268592222216) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981044251920580612) (lf 105564055535640) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 16107044888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 1135020364117213262) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067049149) (lf 129752305074196) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506840682637) (lf 12215148598) (lf 121506840682637) (lf 121506840682637)) (node (lf 1135012671898730668) (lf 7896134290838605381660) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7852564517) (lf 1062954524816015372) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 8117414160427787976742) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 990902974870585418) (lf 13355786375)) (node (lf 100617059360903) (lf 1135024764781297750) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611341) (lf 837764094328520748) (lf 15906611341) (lf 15906611341)) (node (lf 7584210991) (lf 16375513183) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3506545) (lf 3154255887) (lf 3154255887)) (node (lf 1433647) (lf 1080943082922999824) (lf 1433647) (lf 1433647)) (node (lf 5839151175) (lf 136353804124246) (lf 5839151175) (lf 5839151175)) (node (lf 16577880279) (lf 828737103596027912) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 138551552344088) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297257) (lf 963883575726948376) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101304989) (lf 1080983764853276756) (lf 15101304989) (lf 15101304989)) (node (lf 1056891) (lf 8117513229723985657876) (lf 1056891) (lf 1056891))) (node (node (lf 778267) (lf 15033983072) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241696) (lf 9298167905236374257692) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 891794096455729172) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 8117414162626811232298) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 12617121852) (lf 155655)) (node (lf 2214830105) (lf 1116999922186387510) (lf 2214830105) (lf 2214830105)) (node (lf 1459221260487139394) (lf 123156577386536) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449976939) (lf 122609103093796) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342585993) (lf 3293515) (lf 11342585993) (lf 11342585993)) (node (lf 32438747504683) (lf 927820693310210064) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 11677630510) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657395039200706640) (lf 945864779774967878) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 79724190736521) (lf 1335363) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816619585683) (lf 11274616856) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510256153) (lf 9298086856935755857978) (lf 6510256153) (lf 6510256153)) (node (lf 8389615707) (lf 107761535320076) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 11275624488) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 6346436651858344083484) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 666607518017028104) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 15838576676) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3375405) (lf 13556645962) (lf 1597587)) (node (lf 1008911880453062800) (lf 1008911880586788928) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14430036103) (lf 8265069178910537269288) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930667) (lf 1062972119015325738) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1155085) (lf 3490139) (lf 1155085) (lf 1155085)) (node (lf 129205167022219) (lf 756683907872915472) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605092909203) (lf 105565599039546) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 5460866824533992112136) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 1134996725959720976) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 1080958476085461016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139035) (lf 8043744292016778559552) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366109) (lf 990873288056274964) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280084) (lf 864785697394393132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 138548935098396) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 1098983321566609416) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 101166210285606) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 882806687403638840) (lf 13221601413)) (node (lf 30239724216359) (lf 119859854393428) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772246155) (lf 100067101294636) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823917) (lf 1564752) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 86321394720901) (lf 3342691) (lf 86321394720901) (lf 86321394720901)) (node (lf 59927477723149) (lf 138548129792016) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158293) (lf 131955220676686) (lf 64327135158293) (lf 64327135158293)) (node (lf 138555110105330) (lf 8707628889501600137224) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 85771907383428) (lf 13086916632) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023607) (lf 100061195714584) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 8265123242996786741326) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 828743700665794580) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719730837) (lf 12886237248) (lf 121508719730837) (lf 121508719730837)) (node (lf 1135012671898615964) (lf 963856087936303132) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1876165) (lf 105013292859412) (lf 1876165) (lf 1876165)) (node (lf 3350935) (lf 8707854085975643488294) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 1117012567442522202) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137682572) (lf 927836086876094508) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194343) (lf 1062954527366152242) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 3309941) (lf 9731956871) (lf 9731956871)) (node (lf 11142328850567594852366) (lf 9150548910053085855760) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426780905495) (lf 136354072559706) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 8117450172732132589576) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910037) (lf 13087506460) (lf 1677910037) (lf 1677910037)) (node (lf 136352328261814) (lf 117653516222488) (lf 136352328261814) (lf 136352328261814)) (node (lf 794719) (lf 1135030259721961556) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 846767993437601828) (lf 1007711) (lf 1007711))) (node (node (lf 86441664369572614215221262) (lf 16644333688) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 141300197728441) (lf 6715389554328785485864) (lf 141300197728441) (lf 141300197728441)) (node (lf 16712081639) (lf 1004418175557320724) (lf 16712081639) (lf 16712081639)) (node (lf 3522833) (lf 101167015591986) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 134153036005436) (lf 1138821)) (node (lf 2214797329) (lf 927848738104918074) (lf 2214797329) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 7084369471799921393704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 122609640030244) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3539279) (lf 5033271307) (lf 5033271307)) (node (lf 58827831877675) (lf 1080943082922508304) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513271053890756686) (lf 837765193840148526) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1990771) (lf 1099000917913403462) (lf 1990771) (lf 1990771))) (node (node (lf 79724123619464) (lf 774708755769425936) (lf 79724123619464) (lf 79724123619464)) (node (lf 837769598262853778) (lf 963862685005709336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 9298276008120105762874) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 134149814779916) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 864783498371137576) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 9297915703657241051164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 12818907144) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 1062950674377408548) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3408175) (lf 14093533264) (lf 1409359877)) (node (lf 352291) (lf 113260637093966) (lf 352291) (lf 352291)) (node (lf 1630345) (lf 1008898681950863400) (lf 1630345) (lf 1630345)) (node (lf 13429788193594314408036) (lf 14966784056) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 24740957921293) (lf 3277149) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633913990596238000266) (lf 94567664025616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1089988771729391762) (lf 138550948364346) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 666607514057605128) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 94568939094040) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 12214255640) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 9150593972437638709312) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 7231871355800711905300) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230805) (lf 1008900885470511148) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399599773) (lf 9297996768450533867548) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990819) (lf 1004396184787566604) (lf 1990819) (lf 1990819)) (node (lf 17248952545) (lf 115459861659686) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 9002956965054864048184) (lf 2617319431)) (node (lf 30239724199943) (lf 136350381572180) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906463941) (lf 11543412780) (lf 15906463941) (lf 15906463941)) (node (lf 16980484325) (lf 14966997074) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537279629) (lf 3178861) (lf 10537279629) (lf 10537279629)) (node (lf 130303739125901) (lf 8265006115321614434320) (lf 130303739125901) (lf 130303739125901)) (node (lf 7852433477) (lf 14630469716) (lf 7852433477) (lf 7852433477)) (node (lf 2023543) (lf 107761266884616) (lf 2023543) (lf 2023543))) (node (node (lf 10470203524) (lf 119859854393368) (lf 10470203524) (lf 10470203524)) (node (lf 35737953443865) (lf 864793387331960856) (lf 35737953443865) (lf 35737953443865)) (node (lf 12839492372788973043740) (lf 9298167932724164952142) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664395965) (lf 846758099175309332) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615939732) (lf 1335380) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516143) (lf 1116978477548601372) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 12819005460) (lf 7986798663) (lf 7986798663)) (node (lf 3293449) (lf 107763548586026) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541129293831) (lf 3260741) (lf 22541129293831) (lf 22541129293831)) (node (lf 31338833174565) (lf 1080987068958376032) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523139655) (lf 1008900880974118956) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 1004413779926663224) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 3539321) (lf 13892706443) (lf 13892706443)) (node (lf 131403384971407) (lf 9150593946049359642640) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553951430) (lf 138553498501216) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034805) (lf 81373255860236) (lf 8658034805) (lf 8658034805))) (node (node (lf 3825410069) (lf 927831143905607708) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 138546787287064) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 9150566962934502342742) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 846770192460890148) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 16913031292) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151776) (lf 7895981175048344272936) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892521) (lf 1099000914557960212) (lf 1892521) (lf 1892521)) (node (lf 3227925) (lf 103366441533496) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 115461874925636) (lf 1138823)) (node (lf 6509830161) (lf 1008913531397734458) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504854511682) (lf 837761895305265192) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726059) (lf 12819152934) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3227987) (lf 9597722763) (lf 9597722763)) (node (lf 102816082665643) (lf 6862891436130552741904) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 1116988373153251374) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 1062960569982378058) (lf 8255332403) (lf 8255332403))) (node (node (lf 1204243) (lf 837759150552727568) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 1134999473395925016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 8265069192104676802624) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 846753701128798220) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 1008898686447255592) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026781) (lf 102265050841116) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 882810539452432392) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 120952453726244) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483134469) (lf 3522863) (lf 120960372670546) (lf 2483134469)) (node (lf 1466531) (lf 1008919579315667022) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694914) (lf 8265105207707556298792) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 13154902084) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887652997285959254020) (lf 3408225) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 24741897609229) (lf 105562780467216) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933445) (lf 123158187999296) (lf 5704933445) (lf 5704933445)) (node (lf 13724936103172250681428) (lf 9127100424) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1220629) (lf 1597464) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 688152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817045) (lf 981897974504915022) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245805) (lf 107762072190996) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88521223348365) (lf 1135014320024813612) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472877) (lf 8855301932278463594524) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852630117) (lf 909804096918732812) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 828753596270444582) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 1098986069003206724) (lf 4765048839)) (node (lf 100617059377319) (lf 1008923977362178134) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906463885) (lf 136350985551916) (lf 15906463885) (lf 15906463885)) (node (lf 1957999) (lf 15839256684) (lf 1957999) (lf 1957999))) (node (node (lf 11611119757) (lf 3375473) (lf 11611119757) (lf 11611119757)) (node (lf 129753983303820) (lf 9298086833846011674640) (lf 129753983303820) (lf 129753983303820)) (node (lf 51132995510293) (lf 16912449620) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 115457848393736) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 131954482479128) (lf 5838921751) (lf 5838921751)) (node (lf 11511308765289750265880) (lf 1008911876090232856) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16980353243) (lf 1008923970718318676) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 8117450179329202356244) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270363) (lf 14631067738) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 8265123215508996046876) (lf 1564847) (lf 1564847)) (node (lf 2023655) (lf 801722103908155412) (lf 2023655) (lf 2023655)) (node (lf 3244301) (lf 115460130095146) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061028098481635332) (lf 3211591) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10920724715757726105608) (lf 1135030264486920288) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 131405532717255) (lf 8265105209906579554348) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 122608700489796) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 756690501989793816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 837769591886659638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 76971182948364) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959660571) (lf 981874339434151964) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 1117010363385823256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 9298167937122211463254) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 12348489764) (lf 2105535) (lf 2105535))) (node (node (lf 1564827) (lf 927841589735833654) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 9297933724652820332584) (lf 581699) (lf 581699)) (node (lf 16711983273) (lf 778276) (lf 16711983273) (lf 16711983273)) (node (lf 3424537) (lf 12348686392) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 107764756545596) (lf 90117)) (node (lf 1826959) (lf 1008906383028650038) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 105564391079976) (lf 1663171) (lf 1663171)) (node (lf 2039977) (lf 122608700391460) (lf 2039977) (lf 2039977))) (node (node (lf 92918464454789) (lf 3162443) (lf 92918464454789) (lf 92918464454789)) (node (lf 12416524425) (lf 756683904919994384) (lf 12416524425) (lf 12416524425)) (node (lf 1071978770998050958) (lf 9298167914032467279916) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657386792662171728) (lf 1099000917779185732) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10035389081661512728588) (lf 3473791) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11289920815357227327522) (lf 1008892084880637976) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510272537) (lf 8855301948771138011194) (lf 6510272537) (lf 6510272537)) (node (lf 17249018041) (lf 97865930522636) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361555) (lf 1116999920441557020) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 1117024657037197336) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564941984) (lf 860264503768612872) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 655396) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3162411) (lf 120959567364166) (lf 1335435)) (node (lf 12953329809) (lf 105564055699520) (lf 12953329809) (lf 12953329809)) (node (lf 15503843527) (lf 9150449844055423057960) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 909820589593149482) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3359067) (lf 11476885643) (lf 11476885643)) (node (lf 102816082649227) (lf 8855139796094808195088) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 117659958689846) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 1062972121699680338) (lf 16443662515) (lf 16443662515))) (node (node (lf 82814444134824463330082835) (lf 1008895936393117712) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633258007) (lf 94563637493784) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733439179) (lf 1008911876090396736) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 9932406804) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 13087637548) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 123155772080156) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990887) (lf 945830694914506760) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 6936741474914936373286) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 134156257230956) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 1135020366734786638) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15772278987) (lf 9150593959243499175976) (lf 15772278987) (lf 15772278987)) (node (lf 15906726061) (lf 13557555274) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293049483) (lf 3162467) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538124849165) (lf 123154966773776) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995624981) (lf 117661569302606) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028069) (lf 747672310303211528) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981046450943836164) (lf 107215269134360) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 16643981336) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 8265105228598277226574) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 134150351650836) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719763613) (lf 13087719478) (lf 121508719763613) (lf 121508719763613)) (node (lf 1135012671898730652) (lf 8043708243428550230044) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6778560549) (lf 1062926485121916940) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 8707709970787567370278) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 1098999263142838352) (lf 11208351879)) (node (lf 127005875364007) (lf 1008926174237950042) (lf 127005875364007) (lf 127005875364007)) (node (lf 129757137682628) (lf 864785692092792876) (lf 129757137682628) (lf 129757137682628)) (node (lf 7449927727) (lf 16376389748) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301739535) (lf 3539313) (lf 5301739535) (lf 5301739535)) (node (lf 25841409253391) (lf 1116971880478834704) (lf 25841409253391) (lf 25841409253391)) (node (lf 7986667603) (lf 138552827412566) (lf 7986667603) (lf 7986667603)) (node (lf 16577880247) (lf 8707691939896383438856) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 756694358065217564) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184553) (lf 981897974504865816) (lf 136902151184553) (lf 136902151184553)) (node (lf 139103322218653) (lf 1135026961187029076) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056879) (lf 9002956945263654748180) (lf 1056879) (lf 1056879))) (node (node (lf 188431) (lf 16107462768) (lf 188431) (lf 188431)) (node (lf 11806492703664705601568) (lf 9298239962830412316700) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 1004411578487455764) (lf 16577781959) (lf 16577781959)) (node (lf 3440913) (lf 8707709972986590625834) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 115461338054716) (lf 155659)) (node (lf 2214830097) (lf 1135007172595253302) (lf 2214830097) (lf 2214830097)) (node (lf 1459212463387459588) (lf 131952670539816) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8255283307) (lf 12818448420) (lf 8255283307) (lf 8255283307))) (node (node (lf 756683911430455428) (lf 3342667) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 25841543503883) (lf 79170474541072) (lf 25841543503883) (lf 25841543503883)) (node (lf 53331750412305) (lf 123156980039726) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194349) (lf 1004418178912763974) (lf 16175194349) (lf 16175194349))) (node (node (lf 88520417976457) (lf 89619861536784) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213631667) (lf 819747494782369816) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120868889) (lf 981886979388637242) (lf 8120868889) (lf 8120868889)) (node (lf 8389615675) (lf 9395896332) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 13087604776) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 92369446043676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 105012487553032) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 16375513124) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 120959835799626) (lf 7158066364012550996100)) (node (lf 1335331) (lf 1080969474624847936) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 8855364989270316662824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722712109) (lf 12819251250) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 15944059559947) (lf 3539291) (lf 15944059559947) (lf 15944059559947)) (node (lf 6862972516324592599178) (lf 8264898028930557345808) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605361344659) (lf 12482936890) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 630578717038575624) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 89620666875928) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1116987273641295896) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 8265105220901695832128) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 1098959680723779604) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280076) (lf 927836092177694764) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557187757) (lf 7084387479601361141788) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925315) (lf 76972189581324) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 103365233573926) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 7748515317645549535288) (lf 13221666949)) (node (lf 56628003282983) (lf 123156241842260) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314800843) (lf 102266124582956) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517101) (lf 778320) (lf 16980517101) (lf 16980517101))) (node (node (lf 95117487743109) (lf 3424615) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532865973856059404) (lf 7084387473004291375120) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6241820741) (lf 136353267253326) (lf 6241820741) (lf 6241820741)) (node (lf 136355885498596) (lf 97865662087176) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10470203538) (lf 117658683621400) (lf 10470203538) (lf 10470203538)) (node (lf 31339772715033) (lf 963870381587218456) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718556701) (lf 9150566958536455831630) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653501) (lf 7748461254658811691028) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730829) (lf 13087801408) (lf 121508719730829) (lf 121508719730829)) (node (lf 532543) (lf 981870486714220572) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 122605478903828) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 97867943788586) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 1135026963804553306) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062970471896088716) (lf 8855364991469339918380) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194319) (lf 1062947375842844722) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 3342709) (lf 11745239183) (lf 11745239183)) (node (lf 11142328850567594819598) (lf 9298122862643030704144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116164807) (lf 138553095848026) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 8117513223126915891208) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31337759301641) (lf 819744752848519196) (lf 31337759301641) (lf 31337759301641)) (node (lf 136351858475176) (lf 119852807913496) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 1117024657037197396) (lf 778331) (lf 778331)) (node (lf 974943) (lf 91264834125860) (lf 974943) (lf 974943))) (node (node (lf 1319067) (lf 16643981379) (lf 1319067) (lf 1319067)) (node (lf 869299194305118368) (lf 7084324435803647606824) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1974503) (lf 1062954525352886292) (lf 1974503) (lf 1974503)) (node (lf 3424531) (lf 103366038880306) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 108864805060676) (lf 1204357)) (node (lf 4362346521) (lf 102265520816186) (lf 4362346521) (lf 4362346521)) (node (lf 1876165) (lf 819747496795750440) (lf 1876165) (lf 1876165)) (node (lf 16040960235) (lf 129749620613156) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 3211601) (lf 2885804043) (lf 2885804043)) (node (lf 58827831894059) (lf 1116971880478343184) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513262256791076880) (lf 927837186387722286) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986913395) (lf 122609103142986) (lf 7986913395) (lf 7986913395))) (node (node (lf 87970662170764) (lf 10939924496) (lf 87970662170764) (lf 87970662170764)) (node (lf 1089973376620322978) (lf 981877083783626776) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 927847081992372288) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 7305739392490930634764) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 92369916166184) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 94568469331996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 14966390792) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 990895278289027108) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483101701) (lf 3440943) (lf 14764703824) (lf 2483101701)) (node (lf 417827) (lf 113262784577614) (lf 417827) (lf 417827)) (node (lf 1613961) (lf 1080956277062533160) (lf 1613961) (lf 1613961)) (node (lf 13429734148749317144620) (lf 12819333180) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887580933094851559428) (lf 3342685) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 774698306382430224) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970752647314) (lf 113262583201856) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867109) (lf 81372987424776) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 107213926793240) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 12482723864) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 9298239982621621616704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 93468420816916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186381) (lf 1008913530458210348) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021037) (lf 7600923335263932383260) (lf 139100906021037) (lf 139100906021037)) (node (lf 1597603) (lf 12818939916) (lf 1597603) (lf 1597603)) (node (lf 17248952513) (lf 120957419880486) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 9002893916859104002108) (lf 4764803079)) (node (lf 56628540203047) (lf 136352529055828) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713357) (lf 119858310889516) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 14765514844) (lf 15906676909) (lf 15906676909))) (node (node (lf 11611021453) (lf 3244397) (lf 11611021453) (lf 11611021453)) (node (lf 130304812884109) (lf 8855301925681393827856) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704818709) (lf 15033172052) (lf 5704818709) (lf 5704818709)) (node (lf 8121147447) (lf 108860778528776) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 123156241842200) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 1135009369000722456) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305051) (lf 9150666037728258162766) (lf 15101305051) (lf 15101305051)) (node (lf 139104127525053) (lf 9002857866071852417044) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414157133615939724) (lf 1597524) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1581247) (lf 1134992876326518812) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 9932890132) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 108863060230186) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 22541666230281) (lf 22541666230281)) (node (lf 22542605918217) (lf 1117015863829921888) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 1080958476085788716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 1004418178241675324) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 3187075) (lf 11745222791) (lf 11745222791)) (node (lf 131403384938639) (lf 9298167898639304491024) (lf 131403384938639) (lf 131403384938639)) (node (lf 999917328870719638) (lf 136355548954736) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131065) (lf 666609716033650700) (lf 8121131065) (lf 8121131065))) (node (node (lf 3825410057) (lf 89620667334684) (lf 3825410057) (lf 3825410057)) (node (lf 33539064487979) (lf 981902372551442456) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 9298140915524447191126) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 909820588183601188) (lf 2105591) (lf 2105591))) (node (node (lf 1826977) (lf 837769597188259894) (lf 1826977) (lf 1826977)) (node (lf 1153027620231119008) (lf 8264916056523206393896) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16712081637) (lf 122606686879780) (lf 16712081637) (lf 16712081637)) (node (lf 3277077) (lf 107764488110136) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 120959433146436) (lf 1204359)) (node (lf 6510092321) (lf 1080966176089964602) (lf 6510092321) (lf 6510092321)) (node (lf 12027664488512300269574) (lf 7600923341861002149928) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 860288695038050342) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3277139) (lf 10403029131) (lf 10403029131)) (node (lf 96218878664843) (lf 7084252365015470014480) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033618231379) (lf 1135002771931168814) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 1099000918181838922) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 864780748316999696) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 11543085080) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 8855365002464456196160) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250203) (lf 8707709956493916209164) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237069837) (lf 1080956280485314600) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311931) (lf 105563585773596) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 909832137216704520) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 129749620490276) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3162419) (lf 129756465823826) (lf 4630618117)) (node (lf 55528357437477) (lf 1080977171206242382) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500754599946) (lf 9150548923247225389096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 13154115652) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887652997286160605188) (lf 3473761) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 59926403964965) (lf 113259361976336) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852433491) (lf 131954281152576) (lf 7852433491) (lf 7852433491)) (node (lf 13724918087124272316500) (lf 828737101985251336) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 46731190542357) (lf 100066497314840) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 14362001432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 1008919572671791182) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245757) (lf 9932767252) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914654638229) (lf 11678277678) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472861) (lf 9150449837458353291292) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 122604942393356) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 8707691956389057855526) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 8117513256112264724548) (lf 9597689991)) (node (lf 96218610196615) (lf 1080981569252753494) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611397) (lf 138550008840236) (lf 15906611397) (lf 15906611397)) (node (lf 7584211051) (lf 15838576735) (lf 7584211051) (lf 7584211051))) (node (node (lf 6346382602072256233604) (lf 3408241) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763674252) (lf 963849490866536464) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327672045589) (lf 119861129461846) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 120955406614536) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 136350381572120) (lf 12282159251) (lf 12282159251)) (node (lf 11511308769138242289688) (lf 1116998268757737496) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 14832853149) (lf 1080981565829988436) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513899808129212) (lf 9002893894868871446548) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270351) (lf 14631329882) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 9298140883638609985564) (lf 1581121) (lf 1581121)) (node (lf 1892551) (lf 860288693830090772) (lf 1892551) (lf 1892551)) (node (lf 3293453) (lf 120957688315946) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740061028098951421956) (lf 3227975) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1333096278779019272) (lf 1117024662070427760) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 113813078204559) (lf 9150548925446248644652) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 945863680263340100) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 1071961176664227982) (lf 10469212184) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510272597) (lf 864791189650931766) (lf 6510272597) (lf 6510272597)) (node (lf 16712130745) (lf 91268860657676) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107144219) (lf 981891931620196380) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 1135024762163740696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321745) (lf 9298167939321234718810) (lf 6510321745) (lf 6510321745)) (node (lf 2056439) (lf 12616957988) (lf 2056439) (lf 2056439))) (node (node (lf 1826971) (lf 100066497560630) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 95668786282536) (lf 614467) (lf 614467)) (node (lf 1876137) (lf 1826852) (lf 1876137) (lf 1876137)) (node (lf 3375389) (lf 115461069619256) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 108864268189756) (lf 155653)) (node (lf 8191210140627507527822) (lf 1008913531129298998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728707) (lf 113260972589096) (lf 1728707) (lf 1728707)) (node (lf 1117024664420122792) (lf 122608834625572) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 9731907717) (lf 3195211) (lf 9731907717) (lf 9731907717)) (node (lf 101166412513416) (lf 774698303697911824) (lf 101166412513416) (lf 101166412513416)) (node (lf 1071978770998018190) (lf 9150666019036560490540) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242064) (lf 909835982755938374) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389081661512728584) (lf 3506559) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11289920813158002606098) (lf 1134992876326060056) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120885273) (lf 9150449853951027707962) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315284664) (lf 101164465455116) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361547) (lf 1134996726765027356) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 1135039055815114776) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752589668512) (lf 630578720997998600) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023615) (lf 14093533220) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597579) (lf 3309867) (lf 129755660517446) (lf 1597579)) (node (lf 15100813457) (lf 963875884313002048) (lf 15100813457) (lf 15100813457)) (node (lf 13893165191) (lf 9298023796645367906344) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 1004418177033715754) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3440987) (lf 13624500363) (lf 13624500363)) (node (lf 129205167055019) (lf 92368640737296) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361377491) (lf 123157516910646) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 1098993770618060882) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 1080953530431176720) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 963864884028997656) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139091) (lf 1116998268757901376) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 828743699055018004) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85835946946058649289785356) (lf 819749701120606252) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311917) (lf 131951865233436) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892547) (lf 1062954524547579912) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 8707628905994274553894) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000343173) (lf 3473719) (lf 8117414167024857743410) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 117658683621460) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893197963) (lf 9298167911833444024360) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091621) (lf 14966931530) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537246859) (lf 3260771) (lf 10537246859) (lf 10537246859)) (node (lf 59927477723173) (lf 131951059927056) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135158341) (lf 119860592590926) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 8707610875103090622472) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981046451145187332) (lf 113260637044760) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35737953558569) (lf 16912449560) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057749) (lf 9150548944137946316878) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 6936804515414115024916) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386137229) (lf 12483584058) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808194401632412) (lf 8265069172313467502620) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1941733) (lf 1062972117002059788) (lf 1941733) (lf 1941733)) (node (lf 3318163) (lf 8707745999584586399782) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 9003002015344788996178) (lf 13355835527)) (node (lf 6715398561535624495238) (lf 1008926176385433690) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120959836651660) (lf 8855301941074556616748) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449731119) (lf 882810542271004722) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 3178869) (lf 5301985295) (lf 5301985295)) (node (lf 61026049810471) (lf 1134986279256752144) (lf 61026049810471) (lf 61026049810471)) (node (lf 7986667591) (lf 123159932829786) (lf 7986667591) (lf 7986667591)) (node (lf 16577781975) (lf 9002839845076273135624) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 774708756574732316) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565532897448) (lf 1008919572671741976) (lf 105565532897448) (lf 105565532897448)) (node (lf 16980353181) (lf 1080987063388209236) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 9003001981259928535060) (lf 1056863) (lf 1056863))) (node (node (lf 778263) (lf 16107724912) (lf 778263) (lf 778263)) (node (lf 11806492703664705568800) (lf 9298275991627431346204) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 1004413777510744084) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 990885382684540970) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 120958896275516) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 864793393975787578) (lf 4362346525) (lf 4362346525)) (node (lf 1459221259480481796) (lf 136350717116456) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 14965932068) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3359055) (lf 1138699) (lf 1138699)) (node (lf 58827026571307) (lf 963849490866044944) (lf 58827026571307) (lf 58827026571307)) (node (lf 62127843434513) (lf 136351119769646) (lf 62127843434513) (lf 62127843434513)) (node (lf 17248952557) (lf 990900776048754758) (lf 17248952557) (lf 17248952557))) (node (node (lf 720655664502898824) (lf 734172510832263184) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133602945163411) (lf 864783491727163416) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120967193) (lf 8265105217603160948794) (lf 8120967193) (lf 8120967193)) (node (lf 8255135803) (lf 120955675049996) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 819747502097350696) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 7084306414808068325404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827459) (lf 74773166325768) (lf 827459) (lf 827459)) (node (lf 2105473) (lf 846777889042399268) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3457325) (lf 129755928952906) (lf 1089541)) (node (lf 303139) (lf 1116999922857476160) (lf 303139) (lf 303139)) (node (lf 1630405) (lf 9298086847040151207976) (lf 1630405) (lf 1630405)) (node (lf 68727060930661) (lf 14966734898) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 24740152582155) (lf 3178845) (lf 24740152582155) (lf 24740152582155)) (node (lf 8633913991695816810658) (lf 8855193839290336739344) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1089990970954113218) (lf 123157785346106) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 76974940848136) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 107212852920344) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 11677319192) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 9150548936441364922432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 91269397528596) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86322065875085) (lf 963864889196724268) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187741) (lf 8855274910680699322396) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925283) (lf 122604942032908) (lf 1925283) (lf 1925283)) (node (lf 17249018081) (lf 107763280150566) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 882786900221427845) (lf 3277113) (lf 9002893914660080746552) (lf 882786900221427845)) (node (lf 30239321546759) (lf 123158389325908) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634058124478159274122) (lf 105564659515436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091565) (lf 1826896) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9731940485) (lf 3506535) (lf 9731940485) (lf 9731940485)) (node (lf 103915460059277) (lf 7600923328666862616592) (lf 103915460059277) (lf 103915460059277)) (node (lf 7852499029) (lf 138552290541646) (lf 7852499029) (lf 7852499029)) (node (lf 138554908754148) (lf 101164197019656) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10000416900) (lf 117660831105048) (lf 10000416900) (lf 10000416900)) (node (lf 66524279136297) (lf 1008906378532012056) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839492374438441861204) (lf 9298140911126400680014) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664527069) (lf 9002839851673342902292) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6936696433977169445004) (lf 13825761358) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516155) (lf 1008892084881096732) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 747678908379611156) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 101166478721066) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 1135026965952036954) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137633420) (lf 9298086849239174463532) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194287) (lf 1004410481391730744) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 3252619) (lf 13892722831) (lf 13892722831)) (node (lf 96218744414351) (lf 8265123208911926280208) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 131956428636256) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 9003001974662858768392) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 837759151358033948) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120780456) (lf 123151745450008) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778327) (lf 1135039055815114836) (lf 778327) (lf 778327)) (node (lf 909407) (lf 1062940778772611108) (lf 909407) (lf 909407))) (node (node (lf 1319063) (lf 16644595832) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151800) (lf 7600833269868454576168) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2040039) (lf 1062930883168428052) (lf 2040039) (lf 2040039)) (node (lf 3490067) (lf 107764085456946) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 111063828348996) (lf 1335429)) (node (lf 6509830169) (lf 981886984287633466) (lf 6509830169) (lf 6509830169)) (node (lf 1613957) (lf 9150404808059149271080) (lf 1613957) (lf 1613957)) (node (lf 16846266603) (lf 129757338239012) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033517067) (lf 3244369) (lf 5033517067) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 1134986279256260624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513271052884099088) (lf 963865983540953134) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7852679251) (lf 1004418179181199434) (lf 7852679251) (lf 7852679251))) (node (node (lf 87970662170760) (lf 13087408144) (lf 87970662170760) (lf 87970662170760)) (node (lf 1089971177395601554) (lf 1008898681950502936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626206978131) (lf 7896134310629814681664) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980598971) (lf 7453313345080875483148) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 963862690173468712) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 774704903452196892) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 860285394489851912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 1062952873400696868) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 15838576720) (lf 4630585349)) (node (lf 1368227) (lf 981897979403911246) (lf 1368227) (lf 1368227)) (node (lf 13289160840) (lf 1116985074618368040) (lf 13289160840) (lf 13289160840)) (node (lf 13429788193594314407980) (lf 12617244732) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9887652990688889487364) (lf 3318163) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1417261) (lf 8855211853688846254096) (lf 1417261) (lf 1417261)) (node (lf 8929206034056095482002) (lf 12885590080) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 6789068426640514777096) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 1335320) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 12885426200) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 9298276011418640646208) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 101165002326036) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230797) (lf 1080958479508570156) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021021) (lf 864776895999770652) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 14966423564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248821441) (lf 129753513033766) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617368583) (lf 3473723) (lf 909830484191166524) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 138551552344148) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611403) (lf 123156845821996) (lf 15906611403) (lf 15906611403)) (node (lf 16980484269) (lf 14764728412) (lf 16980484269) (lf 16980484269))) (node (node (lf 95118293049477) (lf 3342701) (lf 95118293049477) (lf 95118293049477)) (node (lf 103365704237196) (lf 927820693713305616) (lf 103365704237196) (lf 103365704237196)) (node (lf 7852433429) (lf 16107044948) (lf 7852433429) (lf 7852433429)) (node (lf 7986798647) (lf 111059801817096) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691192343) (lf 123158389325848) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 105558753935384) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218715) (lf 9298239990318203011150) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131228) (lf 882786896194338836) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414155484147122316) (lf 14362632278) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564859) (lf 8043744272225569259548) (lf 1564859) (lf 1564859)) (node (lf 13208400242012120989734) (lf 14966489108) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3440907) (lf 111062083518506) (lf 3440907) (lf 3440907)))) (node (node (node (lf 9739988966106397196292) (lf 3342661) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31338833174537) (lf 1117015865977405536) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 1116987273641623596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 1062952873400983612) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 3219847) (lf 13892706439) (lf 13892706439)) (node (lf 855780147877691534) (lf 9150666003643397701648) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108007568553951382) (lf 138554572243056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515448) (lf 9395535884) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 84626873552489231146975240) (lf 107212853379100) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 32439015923739) (lf 1008923970718318616) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 8855446079352376918102) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 93463857414180) (lf 2105583) (lf 2105583))) (node (node (lf 1269911) (lf 864791194952532022) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 8855211866882985787432) (lf 1597507) (lf 1597507)) (node (lf 1974501) (lf 122606955348004) (lf 1974501) (lf 1974501)) (node (lf 3293461) (lf 108863999754296) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 129755526299716) (lf 1335431)) (node (lf 10805813393) (lf 1135009371618508858) (lf 10805813393) (lf 10805813393)) (node (lf 12027736546106338197510) (lf 864783493069537320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 1004413778718703654) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3293523) (lf 11476770955) (lf 11476770955)) (node (lf 129204361732267) (lf 7600761199080276983824) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222141603906) (lf 8265123225404600696878) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 122609640030288) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 927831143100301328) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 819749693805658136) (lf 31339772796967) (lf 31339772796967)) (node (lf 104575551798932480008470554) (lf 9298086860234290741312) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250171) (lf 882782498147827724) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 1134999476013858856) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 113260167282716) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876163) (lf 909801897895477256) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 134148203872292) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483200005) (lf 3309875) (lf 134154512400466) (lf 2483200005)) (node (lf 10773096719422698307588) (lf 1080977173353726030) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12175328513094792527882) (lf 8265123222106065813544) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 14966882372) (lf 16175177963) (lf 16175177963))) (node (node (lf 86321394720907) (lf 3490145) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538124898317) (lf 9664364560) (lf 33538124898317) (lf 33538124898317)) (node (lf 5704933397) (lf 136352327729216) (lf 5704933397) (lf 5704933397)) (node (lf 13724936101522781798484) (lf 74772159692808) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182728842672787832836) (lf 107214597963800) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 14630469656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 1080977167783460942) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 115458653700116) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682645) (lf 1008913530592428078) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100905906333) (lf 9298023790048298139676) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693605) (lf 945832893937762316) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 7231970444888118886438) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 9002956971651933814852) (lf 10134560903)) (node (lf 127005338443943) (lf 1117010366271782998) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832672909) (lf 7084369473998944649260) (lf 14832672909) (lf 14832672909)) (node (lf 7584211047) (lf 15839518828) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 1062952877763674252) (lf 981863889644453904) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135043605) (lf 123159664394326) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 129751499767816) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 136352529055768) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719529) (lf 1135012667535654936) (lf 106115288719529) (lf 106115288719529)) (node (lf 139103053766813) (lf 1135024762163740756) (lf 139103053766813) (lf 139103053766813)) (node (lf 9335178535360133824700) (lf 990873288056635412) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 778273) (lf 15033720928) (lf 778273) (lf 778273)) (node (lf 11806208975238779568160) (lf 8855446047466539712540) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892519) (lf 828743701672427540) (lf 1892519) (lf 1892519)) (node (lf 3326221) (lf 129753781469226) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92918464454791) (lf 3260743) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335497) (lf 1135039058432458864) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532684431) (lf 8265123224305089069100) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 1004418178778546244) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361898509) (lf 3539325) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959233624260750) (lf 837755296490422296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120885333) (lf 9150449851752004452406) (lf 8120885333) (lf 8120885333)) (node (lf 17249018101) (lf 93467883945996) (lf 17249018101) (lf 17249018101))) (node (node (lf 3959644179) (lf 1008895937198424092) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648939) (lf 1008926169741606936) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095471648) (lf 9150666047623862812768) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 13153894436) (lf 2056431) (lf 2056431))) (node (node (lf 1237135) (lf 107214598209590) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 783718699776720936) (lf 680003) (lf 680003)) (node (lf 2040049) (lf 105015306240036) (lf 2040049) (lf 2040049)) (node (lf 3391773) (lf 120958627840056) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 111063291478076) (lf 90119)) (node (lf 1318945) (lf 1080963977066709046) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 11274977320) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 111057050353700) (lf 1925227) (lf 1925227))) (node (node (lf 11342520453) (lf 3244363) (lf 11342520453) (lf 11342520453)) (node (lf 1400875) (lf 9663873040) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 105564793733166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723024) (lf 1004413780866187334) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10035389081661512712200) (lf 3539327) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11289920815357025861650) (lf 774711497837576216) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120967253) (lf 9298023806540972556346) (lf 8120967253) (lf 8120967253)) (node (lf 2056315) (lf 103363488743436) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 774711505823563816) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393243) (lf 1135043453861691416) (lf 138001394393243) (lf 138001394393243)) (node (lf 843877) (lf 860268901815189512) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 14764703780) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3326251) (lf 134153707094086) (lf 1335443)) (node (lf 15101075617) (lf 981890282822516800) (lf 15101075617) (lf 15101075617)) (node (lf 15503909063) (lf 927833887852838952) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 1062942977796333610) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129204361715851) (lf 7600815242275805528080) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953375891) (lf 136351656640566) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 1099000918718709842) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 1116982327450206224) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1008900880973791256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 1135012667535818816) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889492573) (lf 81369229459476) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85837127537679366701088780) (lf 837764099630121004) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 136349911810076) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 1062924286098661384) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 97867675353126) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 7231970454783723536440) (lf 10000375941)) (node (lf 1368103) (lf 117660831105108) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 95669054717996) (lf 15772377291) (lf 15772377291)) (node (lf 16175177957) (lf 655423) (lf 16175177957) (lf 16175177957))) (node (node (lf 11610988683) (lf 3309923) (lf 11610988683) (lf 11610988683)) (node (lf 59926403915789) (lf 136349106503696) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734814781461) (lf 123159127523406) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 93467615510536) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85771907383428) (lf 113262784528408) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558553) (lf 864791188308672536) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555767837) (lf 9298122896727891165262) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719037) (lf 7231952420594004721684) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572181645) (lf 13087752250) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135011022429847708) (lf 8855364982673246896156) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 2007269) (lf 1099000914021089292) (lf 2007269) (lf 2007269)) (node (lf 3326211) (lf 8707773021182350671910) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707362447522) (lf 1080983768276009050) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129755929673868) (lf 9150449846254446313516) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194347) (lf 1004413779524010034) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 3277173) (lf 9731956875) (lf 9731956875)) (node (lf 11142112669538808283150) (lf 8265105194513416765456) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839052823) (lf 131956025983066) (lf 5839052823) (lf 5839052823)) (node (lf 16577781943) (lf 8117414143935113560072) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 10940022812) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120780456) (lf 1117005965339246616) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1135030266232520860) (lf 1117015860944044116) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007727) (lf 11140382756) (lf 1007727) (lf 1007727))) (node (node (lf 778255) (lf 16643981347) (lf 778255) (lf 778255)) (node (lf 106115557171361) (lf 94569274638376) (lf 106115557171361) (lf 106115557171361)) (node (lf 15503777959) (lf 122605479264276) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 1062942977796210730) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 129754989428796) (lf 1106053)) (node (lf 6509830173) (lf 927843788759089210) (lf 6509830173) (lf 6509830173)) (node (lf 11953940565910645915652) (lf 138549740404776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 115461539381284) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3490127) (lf 2885787659) (lf 2885787659)) (node (lf 32438613270539) (lf 1008885487810838544) (lf 32438613270539) (lf 32438613270539)) (node (lf 62128917192721) (lf 819750795330633774) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541484) (lf 1062958370959122502) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 720655664502898824) (lf 756694357259911184) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213598867) (lf 92364614205464) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549291054145634328) (lf 9298239979323086733370) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980599027) (lf 129751768203276) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 837761900606865448) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 756690504942682140) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 122604673597448) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 101160438923300) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3359023) (lf 134153975529546) (lf 872488965)) (node (lf 319523) (lf 1135012670153392192) (lf 319523) (lf 319523)) (node (lf 13356277897) (lf 963862685006069800) (lf 13356277897) (lf 13356277897)) (node (lf 68727060930605) (lf 12819300408) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 15944059559941) (lf 3244381) (lf 15944059559941) (lf 15944059559941)) (node (lf 8633859947400709554314) (lf 9150341744470226436112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981902380672499858) (lf 136351925076026) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056519836713138) (lf 8707493781512778776584) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 92369915805720) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 95663149137944) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 8855446067257749012544) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 6789149498030877360148) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186389) (lf 981879287706239020) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472891) (lf 9150422815860589019164) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990851) (lf 860280996711710732) (lf 1990851) (lf 1990851)) (node (lf 17249018049) (lf 11140726822) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1105927) (lf 3359035) (lf 990893079265935416) (lf 1105927)) (node (lf 56628540153895) (lf 131952334995540) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832722117) (lf 113261241024556) (lf 14832722117) (lf 14832722117)) (node (lf 16175177901) (lf 14094426194) (lf 16175177901) (lf 16175177901))) (node (node (lf 95118293082253) (lf 3539303) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884139) (lf 864770298930003984) (lf 130304812884139) (lf 130304812884139)) (node (lf 6241820693) (lf 14362001492) (lf 6241820693) (lf 6241820693)) (node (lf 138555110105316) (lf 103363220307976) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 85771907383428) (lf 119857706909720) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136281) (lf 1116992771199516696) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839366271999406669852) (lf 9150593980134220103758) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104664527037) (lf 7231970434992514236436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117288054694580748428) (lf 13826023502) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516151) (lf 1080949679992766492) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 860280997248581652) (lf 16443547845) (lf 16443547845)) (node (lf 3260681) (lf 103365502009386) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 1080987066810892384) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 963864884029325356) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 1004411580903374904) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971431) (lf 9298140877041540218896) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164759) (lf 136354475212896) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147509) (lf 666609713080860684) (lf 8121147509) (lf 8121147509))) (node (node (lf 1677893641) (lf 864780749122306076) (lf 1677893641) (lf 1677893641)) (node (lf 136352328261800) (lf 131948912214040) (lf 136352328261800) (lf 136352328261800)) (node (lf 778319) (lf 8265123247394833252438) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 11408850980) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319055) (lf 16912769148) (lf 1319055) (lf 1319055)) (node (lf 9445602264933595545760) (lf 774711500521963560) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16711999657) (lf 1098983322371915796) (lf 16711999657) (lf 16711999657)) (node (lf 3178773) (lf 11946033202) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 13153992772) (lf 1597573)) (node (lf 4362346513) (lf 1008908582051905594) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 7084387486198430908456) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 134155384815652) (lf 15906726091) (lf 15906726091))) (node (node (lf 80396297311661228071944203) (lf 3162451) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90068884532266470469812234) (lf 85771570872336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1513271053890756624) (lf 1008901980485746734) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7852679219) (lf 1062960575552520266) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662154376) (lf 819744752043212816) (lf 87970662154376) (lf 87970662154376)) (node (lf 1089973376418857106) (lf 1116985074618007576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626206978123) (lf 8043708263219759530048) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 828739302619283468) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 981877088682983464) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 783712102706954268) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892581) (lf 860288693024784392) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 107757508788260) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409392645) (lf 3506479) (lf 16375513168) (lf 1409392645)) (node (lf 1400995) (lf 1008919577168183374) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 1134999473396285480) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 14966816828) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652997286160605194) (lf 3375457) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 33538124898341) (lf 9150359758868735950864) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241820755) (lf 117660629778496) (lf 6241820755) (lf 6241820755)) (node (lf 112434676557187077582389332) (lf 666607517010395144) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7748434236364146507923) (lf 548888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 13825064984) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 963883575726997582) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 103364025614356) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730843) (lf 1135001675037114412) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557073053) (lf 8265006121918684200988) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 882810539720867852) (lf 1876069) (lf 1876069)) (node (lf 9482761497348356702400) (lf 134151559610406) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764852231) (lf 3506491) (lf 990895278289190972) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 1008923975214694486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832722061) (lf 131952938975276) (lf 14832722061) (lf 14832722061)) (node (lf 9298240007368016167084) (lf 14967079004) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988677) (lf 3285391) (lf 11610988677) (lf 11610988677)) (node (lf 129754989961386) (lf 9150512881256066826256) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672045637) (lf 16643981396) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 9127460872) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 131952334995480) (lf 5838675991) (lf 5838675991)) (node (lf 66524279021593) (lf 963875879145439256) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890977949) (lf 981902372551442516) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131196) (lf 7748515297854340235284) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414157133615890572) (lf 14362894422) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564855) (lf 8265105201110486532124) (lf 1564855) (lf 1564855)) (node (lf 1958119) (lf 860285395295158292) (lf 1958119) (lf 1958119)) (node (lf 3178765) (lf 11409162282) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061023700435124228) (lf 3162439) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31338833158153) (lf 1135030262339436640) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644899552838074382) (lf 1135001672419541036) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040714415) (lf 1004411581708681284) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 3375485) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664260774) (lf 9298239956233342550032) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553853078) (lf 138555109113976) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130805) (lf 846753699786424332) (lf 16712130805) (lf 16712130805))) (node (node (lf 1269787) (lf 963877533110681628) (lf 1269787) (lf 1269787)) (node (lf 67623924949035) (lf 1080981565829988376) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 9150593984532266614870) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 11945787428) (lf 2105567) (lf 2105567))) (node (node (lf 1269903) (lf 878307492667850806) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 9150359772062875484200) (lf 565315) (lf 565315)) (node (lf 2040037) (lf 1564708) (lf 2040037) (lf 2040037)) (node (lf 3326229) (lf 111063023042616) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597575) (lf 3424553) (lf 134153572876356) (lf 1597575)) (node (lf 12953329821) (lf 1135014320964337722) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504384708614) (lf 7896071247040891846696) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 12819185706) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3342675) (lf 13624254603) (lf 13624254603)) (node (lf 102815948431499) (lf 702640712344371216) (lf 102815948431499) (lf 102815948431499)) (node (lf 102157552558725185994768402) (lf 105565330604086) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 134155384815696) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422740499) (lf 89619862028304) (lf 3422740499) (lf 3422740499)) (node (lf 30239992635415) (lf 864785690750451736) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 963875879145603136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 990868890010124300) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 1135014319756378152) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860077) (lf 10469670940) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876131) (lf 105012487913480) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 1098999263142838308) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3326259) (lf 129757136912476) (lf 4630683653)) (node (lf 10773348923201055662114) (lf 1117005968225271886) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12175328519691862294538) (lf 9298140890235679752232) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507057873069) (lf 13289119814) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95117487743115) (lf 3514795) (lf 95117487743115) (lf 95117487743115)) (node (lf 59927477723179) (lf 117657408552976) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995625029) (lf 138551351017536) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250566740) (lf 1062924286098178056) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981046451145187346) (lf 107214866432024) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9076653869361651826838) (lf 15033171992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 1117005965339295822) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180221) (lf 120956211920916) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914654638221) (lf 1116999921649516590) (lf 103914654638221) (lf 103914654638221)) (node (lf 864795044787617948) (lf 927827290783072284) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7852564549) (lf 1004418175020449804) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 7453331373773036159014) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 9003002007648207601732) (lf 11208302727)) (node (lf 100616656707719) (lf 1117010368419266646) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906414733) (lf 819749695819005996) (lf 15906414733) (lf 15906414733)) (node (lf 7584211023) (lf 16376127604) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973575) (lf 3482023) (lf 1140973575) (lf 1140973575)) (node (lf 129754989961356) (lf 1008885487811330064) (lf 129754989961356) (lf 129754989961356)) (node (lf 1761367) (lf 131955757547606) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 134149546344456) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 138549404860440) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184567) (lf 113255335444504) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 1008926169741606996) (lf 16980386013) (lf 16980386013)) (node (lf 9445872510601273245884) (lf 1098959680724140052) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 221199) (lf 15033172035) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 9150593952646429409308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 1004410478975811604) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 134151828045866) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9731907719) (lf 3293511) (lf 9731907719) (lf 9731907719)) (node (lf 12416524455) (lf 1135043458626453624) (lf 12416524455) (lf 12416524455)) (node (lf 1071978770998051014) (lf 8855446056262632734764) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242064) (lf 990899676537126980) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 44531361882121) (lf 3359103) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 864776894657298456) (lf 1466419) (lf 1466419)) (node (lf 5839167513) (lf 8265123229802647207990) (lf 5839167513) (lf 5839167513)) (node (lf 141303956283577) (lf 6936741460621285212172) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107127827) (lf 1008913529384468508) (lf 6107127827) (lf 6107127827)) (node (lf 103916399648923) (lf 1080987063388209176) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752589668572) (lf 9298240000213807661152) (lf 140752589668572) (lf 140752589668572)) (node (lf 2056415) (lf 13288128548) (lf 2056415) (lf 2056415))) (node (node (lf 1564823) (lf 963870386754863158) (lf 1564823) (lf 1564823)) (node (lf 1614019) (lf 100066832859176) (lf 1614019) (lf 1614019)) (node (lf 16712081577) (lf 122607492284452) (lf 16712081577) (lf 16712081577)) (node (lf 3473693) (lf 129754720993336) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p33199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46c60a51c5843e0fc28e1c7f511d1191631d86450b690bce3c582f30409470603585e7085546fe07980ef0055103e1fb840ea37b3cfc806819d1e1912c620284b09e6313542688f30a3770f6407590a8a373132482d480390d2200a8dbc71507193046285850709fa2dd2334c6690cce16d25a3cb4718222c341a48b0a98230d541a78c10968f0d5c1a68353168d46d62ee8604a367017c022808aa3633d9482f84c720c946be3b9877b0ea930561fb803f02823bb420744b18d5a12c25a7cc15169d46b62ba86e5084e13da8d5d01f1e86131c81e44b1826a12c267ec4030c4616d2611c5a5003e09aa1c7c3d5071d209e42d8826982b308c1a883471829308e611834b19f92d3e5a78b17068a2d6a8d4c12b0965469e00b801f0115469602281492347006c04551a18eea184c3ad519f80be09aa8cec5730aea12b28cdc5e50bc21e2a8ccc29907190c161198304a32f0b2477a5195880a04ac25851938e2a0e3a875c7a521d546463d483eea31f101425847d1916a1f428c6c09b0056065420284030e261564296518ba04e40bc2389036a31308d42ee8266a13303841e786610f3a123c87b8687105f4264417518781c20baa8c2c21d076a15948c0439187aa0e428c1c3d50e2a0e428c0c18703a545fe31180a5056145f610e80cf02250bee1ec82faa2f70f4c10f83eaa2f30bdc8bbc6750ce216d2205c3f708150a5e118808f052d16163d8858487e71ed41f951759d9a03fc78251739e6a05bc7665171a2e245cc64f8355194d45ce1a3834f197945c65a18b3106922cd28b7c7910e6545b61ea869f0d460e4a3e2c3fb0c221f148b3516b807610428b4c3d50d3e1a8c1c651678462025414b44118b761042439c8b510e51fd645a87f49ddb21d43fbc85b0fed3bae110877f0ee215842c14ee99dd63bb42628ee8a2cb16842d18720a10f179c84351638b8a1774887516187a61ed411383eea2bf1ed42c1515d8f521d6a8adc48f0f3a456633091579176455646f88dd0d0d454e3da822707e1454633083d101c20ba246dc8f911f6236a8a7c0eb022545361dd914b8f520fc21f1c7930796086c1d283e2a29319843178684a28f1e541f051458ad21e74247857ca287088c1f8514187ee16ec206489b8b72226a89fc823101944f634b84d50236050418281170fdd44ee88787a30f1544e620085770aea10aa89bc225221544c63da9130a26b1bec381878aa26705bc26a81409077025414a411791e620ea088c11703de0442898c571044e1612897c0ed021d44b67be82731f5944ae09a84b4864f0f3c1935129806a103403a91278f9a21b2877c3cb21dd449601a840ca247100403280f7085544861959086a23f13ec2818b70a23b00ac847830d0679446e42e9119920220ba88bc16f222b3c8c1398f2ca22722e43fec8fb0ff9444684c888ca21f1c4438785b4a21b088c885c0eb022944267c18faf04e63b5a883c61b0cf109a611a8268a10f08d4843510587a61ebc1af83f2a2070f4c1f951018b8e1c0430250ff83be040a87ec4010446045403280ed085543ee0bd8520a1f3198434350f78cc2092417544838aee03dc24150f58ad2086c877857d21e7219445ec8bf117943c61118114a1df086c1f250ed87aa1c74875c6670f1543a62b983d50e3e1e2a873c6ad026a0c520ebc69d0b6a1b6c36541d583aa07ac0eb50e589ba046c0a150e38ba6016420f50e1a0e6437e03b90dd901e1f3647a87cca1b719b434750d9858a091286bc047038a053a86ac22d101a090a869c8d3102143463dd886aa19f08b401c82c70489433630782c10c65432e1c18204a193103431b90c790de234e47688d2a18b06fc08580daa1871cac35e47c18f82239c35e50c18dd2058c19e4883910623cc4354241807608c415c85c3048142fe2df803f09ba104285ec4c9023a050a85dc5c1048942e6374816309e942de0a190b590261fce46b87f2a16702e4858c88311e61f5a857c6f70dfa1e2a856c66b0d1d42ae0f781ed05f61e0c19f50a98cda0bea0a8c7130a61052e0a880130295429e04e80da8c7315c42c246358bba09fc198806704d5162631c85890c69429684f8146a147183431b50a18b6a19e434f878aa13f049c0928204890719dc241509d87b20be23afc5770cee121a3aec75d0ee21d7a83cc23920f120762bb84828f931f2440e487f916a21fa84dc76f0d0e23fc84cc90111b121de47988828f771eec43b4f738c1e18347b9482391e6208a84bc7bd1109226e395863690f31f0444d47bd8f7a21e23e2c43d0f8a2092444c42d20410bd61ec82f48f8b1f14444481991e6206284ac12b029d424e45d87e591be1f92848c15d02c200aa847c15f02b600aa1f8c3d307e1423638981890a61422e0708104a1131714347508780d609aa842c5730882120a841c3ad043e0fc2840c84f120223da041c3cb07c501f603e808300551b3e05881008d931b3c2cd86c8a0ff3bf41638fdca0fb3bd47c482c11edd41ee1638f1096f3142428384fb16f141e609486a3062941de0f681f503a541d60f781f703a541ce1168240a0e308d42d1830b04d941be031806704093bbe023814e9d5712e42658f609d533aac754802f00663bba754ceab1d6200e47544eab806200dc01e8eaaa0db0b2415f8efca0d716c42d78081010e00aa834c2bf058a3dba833c21b07c1) (ReplayFast.packedGroup 6 0x22e445d88cd119e1cd43b38684a4631e7c0414107820e01cc5a1522f81da044a916c11301ba03ac646866105120ba2915c2210b0548a63f38864a44f03ac84e5225905a218a911c7a10105444e8a2911303554886245848f19e6332c32590aca43f15f445e8836a43b03ac900521b8f42020c879d0f30af948660718472a38303b48e052178a8e335a90ad1c90d7d43ee5a190fb239633ba909c7130a65484643388e2a41f14dc2bf51eb844a160a87dd0fb168630349058227197a0dbc8f5520d89a23fca905c55f0b0548260ef837aa40f05ec38492058936147a901c8bd11c14806336909ca3ff32348fec677213947ee33282eaa3f322e446687fd116e213c1ca83ab195e05e4385837b03561cd414380a90c4e0b628fbced109a23b7a8edd1db0d0d47d63f287fea3e721e443851f18e6a233445c43f387a60fca8f7c0d1039d47b61108638904f209c40251eb86a23de28f4c18919d11fb602d805d04091f0e3e187eca3cf171430251e583d2231a8f1c1030d0a476e3f488e2a3b319ac24251cb8a12335a8ccc0190115465e2df91ca8b2b232c2ca518d8b8a46d28c3c54519ad45e621084f691bf1c2446f51638c7233ba8afc0e3020943ee87d86c919ae3e2c26684d51f0e072479151499efa16fc7c55147898a3ce289ec64f21b544ce33682f6a25321644605125826a1ab418b511d8cda239a87dcba71686052c8ec8f22a1eb003c00d814ea1d71ccc2dc8734a1cb07ec8c642f387b20bca864c3d7223943161fb90c885f308d417c50bb87b245e2855c2332279422e1fb9128a0cf00c48994b4f8f2245225a3c5c12185241e1e590f48d9f082c3674905843e476a481c71121d51f1604a87c492030b148cb48ff87a2461a47dc3d9233123e65a38b4e91eb15c48af48f3846a458a477c3cb228d10461fb841091db0fdc892483b8c2220ea473c7b30d1d237e2b590fa91bb07c485548d7807a42ea45fc043218922d601f90e4847b08b411e43e587960f92174c3d105d10a5611882949153085c845457d8ad215f220cc3f90831107e1fc841e86530f3c1944255845e095212bc22f04ad0bae1e882ea85cf0f44173443d87f610f2121c22d048508fe116823e848b08b4122430784660c1a181c233060521a61e5906687c30f2c1f043df87960f7a1eec3cb07b910361fb840c88130fdc20444a187fa128220dc3f9083510761fc841c893b0ff424e449f87fa127a28ec56b0a3914862b5852088e715bc239451b8ad6146a3f5c8690fd5219e434886690b321a442c484990d2212241cc86910711fa643487e883d322fc0f44123917e048a400c8bf1001223e45f888e90b722fc45447e7917e1f9a006c85b0019205e42d88168fbb216c3ee47d390b61f4a41fc85b107d1f0e45a87c28fb722d43ed489d916a2272467c8df11b920d646f8834905b237c416482191be2082461c8ef11851f1e47787c6919b23ec47c485191f62142415c8fb1055231648088c48fab24043ea48a39202228a446c9011119213e480884e9083240442048cb91ae239a458c8d71161228646b88a0909b235c42648af91da22ba44ac8ed1129221e47688868fb323b43ec489391ea224a404c8f310111ee647987b8912f23cc44b476f92061dba464c9070edd231e482876e918b23fc3b745d5919e1752461c8cb0ba9202e46685d48b2b23142ca480991861652402c8c90b291fb6463859483d320240f447eb901607a23eac80503d1048e3f681228f8f1fac09140978faa025a006c7c700191f0e3e1800c8f7f1efc00647b98f72003286cc22d0b7243621bcc3cd06f10dee1e6837a8a3f15ac28f44778ade11da23ac56f08e910ee1fd843a887f0fec21f443987f610e2251c3fd09453aae2698eaaa36f0f548db41518ae605422c2c5710b0946461e9919087e7089c1f951a18efa46828cfc235233d33f611b8cfca3270f548c9518581a246128d4c405235144862f39120a28b08648a250ef8f4243ba8b3c61122cd4786111914ea2571ab489550bf87ee42fa867c5bd219d438e1fc90e2a1530f64854508d8aba423217bc3d905ed0bf61ec82fc890f15dc24342ab846e0aaa157c237055d0ab611b82ac8a5b15cc296444d88061132240c577090111fe2bb847e890b15dc242433b87ae0cea19fc3d7067d0d061eb8340895b1014256439387aa0e4a1c6c3d507190e2e1ea838a84d708d41354267846a099a136c23504d90ac611b82b0862308e4188431584720c5225ac405096912be20284ae84cb08d413244f98aea13e227bc57509ed13d62ba84f486730f5c19c433d87ae0cf2841c3d521050c6611c8318862708e4189431784720c5a159c237056510ae200842a8967101425944f18aea13c2279c57509e50fb61e983ec87df0f4c1f743eb87a60faa8e0c66b210914d62b985348a6315cc298452f8ae614ba299c5730a6516062b885808aff15c42bf45838ae2160a8cec401238145fe202919c984708dc8bf45b38b66308a8a6c21f229942e62ba90b8a1cf08e487350c187ae430231ac2350c69477e2e386c6a3bb3e2c26e8f7ca3b703448a751d98276335a8ebc11523ab018c13447f991de1fe217cc26504d6178417c51d385ea03cc075808a900f201c0f451d18b8e18148e7c5a30d8d207e477881e908723bc42151cd80e63b328e5c6bb081e472643988e8a38f)) (q (ReplayFast.packedGroup 6 0x2c494640df81be041c8e5925b19dd05a617a82fb0ce20ac2083c10724f248f406f816919de2e9c4f58c59158e02c41058395091a332c2af884b197a0efc5a192350e2a335c432927702762004674817b0349212e06f816919de078e2af87a703c505a656380df109633cc3d29221158e037c4258cf30f4a192c8568ccb01c6037c2b48ba713d63164058820b072a040c3ef87e10fca1ff44319223197a0ebc6578b43079a05e43ea81690349212e5d3839513d6316490b884aa52b170c949c04125231024121928f902e21d2946c0e10512040c8a89289a2321f7a4f5d28913d548f691e8ba6a4b71e9c92d528ba11e0cfa4f5c9eb06b6041a92cc0e508e927ae06f89eb24931e9c92c523d9686335c0a5924893d70e546798ba701be0ee465e8ac7041a33bc90b88e48dab152442540df99ee2e9c91e8cef01be0f2462c89eb0da948ce38f853493d71524083839510962b1c11189eb0912332c875c08924d527ae1ca85490c5e1e4c10792330af9279e044910c9097083c24780b1228a444c45d81df0fca040a324c6490b69032e06580bf0055037e06f86d5a51233ca1bcc70b02f20f342a48793041e15a445b88b9109e1ff4466837b06f206a40d587350e6643ac047860f0d2e046c31988d11046045c4048295060a1b5433188c481bf2e9c67b923d19de15241078107072a037c65e884b11cb123c90d40df820e037c425cac706b7034c93640df875632bc3858179079a0f6c2a48793041e15a4083826f072a27ac4f3848f2226451405580af116e22e4460884f0ffa23341bd837903521cd48b790eb0c1e1a5c08d928b01be212c47286bb02760d6c7fc528b822e202418286d50cba231206fc20f0ad227ac4f3835d1686329c09d81550d761fac47280df0f714a263008106a433197c90c528781c24a16041922902054a0638c9280a50703a408a528183160c3c1c9527d8cc249f293fc299213949f691a927ba4221a1291ec107247a49e63008cf2a4eb228c3fd523da47a2b1c93a8cf6a4ef11040c98532a4eb1e445d3820b072a44c465e923510ca217c42d8801119a4954939cb430296335c09d854b1e7d48f6112923d0b0a33ca938c7fd100d49be2268466a47b089467b8ba7020e0e543c8926d01a631641e4862f11ea14dc2a98b4319d20824384923d0e6a23f640188fca4db0224088526b81da0452780c2c71e0149a60c0870d06f5499e0c08520a4cb0acc16c517d81d645f2670c42119c213ec66b5263886e110446f8ce8a4c3017c1344107820e491292fc2bb1f4149768f8857ca1ff43fc0d5525b844a482a87dc5dd04d1041e08387b121f649662af857ea4af08842b18582a1f744c487d52558a6e154c6748cd702f61c2428f81a909921cca87dccf7197a1e5408387b1181a0e549278ba7041a43ec0415253831214ca083d245020e493e2b090e584421602083ccf3020e1ed43d38cf70eea0e54872924d997a493460650e5974e32f4106923510ca216c400885f119a43949298ac7091a332c2c081ef249e2072929cba7197a083491a886510b6200442f88cd21ca49461128580a49f10dc2208ce9247f05ec2a1922d8e121482872c5370aa633a466b817b0e12147c0d484c922dd041e1ca8cf3020e43941dd83b5077a159465e922b0f3e33bc10d808310ca217445e9119245a2b1c247914519ae13ec26584cd096e14e46709017206e40c46748413094a1b2a916ccf318b232bc068821d245943968729244a41f110429952098b7a0b1c86790d30c6d43966068cf321ca32f45d3820d072a48d487dc86510022d0c1b78351241e48fa872cba721ca43ea8ffc2891fad444e1079112a1f70e5487d8cf3020e0ee462c83af195e48246779217041e1e740bc857d117222f43fe81ab058e0ae492750e5820e2e9c9048cef242e041c1dc8c59075e32bc1ca90fb19e62e9c9048cef091e2b1c2448ccb23fe03b4111820f0f3a05e4872924f100206ac0548112a49f215c470837b0ece1a028ffc0ed050e0a248ff50e581da2e9c657817918b227a431382bb058e06ac3fd884f06f61c1c3868ce90ab2110424084690a661094066818d21c948262af81e3844e160a083c39519ee041c8f68cef03c632f410d9209230e486a926cb4306de0d447fc520999e6123c2448ac719961fe6068821d245d078e6798cf7020e47b46778395076e0eb462c8caf0c5e078c3448c8d120a2b1c8c387f8a3f3110424147f98f2248cc8a246898e162d3c330828911b24464427920905d1078e10f848f09122b1c66580ed02eb0344089410799e633dc3c88395174e1a240838cef0a92083c2be921b246632f431791f918b1041e3448ba719e60e548988cbd246a218443287f90fce200465e820d181a48dc5a1836f158e0d44039923f020e04140cf81e302e9492e4708686a49304ec79d46898d120f24923d131248b33bc8e5d1cb1685490e0c9871f0a65458e21084808d132e9c6068cf319ee0e548b18cbd041a48d443288010d122b1c2478cef16860dbc1a8923f2483152c66b523f872a3ff491ec55319d2335c0bd923b827606a2344d23719de122466580ed0d1207b45a1850319c248e621084850f0613da344c0ed0d1148de1128638a2c7458c563848f226233ba8b1c22301a6044c0768ccb0912458a344c0d302251a0e34487630d0548d61069230a467) (q (ReplayFast.packedGroup 6 0x123c55b52ef81120452933c619055d446e88d82e899d3086c911482d8e1a499a414c55919d11d8e1448397059620a4416911910c60ba43b18082a5db15943ad52eb830e464a974c6a30d954b9e10b91510f3e446442e83e4a5cb02c477a52418e1a490287fc20b0fce200487f52c981c6082c24592ad2127424c08142618f3a086496440f381e6098417d52e38086036a970c5cb0d8d4b7e0288254a4e719dc93952dd85ea4b6e0fe8340a5af188415852c18e121cd295bc15703d14a9e0948310a53f058c27b525d8f26497293ac405080614ba939c0f705f54906144915124820dea931c483184627b292ac44124a9478e3c8820b0c5e02c48f152558ee21dd4299924783ee2072922c35d2206332e3b98775199523f647e81aaa4832144418523d808e429a90fc8fd0e65486e02380daa3fb49d40d54cf385364272677c17b0a3d32be12c82f705ea1e0c6574ccb84b20bec657c1fd067d2b1e1d592a693db03dc8fe49e9816a1f7443a42db90ea1032067c2db195e033c9228221253d033e679921b019e2b1a06fc0d1225d033e0678ccb05b6087465780df13da27a4068912f03aa074c022807f25a1033e16d821d195e033c244858119dd486e65782db019e123c8728ceea41f108424251cb87aa4b0267bc0450fda00aa65ec42108fd32be16d8561248931660228ba78fda022a16dcba7248e32f48e58cef18b20b6c11285830f4e32bc67b518383ee045270dc3a3169d316662c855f2489329e311881c98b32e9c9238cbd041a33dc1d392d724890b6e62c82db158e037c6538cf30f4a192c3ad875d0e1e33862e386ca994f033c2478cef0f4e15fa646c713241d0b6e62c8ac7248e0b6a606c64d0d1d0b6e65e80cf0abe33bc2478cf30f4a0b6c1ec83d70c0217ac6468ca706ce099c60683450492386a62cccf7158e31649398ba6995f0e9c92080df2019316662c8cef174e491c65e820d256a217c46688651002216c3ca83a724a931665d39247197a083495a886510b6033c247848b0a9233cc665866b24c63382482c42509010b6e06780df13da27a42458ccb0aee19ac32585eb0bea443c3ab92b70f15073610d921a819f0b6c91e821d01be27b44f48e4d1c9240240678c59120a32f41d2839719ee32bc0c38715071e460c0e680bd0192487c15780eb022a08143f6812d0055073638a8187071e087408881cd008a4936094814c920b033c62c80df20120b6c91e821d259a450c1f88cf719e61dc41cf862f195e40d40c383910c32034448282af01ce044a067c2db247a033c08892470112493296cc5990b521b2a96bd2b50f2a219442f885b1002233492a41a78276069a8c0c07302092d3e04181ab0d4f2004432464581c6040a16dc0df13da27a49238cbd05b631647268e4920120e8c1d28397174e33dc65781870e2a460c8c99181013a487c1578b4f0cda1e9486d878b0d4e17643224b4f85b6491c65e8ac7169e33ca96ad28f081d2d3e06f8c5920120e8c5d38397195e061c1d28cf72306460404e921f055e02a49108cef0f422d3c955862708b2120c66592c98cbe038c8f152aba42e402290fc619242f40d41628f82a303316406f88e3a0123c2c1618f8285b7491c563921701b232f416d8cef2442088406f900919ee0e6c657856123010b6e06f9009197a0b6c64692c9195e0e6c9558cf685b732f43d08f0b169e037c07088e319e64b543d2864d0d1e0b6c32c877d050e1d6c1748537243d4b567858b4f11c633cc06f900919ee193c81a872b0d9240da959c7b122794aa63d2864d21b5485e5d39247197a2b1c5a780df20120e9c1cc8cf7195e4aac0549217191a0a648c181f7213a1964336867719e6332c3cf80e323b7476c0815217958e2e9c9238cbd01be40241d38cf7073232bc95580a90e2a2d3c95787e51176485c67787a7256633cc32692a8a42f1e8490b857ca557037c32a82dea54f4aac14c83f103d607bc95352d384c20c2401551438f66450a950c17925414b460c1818500554b3e0c58204a5430e8495052cd8446452a965c18903a523563ee88d4a5930a6416a52c785123f3a962c6e10f154b0e3328472a5831c641c792bf8d4e1e2a95ec21f25771ecc1f851e98cca0ba28c3c77505f52d3e06f8217043232f48a98cee96871c741c848e3969e32f43ce866101522d0c62c91870d0a2364471911910ce454415e9222a30f0b241609223223645425a1cb4f197a1e7407080df257645148c38cf716864544143865505b52d0e41b91190fce217408290ef02e62d0a5a7c79d229a33dc5a780a9257218bc06c8c58969f453467b821f0f3a037c8f4914511764aec4678b4f18b147a606f85370a7647a40e952bb8cc222dc45d9119119e454434282870c4e0b6a95cc0e10cc2478a95bc69d0d954ad61d3879501054ace06f9153197a1e7c10580e10cc24a1c95791e307461f7c3138c592232454414382d6a563082c956837987420de2957c0e102054ab62a487930af94aae14c87710eea0e440fb927ea553157c3ad52a7a4fe4a963be8390a54705e4950c70b06f54a7e3d88582a53b1864156529b8f2a4a5a670cce108fd4a663d891eca52f020c946c73524f3233442f527785120dea92bc0d124d9037e922924f01bd48863d39256a3e3158411088f499d31c4c66bc189241d27ae3ce91f12289212e21b8472820f) (ReplayFast.packedGroup 6 0x1d441e14db78d36128a408c8111c6536be3a683018b961b32129c58d045e0f541eb83d9194232ac644830104a520466fb88111b6e01042e1939b056a0adc1628daf27223702408cdf705fe204471c4d9982de01e2599c5c300821032408c81107aa0f4c6558cb5072e0e6462880d9173d204640884d31bad18de307863690232ccc26988109b2b0e6c626489b8b964dda408c5c30082373c9c98d951b320ad46f586070b3216a4122881111a6226c31b93851bdd2cce15b8dd106e60f546258b33027603645cc48f190ce23c241fc307100b20fc40240938c4e0b5a02ac22f012601540064e198e9e0b4c1e04d9f8b220c1217fc2ff1bed366e3dc87ee85ff0bfc6cd85c30b8239926cdce391b3e37446cd86ed272e386426e90bf10e2232c35d86951c9d38666d28e5e9bb7183c3194d9ba72e366c26384dd1b4a3a926cdcddb2526366c2c64e0b881e431c3194dfd84e6090a6edc3d707a60d9c020826f252137260288273267936961ea83d72719368626486952185367e1ea83d7254d094e12982931011366e1388e2e9b330f541ec93be9b2b0f541ec8619277d361e0488513087d08fe11f90d30c65360e0b88140904b425c21e47cf904a1f6c9c3458d9c324eac1eb83d923121774140827f04de09b402793db0b1a362c7008dc9276e05b46fe80790f9e1fcc0a081ff0f1208043bc81f10f0a180430184f7090a382c08a863918222b5a2c6d3db1c320f5c1ec85dd04da013c8c4826f04fe0a046d08d9f0b8616f46c1823d102a16343e88d872746376a6c1ce19056a4ea471c8e591c3e117c15c8db28b1b38649ed83d707b246246cf85c127be16f42e1858d0502368411685dd04da006c027826f101a20547408d951b3236943dc845f08a2360c0488d9a9d031f447404da9a1ba4d226cfc3d71c320f648c4828127b636841378d9f0485368601e93b71b0d367e6cf93db1c320f5c1ec85dd04da006c8c4827f05024eac0ff8785102a1fd49f08d971b0e36a401e8d9509ee05c40a084bd1b42383e350918e9b2b046c08e8e0f1b294f8670c93db27be0f5c1ec85dd04da013c9e38dd0a7bf0f5c1ec918904fe38ba6cfc3d71c320f648c4827f1c5e367c70c83d707b21774136804f27b9367e1eb8e1907b24624140827f1b2e1bcc3bc87850d621c149d5878904021de40f88485022a18e46cf860115ad4f760b9933ea7b70f5c70c83d90bba4f0413653d9808200d46c553d78d4216d2707c3d507ae4e5c18c86a31d4937f608d811d1bfa4e5c70753d5806a103c8938076a7a70b7c16a861905654dee9bd9072904f18444139166a7530f541eb83d9055a4ea415553d182421ee29abd357105e23fa9e7c5cb0e9a1b129e6c8710d2e232c35d535da6ba2ffa9e5c4dd238d4f260298078a78f00f40b6827726794f162d486c6a7871a848ca53c1801e006c0a64e8182da01e2732c3d507ae3a049c68e64a77f027415953bd811e02d29ddc623014a0aca9dcc61108794ede01980311b9143563dc90d4a76b14346b7487d90f221f29d9c5050a1a2b9a578cae91526140c57853b1a1ba41ca9d7c3d707a60d929d6c56f01ca07a29d5c3d707b2179c035826ca753168400c826ca74f203440a881110ee1f6c469843d016a123431953a58b8601049cd53a382e601e29d0d2d504894e7e04a8611087d4e763a981cb07894e6e9bd8244a7331a84362539787aa0f5c09a86ad06314e5641c88c8a7270f541ec9372a7230f541ec929ca71f05048e186baa71b1a8c189538b873232c29c4c8d501714e1e04780b8a70b1c8c36653838fb220429c0c7010e9e1b229bfd37b04854df63508ce0a6f72054439840ca6f3071c77753778d421d34366537597362e641cd8ba8a6e70274155537180a6107a9b7c03d028242d4121536d8de6033a9b5c69b024212829b4c12b02994d9e12293658d764d8e4658812a6c31a5c35d535f8d4246a29aed35d068a0d2c59a535d96120d1c601535b87ae0f649acc05f04c94d5e3308684a6ab0f3438588c49083210442e53538f3e4d4610b9284a51f0104204928f20e54d3e11b823505ed4d3625484f8a57f1aac95f534b8e161cd2679c02b237e33ca9a4c03d04794d1e3d891eaa68b1dcc27b5343844a1612961c0e525854d06068821d03a54cfe01982770b824cf603c933ba1ba090a99cc051006a01e499bd12708154cd60c9871f0a614cce3d68704a663039c074802aa65f1eb4915520b8f4e482a914d22907c94cb611388f4a6571b9c1a053298f2614ec2be5327876e0fc2992c21909161912991c6d702b20ca2990c223263f0d8c989531d87520a24951531b8a9206aa98cc48916414c5e2a48c36a62b170c20753138f5e440a988c5430a8235a2987c34f02aa1b4c194530d9e0a0b1c7bc530b8a0a142c6ac47378c5e1cda984c16309f14976384925ca60f04cc0978204a60b1c2429f916ea6070f540c38204a603061c1c852ff8312111c29952fd8ee21c6438e90890b69354e3ce862f0e1214ec39a4ca7855e19bc6534af581a2044256bcad71afa2bd42458d5295af2b5c247848d1a9d2b5e578848915ad321633b80f709092ade55b8c84a39316fc20691c90d6d4bee15c8df6a5f33dec78382b91f9d4bde1cb9269851249a297ac37b25e6020a911c289072e1c340c0922306f64bce428885ea5e302749334ab79902)))) (q (q (ReplayFast.packedGroup 6 0x16f411f482787f6209a679d34f19e54bf63be92fca5a708e496950c98b5e4322a32c6e128c91ade2dc86b6a8ff00ec206525d8a764972947c5c3251d4d5e33093568e6f1e4439b4261891a098298dc20f263549f63cf927c8d130e7c3445287842e4a1aa2bc4d128d130462eb945696f330445bc50938432424aa1cc53d287151f601e8242a1ab08b486a547b8076103a9d6c3d127594c4629e93108dab0ea436a48e584322392903c541240d43de1e890f6852b0b0414a54798f66440aa29c15f28a551de1d19234a69b1b849a652ff8ab64bfa95ac20d25694ab610792ac991b15646464cd78ab6335a8b5c3f722d523d611188f491af08b446b48698f4221a2978c2d125e151d607691d8a11b15cc846547383d607dc0895471a8e251cc50e8399130951ce1cd83a712d951c65068a2f074225baa37c3c1079251b60c38392a8d7005400b8668a17b132485e4295811e183c14a54698b7e103aa33c169055551962d885af212200ac21484f6888b11140788480a53f1ba494f54638bae17643c549eb8a9227aa993c21f264d51863698326a8bf027404c909ca8bb05c42698b38a8b7117c08854598c361132a2bc6130b8a16d2a2ac7890f0615d40b084f700cb0194102545384be0cfaa28c14d039d513e2c682731b2135de95f8316929b15dc07682049297252c4a685b49503083410b82131501297652e850314e52e065cd8cb502762cd25bccb7917022de427f8d76a89b0ee4966544b8cde16d2a24c553088249542c181eb03de14cc3be881ca127038424790932289386e10787a11c35241e3d08906a88f18bc3c88684a88b038c246865f08e9510e04e82b0a8831dd43be8754a87f089408940df843a037aa1ec21f07dd50ee32f938ca85b12f426a84d3285a3a0aa1cc17b286950de10c848b265150d610781aaa17b00f485e54338d2e0c12a18c897094150be270936aa85b4c2473e542b8d461b1a85bc03d216e090a6d8c2bb1b6150a66138c31091230ca5e5cbcb1799361e9848e509a7b34f46b2848b15c1128e28984a31b0d20ee11688d7227e20eaa13c1c52435360e08e84bd1b05509626486baa84707140a55421a6c6090aa0fccd3283b140c667541b81a2052aa0cc03d0281505e0e3814aa82b011c0a65413813a0abaa08c7d31101503e69c85451a9950362388e44a817033c2b885752617502c9858b3ea81714042868b3aa6ff01049bf54098f76438a41fc1210d3620fa685c5131a15501e2a48d5e9007200c46446b78e521adaa02c02100220532a01d3e71c4138a616382b91c5150060948146a7ff11c48e153df832e4f7a9fec045234605329f0c1c90ae215cc9f053fb8c320ac23dfc3fb27e204843df53f9a62a39f29fbc5190a2e479216dc7dd05b54fd630c86568fb31f6405953b78ae215cc6af85751aae140c9db53f38a8a33aa9f8c5131b6d4fbe0948316a547142469b51c380b2174c20e517f8ae2334a89cc575199d42f634a91c3217921e62868d448f7f21e43df48a58aea15cc257917f0036168c89c4859910e375a34cc1c90295015634b87f70b7e0fdc45a811b0d7a1aec104817b0d320c1c18285430a3e0e840aa88a51156210c42c87eb261e015495153b58ae215d42b98505276942ce859843e8f831f0443853ed891235823f9c7f302814fae2b8857317a6358c29e8d68a7d30dc41e150c58b7643129f3c5730aee4f96052862308994f8e35183168fe71fcc438840aa7c31d442b353df8e46159a9edc01901b54ede2b8857316fa13ec5b553b38aea15cc89553ab86fa0efa9d3c04b02994e861f88368a67309cc99c51c3a3861af2942c48b0432038c942539d8b7e30528f4c0e523d1455e8ab857ca2370394332911aa7371e7c32f8217091a45568aa83e4a71b1e74247915722894e163cf83dea2ab45544315377a4f21cca99ec50d26154c562ba857325a94c26350917ea5ab04ac257512b880a44aa5e5cbd30a762f2a953c71f03260e425a8c3a707422d4294bc7950e124a5a705c60d0b76382a34cc6990e160c1a578d3b315e14a463fa889d028214142504dc18bba370286ac2c711ad3b2615c8ec88947164c25150d3812218349d34e818c323a02861c47115a93a961be8c229d2f0b0c1224e8186fa0ac2734c7130a5939961de82de9c331c8c2c44deb812202d26ebc0910c1a10f214bc60f05820a5a6e0c32b04d533e6195831499231ba4984429f853e063c1c54c8fa3e6103a62fc52323512d3e020931490230b4c1ea83d3273909361268e3885ff170434b8243060a0a4608b880c849b20446fb82ff049a36ca129d2b50faa2172126c24d1ba2136426e8252851f08345a742539cbe3704729424d849a387c128c2cd272509367158dd1049a094472f424d8236170c02083f70b1a08bc1ea83d90d2e4b5446b8243056a317c126824f0492324414782910f8509462e1804107aa0f4c7328251081e21d440b8def056a0aec1e0874f1bd5094604a858d07b2375c70c811b04a6317c64485c300820fdc117824904a2435262fc3d507ae0f6467c8c8f0512317a70cc3d507a638647344e659d02170c0208ea51cca3a5a752c3d507a63862740cdd708b23962129c5c300820fdc15a82529ccb0aec9d04db7824236da6f7c5c3008209126ebc2bb1b9d094e12282531019373e2e18041274137061ea83d30396) (ReplayFast.packedGroup 6 0x912abdc45d0ea955e62e09042aaef17841345575a08613747a05573806a465a8a4d1490b82170c80f505189da14d2826d04d09ba131c828504da09a13248254a5184e62942ab8c6970d7955be15d8f32aadb407c26a8f38aad7011c84a5569a356132426e9018aacf1a5435e5565910610f27dccedd1d720aec7634f959f523b341398f789ed740d415d8fd69dc30e647ca4ec98f3a455a761cec91dc23b0c75e4ee184ea09dc7b54ec99f723e3c1398ee09d8709c47614a4596f22912757ceaf1d923afa528c05114a1437e177952c94a300cc86f8242948b29445258501148901ee476803500f5558e01f84dd232d553e356954eaac316f4121553b9f060b1c7854fdd9fba54ea834cfd105763df27e9cf7f05763f4a7eed0691fba0adc7c44bb78c3a19e2581cb03176d54ee7e7900f05763deaa90c84f25ed3e560bc828e9a63215441a91e893ef34c4a9089f6976f54ec5db4f1b9e363f8c15c8f94aabf4c1c257555d843628b610989529287250c516555b9ec213147ac549b8b86526aaa3c79f07c927de4fb8b589287551c1aa8942aab3046c17f51478f3e1a1279ed1471e79480e9018682aaaf1e7c340555588821202a87c79f0d0248449184b6996d22db2a68c0c129a14e0e15c9382a99f46dca879192960754ec109820d160544a606984669a2302a416a4be5a55a44a49504a2d945a25725d7cbe507360e9c5d74be597ca0e6468845df8bbe533aaa9c55f08d955463279538a47708dc16a4acb80b2095254dc54b24752a6654c8a9b07422b2a840d08125412a661cd83a7153145761dc865522b9553e09a84b2aa9b033c55c8355150d5316a628638a6f7170c9bd554b95920e9c54b53b1a76201e2aa4c42500d9551e4a18349127928b65168347141148be112922eaa8b1e6c1f04d0987323422aa1c5df085555063518314aa7f03b4240553d8efa0b341c79498a1c300cc870553b8436083c10a8afea93318741594d3383da5262681c0e902be01b25dccd3317720e846815453a8a64322a7bd4fd29ed54360f6950c976f2d641048bb6aa7308dc16c553781a60442a9ac5bb291d54ae3c4877d0f0e1dd4a9540998136026410255338092036aa4fc7890f0e0bbc178949eaa631e243c3951d29d2432aa97c13106fe0c42a96c61d055d54ae8cd826c96d314045b4552983ee14c28c1c1eb2305549e0b19245068154960108148aa4707dc1c955218a1a142c69154af846e08e451394af1419158e2b19346a9f707b4a7d5081a1024d2aa8fc1530681547630e82ac97172e2c09d8c06aa370f241c74b558efa1dd43ab84610eb127de2838b549287250c1a789f6a5bb08dc11a823925b9546611a8284aa2f168c2d48678aa2b154c298551397260e646255511867a0cec0af8268aa1f063c157550d83fa0452a7dc1fd022532060f583f098eb53ec5958c75190153eea7a94fb18e120fe119883eaa17108427855098c26195aa83c23504720ceaa82c61d2825540e47b8732aa03175c302544b8ce6512a113c227263d53fe0449136a9fb101420084f0a48b08e420286ad0b6923761ae924504b22372a7dd4f518ea2c8a499c931126616d24d9c9b1136616d228fc70d0302147aa7cc237046a5232a49d493163553de84884f6a9eb142c2838b26a9e71a8436554f1831212caa77c39b0e161ad439954ed81f20812a75c5590a65514627b945109e153a605082aea9cf1ad459c54e58d6a301aa71cc4d06aa2c6a8ebd26123ad15762ae9252a9c30df415654df8042006c07c54dd82c60d02697cd2f02d1536e5d2813b19a9524ea498b9282eb08740ba54d98aa615faa28c15d09650616010818528a1535e0fa8340a8c30554a3054d58a6614b40c6918ea1e71e848798868a9a7210c194549fa93e08126adc5031ab55346066908e98eb14242868c74a99f108433c54cd82620812a65c193031612caa64c163067d531e0208242a6f701049bd54c583da13daa61c1ed0c71528ea518c7aa95304c4a5454c1841a0e9c47754bf89122fca9c1c039277a4e0c83954bd82f623f496054bba95614ca401c56910064c6aa5cc4dd1b9d448e8ce912305e952de29a8566999333245629497891633b28a7d14f292d2ab60e583c8954f2ab45538aab89122aaaa5ac06704d5525ea4b8112a95b2de4a5654a181365282a59d125068152b6a568d6aa96315643aa4d3196b634c42848d24a95f064c1c9512780d609a203dd12700f54c3e033930ea9370144a474d2f81de526a420c79b0426210268dcd1b091634ba6becd7d295b33b42868b409afb35f45c185091ad5527e0fb949f05e952ae0c98189078d52a61bf8316a94f1b4c0aa91e4a7b7003c9ed54a5964e140459254a38a1a141463c4c7b965632042818c7aa94306cc06d5491808e524240dc81b10fe438a987c33104d5431601a90c490834c3c42083e0a93f0e0c0518168a93b0e0c158549b813a0bd2a4cc1fd0219525e0768678a92b088c881549382763142a48c1c5028e2fc601080da817703441e440b797e62c1c2818bf0800702ec00180b6a91f00d4a474c6b891631aaa47c077224e23b2a46c0eb05e919fe45d88cf0cfd522e1778678a91303aca43c21d02291efe04887be9b37366c0a15485984a0ea45c65483843a0432a40c11b28652e265fc8b89074e2faa41fc3fd107d1efe11987be847f)) (q (ReplayFast.packedGroup 6 0xca204bc56d0f7615bc20d881710ee10e42db95f307ee37bc116876d0ed607840f281e7057618ac04b88090f72048c40546cf81f61b3c3e3c07326fd1b3e2b687bb0ade106c1168877087216dc01a95f3102e1f4c1fb859b0eda1dac0f081e5267e01e41378273118637bc15a862b10121a5c3e3800d011a10ec181854d9b7a317c6dc443b9bc237746ec91211b990c0e0e3921a85d321d440b843a84af1a5c18142418b6e23b46d38d8d00824502056c4d110e222c472d82571ca9018673080ad0b3616dc2b7856d05d2013c03084d1081221ac43887bb10ee225c458841b087257c412b8e891d0a3a3462f824085d316dc174886b09a21022174d5ef048201142fd808a848309046fc42578ad615a4af64241815a5794ae38041166621d440b90d910e222c446587f7103201bc2db876d0ad607840ee81e70ad2090408087e30fbe1f8440f884322321ff421d82e90d9e18bc9bf8dd309ba46ac2a686bd0356164434b8143027e4cf4004835704ae09ea367cb3310ea205c46b8dd288770aec6f74241a1aa374a056d5ef00de16dc3b6856f0ad607740f387651c260104af995e51666571c435887510ee1fdc40b87bb0b8a3a8474782411bda235c15a868111c21f9c08086cf015a0ae416188b50876389c73a8e6b1d4a3a62120c59f0b3a15bc2b58045025600ac046843b1d32027c0528dc31c4e0904137808a9d1f15bc2b6804f00c2106c74755f3898a57caaf7c4d101f616dcaf755f3881e47ccaf8c56b0ada1a5424e4e138b8a384aaf7c56f0ad2124cae08408abd715ac2b684c50d2a57ac20855ed8e521532af5d1f3093910e62b7856b0c1a10e2af4c12b0055579e3d8857eabcb15bc2b48b332b82124aae3c56f0ad2571aaf1c69b060957863d483ecabbf12fc6e755dd8c1a10faac8c42d2b21340632f854709123402aedc48f091a331a879c21b21e55476a8e93bb103943ae11190eaabb31b04361944a8c930f5c36f878a8be718fc32445e98be617a42da55d78eea1212837d06f04d9575689f8244aba71b9427b52d7870a4b5aae4c66d2152572417b53678b824d9aae8c9f113a61ad406755cf8d521a943c555cd8dc21e2c35484f89e53135c26e8f28ab971c0467055c981de0ac2ae3cb332b821242ae2c5dd04d5570e24b95c1912a21baadfc69f0d3a1e2aadec20b075202c40d555bb8e2a0e4aadcc3a5010547ee07291fa8db7199412488fe8db31b6c36c85b4ab6f1d9c39855b58cbe123434255b3884256c68bc90b183fa12126f5cdeb2162375aad7c7af292956b62f685f7221d56ae3d18754ab53108464255a78dba13daad2c3a7051d568e2558534915f22bc2a855a18f5a15faacfd0410996407aacec6170899566e3da9326ab334d3c01591bf00be0beaacbc23505f9565610b9582ab27085c04153958cc21a1441782eaa45315bc1e88665272a0baa85ad229020504f685a813ca78b172c9e28656ab131a842564cab996a31441cb8caaaad7562480d904109ba3cfaa64c5970b42195aa59c48d26a536566258d9518b5529610583a9016252f2a51c6150cad51860b1929f2172449ca5952f581b207520efc2491f55076e3be87710d1d07661cb82890f3e19840ec82e903b6077c97a41d990624464428885d06f607649185457a3d24b0c4478836a237446c674527b8f5a18e20a2c79f24f60f7a09fc145000a04fa8abccd5196a2af49cd8cc09a3b17142d08615226a1812680c79d041e455a60bc19f03463cda5a6c351068a2d325d9cbb31a020e8468e4b8d971a30941d08c1697c70e6c5f153f785de55a285ec5c1217936862dc8da0a447086c9114f018c3a3c029a6c1c72ad54cf61a79460a4b3199492c52ff806a515a975c7ad246d1576389855ca5231ba4a6451278bce449a83fc15d269941f638d92fe9fcf0ed49754c7b8ad64fda5b4c11d2521297663d94a32949256e5b48a5292a7254c52e895a92a73f9c4a9850514ad3f9e286850112952da699e8b689e373bdc78d4f9ba0fa561c83f82b91e1d3c8692f8fb49df33be47f38f2105723e6aac8c44f2a7d2c8e5918c710a0631baab6d56d09a2134c7a1506d89f6142459249b38b6a24cc4d9850313593bfe40f88609def41b41648ef705763bfa164c2c70591549ea9390b8ab1f122469f850d16bd5636210929eab1714146a74d5b9ab63592ab4c05f2aed52fe2a688af915e21baa04d40910d54dfe2e1937ea42b52fc5fa40b3833e050c00580b2a35716fc01f84dd24293cf6ab48f3d23555626ac48f4309ae3ce2ac4c4db09b2407a7f3cef91fcd5616075810c8bc31784133548bab0a551a6adcd5b16de13ec5bb4d5b8a12356a8a3d1472a8d3eee27f8c388cff1e7433f857c9f232de45878c350a1a30c2780c5e129153be677c82bb1e013be677c82c11ee93b165f58b0706aa2fda75fcec51f22562475f4ec59f7656241388ec49f773b8c1398fbaab1309dc13a8f6cab0f41f415d907e85930b041648f70a97f52fc5f65585a422555aac1d231228f48448a353b9812a4ee2832c4bd099e41927b0c4d5099a12ec7b04c6198c62e541cc8c60a42b485420647c380b21f0a527ca4f14621224525558198e631c42448c68aaff08dc16b499592ae296c2818a6e925f24bc4ca850313313d367a38f4d098a3d2aabec2771d81305608e84c718294376019807521ba) (q (ReplayFast.packedGroup 6 0x18125eac5a70b3e18125bec2372b2d2dd685c908696e74a7c893929096c70f643d8866d0f15295e1eb815b299a27a636f833c91fb1eac34747c38426085c54747b5868a09247d44769982e3bc40d08f068ecb08c404787b8845f08bc3e1474593d223b237ad565166519d62e094212acd05163ca862f2b6e05122abc54119dd11f636e84f083bb0f6433a878a813f088c97740618e8a44c404f80610d621da42b7856b03c207743b285571a2e1bd43da8d4d1a7215845e1847d16c51ed62af87448deb15bc04f856b0e8a44c468b857f16c61eb46a583550de9155e03085c70e8a155c4789131013e01843b4856f03c207743b2856d0f6a23f468a8a571781155e2ab90e494af351c69b86b108fa2d8247ec0610d3a1a8434f874509ea07d4a8a47b58e8a1ed4478c7a70aaa15fa3dac0610e8a1b143b5c7ad29b11d162b4856f013e331a0c8c19117a90dee1db92ba813f027c38d876b06f623f404f877100c21ac43b481e103ba1d942b685690f6a495466b874517ae1b146bc8d590f5e34ac23e8b748f6b1dac1bd809f00c21da40f081dd0eca15b42b485cf0b961dc435892550882335c29b874508ce2f5c6bc80a911e235d43d995a51a551daea24837b813e0dec3da876b187a1c6c52b480b84460faa1bdc09f187a1dac2b585690ada35bc1a187750ee610844058b7d2a9e0dea3b5c56b0ad2339461e856d013e15ac5b987b51a521bd603086b10ed607743b286f4987b027c5b9856b0ada15a46b787ad1ae12dce38d809e91fb23f45b9856d0ad6336a5b9c09f00c21a843ba87730842202a47ec0610d42027c3ba8771088223f2573d279010523f623f81e51039202e40584848a5f0d7ca1e409f813e23f42974a578ad615b4694835516e523f62b5856d2892336a478c5370882156c2338bd7015223f41ca83a11a1a064c3b684b111e123f647e916e91e31c7c1c7452f813e14ba23ec3a708f510ee36e9178813f11f421d809f10a707bc31c46f587ca23c437a447d88fa110465e447d813e07f43c1847d09ed207e2cf85b10d8911ee2a5921f1535027e030809f241e11ec350862b8842230a23dc78308425142225c403103d048e20185cb0245027e842877d013e07d422090510901027e3c1917880c3027c22594d90c56112c04f80611cc215bc3b9877129fa295c573858103d607b42998531235a13dc2528853085a11ea429ca3110a52b9e04f855308951c6e3ba87732b6518ae225809f0ade15b4315871b0f5a51246a2471b8896536404f462b8896027c730856f0ada1c6c57386b50c5615fc31c855503de42146a3462b9cc22b9c35a844b013e15bc2b687a70c552b9e2b7856d1a6e295e2259449013d1c6e225809f0eea5362297c56d0ad23372225c56d0ad21c6c225842119b9112e38d8e61013e14bc225847b0ada15a423f84810f0607f48bc8cdc88971c6c2b6856914ae112c38d856d0ad22b9a225c71b013e01842b68569080a112c38d856d0ad2295a297c71b013e01842b685690a5e30f452b83ff0ada15a4225cd59094a292c2254c3d8ada15a438d852f085a2b9e4618d5894af10846ac452f94ae10cc2974a57813e1c6c220842d08fe12043c181fd01e203d48bc871b07fe027c030856d0ad2295ca2584ab082a00aa297ce61013e1c6c220856d0ad214bc22e8c3d0976368c216959101fe230c5734c3d897636f25eac18d0055214e22385b488f7134426684bb1cfe148c73d444ba89611fc242844b03fa574c2da41e583ee11ec29a409f8ade15ac2b6856910a607946b78d49013e230e27984f103fa1e0c2424895843a44ba0f2c56b0ada49240f288c31ae50f8694683e090a715ac2b68853112a2f549248d7297ab214c2b6856b112a230e73088c30f5a35c435a8d56918744c42b6856b1a5247b45ea83a711861ff442f92b4918715ac2b68b7303c2077454d8d56912b214c0f2ce610ade15ac0f28421198907962b7856b03ca07b40f784f72b4e1e0c2428d391a96142c5b141e5a4f618e43b987750f4e13dc858856f0ad6079469c48538ad215ac6af80611cc215a42b5856f1a92027c6428c9d0ada35bc94f8cff14c61014222885303fa04bc8488161090a12cc20a952b086a41ac0228c3d04923cc2429d5d322f21e0c370847f103f110c2da480b83fa13e23f1c1f70a6914be296852f0efa491a3e3d0d3219d1db60c992328e3715a42b78cc68d9f1564296462ba892351a0f2c56f0ad607922eac7170e3616d22a6c66b103912462e084c10e5a559a21dc56b0ad2339221cc0ed09090dee1a790c119fd0ba600a802702910906008952483cf176437085b483cb352c35a8d4c8247185c2da40ad912a21ea04fc56f0ad615b42b48d6f0842352204bc893110901862098e3b1cc2166c03085c5048221ac43a80ad10ee205c04b8da71b1a10e402095eb1b3a368c29184572352361486a8d88812f21b4449886b10ee15bc2b48e5b0872124c24880ff012e36ac22b8e06812f025c038937e812f21c4450856d0ad2025c26e937f00e6143a04bc56d10d61eec2b7841b01f621dc21c85b7006a57cc43a88170fa6166c36787c7267e01e41378273012e1a5c174843b1bde0ad42a68303013e0274711409790a615b43dd856f0836205c86c822d022e0fdc2db876d0ed61da40f081e5012e37bc15d862b06f6202412b85d51092) (ReplayFast.packedGroup 6 0x101427c83f1075e1d0415895eb0fc6480227cc66d07b207bc0f995ed21521e2c19985b2879b272c32289cb0f520ee41f881ed158e0de42af89150a6e56dc2d7859d0b561694200840512c202a42ac81a70ad222e4460895112b22ce449f84fb0e1a1e7432f9145079a13e2460c5092b2d069e1058a3914322554526856f01c60f340bc88c124e2069a4b0c3ff0806195423348c1880210140aa8157140a324452c44f9929622dc27c86d1118922e651c89470a1228ca1fac62f26950de648a89cb07ea0de23ccc79914ea1e7453d47998f2e1e64538446b843e0eec8c843f591820fd4ad9821f0b5e007c01285ab0b4a4534235866d0f66420c88182b10e425724987909d04d607dc10195e888d70fd42ce85ab229a195c4b088c12b6616bc1ff84030d9a25ec45c81c508d525ee8e287af182d2586358802907fe005c0a6956b13a5230610f914d263e57442d7859d229a087c98f86c52b6600a400b814d11730ffc20184052ad640bc820903d0a2629223ffc27f2b910fd606c83b70052005c0a681d486f3272cadb8025002e25fc05480db158e25a41bc932d2be61ffc1fa88c112f622e452a899f07fe10148d3896100e63ba24bdc5af0b3a1b32460c5af003e16742d287a90caa45746a283b907e21df43ae81ef05f609ac1af86ca917329b453c43f592f60fd23ffd5f1059a49d2322c7b322790fd610583f51cd628649648a1087eb082c3ff87fd0fca22e4956864514710de69968ac7015227844e395b72be60de41fa853d13e257944ed43f582f215a446e820b2b6e0fd41ca8be50afa23044e189cf1272038c6ba4be58f1a1e641f68363019d0fd60bc820b222650d43fe88b90afa1e6406785ff13c90de60bc82b507ea578c1d092ad17ca444c1188378abe70ffc20184630c9e28f4538848d147128f6245848f147949d6201840524ea14b40fb877d213957c6201840524ea14b40f595ef8ee20fc2536c53d14d957b601285ab0efa1c54158909cabd700a400f80250b561694ae482b1032a09ac90081ef040607f488195e986660bcaaf2c403080a39a2640c7a9075e32048c9497f87fe100c232497b92f6150c2a48a6492f725fc29d897aabc7578c2a585491499578e4ba854512fd571e3e58078ab871b74a7e46cf8806101438986ceab6f19dc200840301ee121aadac66b08fd56ce0c49274ab4b4c9494491e8ab2f1434281959714a61b7452355978a0653f4523475f81ee1d7aac8d3e3224a04c40a8557d86be1b7c19e81ed2209540e38492070f1e1ad44519502aacb421c939552b874e4dd29c5d38b26e9549e3a4873d0f15549616783c88a5314a40ca552184464412a8ed5c109294596ae784b2870f52ac1c39164aa2b0e6c9a553d78802109c9eb904ca9db184c30a878aa9bb0264a765203a4060fc2a6dc427299b1ba4a9354bd8b96381aa59c6530c8616d2967c2ed259e4feaa1ed1770b6a186484e4be38a0e2f8aa10d4db1681343e18686ae98ff4b4410e8205022602f48474c6b8c2618649134be3961e143461a4bb989062dd25d6cbb917c62eb41d38d0e97c70e645f14c41838e439255acab518d631fa615cc2b091631029e5cea1274704d485c538f8f5a47b299fc4d325294bbe0ae904ca2f71a8425950538d821b0c2da4f53876e45ea66fccdf19da140c5a04f4fa0a63d3c2688f52a0a7134c26a9052a58b1dd4913528d9eb613347ac52658bc61b7421552558256491e022814ca4671b7c1a0512f8c3244ba90fc2cf24cd483e2df93caa40707bc17d44a98802109c0ae84f5095216d28d5d5c30811048e3508122a2f30b7c04e82d6a2df193416b4b69897a2da2897d3fb055a028417d50d58c320b4432b50d3a24e421c4f690c1233942c689290c0a10b4bac045506ba06e134480b505181d60bea2a6c0ed0a99413636e84f49e9b083c29e857c9e6332e42848cb49d4b1864168944291b7236c340490192023e241618f0e9d431ba4a6e4e998a46553a3e7c7cf052d3a5e21084389d1f05cc9e44e8d80a23a325bacb7523393a3613a93a29d130b8414a4e8584d64624031909c9cff173c3664e7b8d42148c2594e7584b20bea735c179074206aa730c5432979396e06d8ef89cab0aac078951c9c7716642d486cc9c4f004402192649c4703640e94e1385724e92703c6a10d9937e61618dce9bdb148c9af4de18fb62054122484b90ca223c246865f01c6212c071848d10ca218c3f388cf020656d4054862708d137762ba92c49bb303ac0ba4dd3a54205e442b8801022602a498d4319a57e0c626e6c7b10c9e1a3a6e1c0eb287e1ec49a384610d1d36f60a5956a9b731234ac1437b843e0dea6d5c1630dd243041a0825906dd369e34a811d271d368e2e08e969b3b3f9c1c787190d9936367e68fe906e63fc26c4c0ed24721084699843508a654fa6c2c0452bd135d61e781550fd535ce26784cd1e8535c66b28d3b091a2b7a6b7c79502f6150c1474d4d81c652ca6a5c36f067d351e3d983ec9a8b0ee4af04d29a992479a68bc5970b461b3268ac48f24064512297c7af0a5d343612480e10cc223fc944810499ff09c41398ecc99df55f47d441078416041a3e3c5bd0f8d335e8268f4c8523048414895e28bf317bc2fc85b4997b1194ace846c993b548442e47c780720b1c3e34c5f8b4216643024c3d88e21bd260bc5a50b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d424b4c20f041a082c568471f847208dc38f839292bb152439a495999b20e9c5cf49558f3e45524a5c48f2571252632782d6928f02c41448efc928733fc677493f90ee4ee249ec77d0eb1094e1e5817b04a51f8e36f833e898b410481c84c5203518ce3bd87588b5f084caa345ab891e1a122d2c7a9292916761d687fe880b3f347bc82bb1ffd10061ab80ce87ff3f347bc82b91e0905260758e74803f1ec43474017803e251c00f80172b86256200fc401080a005c27981ed003e53f43b985832b8625543198a7480533aac7ac84bd20b5009632f8db8802f007c2d7859d0b56169449e80251296296400b932f14be142c5234017804a25dc2d585a50b3a16bc4a5801f00520ffc00b8405148e052409d8eab1eb2100e25b8f56804b007c01295a1133d0096012894909fa2572012c4ff127d007e01289d7133e262c01289d7003e02a429b85610806260c2a991310abe29a44e58a7f14a605ec1069207074e47f2201c02513ae007c05484fd0aa644c42af89cb12ea295452480e5874e35ba012c0252b86158407240258802101427981ed29fa1e0c3b995c31922007c01283ff002e100c3f189688807570c20084051922100c4a194fd0f061dcc00f802507fe005c4b4c461086a1a3c60b826f01120a0c06d82b511833de49bd8ff2880753f43bd8403080a100427981f50a6a44c42b3801f226200a41ff840511821d447778f3d128d256628489c2928f565c4a4493d8af216bc2ce85ab0b4a267c5238509129524b62689018918300a41ff8017080a15943a888c11499231e16f82d907560aca460c14f1e791e663cf8686803f007c4cf801f1372262c4d1401f93ae570c00f80e5125a260a072c0e50c6625fc4aa46338a16271a072ca751182257200fc40129fa1e0c201840509e607f424381f50ef614d449e83cf0da2570c29b896912f6251c4ac8799003e29d45348a4114fe29ec31985690e12122446388bd1e99007e10484010806121c1e7850d069e299451c8a7114f215ac0bd865f0e12529c46280e510ba007c4de49598802101427983ff13a610d24a3c3ff0802100c4aa8947041e10d42338627139e25644e9c60129f6469a4e7c4890cbe19fa4b4c55f2b8625a44aa897f12b925a64b489c7ab2e29324e1c50712b9262e975898a937f1ebc8e249838ac2260a4dcc50509fa25224d1c95d09fe294a4cfc9d309f627824c5c3ff080210d430191a692ff141c4a4492da9fa1dcc4bf8561125925fe28591ed12e925eea7e877308021014a6184f2803f007ca60954507460e644dc927f143d24f620084052b86324449e8a090a1627f23f1c3430fc525a6ae1850b0a12157c53a49618dbe1c120d4c20d02f606a24adc7090f2a1cca4a8c277252924fe2828a52927302c414749158082170c64793f091bb170ca6348b98dbe0cea441c47128fe220c6eb47ff830e0e2a3f1c3ef12851e1ea95938a85b716ec16d46cf8f5e0fb2319c6610cbe2904adb89be88f716ec1608633218e23b21e6c77b0ee21c121bcc5d31595069e05481698c4e561a00fc1a706f205a400f89ca86f7034c16a427d8cda370a00fc0eb044609f4563801f22a60fc43ba9227050e25a44f889c713c20e846e9401f84fa088c00f85a506f64c7c882826b291a0b348f0437b819e0e5413e8ac712d227c44e389390e161e3c0bc820913e2574423d89d284fb279c0148017028e16bc2ce801f01d609f417d85a504d654843638401080a3244913837b07fe0f343678f3d12b51b3e11180eb07b215c48659152879b088c2d280eb04fa0bec987801f04d65484a3c8c1684fb03ac11180170f0e0f643ba83f104fa4294a4f8783044600a400f83cd220a53f40b243cd8b3a16bc1ff84050d8e3cf44e9427d8cda03ac1ec801f05ea09f417c9521182d09f61118775292a03ac13e437b844600942d583c705624b141f8416986f2069c4e586cf259a0ebc01285ab289a0ac4913878701d605a43d4949504460f6401485a5032a0814987827d84fa04521bccdd9034f56dc4e583790a6e24540d383cd06f625a44e789e50cbe12343f188e10ffe566c9c689e08fff27944e7865f1346511c2b289f08fc714dc45e91450ac227822d9c0db1f350dee18d89690f6616ac10f837b210651e4ae4827f0b6519161089180879b069c4e58379079a24e2297c33304d50f361e6914d12d10f362ce83cd122a00942d58401080a25a44f889a31386087c64888dd13ae469c4c580730a0a033c1af852f28f2072c1d6865713ca0ac43178eae879b16bc0148401080a2b1c18b87e31385069e4e581a7079a2b1c49c8645138616bc0148317080210143f1cc912afa275c28280ce8c8b24e41e68ac7122a56dc4f889c702aa0f3c10581790742273c2b780e30faa1fec54d89d289f31e0c17b43cd93462454adb913113c2065c012801701b6273c058848b1e15069e4e58379079a24540cb855f004a005c06d86451346065c27c81a70fc60d7c60b47e38f5216bc014801f004a16ac2d2831504d632040b482b103de3e6c3a983f0834f02c40cb84f90a6e56dc2d7802911ba0c5464081a7147a3c2a322c197004a005c06d86448e1b47d4a1c46458f5200942d583ed075e1d4c1588f9b134513e601285ab09f251e46a381ef075e0ac490044f98b5e00a42d584f911ba0c5464087fe89f31ea401285ab0806) (ReplayFast.packedGroup 6 0x8dc049491793ea0e9c4b5484993220e9c4b1429783c2038c42482970492253c4c34849847208dc1c58187071a1c1c1f6819313ea2694500896b041a150c48b4297846a3da411c82371f460e2c0c3838d0e0e064c1b881e1052e21244a7c239046e0e2c0c381931322265c4b18795041a28ca48bcd6f143e4a6a424c1e106e2064c11c82370716061c11a8fa302ee038c424896f12f21e541a283df10ca217442d911923f6245c3e2922c922f14fc4b94849846a3da411b8fa306e221247e189171f82115422d8fbf1f7a459c89f8dee922f08e411b838b03d60e343b881930a6e15242a1858314c5212611a81e106e2064c11c8237071a1c1c1c581871f463da404982979352261c4d78965068a150c1068d6f13164a5c01c85c12baa0a5a2cec239046a27821f6c239046a08dc1c6838b0ef6535a0f0c59f0b5a07848a1837b0cae2684130c2371fb9078607182390b3e16b411b894f13d627bc0f08261140e0fb42ce89f31092195c4d2862f073e0a247f14849847208dc1f6859d01c60b840118a4087db27bc0f0894f13d609845038791122e038c11b896b04160fb491d915305ae02a4501876f8c4e252a1f6c96b0b3e008c2d68237002a195c06d89a507523c6a130c9eb257a25244b58953134907860f0916113ba0fb43d782608b67143449a41e193de253c07183d106c627e433087911226033c49a80e10da608442d989b5138a1c2c52381e10ede232441a884922a20dd499e4a4781c61984070821107a238d4a5349b581c60f4411c823703260e341c589b513b116ce48989ef01c616cc4b383a9074226844e281932476454c4c180a9212627722d9c0e305c208e401182370b3a16cc520c0d927a527e64f192bd1292259c4d089538752254a4f5c239046a0d7419d83390ee607b41f749b58e0e05dc2b594a6929f038c11c823522a627744da894913d6253c4948a7d0432123c4af80730a0634345308ea11415253e4da8949129e278a46dc8db2581253e8a989dd136a27ac48980e30cc21e4c0708219091e45648a292ad265214dc4a780a923b5253e07180e10cc208dc16e86270d0a23843f38645129e24ac10f92ca93d726d44a4915313ba038c11b890f1336267410c8661091e27e44c789eb12c6087c5209093143e19fa520c5370a76265c0c48e2293d71c2c11b83a10a9205e44f59113143f189c05482dc93f3123c0718239046e16748ad92ad12c527861af88b8936b26244d089b513de0ea44b38239046e16742d949bb803a005404549b5803a08d400a8f7b1f56022c4abc2731d9d252611b894892a70ad40118015257a249606d8a3891cb02a450f4869934227141ce89668b6726844e2839f13dd11d611c82351d4216c42cf85ad0b4e22e44a94473856a008c11b80150b650dde06c953881c726ec1bb80e329f229e4528848b14fe2492071c9bb01c653e448943738a8a247a18fc547123d038e537898913760ddc07189c9046e08d417a81ef263e098649a850d019d038e1bb821901f615a44dd8a47046a08dc3d0826101c60dcc4728ce914824d3c17a87830cb2037496e831f13f10dce1308239046e3fbc1b98fd681c70dc41ed823714a229fc0718395073626d44f08a7c81c7038c10c8235046e4d3c17a87830cb21df40fb81fd25ba281c239834712ad11ce3d083cb10d243cc4328537111e11d42398417086e13dc2998a5b14ce1b5c0ac8c7a84c326ec1bb8261047208d411b934f22660bd43be9523143529465238235046e44cc51d42618f420864523823904c207346748a41141e064c51a853d0a7625c47f38a42948314dc4254261948e08dc1ca8a51141e29044d3923b05ae02a43138260948308dc5208261057e0b147ba4a41846e0af41618f7486ef29044ee431f879e08e411a82370f3e085c7f78fd71f5e0dd41bb831f0642479253fc235046e44ca537c9bb046a08dc8998a6e94f756ec1df4a6f9376291ca7c8a6f14f629e4492848b147529ee4dd8237046a09bc00a8a7a94df26eca7c826f148208d411b801514de29e453dd1d32211289651489410a06289253cca411376291c53c8a6d94da248a53cca411376291c53ac48f091a28da538c91b12320e6448648e591ca0734536c489123929a6aab92112709299611c823728d9297e1cd89a694b329644b28399134d29661cb83a312d929564d48a2f073e28324dac9b514560e5c50d4a53924a246c4868929123e249c48c92350a9649e4a774a51847208dc1c5838d03ee1df45be4a4d8aa61132012c217004929261cd9592948f03dc33b8b7c948326ec9a78235046e0bd40f787750c7128f62168462947308dc97c4a33846e0b5c16a86270152398250fc6272a71286611c8237076646da508c0a92475282606c923a940b16c42cf86cc93fb08e411b83b10ffd27c6054953893cf0ee411b916e93cb08dc4f0c65505ad276e11a8faa86f708dc1bd43f58f220fd238fc38b03d657bc1c6419383261c7a4ebc79507bd274e1848392939f170c52849cb8bba0a048cf49c7871e0e2c4e1c6212825255610d84890cbe25524decb410c5e2d124dcc4bd1f09268e669848f1579267e6b98f3e93171e549bb83de8bd3005c38c871d0bd108be2e9822e9307259c4ee853d13b125fe26684cb096e41724bdc5410a96151c6bd47698ed246f24bbc3a1197d25d678c9057033e)) (q (ReplayFast.packedGroup 6 0x8dc04991b701c60a24145828d10d208dc7ee8239012646dc51c8f7b08b2117c32590072006286c80484890de9098613082c993420a3e4f2809284c30ad411c8237012646dc43482c883c319843ce9151105e16aa0ecc39d1471024e011801501260ad41918261124a09840ec8537064227bc04980e3051e4d1c0f08289122e25b20f0c59f0b5a024c15a865704c20c8419189ef03c208dc7f1862f1436260451592a125e64ad2147c26103b20c844f7809301c60a3c4b68549142d0b2611b8fce84c3038c0498261051f0a2411b83231f9d0986049832113de076415a859f0b5a098432b9299142e151450941d9812608dc45181e106420a3c50681d9064627bc80685610ab6285c50a821b252d0a3e191809301c608dc1bd41d986420c8c04980e3046e0764963896c83b30764190832313de024c0f080e3051e28341448179263a215c42a884f100220d447b95bd07ea246c51591c123d22882147c09301c627bc95a885d109e4c7419089c483b30c8419189ef01260784071823703b20b240f0809313de0c8c19081d901c608dc1478a0d06f70a247f0837b08c209820ecc0e312de25e44b6870905124bdc0c081d910ae2154427898110b620d442e852123d2077c21b854d12e10b265138a150f2a0a248408ee1058e3dc2147c17b064627bc04982370f2a083414782c9252d0c864018239046e0e343b8838b030e064c4f783210a6e47ac1efc3ed0a920f7a190c239046e0e2c0c3809306f602a419089ef0f2a05dc1c6870706460a3c42488a38c4e3f72424d29b042624aa401c093047208dc1c5818706460ad4011801512490fb64bc853b12f90f7e2a18a6286430dec190826184c2024a190c239046e0e2c0c380a903c225bc4f78193144e150c1f689f503d605dc1c687710e0e0c8c07183d1046a11842c190451fc23f04514832105ca1e4c401437b864628e4049432393de024c15a81e1047208dc1d283a914aa1ffc4b742e390ba446443283d101c2085c47f8297864a07a20efc7952b264ad448640939342077c0498a0905c627ba049c09303be0c8c11b82d7247608d4142845f04de0a5c7f88f7b1f56400c18e8def101a20641bc843120090c8e4f7923b01b21e541a1823705ae189c91d80a905c6259c10694c11466217c46689d903262714385895d13ba034c32794491226278c6a689cc85c70e9c4b3429784723faa0efc1e11391024e0f089c901260dec191829703c216c42cf85ad046a169c4db89a703be1e547d58e351ef609c41ef886510ba0b8c109893281270c8c049829703c221244db89a71222077c3ca82172b2638d446f484983c248ec42480d928e1212611b82d7247608d47d58f7b1f9e09cc30880951d9e117c2189009200630f48024323852e038c1e88239046a08dc4ce8987131e21243ca837b121e3eac71a8fcf1fd6038410b8a4905ca0dd4432885d03d24d540a983230da20d044c64477aaba28a410a894083bf297c4d44093852e024c0f08477046e48ec16b8459200d024e04981df052e07840718239046a26a44db898712ca269c3ca839b13b609244d28ea1135a15b44518911042e237cac948a38b3e169c94c88a281270a5c0f08093135226dc4c389a713621e541cd8569043633a446fc86510ba0b8e07183d1047208d411b8fab1f9e3fac12482e505c60dd44d2935503d21fee368951e81270a5c3fd8092909326741cd898e8ff7078423bca0928e1024e0ef81e1012628244b7409383be024c50489848127077c3ca847710be2334049923b01b225f42a2897288ef020c6748a2c81271e540ef8297046e11dc04987348d0303644b64477846e1c2c4b680d905a9077e14b81df02f227120efc1e103be11dc43292b5139111de40081e1052e065ca3881df08ee268411b86811452344498d468193422714424854913b911de0ef81e1052e065ca3884771352269c10692b502f2219442e884f2542261c11a8fab01c60f4411c823504920b8c4d28ea1135a24c42b692b688ef077c0f08297032e51c407187fb11be253cabf8627201a11dc5068a1b041a13a6330950e88ef152c51185430a9605e431380e3041a4ad4432885d10c6213c46792a109d20b9423b86812892299a274c2351ed23efc2288dcf1f7911de447879501c608e411a824905ca0b8c3408a0714763a842b793ad08ee296c27493548d031e54340494f81c626444cd820d0cc255fc313950e91bf08dcabf846105a9236e3c888da91474bac30247fb83c2065ca3887fb141a263c95a886510b6245c45188df0aa6285248bc54b14251fee0f08917129e28443fd854b14451fee4c887fb1145253e0f082091281228e11a8fc11f264d1c13989bb1dcd1fee0bc8e6b0ff6228c9168553144d245e424854b13a1212695a885f119a1e540bc82372a2a287c14741df83c20a5c0cb9471136e28740ef823705ae403422a900683bf05e40f08a2f041a038c11c82350a6e077c5058ea114c2212453b853d19d229ac432891714864eb40ab895e922f11042bd9054909308e411a858103da0d043b9857e83bf2674071823503bd0a5e4f78239046e0e2c0c3896701c6078411c82370716061c14b884907da245c1248193074e26a45138543129e0b5411a895308c23eca4a9c371046a08dc7b68fa51f92115c7e391671046203422e8def1f89253e0f083a71352) (q (ReplayFast.packedGroup 6 0x219444792c3086e08fc1b98928847f024c07183b5077a157448c8911244624820bfc09301c608fc1bc817f14ee28dc1da83bd142e26c4144945723d210dc418855d10a24bdc531417f81c6024c1ca82370f424a1c054817f14860ef41f689aa82ff038c04983950f424a1c67488650fce22a4017885d2232223c0e68665258649648f491fb012205fc28b828b86ee0b020bfc05307f6024c1ca8ce910ce1e8410c856901c603841e8822b11921394871888110f60034443939f02fe14e414582e313f50de6049839501c6288451783b5077a28344d4828928ae47a421b88310aba21449348a26847f08fc4ee837913ea0f7611a82391d4228921bcc093072a038c67481cd10ca21742a2853b0fce223c88c88a914620b0603780e3046a4b0c92c91e923f64e7c44587c922120de211fc093072a038c1e8823f145228dc3ca856f0cca4a1cac9886510ba217c4479119119a4b0c8f486db13320f7450b83b114ca064c4d8870714c60b0446292c10a320b8a1eed3550da617fc539423f81c6024c1ca8793047e33a40e6928710ca21742a2853b0fce223c88c88a9005e28c41bbd2c324b247a48fd86db273e222c44287d30f7a4f2428190e2847f0864049839501c6288411f8a0d0762064c4d48a272652497445b88bb22321f948f482c1264908fe1b8872301260f04327837682d7278c53a82370e66209c137816b056a19347eb8f83206a183c11f416b81260e5407183d10472008c11b801501b6192c77c891112ca26ac070820b0ade078c2af920b135211a40f58931086e56ec96189a7112205e443387e90fd60f740b588a8904f26ec4c4823522111cce53a8a048d27038c332856f12ce082c4f78093072a0f441e483c313920ad41b881930f2a4ad44ec886510ba217c3848543252e216c4479119118a233439985b9247e49648f485d10d26209a502c96713de009c00a8147126a28142fe80cf13a21ad409d8f5e94eb4a644f14a6d94ea29b2344c689142d29e6049839501c6246c51381d9141929562ad818914a929c62e386cc94df171432b4069964641b459384ff18f10196034806494c317dc2f685b494bf150ca524a5b81624d4252cc0a50c460aba52ac21d23dd294607a802a94930e4c10282ed23a9291e2468aaa8283171c35087010d95000600080090281290699a84570ed928ee02593689037206c1bc4a398bba08d42e386fd215e56fc31085b4946700c46cc4017802e50f2516c01718fd287e00b9052942b005ca594a11802e36122fcc0170bf1175600b85d483cf005c0f34191802e0642505c0172b31282600b92d0940f005cad646d9802e1b62501c0172515280600b95d88be7005c2f949f9802e53424f9c017289527ae00b8c1093cb005c67949e1802e4cc24edc01722ed275e00b92fc93a7005c96949b5802e33da065c017019519a600b86689367005c85d48f3802e23ca4d6c0172275075e00b81d6933b005c887499b802e42824cbc017211d264600b909080fb005c03e402b802e00aa2dac0170b69263e98580ce931b51cc05345898e5216224c5c09314320ef44b64987807a1a5c9b349818aa623d24b9c34512c525ae4e0834b1269258e49d89ff0a06280a4afc36d11f20ffa37ac6f508cd14c62988cbc92a708e411a9232929f1e545244949874a275a48ac4bf12291e663308798910716ec441478787b61e1a4a1c03b08152156a4f88549093027442448418b622102417c5b1105d25060c589d29267513c6fb492b8e2653aa492c0391b451f0e10d87c2922f085caa3490f8ae22d8a47bc18d2b45237e0308e4a9147005c17080e3237d01562b5805490d30f3ca5340b3806e02ca42bc2091535215630e9530909354f4a8248418dc6514a413c231104d20be37190c89007135483247fb8c96554a3fcc0f52a911dbe1a388408ec727b489146f588da156c226468192863d9c7bc82751d71169e11b85639ed63e0a290c017047208d475085b10b3e16b42d389b2851f024c1de82391fce0c8c14743f58bfa33821f6c64b1f350c8e07189c506430a244d0428f84de007411a8237002a0a3c7b78fa1059309cc0458ec6851f024c1dd85630ff2024c1ca80e313ba272488d89cc8127038c11b809306424b1c16441d983024902049c1d9051e034414781d901261594a39934085bb03b440e428f851e0b74191839712922682191c32313910b7611c8237012646dc14782dd134e192c7ee437b9dfa0adc77a42dd83b2065c11c8237012646dc326868105b90a3e0ec8093229a0a3a191c093229a0762147c1d9012648841474321847208dc04991b713890a3e11c8237012646dc4e289c901c608dc1cb89dd122626844f18321043648ec16b80a90edd098610b950e83b3259c14781d9047208dc04991b7004600541918261122229c4492426184c2496c04941d984c2454c1bd80fb047208dc04991b70046005414780db07da0a3c0ec89a101f6008c00a82b501b6082c07180e1046e02c477b876287db28e44d341d981f60a3c11c8237012646dc5068023002a036c0ec89a886f70c8c1bd8399073a0a3c4d4437b847208dc04991b7064628341478a588647454c13043218f3a278a130c26101261954abf826184c22682145c56901c60f4411c82350f4233a4432885d03d21fec462426184c208e411b8093236e038c1448a170472) (ReplayFast.packedGroup 6 0x4924494410581260e54898891b123e041449387ad271e15fc485890d03be14dc2a9813b10ca248440081a8820b1bb489886b5020a493c4864105923619ec3c8872301260e540cb92b514a6217c0c988cd260a2482081c48d2492290c3c8810322622882081c093072a564c4328801128a040c2858a30820728fc3d691ed0afe28c44b885370aa604ec0d48a34801b024c1ca80e3001a05a4082817f020504163ce8661111a069a081c00d020a244c083816924325114081943b0a2e146410c80e301c2105c3ce856901c619841e88239046a1a1c84d88e111b21b4427293ad2232054c0cd82ea834f2364343419b864a0d0427b89fe8207244c006810502d2038c3ce86610206492a083c09301c6290c51083b907760ebc4d58971020e283a081c21901c6038404987e70206066c5218a2107720eec4d580b112e1066e10c80e10fce040c3ce88bd0afa15a41e89219288a02440d384e709f607a40cd8551115a21dcaee939f03c1069e070866121f2236488c915105d64e7c84b90e2820b244c00681690f3a038c330867b01260e540708219034e078c342894b24ba238446c87e7111e4464082802f041e06ac137864521ee2f542ce893a841f15e40718a2107ba0ddc4fa41ab82d20864006879d01c6069c0f1894b01c2198434288e10fce041401788d92232223c054867f0a92024c1ca925d0e4619ec2cf85ad046e083c32b8f9b0af2038c0d5852106ee2692107c2190f3a038c0f1894b01c2198434288e10fce041401788d92232223c33f854901260e5492e93570af215a415a83b7041e06ac9aa944506ee139440d41e383c6038c2a486612719078e31780e30cc203843ce81ab249618a43178219117a1f9c4479329020a040c0179219012242ca0d5c09312e228841db89aa834f038c006816901260e540bfcce910c6233c3cc416981c600343308093072a244c070817f034e05a45148a772b2a4d4c313862f015254e44d84169834e05fc071891301c200340b4866101260e54927896f130a56549a986270c5e02a4a9c8964834f05fc0b4800d034e024c0718a7712fa0edc1d686891361069e0b491f112cd05fe0718913001a05a4049839502fe0eec1dc83af12fa25944b681d912f21554996417f81c6244c070800d02d219840498395046e06ac0bf897114420ef4aca9353034e26aa0d5c0e301c219840498395046e28a44be959526a60ef431380a91f3626c20bfc0e31226038400681690cc2024c1ca922112de1e7caca93532b26189c0548865111e486421b855f08d105a6489817f001a05a40d5823f0416038c07081e302061f7c88c832322a1078e05889b103c626a211fc20b01c603840cb8093072a0f6c3cf9593078a296c4d589b10abe212a0d5c09302fe0ee400689c902d7038c070866101260e540b5417f801a05a40bf89cd13de15bc10580e301c219843c881ab138a2774113c70b02f20fcc113835d126a033c43489c08357038c3c880e10cc219ec5ea859d13121a1c47088d90fce446432286db127505fe0b481970786024a0b5d59511ca4d4a0b4c197001a05fc0b481ab143205aa0d5c17f047208dc0d589b1136e56ec0f5920a835700340bf816901c60384049839501624d4c4f78093075e27220b4c19701260e540718023046e005449483b3075e036c488891b02d249f20bfc9130e46065c071800d0cc203848f189a102d7024c1d58693139900360b5800d02fe244c0d589dd0126083c11f828b07562712145ca21141a2864349423f81260e540e685490a7a151c5098193143229aa107c093072a25b44c58193075626144b783df039906ae489817f001a278c0b58093072a008c11b8015047e06ac107896512de25b40e6819307be26143258e5a841f0864049839501c6083c14580b1255e1f9445d8863255a33a45178a0d0e2a52ba107c093072a14f410781cd135106ae0718093072a26c450b897d0162064c10592af14c61f840bd87fd130606aa11fc91302fe00340b5809301c608fc4d88a1712fa02c40c983af04164abc5318a770fc205ec1ef87fd2b7908fe011800d002a036c489817f01260e5411b8219047e25944b68193075e25e44c2816924b908fe10c80e3047e0a2c05892af0fca22ec95682c1141e0c8cad242c18126064c1d78a6a8517269c0c989ae847f2684107c21901260e5407180b10e1a4aba0bfc91302fe0ad400689e3047e0a2c4f3820f12cd0a2e006828b27d2024a145c23f02fe278c32689c901c6024c1ca87a113e24a1a11fc16b13b9083e11589ef12124ac20bfc17f001a05ac049839501c6243448e89231222083c0bc828923d220dc41888bd10a249dc3b0831f0af905fe006816b01c605fc51b89b112fa0a2410580b123d24a24957417f8046003400a80db06e2038c0bf89670646268405895a482ff038c11b8971128e26aa0bec0731d65003604980e3046e05fc1db83ad077600344db91ff143900360bf816b1226277404983ad076e065c4e280e3046e00348ff89aa801b038c0068837064247a2006c0e30cca1c2c3c982190ad203841e888bd0fce223ca1b932522be4b0c92c802f00a600340be84e5119220e4145417da1c6107c2e89228801b0fec0488093072a038c115888110f61f740068887017205f49cf8d3124ed05fe4f1816b01260e54071817f123a248c48d8ce9039a)))) (q (q (ReplayFast.packedGroup 6 0xa261448e9d262a3a7c145c4db1ba90a262608e9e8433444434141fb8cbe12243ce9219222216aa0f1c1d10ae215cc6698cd10a7a2e7a0e8c219099e098429b81fb03e6078c0e780d1015207442b8857719a60a2465a83bb19b10a261ca87a119824a1455e42618ae2334c2b9824b8a76334211fc6030d9108660f18dd4841711c469d41e383c609840e881c5047e092a0f1c1e303a207141258219041608fe10181f3022608fc72642198a6e3e6c9f38468841707441dd81e304964c540e283950ae615dc313864b051234e4690821904163582144ce511bf636d428982b928063912125c57119a6092c130c4b7262a07440e281e31b7e1334753874f1d460b1c708424b8ae2092c678425789ae39f2125c5710ae6089e29f8ce483c7089c0e8857103c60ef462a41e383c6092c29f82270ae233c2125c261044f078c0e885730a8a14e467583bd18a5078e2b98cd103c633640e883bd18a1078e2b8853b19a5074e38086c883a3078c0e881d30a8a14e42b98cea83a7078c0e893b70a7633620e8c1e303a2092c2b882610a7e334a0e8c1d30a6e07cc0fd81d1262a3a720e9c1e30a6e07cc0fd81d1262a074c06c93410ae208fc12b8e7304c2089c66942618ae215cc67242278ae215dc29f8d511906098474a84711d160a2422f8226851314dc51e4261a7ce116471282bf1d45095e0f181fb0a6e4d0411f84b722fd092e2b885750ae635e46bd849b1ad108fe2bb823f0a7214ec6a0848b15c908fe2b985770456122ca07422b95ba151457741e38a6e07cc0fd81d1262a074c9a081970efe1ddc391875b08b2192c22f81e2843315cc2bb93ed1a71078e29b82190af6078c25b8227899639f20f1c7770ae215dc6b281e3091a34ea10cce931cf23a7470685c30082132c28988af081d083e8958e508417197c0f4c21b2b05078e56f922b153d07863d28c0c83bf2d4457e839b15fd07663c883a90c5e25720d5c63d0c8e16d20d3c50309124a8a0d2c1a509122dbc6be84fb209a2dda0d2cb5f09f6141c5b0904d16cd066e00891988303122c2468d6482ff010c5d3417d82fa2f8c61a8509162d05f658a8c430a1630c20bcc3d30f66573a0bbd4cd02d7449c94f41678a1614246a7415382a617f40b38b670a022d820b3c50310f1054e6a18b650bfa562a08fc16d1b4d041e08e84c7094104162df84d70e521f0420840838b8e1c04a154061891a525a006c015046e08d42d680230b3e038c041800d13de01844d08105138209247d08f6706460aec15c81931f6a3bec4ec865708c2036c94c8fb30a762772082c239046a3a8403089a10106038c489826f0b6208e4013801d046a08dc00a808b126a01cc7658eb91d8e3b0411d832305120a34125883f032612d476c4061847208d4030810513823a842ce89d5019e141449a41058106038c489826f003a08d400a8249011624d40398ec080c300344f7808301c6244c070826f01260e5411a89c9042e1e54ac9886510ba446403089c5020a0c6c3da90f706ce17f44f14105801a27bc04180e31226038413783d10472007411a801513823a844ea856d020a041c17293550da20d040a981e9011624d41ba80731d95041e041826f003a08dc00a82c91edd041611a823913823a844ea856d223227bc48480e301c20f442d8859f045608dc7d08fa711fe0a4c1ba86630faa054c08f8953019e1b1c7db869728661acc4024061832627f44ec810512cd00360308107001a244a083c093077a259a006c08300c20034049896707760a3c4e489e30f3e05aa030c00d1226059c030810713c5059e04180e3122624240cb80930472008c1158235046e005406d89a108e64b9405889470e9e08ec77e8efb1e063c44146824904961a5c40282568107244c0418989001a024c0118237002a059c4d089ef02ee27241d783bb0646259c06d80b11df905de0b5879f0f36278c2ff80ce82d70f6c4d08093072a08e411b959310ca2174400884f02d6259c1df80b1032656ec4ec817703d650e449c89dd0a6e1e9c2c1416b9342038c04983b5138a4bdc41489d882cf020c4f7817d13c6018604983b913920ef44b38655072a48d443287e710020ecc4e28179042e038c07083d102d654e403080a903d206940808167126905f600681078f4a193485640839226262430081070106003415a80e301c211bc049839513c627243308791042e48c4432885d10ce216c88c915111fe05fc1d880d9138a1c2c0be89d90ab61104a24846913ba189c247959482fb038c1e88239046a15ac0c088c503d205f43688153068227020bfc72301260f0c4b3837103261f1491f89d8820f020c4c480e301c2024c1db83ab0c02237c30189e312ce271406786610f22082c11385b313b9020e4c4800d01260e5407180830c02041c1d689e313422714191862f03b207844ec944913b9041e30087230126278c4d083c712ce1e44317819314be2762041c9890c021c8c0068093072a038c2cf85ad0cae268423985a702fe51248f68eeb0f1a299404186610c5e0984083408381260e540718a2b14ce286c10b8c9d010505fe4f1848f13b905f614b88c882d31c4ca58410794f226a2081c79d0d0d00364898103001a009c00a89e3139a122c4ee9299126a051c4b389d1027618044dd817d131104162a18093072a03944729296820700345368103020a) (ReplayFast.packedGroup 6 0x1ace0228570897f1acc25f8f6309ae3d5a25fc4bf09823d6a359d55b1ec91a4e38a83af0eb11a26335881d090653a207bc0f723b11a1e05182028d0b0bbca4c467f99720ebc65646658cca05cc0b78f248ccb3aec0b88eb0800f001c5244179800e05e2032c00700c9198e0038ba682ff001c0bf464d800e28e2324c007259d191600394dc8c53001ca7645ff800e45922e8c0072a4d16ce0038a2c8633001c18c41dd800e07722d8c00714ad16ae003955e8b4f001cae6459d800e35da04cc0070131163e00395ce8afb001cadf4577800e41ba2bac0071a3915ce00386488ae3001c852456f800e518a2b6c007257d15a600393028abb001c9834555800e26d2290c00718b1146600391ca8a2f001c3f642f3800e0bca280c0071205139e003919a887b001c89a4419800e26b2204c007215d0f3e00390ec877b001c4cd428f800e427a102c0070f15080e003820483e72d6427d8b5683c7078c0f98c310a0630ba0f9c5091f75078e5878b1109f62c520e8c6d90e09043e00381ad2149002e2418ca6800b002c00280b4820f001c11a87390e8619048cd85b480ab15eca5f8408800f043c0f984071c9a001c02a80a9007610c410181d10c4e372c70293151106041c8a08e09051e21ac9f384b510463a246fa41d184063854101810f000e015421881f31c9a00ec0e88e5708aa041c70281e31c12102c270809108e221ac3dd887708320a562c7843c841f1bcc8cb4203800e375410781f300aa080c6e782c31c6d083e0f980550406373c15a82b9058e38841078e5d03a2395c2b885750aee171430c875302a6195a107d3e7021e10c4726940d1c81080e0e88e57262a07cc2e180550076103443a88171bde0b0c10193e1097239ca101c1f3080e080a083c00703e612e40f140559b6a001c6ea81d1282e395a003c1f303a2395c10784c7000e4f9c22a83bd00aa373c7148db11b8901560f9820f098e00fc003840b10d6208c1de81d11cae11549f38499021e10c42038df5051e38546d6829505c212d2003c055021e10c40838e9b000e3a42083c1f3041e131c0878431007e102c43588750f76225c3fb81071d0e360c149942f1ce238741bb8e66820f07cc01f820f098e102c43a87f7021e10c46c180071cde1c04a05400783e6083c263803f081621ac44b88770f7639342708471000e041a107c0551b0e398a003c5930b22001a02ac4e7041e0154716420f8aea15cc107405583e616fc01f84dd081e21c4465886b022e21d434b920f023650ccab183cf00aa4ed2003c43d000e1072273c1f30b7e00fc26e840f10d6225c34a8c15020e1414ab144e58076465a25ac05f050243ea250c50919b907ce087843303e511ce2478c2887db24fc40641f383e6080c23941f3896a15c42ba84a11bbe263c25a93091cfa043c2188e7709c21c04736877703e6074472b93e10e020fbc89c83ed0ae215d42848d2b06a2180c61c44a1896a50b42ba93091cfa043c21884a11ced12d6219810e89474ffc238885910f512862708cce821f364c087817307d90ef60e884571cad043e6c98e31021e502a190c4350bb618120fdc59b0c09078e70893151b95043e37687010bfa07ec08782030066078a101d42d04063a0c6f884b9262a3a9a101d42d09a212ec9fc8dde821f07ec0e88e57040607cc2bb842d06423a4474f844f08ba3a6c6e3810f08e203fc55d4321877a0c82239c5710aea334c667850307d90ef60e88e5709761354227845d077a4c5422d8e9d1d463a543e38dbe877b15c42ba85771bc6379c6f283ed08e2142427f8d428643074472b82030ae207cc2bb845d19a6330466a810f28762af20fdc1d11cae385c0fd83bd1b964c5470884bb2ae6380c22e8320877b15c42bb816f166e2cfc5a084891c19078e2ba85731cc60ef434b869503c5105e0198dc887db15c42ba83df96722cfc27d8b3a87bb16a422643d18c7a1a3a1dece3d232e398a1d6d41105250de6163937a851b172c146437780be0dca1bac03300a209cc03c437384fe3702192c02105610c8e5478a8d0a022a4a190cd8f1b5a074472b820303e615dc227842d1c1a043c7048e0501fe430a18fc877112e128a175c03304ee19d2172c2bb0c6d0b8e0b882c9807e1fca160c5db08550afe270829310fa4daa14bc045028d0a4e27090e2851f37cc70a8e051c0636b4708916b09c25022146c6190e9e0b3c32b428b80724d9a144c0ff0e8909862e0929284af1704ab841fb8d2a1a5c70893b31bfd078e1078e2c8303060469d41d183c612dc0fd930903a2133c0a58de883f7098429b877f0eee15d42b985770eaa0a24ace8451004212bc0fd82571d4e12fc74142578982095a0fdc7770efe14dc1308755051215dc22c84370c4e192c101857103e615cc1458d5f1a7235840fd811315b90a2e0e887770efe14dc13087550c96195414484370aee116414582030ae207cc29e8d3b18e20a3c0c0828c851f080c2b881f31b7602c4146c11315bd0a2e31382030ae207cc2bb8bcd177e2f3c0fd8113153d09860e8828b04c24faa145c5710ae625ec14585390a7e2f82145c5730ae225ec5ed854517b10a260e881e305120a2c147828d0a820a4a145ce9b09820a2a149c5710ae615dc5e185471a910a3e23884b7051d0a2e74a931505150a3e2668ea7114a3a42146c5710ae615dc5e285391785)) (q (ReplayFast.packedGroup 6 0x27411b80a90086042c084843100fe3e0c80b8faf20424aac015822d166616f41fb85d306fa262443588091fde1a6c81848259ece1f544128f80947b088c8eb46118c22209604a8471104a4ffa51cc4712a3a2cca51bc2bb1f42289c51ac05104e654d250dceb91dba0b147674a17942e286c5d5839f177928c61eb85b50dce15b4a88422f87f208ba440c471110128be2388dd7012e1252516c5fd056a04447cd823712021faca7d8601145a01fc0428a2f0ee61ecc3d28d4b096a03ac2d983c8945f436c34784b50f06199ca708340945b0ad40888f9b139646ec52c89a094573fc47bc82c51ffd28a66d98e59058e37da513d0692039288670f8e59057637da50ec8f906da101250dc397074a2ec250cc1df1609285e1d183a9073a341a413cf7b1f563b3ca4d90028c931924413437b9ef64dfc80142c39c3e0adc6fb42bda5f20dec16182bd1edd283615a93911419284e7f88f0505863de2480c9011ef63c1c163900e941f184461e4a0d9c3e4bec6d94a05807e3c8a4ffc33d13e21dcc3c1908893fb16f4abc49f58132509a4f8c6e706792596021919912c9240e2b689028147028ca4e49ef83fa48024b2c8bf12c9279e2a9926e93c7119c23689d98aa64f924ebc0cf0a1a334a4eac2a506fa274e3738340939b141c59c470b8b521c2a4e4c6250b6927164d38284938317141e982232b5e1ebc37d86290cae1cfc2b7914f087926ee1b589b7a53e263a3f6c7ed1a5126d6a3284a920fd26c65868503183d26be38e871914c126b650395aa935717144b647ed8fda479a363c56f220116ae03f928282ef0f4c345868d0b8a118422c845f0c960f441e386c7248617ac0bb432f865e0e4a0bbc0cd06d6088c1e98177029626ac084807f0b5616b479e89d0935743f421a490d87261c6448646c78b8e15f436349a99e7a2ce24d3c5dd0aed2696a098562934310cc233499b85de0a124ccd2810055262e3c187750e092626508824d0ab92616187802a8bf31c6438e85f8930700ac9e5836892374e8c86043cf87aa08141e7891a92fb1c641c949678ef6259a457d267115e4e44073820292f3509c1264971928227824b7c74f0b9625b63148656855b188415649678c4a1b9a4b2c043294205fa3b2c6510c821b9a2d6c22307a604244fc80c101a21d94101459f8b5a167c32b42ad870a0ab24aed0b121711c8652a87208ecb1d941e3494b860e09924a3d183060d25163bd8381068124ee9d481ef127524fea6a84ac927753a42d0857687071b9c102400784c60b8407183d906fa0a8c1c18997000d220e00c88829273032444249318f4615ca494c2b50791249e17080e307b2081417d86e70bca09aa491c4e704d51376199820489b3136426e8f9e9243136425f491f897e13748d8491d8c2a246e38c85b49107003c44149199bba1b942da49138b520ac20f9c1f31672347c2818d2283e707cc28484ff1a552446931919c845708ac29c853b15c9243638e85b492172b542448ade8a47148c9f249098396429a481c58f026d239626984d5099e417a373c6e70dc616d2191caf1064506460c885328c3f187c10248e1a4920f2246cc6f90dfe0812462c65111690bde89782f6917718642da48b78ea60f2245ac2e101c60f6430c82ef111922be1c180a327f522b639f874b040922a60f882010229229605080f891232964233488f83de461a04dc09b01b514be2f2852e911b214432b48878f461d5a442c26b1412265c10148838036282a440c5bb2a3a23b243ec4a70acd21ee04980eb10f6005a43cc879074a0e8c5e9487b8cda48748c185191d491f7e07583d90192061c7f3856913a60c1c4c887de90f3349c1d48bb490d309fc8da485d93463352324c66d28be010c50583d9012619244cb89ca90b302743118c2314821132249d48507460e945c840ad815a1252205c57b0996124cae0840a90a31b6420c484f8e8615f241bc093106d20a62e280930bd61ecc34588289097088c089483faa2e27aa413c04300be504c04e85a1104e0aaa41cc56d0b6920de4eb83909063090490d48298a3216d2413c093005609b40c58309138d208e094802a8e5f1ca439790109037173c7034807957a2a1c09d8a96900b26743aa47fd8baa1e32154c309055200aa3f9cf8b20f6410a3f7d53b20691fb639f856e8fd707c410081128fd3031c23480a505b114b62ea852c8fcb1dcc3c1868e8fc304746c184e128621fba3efc12d02c91f567e990248f933e1c7ed82bb207d1f1e15a926707fd1f062e0947c8f7b4c347ff4791856a3e6c3c88c228f6b2644279479d818200aa3cdc44900551e663c287790e090f4633383d08f273c2c7c182b91fad1e4699a93e48f1f15b418a478d8c3e113213dc345049209ea3c5c5d50a651dfe38981948bd30f542f48204863f04740cf8037063e1fbc0a1477788e237aa0c7c18f0ecb062c01547618b0215fc0f693448e8b056c09b473587b61e1c1e18ff08e6708742b4427b84f63bfc877470b99fa186423346db8546063c952909c8b7f0df4892430780ce018c101420989122a3a0ccc1350d5a33e202bc5bf00761a5c1fc811b09ba42fc90786db10d621c410491970332045c4659481060e1af40aa870b0f1e1cd484088cd0eca015c4034289806a0a22386c5c3238d1c1e26e92948db7137445a8eed28d11b4e27a815d0299) (q (ReplayFast.packedGroup 6 0x16d44548519142d22be18583648c8f51cca7d81772012001c32382bd0c32283404982b50d1a1a2c2f584310b6a4d0ca3a90050a32169c0a98c2308e2401a454cdd929d205d218fc4c3063d224e98b8b8e910307d4053899690fb2e6c1d28ba8873b0e745cd486d872e0e8c5cc482587ae265c015820302620d02390cfb320663f6c8158611204518c65b58b6d0a762dc230acc1d068e304a2e9c9b1184116ee2a38545172116b64fc8d328b2f169cae985b48a031404067454d932253dcae986e1035514061ab83531669129627b898e892f3c447c582b91fbd015e46f8f0b202e391c81b90211e76015c7f741778bfa05da215cf83202e3cec99f832f9f063ebc1388ff882ef0cbc068800708560cbc13e84970c02443415a868d02ee525224bc0d10c02001c346868b00860ad411194950b560dac0bb934f0b590f561ea820288570cbc068842a892b44b476843c59f9a3fe47d48ff70c223fd2197c0070d161a34300811129f61fac13e83c523c2525425a832f210612543bd8615092e0d041b544978b3a15b40948720892b1804003868d0d161fac2b7820506d64d0c37486e3148a06aa197c32f000e04441e291e1096a1a34a4a827d29f6180415a83c7128a0daa197c2b5000e53ec1e291e1044622bc346949504fa1faca39868b0c0208141e3832f06d50f1613e94fb022218041e2921d096a12543bd8d4b12bd125600386010d1a1a2c3f5820512be4d0c374898e885709f449443f79e123df415c8fd0878b53ec1e28007056a08746ec88ae878b5494003427d8c96001a118caf916322c340728b12823f14e45ed40ada4be3d9a04bc597239d001e2fe8006809f00c408f4007800e3e2402784310c0210b400385f50bd628b415a8097224e421c90e911d21b652240ed8edd23061e9413e8601203a170c81a867b01f615345ba8b3310ea21b43fb8893092e15ec81f934d1e82134c0b780012115025e07d8007009e10b4218901d1dba273c7da409588e2125404b93b8809f001c8128a2d0fca40d4a3a804f086654349a184f708a62624816404f800e0ad45168f89206a17d42f5867b01f64074599886d1126125424b84710af240b404a804f015a4872027c007056a18047c485c30bd603ec25a90fb147a296476e804f078a523a04ac007206a03ec33d82b51f122ccc4368893092a11c481685c3237629645214007812a1804003912721b61e94218918303b6522490e910d210e17d42f582b5046209f66118cfd0616546a118c0950c02001c89390db0f4a10c4a448a2d0cda517c13e806b085a08d42f5854d08562dd4066846310fa00aa003c0950c020fdc0039343145a012404a809d0461001e15a8095145a027486f94750bea17ac00f8007015b21649f28cfd094a263a003c2b5012a28b404e90df0d1e1e9400386011f06239c123858d046a17ac33d80fb146a3ae40858109096a220c51f80ad1272285a003c0950c02001c1fbd21d23124d0c4db43c584ee0dbc2024007812a28b404e800726860124118c2350fca02eea7b898e800f0ad404a8a2d013a437ca3a85f50bd6001c52c885927ca33f406684ab141610d2003c0fb0cf60b140038095015a02ec11882b5145a034404e90df0d1e1e9447383c8846340148038881200502ee76a8ed314723b42056c2b5145a027486f88e728ea091c2c682350bd618040858109096a272c4418a3f0fca007c94f8939288614041e290051312401a003c2b5012a28b404e90df11ce16f42f5860101f6001c80b8ed72042014ca47827706de3fe2003c2b5145a027486f88e7048e163411a86010086042c08484b51396220c0ed868f2556001c49c87a5078902561188a2d012a10b405d80ad1ede183c22988248463025421680bb0ac602b68dd82b50cf603ec52c8f811f063d9c0568f7e81770aec04a842d145a19ec07d80bb0ac63e843ea80ad08a63f5205dc09508661804216950d0fca13dc45482c5268628b48dd82b50cf603eca09950514b2140447382310176401480380ad1f5508c68848f90812b29045168a371436174c33d80fb144e16ec476886d1126125c04a857b08ae3e1a04acf67144e0144a9a8f6f0c1e16ec476886f11a618c44368893092e422c4358877006a0fdc1188fdd1f0202549cf87b90a7604647c3911703963bba520ca1b144e286c2e985bb1482290e516867b01f6115c3e484cb0af646aa50eca1d1a964a7c5228996948328dc50d85d31ee63dbc7dc8431104928de50d8a27143603ec51b82bb143629042188ec6948328b450d82bb1f42174c33d8b3301f621b444984970faa02b42bd8fd508ae1f2250dca1b0ba608dc51682b5272602748dd93732a0a296451f8eb91efa28b415a91bb2a0a239c2dd88ed10ea1f4c01a86011ece3a341b78f78946b3df47bf88811f0102b69ff84710159286e2e98a2d14360b1415a91bb2a0a239ca0993930cf603ec3f28501148228d405d9002948316f407d8fad1f5623b44368893092e15ec5568fb2943728b42e982b5237654144738237272602749b98a59147e504c33d80fb1da2286c3f28b330a0221b444984970af62ab476d4a3f8a9a239c51686010086042c084843100fe1f9400f94f70056062c101899706da23e47fb8ff5131311c40a945d38ac63e0c51682b523764dcca0986070ba603ec76b8faf04e60144a9a90168ba7) (ReplayFast.packedGroup 6 0x1f1e51e800c8dd353e4006460f810e0204044800d005505ae123816a8ad74f5cad342538ad6094a23dc60f08f5169e2648da6830f061c6ce4145874a05122cbc007229d15d62a095028a9b536c94f41db8dd251820e0c6130ae905e679a8ff31ef252e4800415387920af207bc0f7086217f41b79131137503de00384310bfa076c34681c10336003407b804325c615348f6898e81ef001c21984310bd617f40ed868b0b8a1a340e0819b001a03dc1e99131220607ac0f681ef23b206ac1e8869102f2169c2be856d13fe272c85482af0b2e29740a98b790f8e1e4c1fb918b12f21fee020820e8b2f11543fe853081ef001c21985eb0bfa076c345868d0382003407b858523da07b40f887fb03560f442c7857d0ada46944ff8f3d11f20f240f040f7800e10cc21885eb0bfa076c34585c50d1a07040cd800d03560f4407b8597055e28c447c88908b2f0f642c78a55131d03de34685c50d16001c00685eb035603dc2fe819b08aa56743fe8597055e28c44af88f914ba38bc6ee459787b2220c493858f2a5103de00384310bd617f400691d901ee07f410094e91462165c4af8a5c8383193c0ed41b5838206d40bf4999852e049c29049799efe3d9c5268f80921f140453148919ef23c147f98ff51ff23f347fb808f141d0a768608263248907867f88f791e0a37e47f941db853a1e940f0843303b6001c0cd889125c60a8c97648918f4a1a3c856846708da1564a2c47cf9efa40741638f0886e33c8c7a082c71de10a760f08433086217f43f28007001a0a74021808b0032017402d805f29ee4b8c854929905464af41b88a1d14b90dc69b98a590ad2070423142a38086022c00c80a912f2259214ec1e1086610c42fe87e5053a2404151837122621f3c95d43718bfa19ec1a9836f1ef23c147ff8ff314ee3f321a9c3531d890a8e0f084331122078414e8901086217f43f281db121e26644e590a903fa0dc214ec1e1086610c42fe87e5053a3e6c15187b3226229d44cc836a94ef170c59990c7219929d688187cf83da0dc627b8a5c85473e6c1b783c1079228b47e68f791e0a3ffc7f98371032e01043e7429d83c210cc44881e1086610c488e80f707820f2415282a30de90786003800d053a078433392a9086217f43f28a750086022c00c94f72492263a53ac2d905be0ecc713919929312396472928c94e729cc7a384bd209529b67bf8f811ece3e0c526c6111edd2726003800d139128d67d682711ef91c2e80b9013200640543c3847117650a762fe870b06d628d447386670f6642b48989327053a12d415a8433086217f43f280071a8e440c1d581ed1c4e13dc04590f5000e10ac7c8832316f2054c2458b3f0802299a51ac70b056a10cc2fe80070cf60db447c8a35149a1ec48f695e708ae46945364a738972134c7a54a6d9fe63ffc7bc8ff71e6a01042698e0a949b10c4003800d146a010c3f2808b003253dc2fe898e946b1c2c14e843305b228d43d895e7215a1a3c3338467014a293251ac431086612d42fe836d11f23ea47f98f791fea2ccc43587bb21c6285e26f898e8e1710c42fe929f0e16261e898898e8e170a742fe836f07ae12d421985f50bd61f94003833b067e07d40f6817f0cc60b64532870b1c4d0a762198431000e19b488e80f71106022c02182df05b20a6414e80110dea0f0a252d01f1fda3df44c38f38803f1a8c50b4007800e193c51a80070866034c00384a5268e1ec4856801f287e039c894855328b129ae59f8351181127c619e9507132d26364f882350671248601589e113190ace16c8a650565130e261892120b9299e7f98dcf1ef1299616c837d05bd298e61a8c1d06aa2c3a52fc68b0d1a17745184a5b8cd215ca501d5071405295e2c784f494ab1b842784a5399722cfc1a38ca49493214450f8798948b04c410144a5894a034c00344a5894a28d230ac615161d290e2c682711bed28e61a883451691129651c85fd08621f94a7d84a487c31e541f0497792ee32a2520c99109e9272633489c8947f3b6c7d982731f0d12a601384a8923f46c448f91b9097d28f600380d32aa128e6327800692071faca398902946f1e1c5c64a35aa6e001a516d4e3019d246648c8204928f091c2c6805f128d209e62d88271899286e1eb868d0c7a06ac373856d0681255e7bd89571f55285e350813694170e0418949b7860e09a24d8c5f50b69032605e80c9005525164a28f7a93334a7c52e4989870216724a2cdcf20051cce1e48733078124a61248c48800f17f4003934318e923b6a5a87e509ed21ee1a88345163920de2be8ce0904f0e9c5c946478efa1d6a273ca7b079109d62c684e704ea09c46c545198b5a0cfa273c58d1b2e09cc700435386a6319c1a88b2a86a70d4c1ab8b1e84fb2fac583834717d105de123826702d71634273409582d63a82003c0070c96001c28c91830d1a171413e8177228617ac43d92f1106e191c003827d02ee171428c868d0bd621ec97886010cf603ec7e79009012a3b3c7bd842d224e209c454c2731f55146628c921d096a09f4003804302ee450c049807f0bd610c422c864901a203040d58999142d19267e790091f56401430890068c8f034450b451984fa042c0bb8007056a4bc432491ba812b11648028095200d09f6088827d0c8e001c0bb82bd0c32450c04982b528e61714346868b0bd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12d401584ab861a0d0201fc0f700ae0dbc1b294fb12a64bac042807f086210cc380870307ae12ac01080e70b660a5cab6803e895717b42fb86df00562d2c3fe844714c212ac68744af886610c41b787010e060d9402b80f7001a066c4af8b4d190a110c22084b514c2491c94f86df2ada12bc5a4927b271e15fc92481ed08aa0d04159830b14b20f246558f9b201640142708c6e951f0ad45474b4d80ae0dbc1b2819b0e062d2ca6c8a7c96971e34a2c857296270b6403446f580421bd201fc445134100de01b803f00763bc257eceab10b92a26ab5885c94fb03dc526ccc92bb62aec2448ac2944b2af4660848d19a927066048c050912302a4d0ccc119a6122466a4995a02e3e0c81b94b91e75258e0ee930f05e524be12b8fe88a0314045848c0302270d5406740579342044c02b92370f4e44c4975924f01ee10cc0fd8d2925c20ad40a58890907f24c41b241138866044a41cc90100d11c5e071895312e624bc4b1824906ca3ea2089c11308cd1396186802a822710c40898a4d00ae03dc27291e104461ebc42583f101ce270490f82b513fd139652685ed00ae021403f84650b8a189ca7d84312b4e54fc08980f708ee139441f89eb0cb2184ca468597040e087438b874d03e6052c4c5956d0686522c6ad4717aa120a6c01587170acd139607b805729f6293421895a70c4e139423bc0e308ee25cc51289950cc2522a272ca4d10721b7c37b84e49073044c02b9051149a17b42e284312a7e53ec3f580f71072139437e8629077913961b28a4d0bda015c2e2843129f6569c08986ed09ca186448144e586ca16d43488ad509c9240e56a83c4907317143f183410e06070441c48e5883222b404943a987520e8c65f411380ae12d40758113043a272c2ee843129f62934ad3805f01ee02142fb846708ca2c4c00b8a7d0caa23940a5890291cb12d40758113043a017c11a93f711c9240ea7d922713ca0a6c4818703105d29f632b88b50ea6290a526c43308ce03dc218805729f6479cae9898e93671ebc9934209952208245444061966e018454344a189fe1282490cf271f3a558c7cb40578866015a39ec7ad13651c2e4cf885c80af015c23341e18c42187446c4057801a03dc02b91310862171439e82b527fa243c93d85ed0f5a4e3c0f681ef03e215fc240892114fa1bdc380874d0b521a8c1de898d13960bd416782990e16293430a81e092431bb415a800d2ada2482487c5c5226207ec365889186de55b448781788e7b10c42e28057226203dc200927b0f5a4e3c0f8924927ea528ca8483c90ae610f415e827d112110069248d2880af066c07b846508624ff420080570bb30ad450540579c92171429b85d90e7a3e0c80b8b3310ea205c79d8f0b0c4e40dca5c89250f26238c7408056880310c407b846527fa2d3415a8401113621744dc93a515fa3ce2200c431001a03dc9fe8b4d0c860ad432a840116962982200c5c503f65404970847f15ae11cc4c7929f06d605e4200834d869a2cc25a6c5c508ca17645a68b510e021bdc37e874d27ea528ca848891040a15cc1e9827c96a355b4555caab15652d362e28465141a2d2439ec6f70dfa1d344b645d983f634a48f3873d0ab21d242ec856f28a2283452e4b4b8d221bb4ab68a629347268c6ad4ab5956a576c5584b49aada2172591c54d131d2c7e3a693c4894b4524ab684a4963b0f5c36f8628963345242524b159f3601a2589c5a118d64982586c76725351d663d1875887070f5c1c14b05a0ae3c7c0ce8f5c95ff3fcc7bc8a791b9d2bf625e901895f35594642487b93da308c3af427d90f609f2295c0410a551e6e6328b2906a22fd23a2c98d0e8a1e6a56acad50c292bc6236943f01ce279a577c43108712b560f981e3169a0d441a284fb169521ee43d8c5d06962c7a252c4a51b9e103c7c593cd1eed2b2e79d84db206d2b1e1b884d50fe52ab63f78a0a955731c42478c72954f13dc278815d1cf52a8e4f0884a953743448e14a8f94b23e6a291c4670a4611b251cc9e708d907ee2d181fa8c2b185451c8cfb06962ce2263cf2d1f5a131c7d84a7f9efa3e142638f2289cb3c148008ff314f213924b9ca2512a625cc4974a7d8f5a18e437b8a6103e218a253dca752b3d29e6906900094ef17b4376800d056a24865318691142923962b384550e2e248226cc8e5274a3ca426c8f2a94eb1344266901a94c7298c77a8f8b09ca3df2531d3a51e120a2c80f49b993723c8a52acf2d097a3ec2526d3a509a63c8a523cbcd1792140c580499f9ae6267c26a9040857f3ebc8108fef057e40c2521c2bd00d128f62cd865694633e2c7ef8f111c26407a50ecbc71546122c5ee4473954e30ac5538a4708e51b16362939914a9283e4f98484806f3c2401b8f3894173e0c9d290168a5700ec77a45258a56149423249ff94da4e9480990151f5a405c3088fd085f34d6c02f935901d60be24d9c45b0afd26667f993a51ef125e685c954f0129257e00991a28bcf449c2f387628a4326640d785208f572e4c62d83a1189517a60198dfc89931eac2f442a9846e0aa2083c651020d013e264804e84a7083412940178dd2005a436c86d2a252426166890892770bb449d483f8d1620fa172c5bd05c9249e37489b291ef290c71746ab8d56282a36dc0ef0db51a4e3d4869283571f1c0d54883891a486238bc71711ed) (ReplayFast.packedGroup 6 0x313458d835117cd015eaa086a3026204b41ea831280ab3e6c1be890080773dec9479002800710cc042800300ae3c2c80b803b01f6478402a880b0b2e3f5c7c185c3270612d419740558872000c02b808500761ff442580e708aa40ccace89811f060f4c8f0901701ee132c5a7886b0f7612d42188faf20420a4c871903109be14944c787af087a15bc883403b8872000c02b861700763fe44af9017010a03dc2e28055052e517479d403b80062ab400190171f06170c02b86170c4e3c2c01d8085086e03dc898840d10d621c43dd88cb0b8a10c481082190dda0d7c380840b13963ebc7f7829321ce40c210cc36b236a15347d78323295a470c10c8882814b41249d28f8e810b000c20787ef1f060ddc280834305b653ec724805725d611342e386f70dfa10c427b861f00fe02142f680a4889b405c8358dce881f000c1bb82db29f63c2c80b803b00ae03dc313861708621404376834325d6569c23b8a610d22103c35189e915a9103e80b903720d6465a1bbc003202e3e0c2e18ff906de0d9436f86ed1e1600ec72480570e061c0430f906b081e21ac43887bb1196102c7f783771f5e17dc2189021253e0a4c818912b224a49142eb90e88817405c2e1903720d64d8216dc40b0a02000c02b80f705b610e60018aac85b717dc1a1861705b6176432b440b80063fe41b783650dbe1bb400680031e16405c01d8e4900ae1c0c38085f70bda41ac30f90370b6a1a448cb40038866000a16dc7a3001a1b6453086c10e0905e63a795e080ab45347a98656807f195416c82df07664eea01bc46f190a10e4ab481788007000c898803f00ae03dc01b846f0ffa00344af8431190a12d40bc80550f5e17b42fb910303da07bc10f843b090a0a5c30d89f313161a8422082db03e7078c57e8a3480ab00fc00180370ffa11bc2188c85096a05e44af819b2262015c07b8055089a29647cd8a5d156e11b446186f31cf628c202ac0f703f61ff4218800d2262479c4f5848503fa46b44c74037800644c41e9803f01ee00dca3995af10165254111884b0ee2145c0738bd503f62d645088530806f2d34001400583f63382001c005006e000c07694fb24721faca39894d043a48bc01f805703e60154221844108da10c42f68c8505b612d438b42db943e159a0f9c037000603b4a7d9239245e263a002c057006e000c07694fb2472021403f87eb28e6253410e922f08de03ec01f80f7000a015422a81f3029614820f9cff31ffa14ac205408d8e9e1b040498a6080ab262c57740058a023fcc295845508163ff2001c03729f651cc3f580fb007e015c03f8085000a4bac02a8003086217dc2f695a7011a1bf437b861f0149023602b803f006e53ec03f800525d6021407d947300aa000c4c5808d0c460b647cd922704fa12d43f1408d806e001407b808500aa02340a686f5029502964b985b515aa149c052882e811b4bac5a840039fe63ffc001852b05b5000e7f98f0500761ef400180b5277a065c0468fcd046e4f94291846d0056156497781f3029604dc0348a650e69015601b800525d6021403f94fb28e61fac07d803f00ae03dc313861700aa115421885c50bda569c24f86fd0dee148423b8a1f077a195c8be814a8a4317b42e286170c4e11dc53081230d461d1456a449f81ee29ec4d0405580aa3fca002c03701f600fc02b85011fe63c1401d80551ffe45044358875112e1f749868ff31e0a00ec07d93bd000a3f3431193e50a462bc42888ffb131e12e426f849e80ab3c1401d8f790b862ccc43a88710fba22c402a8fcd07fe4ef202ad3e508aa14447fe857b099601542a78723032e068ca928ff0806f00fc02b895f006e11bc2188c85096a05e4280852127fa49ecad081ed03de1f8c242898b1cf6185452a89b904e24d72290c03f01ee00dc2908431190a12d423781790a0217b42fb800d00ae110c23686d90b6a4ff45a486a3154e1e3a478cff309a63cd2290c03708de00fc02b84550862321425a81790a02568402b8617001a17142378431190a12d40bc85010db229842f6852102461a8c461878faa222b52290c46f01ee10c464284b502f214042f685c500ae115430b800d0f32262c53d8a77111905e67f98f791fea3ea454d8b32806f257c0cd803f00ae03dc2908a7d27fa492401b817908da1bb493d87ad13ce154c4ec81f10c3638ec5a58f9b2ada1e3c58c41798a0207ec3de8ce102f114860cd805701ee185cace85c508aa29f49fe88f10afe195c3d682b5121d113616c8623118d10be1ca950e807f015c01f8aa323c214843d7822307e2165c42583d32262039ca7d805701ee113421784512b4e149a2cbca5907564eea293cf9b16251136a7d9473129a1c0437d85f70bda187c2cb844d087a149c2ea8a7b149d187e30d861e954700fc8988aa296c72f3c54f848f17992a8e29080f727fa1c042198b488a430dac01f83d301ee2f54218843303f644c4290947329f601fc04291e10446212c55184b5129a039c5ac8a1102520d043b9877b07e214c634c853096b333845a8d56d1341148607b803f226207ec5a8852119c22d225a8c03f169b03dc8988a4c8ffb03b442545b3954a302c2478c088a43257c1e98045052e022c10f805b0a4212143ba91c4895f30c4619848f155100fe1b785f708620d9436f84af29f601fc0428953007e10e4642844513e6)) (q (ReplayFast.packedGroup 6 0x262c4988723045a1bb44ee89df1972329452482132a8e0554127c60710c2210c194832704e6093c77286bf0d2e16521e2c5fd081a2cfc5a08b35168a26f410d83c521dd0ade15b8862881b17b42fe840d1f2a3b3403982f915862b1455c840312aa563455d440d8bfa262c20685030a12333c66a8cb51d2e2554660440d997233b46788cd3042618bc250948b1d2e197c6634403a10e52d4ad343e199be32dc67190ef0c5e0f161d2886329160ade4678767056e15ec94d43bd8dfa1bdc20c857d14e10e86317948b0ece0f821a6d0b9210e13c427985e529690ade317868282c32dcc132912704ce0584ae942a381d653a2145c34b189109ee096831684e31404509422188fe12043c192da843327cc23f411f92f6151408f405d80ba34141d08d3483e7256465a40299d5600a42678402804718c42818022836b16a451e41ad95b62a2c2828ae2834f3c7482c828b1f2d069623b819b83362bcc2468d50833712242478ad88317062c0cd84fd0a0a2ce20cdcb5b09fe34920c5cd2d16ae142c68f417f8a162c42087ccdf034e0692085cb3f09122cda07bc58f14c103262e285ed111902fe5d98baf017e28642828bc0817f0e9c684408b90f231dc63183a7172901fe6b4911f1ab9017e2818d5680bb2ebc5dd405b82f6147201bc4230895008e6ae853b1aad000e001802301a64ff401b8003015210cc12640378006008c01b80d3001900de0118003006e016c0858109051e01fa02dc0370006010c291808a806f000c01180d30006010c045805b00be01744af80370b8e008c15a80f7086210cc06485ed0dfa1c0437b95a70fc6043c707817f22620884ad0855f08ae38ec4cc84810c2a0ef453f84c705ea02fc13882cd146e0dea0bfc42b056a2934240845703e62662087c03701921c0400180430116017c219805d0fc610c4ad386fd00460ad493d910315aa2662064c03701ee001201bc0030086043c085808b0192000c2198023006e043c08584312ada07bc15a80f7132a2174ad0845709022892087c0030046034c001817f0086198c0878037004603dc219956d24f60ad429240bf8006010c14c91d2806f000c02180370216022c05f80c9837243d205fc0370006010c085895f01ee07ec01180bf056a10c421980c9056a263c898889083131dd42bf40c9aada07bc0f687b5247212cc4ca80c90aa61d82064cd3d2b1e35c201bc003004602fc021817f006e0a3c0878554817f02fc0cd4037806e44c401182b50866224201bc023086210cc01b407f80fe032a01bc2b5131e4a7c1b5834d15fd008e00180f7086210cc021806f0312032401b8237046a008c00e8093210a22fc0d681b50dfa1c0437b9103140625bc0c588f104fa289c2698f331e460aec7a041b5aada27420d6c093038a0ba20c5c0e31446264c525827b13f503260f881ff0b1a4e4c93d95a700d2392471f8e1f1442184422c8e42806f062400184310866010c01b81ed0216569c0cd808b25c614840d6805f271e032438087e3036903260018037021606240cd92e3271e06b421881ed2b4e10ccab68526806f06242f685f7000603dc2188433008649ec0bf80c90dfa1c0437b910305461034010812d0b6253dc4e580d10316086448184590c3e16d41de8a1f250200dc1e08fdd04f9062e01085ed28ce26bc0c58409071e187450f83c88547062406486fd0e02440c37b800324f610c421980430336022c97181ad29ee017402f833f036b2b5447885268193000c0bf818924f610c42198043036a01fc06480c10056157423e8f3d0a4d06d6001817f031249ec07b84330086066c04592e30a420a8c0d6805d0ad255b4655885d201102b60568fb48313000c07b84310866010c62f81fb0b2e0624085819b01164b8c0d6805f043e06d4a098ce12ada0dbc1e2850108b2175a0dac00300860624085808b00be066c97180f70b2e06d44af81ef03da2f540fd84310866474c64282fb0f0627ac27b8463231e21620c4c0f703f633840018043086203dc5ea81890182165c0bf807f005615743da812d0d66317c21986492826186c2ec845908c21b3415b45d9930e176230dc8250ee6186a366cc5f0b8a1fb43a586568c93000c07b859702fe010c5ea818900fe030401584310aba1ed4359864905f5062600180f70b2e07ec21880430336257c04592e30cc606d402e90e5031212cc279898e8d67000c07b859702fe2f5462f84310086017c4e584b501164a7c4fc80c1040600ac0c582b1244e19263ba861ba46e263a2ecc36d11f229e42ebc40514cd05fe0fb810902fd165e1e983d70b2d0f161b785010789165e1b6840a8a9f1b7c41240c98212042c06445318b66282a293cccf19a6140c59c452590ba2652291c1ad21e906ce0df81b3040514860cd800325c60f4c3d7821f12ca0fc228bcbb9224d130e86a88ad23250d3e3c18966869b033c1a680cf17fe0d3c58444bfa6fe3de224fc3172a2e167223bcaf71afe122c6aa40c9851e1acc0e28093019110e685c898e881f496c4c7440d80fe000c021879c825b04b4522440b87ae23e471741ad808606b40dc8662856f27fc324872114da0adc7e88fd51fb224547e543d5923e12fc26d84c286af140c64a434d86ae0d321bbc5cb0c521ce432b42f995862a1c2818abe85b70a3c0a642978e761b3210cc2f9291904c61a88b38810b) (q (ReplayFast.packedGroup 6 0x102c1f9858503da1f9447c82b7067d0f462fa840b0f62036c6e687e507a242b494c8007001a19a421a85b1048228e40238eef136a006c16045b18816036c6e692b3056e001c00686690f6218e40f687e50b6213d453986810a4516c635086ad085516568d685b503ce295a291cc2f161e141461a440b8bfa102a235c0d70099102e2f5898f02fa102c2168522881705f44c78007001a10d4214840b08ce11b43408161069a571488e8e991b55102e06d80d7018e00ac340891b2b890e6601089e482ab05549ae427d819e141c2858b3e8463122c66941df83be28645ae839916a501765d7805c81b709f420581450e7a09f406d81450c2a100206dc14501b60fcc1a98230832b006c0ca427d88160514235927b03de07b489885fd25d656849c7842d01b6105422e844f0b2a16c43cd827d13d250041388b0716422a1424685268b633ffc7668ff91fea3de47828ff722ea00cc3bb446b81b60514205842d08d6131c3408bf70b921814924809717de2fe435a850b20863b7c7db8f8b0a1f16f420b446b828a44c406d867b2bce0d4c7ff8ff91fea11742278f0522ea28bc7fb440b828a0fcc06d80850463266406dc0db028a08c4975800d0bfa49ec0f885b12b424e3c20583f3116e0af2205c4612b4108c6118814507e6036c9c788e084e311ac8b9423181b60514ad0823108ba2402118c0db028a17f497584351202036c0a2927b03e207bcad0938f22c228ac05485d727b63f742ec855308ae0274235800b0462499434093331e02193206dc0db04e205141f9840b0d9a1ec48f688b72bcd036e06d814507e614043de40db828a0fcc06d85010809036e138809d028a143c02486311212439406d442ba2e610aa287c09d028a0fcc21a8631284e14047f98f79166621d443887d31142143a318c007044a045489b8c5f29d1143e7f98ecd028a15e479a917311e21c341ba850f1fd23ea426f837d0515186e3d387530afd185622d95e68c272abc554850b150518460b589b68bcb14145e445d78f4e157c3ad87110e2a510c7ee427184e249240a242718bae0514694868d0afe11848b082708bb33f7491e89008baf05148b08501145516c62e2861927ea1b643d1870506ee15bc50f4595890210b423345699f064dec80b444d889a3e0a2aec2050ade19e22aacb2726322ca229dc48501ea43ea293cf831dae09dc7fc4525819a1e72291c681253e23b2290d1751ff114762b785b4898f17248da44778dce0cfa23ac5dd1d09065600c8195060d03ce079802a88d705cc0b88eb285930024164444b9dba3ae41638eac80eb00d403a442b9e6a3fcc800920f1fd110663178b86878b29841a2c61d0c421022193d29f08050ade8938434854b1054066804c853b46bc27b428b9222449a127c65f1a7508ee35f858b0d7105160a2823b167e2734067423b828a033c286850b19a505160a28c0916121424603415582aa2cd41a28b3082ab0d441a58c9e828b051411d815505162c6a11dc5ed028a093c0aac15504ea051411d415582aa1ebc0a287050dba01a20aac155028a02142f6824f864e01a20aac14504ea055411dc24f00d1055623a82750bee17b436f898b083205140348b732522430485c829d224a553c15292a720fa0f220a2c5fd02aa0f4c0a285f70bda08ec37b842b12d6112c59f8b41056e11ac20c8b39078a2bea15bc14502aa0f4c3d785f70bda08ec37b842b08962cfc4b689bd1d7e100c15b444b869632942848ca0885708ec0aa83d3049e0f7c11d815507a6093c206c4a1283d0f862fb83bc86530c1c87d423b82aa1ebc0a283cd13161c142b986dd07be0d2c6528503194505562fe814504ea055411d8b3f166a0d14598824f056f2cec27d8b3884770d441a58cb9193e140c1278cb682ab05141e6898b02aa2cfc5a08b35068a086c5988931168a26f41d283e3056e543a0aac3511e6105162fe814502aa09d411d8b3f126a2d0419486c308d62ce457d84fb16761b742f68419078b34045008b36865308ec0a2815504ea17dc4de87af0dee25b47ff423b84761424281815504ea17b41948cce847705140aa8275047611ac6698ba30296128409d8665049e3ad42f6840304e63cba11dcced19e218bc3d782750bee1bdc4b68ee300e656bc56141458bfa08ec0aa82750d620f1449a8b41166a05145a286c10d862ce427d8b3b0dba17b4530841912aa19bc59b4145a1de217c46683a5028a15ec39b43c58476055413a85030a120f1436086c313a232d466a8ccf0dba17b4530841912aa19bc66043c58476140c10a815504ea17b41f08329849e0c9e2018f94849f17dc23a929116e6430448d90b9053a4f8c33889af081108ee0aa82751972093c678894910be233411d85fd19d9093e4ee86c1140e102453086130c3a101211dc79f0d6233c431783a50e621d9c5344155879a262c2fb85fd02aa1ebc38285730da21b7466f823b167e24d45988b3b0db2056412795af150e123c1938329048e3b0a193c48f108e211445e88cf228a1a0c29b86272b55093e5a289bd2b5e2a1c36a8d1515f614ec83e8b3c84771ebc38286dd0942507436e84a119a505567bc823b045a17b42fe85f713160f3437683c50e461e8c49887050da21b7466f8155167e24dc49a8b3516622cec52490ef02b213ec12741558f461c1436e84a1283a1e8c38286d1079a) (ReplayFast.packedGroup 6 0x27da044c089000502fe3d391ea80bb1c7c1c88719062900ee01d924f01a900eea9b865503a6003432a80d5056a00ec37686030bda01741699131142a052c75484a5115e0f0a02ec0d50caa00ec02e91530bda180c37d800d142a49ec0f682b5061901768a986030f5a003431382470b1a070421a927b2b42449c89081eb0a6e1154230855309060ec428b8787029603dc7a786650e2e1f9432c88db15c100ee006865501aa171415a86f504de09fc2f8828905a20b4c8a9864308c2031c06b8459142a15fc2c0832d0ee21dd40f581ef0722207401d856903be2eb402e80bf0a0a123436e428981aa44c406a86550dea17c413f800d0b8a0ad41c982cf142a0a242bf877307860a7c1b442898dea09bc34c956d229226544308361011e0a221c9c6550dea09fc13782b5072600ec2b483610ac21cda1c9c26f056a00ec2b491f70bb203fc78884d11e110e067c58fb704e63b7a1bfc5e5160106f627e8a8c81ab035406980d501b20354169809305a2171415a81bd07a60dfc38087030df60d7c1b185ed0c52285423080c701ae1b540a584d90d650dfe37a80d501ae031c32182d3012617142f88a1501260cb44c741bd81aa0b4c04982d10caa171415a81bd0e021c0c37d86030bda0d9458e85b5018e035c1968435132e179c186c5e1007506f6169809305a217143db836906de0f5c13f85f10c86031c06b8a150dce12ac0de899706820c34388849e865b079c4da40d5aa6e03520d3c38d147d035621a80d5065a0f4c0e0837f0e021c0c37d835f264e052c0268ea9001a298437685c5056a069c4da84a907020eac18884a487030f4c16a83f1053607b442c41a78d220ad40a584a1034d0dfe37a832d81aa0d8c13ec27d10f10826283850b04110a7e48e837f06160e4a0dec30b053d06c62438ad081ab54dc0d8800d065a0d941c08703163a1c0437682b514c21a4406a8a6314ea1a64ab641b183620cb41c082b50e0200341b28703163a1bb45308691037a298a1d8c9af071d00ee7bd8ecf115200ea0dec5c506ca1534250906a836300341c08703065a0d9458e8a610d2218d437d87010dda0ad416a8a6314f655b40a58435037a06c489343818dea0cb6a9b86030caa09fc44082cf0c861edc2e2836907020ec41b487b7001a2234892832d0baa263a446cea1131d0e0600685c50dce0f0c1bf888d07020c2c4f58382911b00342f8890c9103180c44048839c724dec6fb488185aa186413f83690b8a2c8a42cc5df0b29068e0d081a31de51f0e39c87430d8d1d8e3e191468dab10d44da876289cb1fe427242898daa0a247be46d5a51e21649c1428985123ae235ccba3152e123c5d245bb8b761ae22a2c54518110e361c686d48a7f14fc56f4545980e303ca728545208121e64eb8b388a7f2bcc29f8aec90c33f449478f6e8ac303fc768928f1d7114a62b081d48077400c80884d1007506c6123858d05320a6c17782ed040a06c4101828f0a51216607f8ed09097293450548439816300c55292e717f503567c593a5203d030e06180d500550676796819d1df52096240847f01ea55da3feca8913291fb67c5937b203d07ce0f9878707160f521b0cef5251e3c2214fc29f0e4109b6136836104d113e64e98368895713e425547eb899612dc80c47e59a722b7469080251ac11b3642e86cc86ff07d41bf83408f6b50140a6899702520d02255c92705ea07f425588a287db0fb483945e186ca0d044578786890f12242478acc84cb449c13285e100c6121a3c3c78712ee4dd23cec48d1a3108261048b65091a2dfa3cdc0f114a11e3e3ba893c8c671dcc319477f89122a722eac5d509e91dde26891c8836306f40d882028e8b033c39ecb390a0a333a39bcacf15ca0e9c54f4735814e2642398c56f23cd1b3655e8cb51912335410b86cc8e43265c1a047179a4e35b46a0802515c91c463fc802a8deb479c2ed8434898b25fc26246dd95322baa125c24b19b11b566698b9f0a92195466c46d18a724fca35cc89318611aa63b986b887174a9caa7838a871b0e342a385450caa2ea21c6cba30a961954678438b871a0e2c35494ca8d9b19848a346bf97c214fc5ec46b98ef61e0c48c46b39942334c6448c0719aa426455e420d996a2e7c66c8cd1041a256494b45e58bca2f42343ca1d154212345e245d58ef61e0c3c289188943217466f82f90942123c59f41a792424e9482c8f5509aa069a1c4c0cf166e0d54659416b84ce05ac38a82470b1a099c132894b02d6006400d877e863318841c48325063114d62ea85348693033c65a834919410de67ff8ff31ef20de478246659e0e402407f8ece8cc70284343463180262fc22cec1290b390ce61bf8338828b18040a2864f01b505162fe8631050a14040a2847b856a26620a2c601028a18c42804145828a1ec433d8663215a278c7f9847b1ffd198e0a287b10d021a3c86d95051fe63de4202937a8c9319a4347463187e6051230ad18f19ad184e808900f0e52403223dcecd1e0a11ec7e645d9aa962ae22ebc871119636822d8c1fd1101102e38a83be8567033c65c8355167d051615986010c9e0512159c6010bfa0aca1e8c8b902a90ace20583f30a020f4420587b101b616142f581ed0afe1f9486d868f0cce16c4134918900320cf422e82b28b631ec42bf845d000e1a04290861287a3102c06d92b307a2)))) (q (q (ReplayFast.packedGroup 6 0x7ce327803a83a717ac2f940a58caa02920d1cffd0af63fe2052c0a5047e068a052c1f303a6193c0d185cb001a000c71d94bd0d920c0468b81d70d9e1a8c052845108b6117c20a852d09060b5414d89f102aa14841cd814b029a4e3c00d822b04d628fc239904e87374bd42ec40a583460c040f986a31a2e1b2432783d903a6172c15a800d0736052c06c82d5014a22e417783bc814b1b240a5938f06021b3c68b94bd02aa0f34007826b24e602921e6c0030952053400d826b0d02078a1cdc1a31c7600342e581d71a2e0c0400181f308d60e6c16880c70da90e6e001864f034611ac180869f03e61a8c47d81d30d921b3c71d800d0b96075c15a82d5053627c40aa839b15f214a4052439b8f0e3fc20f9c1d30c9e068c00186c90602345c36786a30b46099c0aa86811fe20e6c421828722d1074e0e981a2812f025c9cc85348347193c0d181f2865b151406741a38caa193c196800d00760c342e6845f08a226cc8a987af0296116c1f881eb03de17b4216878b090229340d1432d8caa14c42fe832d2b420f3422f81d50a7d0f3615a87fc8347068c08f9032865b14c400685fd056a0f342e285ed2b42190c50a86d9065a29ec42e8a0a8a6317f4321865308b6115400686030db24ccc15a80030a62212c28b86808fc70bb445247e1858210d23efcf8d1b9e411a196c04b14760cb40a6439b9802303c1cd8c028f8f1cd427940098fa2002403c46e58b621f8a368cb5f16de123454542279a7e2b8c2468d6a82cf059c368822719e108863b882208bd317042f440f581ea2412213c6e5084d1efe3ca95b88e33283451446bf83ee24ea357c0892a6d0bc630e82f08d2708e4411465d846e22ea32dc21d1271195e3e38a1a8c6708d444244d9817a1f7a200c23713a90b8e25e87e08497134c17142218efa262208fcbcb023e1afa052ca4d0149035632d865d1011021e0128003010e117c37a408783e6003411085cd08b6105422880d52262021c63a88e3057a263c9fa86930c66120c0ef899f030103560f980250006036c1a1862706da100406a4221804a000c37a421f86de036a0f9c0250006194c0f9845f064107ce3cb81f30caa0094001830d02961aba0f9c1f3082a00940018653041a493c043830d0dba05f2106c45b064107ce01280030ca60c820b3c24b19a5021e1e9821f0ff100960b381f308a2117c2e6820d0c4e052c043877f04fa44c492485810cae4fd40f581ef16860af440e899f0049021e0f981670296114422f820d04fa44c42bf858104421dd40f7881d08660a14123808683e707cc106826f02ce1e5c1bd8a7b173e32d4104c3a318a103564c7958d01a907ce104820d056a195416880d9029613643cb81f3128908260b3820d0e31059e10687e481ab035456b8209030103566be80d50cbe1efc0b38b670a0e2d920c0cd3d0302242a3fcd07505b60752349d29d0d264fd23f2d0e504f91efe5af8d3b0a1a34fa3dbc271167108361068797a26209f2106c45b0a6e189c13e924f0aa6157c0a5956d04190a7e212829e8e6b07d40fe87348eff1e3ca844687943a1a1c2478a1d0efe1a1a17bc2fb05ee07dc8c94181891e06023b1cf8326fe405a38cc14b0e311d7e62d8b930a92315239bc77323891ace15e86b28e3f185c53747198ed255ac5cf41a383462c12359cc571562123c62a46af8a021762043c30d0caa189c00692f50bb2021c35745d98a42201c2ec8f448d5f033caa686b30d5e0e240708797091a4e5238bc619299e4a72012c02515650c6618c8204804b31a46318c7318c200921cec86d19520e7462642f185e253a2388d2250595168e2d186e32a211c2e45189db2139005e45180168d671acc06740878a02021c8b846dda36a1a0212fc08104be057c3fc46cd923a0e42043c087195e332c3bd87830c3217ec1c14087995e096414d8285067e021c4cb46b3990e0d5459646af99760d545a0417f82fe30ec27f8b1682ff13f40bf46738bbe13c2213c42709e119965a284ff19c51796211867308fd153685e9030861b15342f2803b08a21994167830d0c4e116c38582b506863f5c79d903720523e0c2f0883b05c21b32332c54d0cca17962f295a08ccb0c342f292f50076117c32a853f8ed21ae429f45e588b600ea29fc53f20110996843875f04c9178656590328ac3085ca45454d84420dba29fcf3b206e40cc1bf84db17a5145e241912710490c7e18f903089cb1e6c260c9f310390dfe81b872d2065088613f803b082a116c22f8451061a00341a1842d06fe0b3c14185f1142a267c1b491570b62088422284e48313062423f437f807609fc216845b08be0c3497a87690506105c4cf8b630ec20dfa255d0ab1fdd105e79d90371dae3e0c7d785c102de105a24fc0312ab1068e0d18974871b0e348308f991fca418c41d8f5c861b00ec228845f00960c3422d800d000610b40a5924f06de1bec1b28a3b029a1ed400d812921f6120c24f430d8c8600ec00685cd04fe012c186860306d1127e24f89a10949127e526849e845708ac29f44a98dc21b4a252ced71f0640848198fef20523c2c818803300a61efa24fd0372066130481844878afe223c2c0403b80760e4e141800286c314145d0432d82521aba186c6e70f690a7e3cd848485133c8c9bf8f3883bf090484a8a40836306c456940f7897624b206acd7d0ec6) (ReplayFast.packedGroup 6 0x213c28e44858c3e1212323c17b24090f961a883e48c87180c31fc00301b51216210871b10a6121230fc4210c371dd43c194c48be7180c06d45e9a4da009a192c0030229009e0018110802b0054013814c86233e6c02a83250621178e18883130042244a2eccc4712522f9a19dd50706761a8c2da455d8c3e15722eaca07110d16ee0e08a6e87a30f442804595a85e47cc5a74585934a1fba2a2c7750c8d13ae01993b0859f0b3c27587530a8a19dca8284648a8b0b3c241861929d22072275c6190d124fd226ec45b0efd0ef60fb83bc87db55d480e433386660fb2253d2730cee1372157c5650eb9085610a8b3f042632e20c9d26d01a2052c0c9429d8c420aba127c32b09cd064e301926d032609f4066809304fe08948a98585022a03a44f0836924a24f2c22e87e0832749b41278193075e496c1ae93210d5e001c2f890eb221a4dcc14e875308ba2d442ca429d800e4434a86918324b60a74320845f0cf222b421a84eb07aa275c4d4429da4b60a742a24193a4da093c11186af04fe030406680d1078e17c487585ab0b76115c22e9131086a43f42b38193094e1db22ddc00711ea267c4d08416849f180c357839504fe0d0c00385bb0c4e49b4068845f0792496cab689f7131e35f420b8d8914d2563c12745bba4da09fc00380c1019a16ec92d950d053a10d44c78421085255b420b8a4f13050a7622e842d053a263a2ddc0d10d5e0f222cac56318e91616112926a8adb117cabd44b5a9924fd425a438d8e961cfc1c64215842a086c59a456b974604ec59f4555800e15522a2c22307d202644a6854508c515a6396872f2085158681f872b208115160b4878d0ea913ae27585e30d4a1baa253c4a7005514fe3ba877d0ead14f6ab6853588ba267a298c5ed176e10f2294c74f2789148e1e48fdc8a0708d4035802a896b024c36644a98cf22392205c75508161d7223ac093133a1d62239cc4f18aa122462b43ed9e02081203acd2f26e500d601a933700e90f6629e8e1a87370e6c41343778ef61dc41bb43cf877e16941e343cd91d21fd4a0c43bd83fa04dc3cd42a185420b5a15bc4b5056d0eee88a8eb2863f21547cd420d841a405a0d3d3c5063d00960d3828300490ea638b82bc863f0eec0434025804a180c0d34025863e069c052800d004a172c9e2874f0e8609fc1d486cb25d216a43508ea10baa07b49d042c3858638ca1d4c0a5063e00949e28743163e15fc4c74025814a0ea401283bb8c360a2a012c1a7063e00921d4c1a7086a0c7c137898f08420ea21dbd017252a3e0a1d4ca4d0ec50e6e1d4887c871b190448c432d884208620d8c1b11a36123c3ce4327874a4a6a18fc601034d0c361e98368834f000c0d387030bda1bec38085c50dda003418687230c8216d4348831f1c72397c9ec8776863f069c1a187010bfa1bec381830d001a281c18f8627040a19641968a7b064d0cb60d387030e021bec186832d0aca052a196c1a70bfa0c7c380800d0df61c0c1868a070c4e0d0cab693af040a1964193ccb5157a158466a431f834e003438086fb0e060c3450385fd249210d418f814b077615943ac431f86be421cab6885d082d0c362fe85c5014a25b42c68e391cbe364497f8875102e17a46fb4301954a30142458c08846333041188abc828f06bc0a341a78006069a145d131249e0f220d3c6f50c96000c00685c50bd61a34345836b034e0c040b18656834f0dac052868b0d1a17ac2e2800d034e18f437383cf078e4a644c741a786d60dbc34585eb0b8a4aec0f6865706de4aec0f5868d014a1a2c0d38829051610d2180c5c5048e4c3c0d3858d0b29069e123858d0c3218a41998474814b19540d3860301490b4e671850319e108362698f3a83a73c2c8148f3b063e40ca052c6c9056a029416981a704de074c106842d06021144167830d20023c448c58fdf205e3e2c81393b90072222c3e98e8f08663b7a186d36d1e0a3f347fa8f791fee170401c847107d90c067c18f0b206e3fe481085c1007241cc40a87d11d1e08ae2198ed6841b074c0d3826f056a1fb49b688c083a71b2432787970619069e32a80030b8a069c05282cf001a074c2f6820d07e649ec9c781eb0c86285436c822b266508360e985ed034e0294169800d06022854196820d13161a8c552852102aa43040f1420d83a60c042fe85b3065a029416782d3034e074c1808643001a171415a820d1ff215a40aa8451082a1b92106c5ed08ea083419381e2865b069c0e983010c8600342e286d90f5e4c4c38281ed0ad6078a180c00d014a0b3c0d381d30bda1a042e285fd0a4e190c50a830113161a8c35090d308fa1282180c5270d0217b42fe8475041a0c9c250420da1a6179c19a92452099074e2e281a7014a0b3c006832d07e60c040e991e7041a176c3b0817e83a70b3c346868b03a616148f681eb03e20f0c2b6897c8603171436e863f0602074a0bfc17f0a450cb62e281a70c9e1b7410691d106590c06345868d0b8a23dc340856d08ea297c37389ef06790b562dd8c08845745b41e141a7814a193c11581f3061a0edc0d341f38e0247420d3c1f3085a193c052845105a60b3c006830d2262116c20a814b05aa0d7c18081a703c61cd4ad341a7861a44c400181a686030ad48c4826505c229341c642d583e6193c1e981c1226217341b5918d164508ae1dc874f0619)) (q (ReplayFast.packedGroup 6 0x205c059813f00e61f0203dc5c10d62433c90488130b26183446586bd2052113c2f0407783ea0ce201ac30b14c1009e0f88007056a009c15180eb021203b4073829d00f601dc00380eb01da042415a80270546039c14e807b04fe07bc0fe86bf006a0cf43b99103218227a40fb82ab138e034420783c8806b03ac15a80270546039c35f82ab01d200d203bc5a900ee0a1203dc1f10b321684302853101b501de39a8ce1032500d606682a8804f07c403d81091f72158c07581ef03ee03ec19480ad00a2009c21687d508a629b4019827300ee1f2c3dd93ff1faa0aec816402782123ee403d8a27004e07c407581ef03ee0ca407d80350296093201ac16f09a600d2126cf23139e3cb203dc1f101a203340848fb91fba0ad407480ed01d6039c0fe81ef03ee03ec03d8a2708a611742e4824d050a064c38094f30b02263c21684f2849b07c407580e703de07dc11a827f134e27841a789f106120f3a03dc1f104de093402980510faa0b0403d8f6704fe269c48d850280f709bc2e1807b02e6101413f8f20849b54d4a4785c31f1107c60f886ed061907c613a8e2f03e2397c38080ce83e337dc0f88dd10b8209d471783d707a6135439787c1102a204c30c87f51196393c9cb8e2b02364d8483386ed1b220a0c1b641f19bee1cbc0f8871904ea38bc0f88db3049a163418687011cbe17042198d911c92014414a430d84ea38bc1eb830c84eb196c13a83430f3109d632d824d068616341eb84331b4a09d46c88e2b02e60c743018b0a8cb70f5c1e99170849b1d5c12680a91ba238e46fb87190cb6373a3abc72f03e21c64441473382da4e72385c79b0901061e35181868bcf3c3c07f9034869b0d342f346e9a17e21d43fb811b20cd19760b78ece8cb7134c71c432183560c8226bc4d71e4e00c475e4647a9a620ca004c03d0f824dbc00488148c7b09dc9b746398976559a30cc8131196205401e869516d218f2261c21d09850c9619291d684670ff4119420184021d8a1f2c21307c90a7e2a08646803b007414f45798112362226cc0630fc508863c0822081e7001c079410f8af2043a174c2350cb5008e2bc8022819317f406441df85d2077a00ac0150f69130e11a84d8853f003c14f44018dd21c2a1d8c09307610e360f889f485a3110416e42cf8cd620da146ca1f2b5509762da84471391096e025909481e7022416880f30c321abc15190f1022a07b43998651043a0efc12d84c305de100212dc6190d5e0a8c8789391051a1c5c06d82850d5e186415190f1051a4e4438b80db046e1abc9c880f30c320a8c878811503da1ccc32882ef071a096c936845f08b20b3c3f040f38c724b3431c865105a2186435782a301e64e4414682370e2e036c08a81eb050a096c12e865d24da3a9404e80cd130a464a38bc19306c903ce31c811503d603cc08844c385f6098c12c88b5043d03ce11b87650ca21abc9c8828d25e23a9404e80cd16aa130c18480f28c731abc30c8a6e8c27022489b45ff88c217a2168d2f102210a3604485ff0e861ce4168828d0b96186411b8655272215bc2da8a1f03f6213c351899b0e2d17fe2e586af27e90b462e582d121aa0442168c2d1051a4b343a187390e02172c30c823727221f0c2b7827f0b6a49b4351869d018203342b4c72106d10b4616881108ac3159483a44eb98d218bc6a044d7806600f475b441d82e609dc27542c3887a036a14ac0ff21c1098678b819f1e9107560ea8b9284a321dc3dd805308e20a5420e423384664f42032c02b00ca2644a2a85fe83ff184c2b4856083f306c40d283a51569071e0e3875c83e307e43bc81f10c7107e60ff81f91bee098440882511c720b0c5108e5f0e5e134494741f984c24d340e382c30f021de40fc845708c21d5ca5b426183fe38e4161872f1bee397c72984d704c11cbe1378003126507fe3ce860303fe1de40f887850c721e343bc845f05861e0409593791dde435c3aa80d9272628847298e590e5e316a3edc53323511e769d783d707a60554717479788be0092161c3d720f21e5c3ce80930ef207c43c280470586505c2c1940526d2290403442c38f2e4e4c1eb907905861e769c981f907a60714273479781b2052a3c6c4f5131d1e267c38f0d058e40fa3bbc6af01491a2e3c487750f061a2c4d5432581d60c923b6c4d309963cfa1cfc39f197e316c1cb8cb0873f1c8c6ca839f074a32a23b1c0a10c6d013620a804c8eb302449c4473581420bc414e843c828f11fc1788480824f049c0a3472d83260dba1f7c7a907dd1cae0b785a68e074b341b743ef84460fba37ac65f091207a2346c7af06be258231ec6952849165e86788150fb6203443b80390c1a024421f9209017214449ef41ab8c02001c37a8025085a17ac2fe85970d1a1a2c2e2800d0c7a116c0d595e70b1e16c44c746f5800e029431f46a98bfa0dba2d8c6a909e1165e2fe86010b2d0cfe2d8834f067d1bae02880fb2a691b9613b933e86b30c6c1ac46dd8b8200cc13b82428db3172ca51950911b24f12164c2cd213900d616480348dab0c1cae2402781a2009a366cb39019e0d5465a45d581261752352c65501b23992344c5a10b324b644024657a886028c0e74653a6be46a438787548c7700e40198eac8c6f4b5c17882048c3f4e1c46a86368bff13dc27987730ef614cc2ff451d8f4a171c39c863b0d16) (q (ReplayFast.packedGroup 6 0x86c09681310046325c6b483a50c5e01fc69d865f1342560a03fcb6d06a216bc42f882b1ad218bc1d280eb0112321424186770846109421b807f179a225405480bd05d20b2c14382fc80ff2db41a885af10ca216c6b4923f05a2357a011c13103e201f4628820b043602240e680230746022c02f8b2f0a1a543464c843b06ad017e42f88cd2b5201fc6a991f900be2daa045c1f10416008c6288131039a218c467885f119a219445e808b255a2dc46a0835112a9022e24484eb1a8207643b39556804704c40f8807d18a2082c10d808b03d203ac0ee802283d3326c64983a50c5e1bd2045c08900fa07c4076808b290e2e5a045c21b2b52022a0e6c79f07ca0f8c5b8408b854a291a011c0eb051a07a404595a900fe0e940e682d10045022e04586f5054a2efa0f4c0eb0cb219dc0ee808b03d20a36317817517a5022e1ed82a5011507762448175177d04c6098807d054602240718a07055607c410d8c89000e19dc4d041318546022403e80e30262281c155413185ea189c0f8807d04360a8c0988cd30efa1e0c3d181f101c6322448381dd0ce214dc14642f583e201f4105821b025a04c4aa38863119e1a0a152c08915e90a8e0f883db00fa022410f4259804e045210dc08907b64bac10f420b800e33520d1c089054904b610d821316d901f60f880e3191201f40d1827f0259068e096808907b6414433885c70e024ba4a8684f8825b53fc044812d04b210b40888ff91fea3214229845d1fee068c10542599ef209bc104d2951fe504b61a1820904b20a8a03ec5e901c607c4644835b011237640a5807d29fe064c17a8259025a001c1a389a1032656a44f6848324c612c4229837d1e6e3fc4808900320163b3c08e8732868f53fc0c982f504b204b41a3848308a60824215412d825a3fe21a3c00713410bd60c982a284130d1c59c412d87b6180c1a4407d872a01f417a812c80fb0f6c6558209072a1b6c03e812d98a20e9466c407d843a03ac2618fe7290604b403e420984122e7a17ac0eb20a20bd4079853e868f0d1c65042a381d6414415182f48a0f2ce4067876f194107c60f88c8889e30c1c1fd410d85b60114023810c83e332d41118089221500fe2e492490e0210b401f81f109e2141c4808f9b0ea2051ca79879108d1141e3808c7483e3065c22d874f02961da201fc433007e0444300842d0e0249240f885690caa1d3c2a282bd11c6051c0c0850715ad15a60f884f10a8a24043f787510af61e222a2c701249231d2278c433007e0444006827f0e021724974841505be0ee496c81d70ea21fa42b441f1886600fc088800d0be21c042e4842d249207c43a7875129e64b64234853b09e231d43528bcd17be13f45eb44f1856a3e6c0a3879083e3044400685450c8216d434e86a109e2263a01fc701249207c401f87510a8b0b7c4808c7483e3192c281403f8e02172492484690a8a1d1c00294f30b2607c43368791007e31d22a2c7010a8a164e002858f8f4a10f22c6c28501b515f64018f611e8515be7668f79200200cc2e0867504863fec40990e7119624ba167c56f25ad013e76b90371e763e0c81885c1009d07c60f882ce8aef07c438b406583e2019216dc1f105b515c60f8872c8adf07c4331455d83e21b622a8c1f10b7514760f8851c8a7707c42d8453983e21b52299c1f10ab9064e0f88192894f07c4253433383e20cca254c1f1095114c60f889c4863307c418c452d83e21cc2281c1f10f8513060f8859c887b07c441b440f83e21842194c1f106510f860f883e084f707c413d419583e206521a2c1f1068904b60f8812c86ef07c41bb41e183e207820d9c1f1036503260f880c8881307c4456440583e2269a174c1f105d10fee0f8892287b307c446c43d783e2252a1e9c1f110a10c1e0f8830687a307c431943cf83e219121e2c1f10c510dfe0f885d0813307c404c436d83e2163a19ec1f10aed07060f881c0867307c44a6430d83e215c2161c1f10add0aee0f8843c851f07c4204423f83e20a3a102c1f10409080e0f88202830f02248d9415582f60f6208fc23f01b6171c04e8237059a061c06c845d0092114c3648d171c7629c40eb881b0d9e568429686a313e2047c0aa8ffc830f0b3416182bb0d921bf40c3814b14e21a7c35086a30b4605dc0aa868114e6301a0c3c1f10b8e0b3416182bb0d920d149df818714e10b0e36786c88577036414c82cd056a027436481f105761a04177864c857728dc0f886fd057615f435086a30d0a052c1e88a730fbd0aee0f882370789047e08f931112f6501c6b1410783e2041a07cc1f1278203e416d42ab83e20b0a154c1f10d8e1cec0f942a38112266a077c1f10f6619b4854920301de18da14ac013061227c20eac9010ed2075213acc5118aa151c29c8b93211a314a09fc8750fee04fa126c26f000508865718d6b091e359a09bc1370a66562201bc0370981074e0f885c50dfa1bdc2f78629143e25b20cfc4b92529051e6428a59028d050e3358c850a75042615d8dda81d317a405240e78112516a059cb45074e2bea03dc0390b7a187a038cf0b1e7640cc0cf85c100de02cc0888875116651ec80b807b206a114481481d307f60244038811902363fbc81986b1014a553c28885510e460dfc8048221297501c601e822d216e050c6cd87f100e21f6203dc72900f502ce0cf87f70fba) (ReplayFast.packedGroup 6 0xe1c0bb42798c46028c1c284f081df03bc899410181c209249918847108a1f9c4108835020209e415c82e684eb18bc193426381e6489a130c04b0d4650042b28e7e84a3477c2e387a50a3a192211fc193050904360a5821d0219086e5c58b0884271db42678f38839f3fcc7bc90010e0e3cd209fc13f22d5071e81a8f83056a0b143f794912011070e15a858482a3163c3644135813a4b8a071c6a32b9502163518ce1010a1a8c1058701000617ca042c7510e9e1a8c11c83b3062e0c4cac8802101c6173c04286cb01a604d2071c7510e9e11b406980e2810b038c3a886a30472173c04283170626564401086cb026b071c2344085810a1a8c2e782390cd21d1c34740858d461d440e1812907660ebc1be85cf01c61cec01c8239026a02e436581d70df2492431284431f362e4c55a81510c0602120a8c261209d04d635194a90ea2070c09a81510042173c071823913e651643a8846883871a8c1fa875101c61a8c234924904260ecc1be85cf295200e411c821b13e6070c0a88f9b04b6073a10dc7510d460c542e787470e7608e42b986890705084e3a3873b05861a8c2e780e30ea208e42da844908d1082e3018ce081c71a8c01c80e3076618c418a87470e7608e410582130d86296a109c20b0d4617d4365420b8b8e082c351803901c60ecc31883150ea21d1c39d82390d961b7c2b98a0113b614cc231420b8072038c1d986311dde1a8c18a93db075e0df4a5487470e7608e42e7845324920124365840109ca15cc11483cf02c60cd4aa18a6d039e29347b541cfa9262ad479d40e380721a8c18b863107720b34189815b003652a411c81cf0b9e114c924834f017227cc0718229079d073e351831700421d44ac883130472118c67081c78e8e1cec2b98a011695070e351823908da51642e789f2830b001c006866881c70b8407189da80f700440c2403980f64534352800301b60dbc3808038837f158c03441af8e721d0c28e852c832f3c8c7a082c51e6d040e081840e82bf00a41a48ffd1b1a3fdc6858ffa81bb237c84d40c591be232205cc7470e760812050c0a1140a3df2050c041007a3ce2047c28f0879022e1d48900807300e403dc603244209f2038d0371f0601c476b4039854a01ec01c879700f600e4152802500f6057c2b290750e7e1d2c0df803903fa07bc0fb82a5001a45340258365249a1d940e38340807303148a686a5010a1a9403d815f01ba0ed4050808b018a065c7e68f7920023c1404780390b82378405c40dd811615840af408b82be0374062807b0d4a0a948a692210152192c6268ab118aa021462b87a1091e022a0afc1bf02be06e411f941482bf01ec0af914d06ca0dbc36f87a3078a06fc152800d0b8a15940d7840907060f4c83b870f0e2a23cc9f7932a835f070c3c740a181424fea062c0c502bf1a9431f40c58d4a06fc8a680c50f061dd43be815f076a07140dd81c9035e070c0fe81c705e207f43c1836506de0d0409493ef224a1a4437684970e464e9c1fb84c50a5647220e3c2f3081d070e0df81bb00f60a9411f93a70049057e06285650f1d031603d81ab229a0dbc3d181bf06ca24c438a84c100f61b7c20486a5018a07b40dc8341057a0ea413188c4818b01ec328914d06de1e8c0df836512621c54260807b0dbe0dfc20486a5054a003423a81c305ee0d041d481fd02be011c062854e8387098c3cb83a880f71a940df914d038e01ec15781bb039251040e18f9b06ca0dbc49887a3059e0cc415141c3837e0abc0e486a5054a00346288251135a033a03dc2af037e071c352914d0e46065c1da81c3039e1e8c1a98f7920023ffc78280390b8201ec7e68c231fee1d6485141cf838606fc0e486a5054a00348a68755039e281c1a941cf8d4a06fc0e481c30eaa1c4c910865304ea3ff20e1c1bf039246bc0e3914d0f7a14043d18704837f1a9431f8213054a45340df828d0ea6267c1a181ab004a114428b9156837f45341b786fb06ca1a9410d8213076a0a949108723032e0ab41a09125039e07bc0e181bf133e0ba40d58025041610b422882d085d31e8ca20875505463e6a0e7d14d06de084c37d82ad0f461a9410d82a5001a073c5038755040a072c18f41cfa29a0dbc3d183650d4a086c10983b5054a48843a98b1d03561e5c4cf80250cae073c3c9842d08a207dc168c48103010ab68a6836f0f46084c15281f503da0a343a9873f039e15b4012428da29a0dbc3d182a5001a281c14642a985da0f42151c77b055a080417d428d8aca1d5210dc6a50436033c6288251a44253d210dc6a5054a2ac42b28be70e461bb40018b1b00e63acc76f8eb91db6136c11d936311ad084e15782a50356171404385ed0aca11d2105cf831e76153481b41c7838a071a0f9c4b9201507c6023936883d3191c47f41dd83e61d1c15441d98e52133412b41cd8f7a14847ff8ecd1ef20de42de842d21c2014c7fa413d8b8e5404364867b1c3104c62c986c8825b024412841038a5e258a05ec03d027a0912045c217216901fe30182aa80fb116c012405f8d5e008e03e81f118a2008c5fe807f00be30dc04583a3072e2e3c8c28c188117001c6198b0f1862084c9188863119e022c61394290cbe040a045d5a903c5017e6188b0f0426001c6198723074a1efc31786f500be309a03fc07d0046184c5fe402398a2001c0f8807d0416))))) (q (q (q (ReplayFast.packedGroup 6 0x1a84539845d018d030e00d80672b8a030c4e586032306007c67040c7899e3ff2061c01b2b8a09bc0618535039d030e4e5811080cf031c4e5950d0196015c092863500ce05740678f35024e1cf2033c067018e571413781f503da10144e581310196015c31a81251e6a07f412382350202030c077815b173e2e0428383a70add056e79a812789aa4002080c067018e57144e581310c6a03da063c0570c6a049479a831b066a04041378281018d04060ad81630196040402b81250c6a131c0fd86150e89040603381768197015c03386350bba180c135833726661774033826b02c610341ef40c79d9a3fa47bc849f2001015e0fe81ed018e0cd402b40c7818e10cc09882b50c6a049479a806703da07d42ee80cb067a09a418d816302b609bc7078ecd1fd23de47fd8031052208f2065c0c70866049431a80cb1ef209bc79a8ecd0062180c13881268197031c2198635024a3cd403385dd04d6058c0ad842d1c1e00b4138950d190a3fe47fd84bd0da1031e0988635024a019c0f681f5046a04040b1815d2b8a272c20280cb01ee031c2358990820318d4033816b2b8a0594097826f024a04020b5c15b1c1e18d40928a73167205ac138419581721b220c3c02d21f505de30090fb0c6a00b2098c1770c0605dc140826f0c6a049479a81311ef209c401e8126826305dc1378635024a04c20bbc6350c7d05ae140800282633de44788208824f3b342168ff500a64f243e587cd0f76203c12195610b0e3ffc20f8063142d049631a8125024e4e9c0c3847b01b5049e14080670c6a08d430185fb0c0209bc09281ed03ea04c40b18531024e012c216802b2a1a56a47fc816b0a7616a4153840082d7012c27781df0072493c9cc81a503022b5c35a9000824f049c276843482633de409881271fe64f0c94a84d1200104c60f6898f00c6160422e81cc824f3de47fd819f1fe504067bc8ff314e64a52065c0cb2b0903de13780a5039903be88183eb0eea0b2206bc43301b502ee2ee823507c204c203cc03d1b5201e202cc059075a28ca04dc13329e101d641f836e80e31e9c3a6857e80c7018c2ff925080c701c4031845b004a02943214071a49206ac05281a680c7492492791312b4202940d5806280d7124c5c44063a78a0f24043405d9032045c6cf92de809b1804001402d8c0200b43d987b10ee617f43368007009a10b402e84150006036c03180190731018e001800d29ee018a02ec02d0bfa013421687b10ee619b4003800d28be012405d404d8c02000c06d802d0f661ec43b98007028a10d4843806b009a0a6c14c82ed00ba036406b822913e220bc13d405d8c02000c0a2804d0bfa00b43d88435210e1ecc003805d00c70c8c280852080bb036c14c895c809b18040168003028a177421a80070ee206ac006834d21a617d4356825d2a9d00b60d590da80231d0c102400f84de000c007801122624424026802d01da44342f480270aaa03440a5826f222e1764760402d805a003c008804d00c61ebc37d82010e0201c4007826f000600442fe9131221207f402e407184de000c1c08f9b1f72524488a911700db135459c405d956a10ec034404d84de000c03191090df644c42f685f70bfa07f42a881c1009a009421695a709410136076910d095100462fe800f04de000c01680630df60f9c1a1811500da2be40388011009a09bc57c8003221244c4024843508420172008c011194e0f9c08a91312922012c21a802508422c52038c26f00060f9c08a913122122be4006834300e20b6c02ec05d19be0be42478c8b19ba2cfc652911704220402038c421088a53da036c26f0006003c0168063221244c41f381151499018e13780030d01003e13787af005a03bc1f3816b001e19b429c80f70575003e898826f0f5e00b407783e702ee05ac843800300ea018c036800f00ce0c1c09395a701ee1c042a882bb133e0bbc8868181037d01b613795c480c71ebc1f3817702d608d403695c50072000c0078063060e43d44cf8115149a026c038407584de1ebc01680ef07ce01d40ce803919021d042ac8194833b44c4137802d01de0f9c29c81b72956159a0cac19507f505de0b5908704ca21ea0b5c177007205aa07bc1f703ea1df4167909c81df09bc31f40758d5654bc278406d8df202e436086c313b500b601686cf0f5e0fc411181ef238a454c04986fb0e0201b40d583c503aa0322036c26f00da1774ae2840327b620e2036c26f0006255c0368fdd00ea2402036c5d50f5501765588c4918aa311c84c8c56805b1ebc1f881eb012600b44d78390805b09bc00186cf00ba255c37d87af238a024c01682ab0992480c13c871d0e2a270c1208a6f120203ba016c26f00da000c367805d12ae1c043d783f1044607ac8e2877d0c3a0e3c016952d2a0a0904077831103560752077cb930bb20672016c6cf0f5e0fc40f681eb0efa0e3c873904d04de017438086fb044647148a9809301de1b6c0ea802d2a6620e2016d0e704de000c1c086ed092a03dc5308691061e00ac016919683ab171403e877e80db017436787af07e2088c0f781ed040e47148a98003003201b487a93db04f21964a96866d24e610b4526802503aa240429b8c571d92315213cc0030f5e0aac901829c80bb1b3c37d87af07e207acae280190036017486f83190761099613283af04f227b40bbc26707ae) (ReplayFast.packedGroup 6 0x1479d84d5076d011601e80051e7613541db80051e763fe47c184d5007a405c4a8824d1dad00f62198f830b82001479d86b11dae05bc01e8ff90a4e51f43798b091026013c000884d06b2439a01ec0051dae1ac420b80051e763e0c0b7803d0bba09fc02286ed098e06ac03e831b065612aa03ec267223a0d9a022c0051e7605bc7c185c1007a1354395903103323fbc08d83cd26c1010622e9032802f00e40a540059f0601048188005097212dc25d9017206640dc22d845d085a09842278433206a3c2c3f790211fde40a476b863b0b7a014c090869b0c1a024420e8233045e3fe446880bb1f5d001602090311f0600147fc8017206e1a542e086f3024a1aec76b88e9086621cc07c40179f0600147fc8041206201147f78017202e1654810895108623b5a00bc017206600147fc8f8308b611742168433206a1fbc8108ed70b7a049a022cf83002e40cc0028261022e405a002c0411f060014137827f252a405c025842d01d1001600b9033000a1a6480440059f06005c8198005206e170402090310d2a0e4c76b80450d762d1c81a85c508b61bb419040459f06170401988e911d621cc40b92ff048a405c22d9216800b0e4c38080050d92301c0a88039221219b487a9576802f01048188f8300fa405c07785c7002e1c041c98b4f252a373c022826f20120c8490b404590d6225c38085c707fa020c7f7869b285e4dac6db902109c6144428a85db008a4fc47eb902919fa4f9434e84790329011643788d310d6405c2e1822d1c8e0114065903502120b9406a872701b90116391874f05ca40d200bcf8300fa405c7fc801712a23b5a00bc089008a01f480b804120623e0caef81c701de06ac00b81078c2e0ad422c8a6f0e9e238a00bc0ef0b8e01f480b804120623e0c8148915252a3fbc137832f02521a8c2ee8017056d03be7c1807d202e010481890370d2a03bc3fd8ff881df0e4c03e9037202e3e0c76b92ff10e2232c0838fef03b2095c81a872301dd041e7c19037008240c403e90171dae4bfc43888cb0922402443788d30d2a391c09490d7020e40d43f787290d6e43142c486ef0de2182c30480dc820f04a486b85e9004901f629b810700f904962e086f326ca1b72083c04b0082117c2198451085a4934252407d80960104818807d206e10cc216902101d2041ca17924d1fdd041e7c18ed7006640d444f88990fa6234c05d8ff90a4e3a3a05dc70104fe02ec00292d90cda070c09e40e9a49a0afa03ecf83206a16f402090310e5201f4474863880fb01048188f83206a1ca42198ed705d63fe434a887f113a10b48108053285e13841498fef093a106c7d7812906e61444289846f19f200641ee902880833e0c03e903301d240d40838ff9024a40dc26686f30e5208ec47488eb10e6205c36e8ed7008210cc80b404180821042092cf83020e3fe407490350b7a01f481981250996405c216843320423b5c293803326763a3a092cf83020e3fe407490350b7a049480492171b9e405c216843320423b5c093c053083904962e386a10256435c4e8937d14e23c2c37b87a30e4600e405c873b24120b0c0a78a0128d6276c3038678820f03a403e8f83028240dc0928393020d049603e80e9206640d40a090370e52133412d803919b1041e76b8033206640d439484cd202e2d3c43a887110de205c46588d321b2076417290091fde16fc7eb40e981d204ac0658039020e00940448eef0221041e06581038072096a074c1ab1f063fe4081845f086610b40748ed701b617cc810828500a64f7481b86a1020e4f12081c07d20663e0c80b84cb022d01f60818125024e01f481b8f831ff2003422d9017008241ac2e29295041e1134230832f0d221e4c2ee88ba824f02249a68110824b040c09581251f06405c020906b206a40dc5a78875102e436480490d71559049681a8f8308ba3c2c3f7844f2052165c927825a822f4a5413780030a4d040e7c1935f1bda40a444d81170206405a08bd0351f0611742a98f0b0fde165a081cded205240d4306935f0a222ccc4358877087e02449a68f0a8203173ca7940f9969e405a041c085010500067f7811b027209bc76b816d1f06000480b85c3041a4dba000cf831dae00c4137800100ba51f2000cfef00023ebc11a8ed7068603e418d86011f0600c408d826f0b7a170481a90370202205411e82b503a64f140bc917082033e0c0b687f52832133c22d903281f318047c1816d0062046c13782ff206e03e4121823d2ac2162c15a9035060a03dc41e90330fea133ca0c40f984de017640a87d11d1e2222000cfef023609bc18e80011dae00c40b6805100ba571a000cfef04de3e0c219831d023604e480b88dd101a205440c81170fea0c142c88255041a05c400040f78e9a074c9e240118e720042065c0cb004a012c92680ef81960034012804b01ee06ac2e680a529464f040a58a0926d21144a0281b504324fd407780630f8e290c0dd946f01f20fa4493827f020503de065842d004903be3cb80cba83617a2063c6510c821d4c04987490c9617fc3a681d1010d030e3438ab5074606c2033c14b292628b479a401f9fe206847fe401393961edc0ad80c3003657144e58f350042004c0338235018e03dc06585a9003e060c0c782b107fe524a065c0c7003657144e5826f0c06073408391de818f006cae2820b1e6a)) (q (ReplayFast.packedGroup 6 0x8c22d806308a201bc045818081870094011845100c604040378a4c811700944cf8103011501be210806e80c30294006832d000201840618687030204ec79b402b80c600ac000400f801e0d92015c023004a029421681ab0aa2140c0158a4c811b0e7438a839a80e32cfc1a58ca4807f19f439280c4805301c4014803f06be0d8c0119131004a1ddc22d800f000212bc04580390c8202340a5899e81171ddc065855d133d01c6014803f06c60d7c33d864f001e032201fc1ab005200fc32886552262009422f845b0072052c0118001004a263c63a8045133e0604210802a808b000401c80230e9e4ba43b48c810116498c343403f805244c401180250eee116c9e280cb133e00040c0822101e2108498540298eee44c4321827c803f1db4109901a802f18043018023014a4f1401c8529001a03dc01f8179008a005c03889eb0d4200a43668f35003e2e7a038c6010c06008c05293c50e8610f200bc023014a18043018017278901163008603004602949e2807108be10b42948045000100fe01f8024819317f4605409982f6042203fc07f0cf61b44246822706aa344a03fcae315160d54567405f8356017c16b917905be0324003800d0c020dbc1b587b307e2239c0f594990132212202fc1ab0c0217f403f805f18e9032604f80bf8c021aa204fc1ab223901fe30082b512023f7403f94130bfa44741b7407f8cce3f74300868f0f6602ac1b7405fa2a60dba01fc701004606ac05293c508be00fa012c023004901660f99002807702242b840358112036a011c02300b24e040118089000e064c01a86af0aa100d607380590046001c04481930e961cfc29686fb05760b0c3a981c1007610d402f8039056e177c87e950d0aee0efc1a089530069017e17080eb00be05d46de40598126008c04f87010d9201fc07192cd06d2008c04486410b5a016204fc0230112001c0c981c1013e1abc537409f8caa008c044819300fe001c0e0809301922d542f4407f8e06008e357802300fe17fc04f878f012602fc32080c904f9027e00385e908b201fc01183ef012617fc079874300721ce4161808f0296117c8d089eb143e068c06081fb0d421a8c8b488411cd2057a011c5e900fe027c1d785ff017e0ed458186af0e9e049c1ca808901e6001c313845908be490c8c195bb2a9e0f540118cd509d232d204fc07f0d5e03742d2807f8d5e171404480070d16528c03f8d290252027c92b83c6813f04a4357868b000e02242e294a300fe34a4131859f01e6460c08880d1019a0f24111809f12e214c2094c6af000e02242e28129230612d2094c6af0d16001c04485c5294601fc694826f0112202c088839f08be0dea093d4230bd100de01b8a0e81e301bc30b80a514dd01be052847f0cde29bc23f8127005600940528039000212040f78753031207dc90981fd00de0e34544402b814a00342e6845101ea120423f821903de03c43ba9509082a116c015907f0b0600e40a5899f13460002093c0a5024e173426e4127814a003401289eb0b3606d4063877e82432ddc5bd862f164904765c184191655026618582a10109016613f85fb13a500560908015038a26fa00ac1b9008e04a409086fb008e06e40938059249a31040e280990bda4f041b2801504da0aa401c89ed064a1ffc3cb811d1fba0e7c55a9008825307f416d41278c060486023936918820484092c43906d10486620898f038a011c39b86d280b318040dc804705b6053402c81ab11fa06e40e292bb06dd047616b81c505b1046e216844480af29340004021846e015a00ec0210529006e00d801c80b3001c02c4097903e025a08bc7830ce5008e1ea802282272c34ac140d58f660352084d2b5074e1a9c42b40af815e169a083c259022103e61d180b1059503be04e953281d30f0406ec039077d03560d590ac817b1fac81c84b9203502ee65d8113168102ae30e8621057502162f589b0810754fc006870a80df119423380c70acd01760a580391c75013e10b804e80b319b433594de80af078450f404f8f2a2b9c4ad4045949a051c359404183de575a01ec21909021a8435183bc800b10cc2f94001809e08ac02280051e7601047fc803d206e013c2e7806f2a32000435182850bba16d402b90310b9e53cc40d9125068a02141c5405780823fe40028f831e7600c40b8804f097a047431e858b05c62222022c0051e76013c2198ed70062010406d82b51ff23e0c293805d26910106027803d206e001479d83430e0210cc7c18ed709ae08b40b78059085a40841fc80530106131c02b8045000e06ac0a18fef206a046c2de80bb048a02f486e880d102a1ee43fa80ab28323c2c26780408177013c15a92170ac61fbc80484d9009206cc8534083809e10cc76b803d206e0164216902100a6001479d816f1f063ebc884850f00f240d415a81ab0a06154202cc0051e76013c2198ed702de00f481b8f830e0209bc13f86011f5e014403c83750a1e0ad43e590350f76041c1bb842d2042438c02c84df20621a8470793cf096212b40c6812f026d013e0278005041a405c7c1807d849a4a52027c0051e763b5c0b7820d202e00f481b8f8326721c347d78fef008a25447fc40458d4608d42e3870104fe09448da403d800a3cec7c185c1007a405c022804f00fa3b5c884816f241e30547f78199206101f6126804f807a) (q (ReplayFast.packedGroup 6 0xc0a054c00b1411024e0058a06811b002ca7b4089801627ca03bc007292101d600390a680d7001c5454069800e2a42033c007157901460038ac8808b001c55c403b800e2afa01bc007158500d60038a868067001c5584027801616d2012c0071529008e0038ae4803b001c5674013800e0c8a007c007152d00360038ac080170034003c2a5002602240798013001e0dbc2f480d30112460c009800f001600741b286df000e008c012839b12ae0cac2ee803503de042c1d8865d021a045a012c0070026008404585d48047001c044950d0026003c1b28953004200941cd808d0212008c1ec4025802617a4005802101123b3c80789571ef60cac28b808b00663fac22b845320221a5c80681052005008e500853e800f004c00783bf07921c5403a83650dbe0224a868953230617a406680c10046009439083090a4a001c2128d02804b437c12740078296004c007836501125434005801d004200040038721275612c4034810f1f72040488a40238f461c5400983650dbe0224a86895309ee00940118013000e250419993ca804b004c01b84a712f1003e00585e90026034c0129521001d009600985e901a60224111910d23060ca40058025147e117424a84572a1a0ce401081070b560454066800717aa317c4f09413004e4e947b393cb0bb1009e16089fe804b009c01d944d004a004c0448223003a00840838b9318fa1504638403b8f52004c010808b02d1009e04482230026008408385e9003a034c3af40258112088c013926b0026022411185e90042001c0698025002617a406980890446008401d8107172500ee00084890026022411180210a92041c636402784460224935944d0446004c0108089020e007400080072b02151c5c9400b8bd20074069800b044600ea005c001003a001c4e080270bd2034c00980c100420224076804517ce115c22e800b0a2e3f747dc8a27015a1d4434c914900a10116044950d0bd2034c01380130042052c1b2836f0436254c36f87a301ee011420540378112460c6464027803a17a40698037000e302c0548013004200046228b9117f23094244802702aa30b461f95550842038a01bc01d0e460b5401b403b807611bc03b403b8446004c0108001011204da01bc5e9003a004c01080010112001c01d809d006e088c88686af14b254b416e80d0806f17a40698007181600040098343003a17a4054803b050e2c0c391806b00ce122401b40678e4630845f980eb0e2223ba01dc5e901a600ec111800718160004033848900ef004c01080892a1a460c083833917d9019e0448223003a004c010810717e500ee00985e90e46001c00080d3003a008401d8523242900ee2bc801d03c500de391806b003a2c0c0038c0b00260d0c05b83a10ba615e460d401da4b644c400e4035811254341928340803b4bac00e40238852149200ec0130d9200ea009c023006a1abc044801304461694a4a81112a320a9406d80dd128e1dcc292801d078d004e09c801300ce000400382b3017612241c48013027245c401180350d5e022406f83bf0bf600dc11b8235047201dc2734037806e024c37180c8812702242d6803504be040c01b85a920e2263201bc0ed006d008e09c8023101645c40094023804604f401a810301da202c04980130d5e022412f85fb0c0628b42d680370b5211dc4c690711caa3f7209ec01300ce202c000800702720acc05d8489071104e63018034802700d43018089006a0a142ee81390b920444024951923065434033842d131e13dc94f84f30dc2037410e845308ba1e2c2599095002504e67f9803504de12fa085c001000e042c5a040358d5e00d209bc00701a3041c90a40678bd21abc0448023044a045401392eb07e6034403340c981121462061c1ad0186032454541318bfa492413e40b7800e000490a8579016d03ee3178cd880a303ec02886eb07da4f52084c109073504be6788ccd09162b22094c601005a0ada093c00d0322494c9ed412583561a3a00bc74f01261ce43a180170586287c0d7400580c61ddc010800504f9045e1e187871e6d04261ca808d110d040e33b8148820315ac66940f78eb6023479b40f38116064a075cbf30c5e3112073c5dd030e1812071c2d3168903768c1910b0a61036e044823f01160a12020c57f00821602065c015029503260de8a92818b2d8427e8b66818713fc2858ae8817319bc40e40a78b52110c196408b8116024c38085c719c21b2496c81d70d42492421c898f06d213d40f6914a81171c0404586c8814b55bc791408b8e02022c3a381dd0b8e1b2c96c843d0d42492414181250002029488686771499029608b898e81171c04010860106d60dbc89886c9075e447403dc1db131d01961b8816f089501862168760808b280405c402ba2622af46698cd5091e0002012c10718ad00860108601005500460eb80108043000401586030042018c4c7402180c2009401184510b9a0034031802100de060422d84150afa032c369864103cd0086011879700c242e40108025014a173400680630d92116c96c803903ae052ca858369008a2ad2010c061004a008c05284510b9a003403192ef08fa4134213842103ea07b40fe818108b6105422f806500f60c34053857d00424fd2030c0250046029422885cd00c600ac51d80c306c6022c2ae86a100721d3c030408b804a) (ReplayFast.packedGroup 6 0x1ef400c801d056a1fcc21980d70c06112c0b986f300d501f65b8802b8c5e006a00ec01d002200e415a814b249209f43d18057133e00ac205401d8002157c03f807d08ae11742af82b500720424000805f003a018c09d828904de000c28b83ba80fb157c000807d00ff2cfc01a848f009501f600080110072052c00e806302760dc203dd24f007233c403d80010072123c020407b80720142018c031002f142c00d400b8016005a03cc00b10d100ae005802a80eb002c605406d80160482035c00b023901a6005942080c7002c0794061801603b202fc00b01a5017600580d080ab002c7804053801601a2026c00b1749012e0058b40808f002c6764041801633d2018c00b170900be0058d80804f002c673401b8016335200cc0191dba006c219901c8037006476e801b004e12e492a903a805b1a6423640279f12006403e8edc802b002c00a89011f360ad402a80e90bc64fbc1ae835f03f5005600a8047056a01dc03a8fdc8033009c80e801b003240fc23684cb167205cc0658ffe8033006401685e68033009c80e801b005a3c3c2338019128601ac43a8173102e3ffc34c808b201e3e244929042805b505c00d4027803610b48128001004e11742278f0f0bce40b4017812d01221f5c05a86991201009e0058001085a409400d804b207e009c927932d00c2568402090950316030c81d84b709c2335403f939b1a6d009e0058001085a006c01380d30b9204ac216804b01061104221811b010e4b52013c0010af6409481d84b709c2002c6ac88c31341006e7a0801b1dba05bc7a08027011601b4821402780363d0476e8fff004e40743728f88804f009c2169024804f3d0400d8edd1ffe05b401880531f124f1c13b858b0b0e16dc4fe807914660b8c15a87cb207616343dd86a10bba4dc401384df1c1e56240998447125617cc04b401b9e82000c13784331f124cfc80e401989a212e48218ded2075002e30080030016180400c85fd043d006600586010bea027c09887b30bfa0224092818500320dac02f9131078e0c2c04a898e80331804001800b01ae0232005c01b0c02027c2fe800b06d6017c89883ab00f5002e00d860100060174333809f0002002c04781ab07e6231c00c90fb0d02041200dc5fd0c020dbc026802d0bfa1804203842d0036579c22785010002002c047860100c605fc061807301fe3c4c78a8471018a2d7a016c02d0bfa18044c7817d02c210cc3404089a532024c2fe808881271804049842d0bfa4a644dd4093a53206ac047860108da156c02685fd0126027c1b58979131d024e05f804d809a0232047c04d0126026c04791310c02027c3d985fd210601ec1b5409b812644c4000801d011e022c0a5853c812702fc047c5fd011a1174af38088811b04a40a240898036263a022c0570089018e0318ff2810f03ac046403f8dde00fa031c4331d99011600880932b5500ce0198cbb010e018c0224087806632ec0228001091e32e46598485196e2cd427f8cb480672cd402286010bfa0134601850106de473200bcc55002e00ca037c0570022175202bc06f0d821b0c0c280892492015a037c7a30126023a031c48d000101760d588e680b3030419d40298072017436482b11f9e26fc1cf402180020076081800b0199005e2478c56802713f4660401180c600163bb81ab0002001400889a10052004c01c81b5021e005c2ad801d2ada46a40e48058803b06ac3bb8039036a36ba00bc1ab007206d4a6480bd14f6007c04d8377016e1f6a009c001035600444d080050eee004c22c846101c602f453d801f22f60ddc02380a6802700040d5801100521ddc23989a10042171400980c727ea054a009c0050356119453d8617002e1c7a008c77703560354043806f0022171400981b501e21c7ca518421127d004e3bb80d5010e00440d58001000a01bc53d85c50052335400e81010c4e00e432080db0176004c1d1842101d6543c32c95b0802306ac2e593c50d420224320801080df021c06a8029000200143bb81ab0042031c22a81b5278a120c03780f9232a55b2043c0d50052000400287770356008407380c708aa4f14078848301f255b43bb81ab278a171453780b9294607942b381c9010d03e63bb81ab278a189c66a8c89003a19840438215085d039e0008005017a039a009c1ab19aa189c05d94770746217ca87882b0cc232244f6828701f2004a00ec01d091e348a073c1ab019903563bb80210c85021634f8296803718040d5802d02c201340a2842d00361ec430d868e80370134300802d02c217f4340817c801717f4300800b01aa0dba005c01b2bce17d42fe866b131e18ac38d836d0016021200dc01b085a113cada401b8bea18042fe866b0036000c30080e70289001e003812e814f001c093400b8016029a03fc00700fd01be003806e80af001c02b401180160042015c007005503c600380f08223001c540410f800e07e201ec00b00790216005808481df001c077410d801617e2085c007026904260038830820f002c19f4105800e0c02081c007046104060038aaa81ef001c26c4087800e021a079c0070d7103b600384a081d7002c0f340e3800e18c206fc0072479030e00380c281bb001c0cd40db800e2d8a069c0071499034600385b2819b001c42e40c9801626ba060c00b0dcd02ee0038968816f002c09140ad800e)))) (q (q (ReplayFast.packedGroup 5 0x540088009173a2bec2428360802b51246604011998a2cf4242850519b5002695a8867074e1e7c1e58543252e00fc0274007a49e49243b5800716722e7c66c8cd101ca03f400440078ed6493c10b848d2492001c5a280b315f62cdc59e9231090a1c244328b3b10b60a7a003c48d00221dac9278006802349246668cd9090a1992004c48d000e2e7c6688cc104a612140ab8cce800f12340038099173a121427f8ba0800f331424284ff19b5000e0088009000e007c7ee809d050e007415a80150086000c085808100321a4c05486c9076200a200cc01f002a000c137801900420b14219837a8043005421980150012022c7be801f000e3f7404e80030c1e04640cb824b145500560048007003e3f7400e808b023d0026003801f1fba027415a8015001202b40ff807a802b0054015801f003200740cb80211e7a028403e801b0c5e008c0168f7b1efa3e142eb84108043007c7ee8007056a008200ac01f1fba001c15a8025002a0086077845d0a6a4394010402583e2001a00ac019003a009400a402d803e00641629003252a09bc03980031d9d00ae00f801920220b147c54025803e065c00c8f4f058a477200fc2b5000e009403b801f0056022cab6402b800e007c15a802500ee0074024845308ba104c4cf80010d921bfc37c95a11c760214102805f014e19dc0b394130f91007e15a8007004a01dc00f8535056a0004216800708a6012403b845d0b9e00f401580ef249e017a015c2b5000e009403b8019014a133c3e4401f856a18fc1378007004a01dc00e801f2ada072c14484d3144e042c08f40258032007400ac0fb0035002615a890101be3f72003c0111202001c00c801d0f9e00243de80151dea00ac016837102e204fc05880250c5e014a016c007005900ae00387cf0996134c0178788802b002400387cf00320b1c00a84cb09a600bc7864015856a18fc13792950f9d002604580070f9e1fcc268802b00320e4c22592ff10e2232c00a8009058e095c7814009802a00247bb4015800e0e4c7cd80150b7e01944d44009800e1f3c3f9839308960024374802f8d320dc2015c0070f9e006404587f309a200aa004c46d000f0ad40358f9b003a001c2e4842d0c6a01e40a380ab00aa03dc05182bb040603241f383c0800f007400c8433056a01ac2258f9b085a051c04587f30b72001c1638efb04e601b403a8603005e1ca4786869906e22b1c0328008805f00c4017406d8002006415a862f05160372003cf671dea00047cd8019056a051c7bf84a31f022a3c22787890e52121c003406b8106104c21684330f7a006400e82b5089617cc0b986c500d601f427e806c8107) (ReplayFast.packedGroup 4 0x20b2001c00510ca002c42d80070006018c009848f19a6017c21b844119ca150400c805a8017001c00480cf00be00740304005800e000c0318013091e00cc00480cf256a48d4678839500dd000e0038009019e004c2478cd30066017c002848d0016120c6458003056a1a9406c8cf108d2119c29b855b082a104c67287090032005428d851f0f8a4b9c3018a6a802b198400288a7115620d4433915111fe245c14382470686041c529400b8012033c0038013091e334c00a8c8b00be1104672800b0d4a33c43848167086e00cc10b80190a36229c455883510ce45444a7891724620a1c6568a6b072a043498040198932126c3158cdc802b001c02f95a900c1002e0038013091e017c2208ce50066085c005803919e2059c3848274800f004c00480cf2262001c019401380ce004c02892490029004e00480cf002600343b58013001a0024067805f0882006400ec43b03fa458a00cc03709f600ea009c013002b00dc284807e802700240679131271e00cc01a8099001d0026004801180ce142c01a400980121bb413e40038006002a004c015249e004ca2480112492002400c8b3d01662bec59d85751689006627e8ba119c6026466d4009a492002466c4015a26200ca009c011091a004c6614011891a1214660850b166d0026246924f0222)) (q (ReplayFast.packedGroup 3 0x4e3c007400b80ce00240029131006600d43d6924900a20264a6c800c801300440674007a49e001600080050096142400d4005808e00060008003800e017c00280f50bca120c0018009019e002c1af868d00ae38ec2e3860321f60162005c013000e123c02f80050906322c3308009019e007466e8ca50dae0564301805d049201c40f44005800e018400480cf0026123c003805f000a229c41a95a90c065634645805d194a038487b40058012033c009848f000e000c02f844119ca10dc1ed800502ce001c009848f00be110467284370012033c00183db000a33c491f80630f5e20b48418cac800b01bc022867f0a6e) (q (ReplayFast.packedGroup 2 0x219440083a70a8601a40d44003800a49245a2804b0006001400580cf0f5a001c004821724922bec05992b510ca200442d95a129b214dc59c8b3d022643fc384804f0352155c31680ae8017012c0029249168a000c376800524921b24003800915f602cc59c94e70a96013c83185531679002600280090016) (ReplayFast.packedGroup 1 0x803322620012000c001000600149248041000e4ad40264003800a001c02692490082000c00480270aa6568400b80ce8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33199 : (runProg 6 (evenMask 217) (s33199,get4 s33199 0) p33199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h44 h76 h82 h88 h90 h100 h102 h104 h106 h108 h116
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33199 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R (R Z7511 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),Z4450,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5223 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u100 Z2692 100) 116),(R Z6186 u82 82),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩⟩,⟨⟨(R u100 Z177 100),Z3651,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u116 Z1006 116),(R Z4733 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z2025 u104 104),Z5413,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6566,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R Z374 u24 24),Z3881,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1248,(R (R Z4914 u76 76) u106 106),Z1248,Z1248⟩,⟨(R u44 Z2248 44),Z5655,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u116 Z3112 116),(R Z6939 u104 104),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4178,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,(R Z5052 u76 76),Z1480,Z1480⟩,⟨(R (R Z2502 u104 104) u108 108),Z5872,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3256 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3512,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),Z4522,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1796 100),Z5264,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2744 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3729,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1058,Z4764,Z1058,Z1058⟩,⟨Z2107,(R (R (R Z5514 u26 26) u90 90) u106 106),Z2107,Z2107⟩,⟨(R u113 Z2946 113),Z6667,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4030,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,(R Z4944 u76 76),Z1356,Z1356⟩,⟨Z2319,(R Z5733 u106 106),Z2319,Z2319⟩,⟨Z3175,(R Z7020 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z690,(R (R Z4258 u26 26) u90 90),Z690,Z690⟩,⟨Z1510,(R (R Z5109 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u113 Z2530 113),Z6006,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R (R Z7563 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z887,Z4644,Z887,Z887⟩,⟨(R u102 Z1899 102),Z5307,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2787 102),(R (R Z6368 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3764,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1086,(R (R Z4821 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2142,(R (R (R Z5559 u26 26) u90 90) u106 106),Z2142,Z2142⟩,⟨Z2992,(R (R Z6765 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z483 u26 26),(R Z4078 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1393,(R (R (R Z4976 u26 26) u76 76) u90 90),Z1393,Z1393⟩,⟨Z2355,(R Z5822 u106 106),Z2355,Z2355⟩,⟨Z3213,(R (R Z7093 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z712,(R (R Z4370 u26 26) u90 90),Z712,Z712⟩,⟨(R Z1548 u90 90),Z5166,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2550 49),Z6094,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z7349,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R Z7799 u104 104),(R u65 Z118 65)⟩,⟨Z960,Z4690,Z960,Z960⟩,⟨(R u102 Z1970 102),(R Z5356 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2815 63),(R (R Z6399 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3831,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1129,(R Z4886 u106 106),Z1129,Z1129⟩,⟨(R u44 Z2191 44),(R (R Z5575 u26 26) u90 90),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3056 127),(R Z6822 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4120 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1429,(R Z5030 u76 76),Z1429,Z1429⟩,⟨(R u102 Z2389 102),(R Z5844 u106 106),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3232 63),Z7159,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4408 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1629,Z5189,Z1629,Z1629⟩,⟨(R u113 Z2633 113),Z6135,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,Z7440,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4464,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5231 u26 26) u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2701 49),(R Z6204 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3668,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1025,(R Z4743 u76 76),Z1025,Z1025⟩,⟨Z2038,(R (R (R Z5424 u26 26) u90 90) u106 106),Z2038,Z2038⟩,⟨(R (R Z2885 u24 24) u52 52),Z6579,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z380,(R (R Z3919 u26 26) u90 90),Z380,Z380⟩,⟨Z1273,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1273,Z1273⟩,⟨(R u44 Z2255 44),Z5686,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3127 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4198 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,Z5057,Z1491,Z1491⟩,⟨(R u49 Z2510 49),Z5959,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u65 Z32 65)⟩,⟨(R Z810 u76 76),Z4538,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1800 100),Z5288,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2755,Z6344,Z2755,Z2755⟩⟩,⟨⟨Z247,Z3739,Z247,Z247⟩,⟨Z1069,(R Z4777 u106 106),Z1069,Z1069⟩,⟨Z2125,(R (R Z5521 u26 26) u90 90),Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z6713,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4046,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R Z4949 u76 76),Z1366,Z1366⟩,⟨Z2331,Z5738,Z2331,Z2331⟩,⟨Z3194,(R Z7049 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z694,Z4270,Z694,Z694⟩,⟨Z1520,(R (R Z5114 u26 26) u90 90),Z1520,Z1520⟩,⟨(R u113 Z2534 113),Z6026,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R Z7645 u104 104),(R u65 Z68 65)⟩,⟨Z922,(R Z4656 u106 106),Z922,Z922⟩,⟨(R u102 Z1907 102),(R (R Z5327 u26 26) u90 90),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2792,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2792,Z2792⟩⟩,⟨⟨Z284,Z3774,Z284,Z284⟩,⟨Z1096,(R (R Z4825 u26 26) u90 90),Z1096,Z1096⟩,⟨Z2146,(R (R Z5563 u26 26) u90 90),Z2146,Z2146⟩,⟨(R (R Z3014 u90 90) u106 106),Z6791,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4096 u76 76) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1401,(R (R Z4984 u76 76) u106 106),Z1401,Z1401⟩,⟨Z2364,Z5828,Z2364,Z2364⟩,⟨Z3217,(R Z7111 u104 104),Z3217,Z3217⟩⟩,⟨⟨Z716,(R (R Z4378 u26 26) u90 90),Z716,Z716⟩,⟨(R Z1552 u90 90),(R Z5172 u106 106),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6102 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3328,Z7393,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z966,Z4704,Z966,Z966⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5390 u106 106),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2837 127),Z6442,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3848,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1153 u24 24),Z4892,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2209,(R (R Z5579 u26 26) u90 90),Z2209,Z2209⟩,⟨(R u127 Z3063 127),Z6844,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4136 u26 26) u90 90),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5036 u76 76) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5849 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7177 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4414 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1645,Z5195,Z1645,Z1645⟩,⟨(R u116 Z2678 116),Z6148,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3399,(R (R Z7489 u24 24) u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R (R Z7521 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z4484,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1737 u38 38),Z5236,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6212 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3688,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1032,(R Z4748 u76 76),Z1032,Z1032⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5447 u106 106),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2912,Z6600,Z2912,Z2912⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3986,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1282 u90 90),(R Z4931 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z5707,Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4210,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,Z5072,Z1497,Z1497⟩,⟨(R u49 Z2515 49),(R (R Z5974 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z7236 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3538,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4622 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5294 u106 106),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2774 u38 38),(R (R Z6356 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z261,Z3746,Z261,Z261⟩,⟨Z1074,(R (R Z4785 u26 26) u90 90),Z1074,Z1074⟩,⟨(R Z2133 u106 106),(R (R Z5531 u26 26) u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,(R Z6731 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R Z4058 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1375,Z1375⟩,⟨Z2344,Z5748,Z2344,Z2344⟩,⟨Z3199,Z7058,Z3199,Z3199⟩⟩,⟨⟨Z704,Z4298,Z704,Z704⟩,⟨Z1534,Z5137,Z1534,Z1534⟩,⟨(R u113 Z2538 113),Z6044,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3298 127),(R (R Z7314 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,Z7677,(R u1 Z91 1)⟩,⟨Z934,(R Z4666 u106 106),Z934,Z934⟩,⟨(R u102 Z1956 102),(R (R (R Z5333 u26 26) u90 90) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2796 102),(R (R Z6380 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3810,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1112,Z4855,Z1112,Z1112⟩,⟨(R u44 Z2150 44),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3018,(R (R Z6796 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4104 u76 76),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1411,(R Z4991 u76 76),Z1411,Z1411⟩,⟨(R Z2373 u38 38),Z5834,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3222,(R Z7121 u104 104),Z3222,Z3222⟩⟩,⟨⟨Z720,(R (R (R Z4394 u26 26) u90 90) u106 106),Z720,Z720⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5176 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2608 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3357,(R (R Z7401 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z147,Z3637,Z147,Z147⟩,⟨Z972,Z4712,Z972,Z972⟩,⟨Z1978,(R Z5399 u106 106),Z1978,Z1978⟩,⟨(R u127 Z2847 127),Z6464,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3864,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1171,Z4899,Z1171,Z1171⟩,⟨(R Z2236 u108 108),(R (R Z5583 u26 26) u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3083 44),(R (R Z6887 u24 24) u88 88),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u44 Z581 44),Z4158,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1447,(R (R Z5041 u76 76) u106 106),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5855,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7191 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4420 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1656 u88 88),Z5202,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6168,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3415,(R (R Z7501 u24 24) u88 88),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R (R Z7525 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),Z4500,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1786 u36 36),(R Z5251 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2733 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3701,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1051,Z4756,Z1051,Z1051⟩,⟨Z2083,(R Z5492 u106 106),Z2083,Z2083⟩,⟨(R u49 Z2930 49),Z6623,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z406,Z4002,Z406,Z406⟩,⟨Z1287,(R Z4936 u76 76),Z1287,Z1287⟩,⟨Z2304,Z5728,Z2304,Z2304⟩,⟨(R u127 Z3163 127),(R Z6985 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,Z4238,Z676,Z676⟩,⟨Z1503,(R (R Z5103 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u113 Z2526 113),Z5990,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R (R Z7274 u82 82) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3543,(R (R Z7553 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4636,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),Z5299,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),(R (R Z6362 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3759,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1082,(R (R Z4815 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u44 Z2138 44),(R (R Z5538 u26 26) u90 90),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2988 u26 26),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z459,(R (R (R Z4068 u26 26) u76 76) u90 90),Z459,Z459⟩,⟨Z1388,(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),Z1388,Z1388⟩,⟨Z2349,(R Z5818 u106 106),Z2349,Z2349⟩,⟨Z3208,(R (R Z7085 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z708,Z4312,Z708,Z708⟩,⟨Z1541,Z5145,Z1541,Z1541⟩,⟨(R u49 Z2546 49),Z6071,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,(R Z7336 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,(R Z7753 u104 104),(R u1 Z104 1)⟩,⟨Z948,Z4680,Z948,Z948⟩,⟨(R u102 Z1960 102),(R (R Z5338 u26 26) u90 90),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2806,(R (R Z6394 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u102 Z293 102),Z3826,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4882,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2154,(R (R (R Z5571 u26 26) u90 90) u106 106),Z2154,Z2154⟩,⟨(R u127 Z3045 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4112 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1418 u26 26),(R Z5008 u76 76),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u102 Z2382 102),(R Z5839 u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3226,Z7133,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4402 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5183,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6119,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3375,(R (R Z7405 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3644,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z991 u24 24),Z4720,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2015,Z5404,Z2015,Z2015⟩,⟨Z2855,(R Z6544 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z349,Z3874,Z349,Z349⟩,⟨(R Z1179 u88 88),(R Z4904 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2241,(R Z5591 u106 106),Z2241,Z2241⟩,⟨Z3101,(R (R Z6910 u82 82) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z621 15),Z4170,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1470,(R Z5045 u76 76),Z1470,Z1470⟩,⟨Z2454,Z5859,Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4438,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5207,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2688 116),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3434,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R (R Z7512 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4454,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5224 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z6196 u82 82),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩⟩,⟨⟨Z179,Z3661,Z179,Z179⟩,⟨(R u116 Z1016 116),(R Z4734 u76 76),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R Z2027 u104 104),Z5414,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2882 u24 24) u52 52),Z6568,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R Z377 u24 24),Z3884,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1257 u26 26),(R Z4917 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 Z2249 44),Z5660,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u116 Z3115 116),(R (R Z6946 u24 24) u88 88),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z645 79),Z4184,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1481,(R Z5054 u76 76),Z1481,Z1481⟩,⟨(R Z2504 u104 104),Z5954,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3257 127),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,(R (R Z7535 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z792 79),(R Z4526 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1797 100),Z5266,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2745 113),Z6319,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1063,Z4765,Z1063,Z1063⟩,⟨Z2108,(R (R Z5515 u26 26) u90 90),Z2108,Z2108⟩,⟨(R u113 Z2947 113),Z6668,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z429,Z4034,Z429,Z429⟩,⟨Z1357,(R (R Z4945 u76 76) u106 106),Z1357,Z1357⟩,⟨Z2326,(R Z5734 u106 106),Z2326,Z2326⟩,⟨Z3177,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z691,(R (R Z4260 u26 26) u90 90),Z691,Z691⟩,⟨Z1514,(R (R Z5111 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u113 Z2531 113),Z6007,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z7296,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R (R Z7566 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R Z888 u26 26),Z4646,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1900 102),Z5308,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2789 102),(R (R Z6370 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z281,Z3765,Z281,Z281⟩,⟨Z1093,(R (R Z4822 u26 26) u90 90),Z1093,Z1093⟩,⟨Z2143,(R (R Z5560 u26 26) u90 90),Z2143,Z2143⟩,⟨Z3002,(R Z6772 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R Z484 u26 26),(R Z4080 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1394,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1394,Z1394⟩,⟨Z2358,Z5824,Z2358,Z2358⟩,⟨Z3214,(R (R Z7094 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z713,(R (R Z4372 u26 26) u90 90),Z713,Z713⟩,⟨(R Z1549 u90 90),Z5167,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2551 49),Z6095,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,Z7351,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R Z7829 u104 104),(R u65 Z126 65)⟩,⟨Z961,Z4694,Z961,Z961⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5366 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2824 63),(R (R Z6400 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3832,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1141,(R Z4887 u106 106),Z1141,Z1141⟩,⟨(R u44 Z2192 44),(R (R Z5576 u26 26) u90 90),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3057 127),Z6827,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4122,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1438,(R Z5031 u76 76),Z1438,Z1438⟩,⟨Z2390,(R Z5846 u106 106),Z2390,Z2390⟩,⟨(R u63 Z3234 63),Z7162,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4410 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),Z5191,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),Z6136,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3394,Z7442,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,(R (R Z7516 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4466,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5232 u26 26) u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2705 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3670,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1026,(R (R Z4744 u76 76) u106 106),Z1026,Z1026⟩,⟨Z2039,(R (R Z5427 u26 26) u90 90),Z2039,Z2039⟩,⟨(R u116 Z2886 116),Z6580,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z390,(R Z3974 u76 76),Z390,Z390⟩,⟨Z1274,(R Z4924 u76 76),Z1274,Z1274⟩,⟨(R u44 Z2258 44),(R Z5688 u106 106),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3128 63),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4200 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,(R (R Z5059 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u49 Z2511 49),(R Z5962 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R (R Z7542 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z811,Z4542,Z811,Z811⟩,⟨Z1817,Z5289,Z1817,Z1817⟩,⟨Z2757,(R (R Z6350 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z249,Z3741,Z249,Z249⟩,⟨Z1070,Z4780,Z1070,Z1070⟩,⟨Z2128,(R (R (R Z5525 u26 26) u90 90) u106 106),Z2128,Z2128⟩,⟨(R u113 Z2956 113),(R Z6714 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4050 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R Z4950 u76 76),Z1369,Z1369⟩,⟨Z2338,Z5739,Z2338,Z2338⟩,⟨Z3195,(R Z7052 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z695,Z4282,Z695,Z695⟩,⟨Z1528,Z5127,Z1528,Z1528⟩,⟨(R u113 Z2535 113),(R Z6035 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3295 127),(R (R Z7309 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,Z7646,(R u65 Z70 65)⟩,⟨Z924,(R Z4658 u106 106),Z924,Z924⟩,⟨Z1911,(R (R Z5328 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u102 Z2793 102),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z285,Z3787,Z285,Z285⟩,⟨(R Z1100 u24 24),Z4838,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u44 Z2147 44),(R (R Z5564 u26 26) u90 90),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6793 u24 24) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4098 u76 76),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1402,(R Z4985 u76 76),Z1402,Z1402⟩,⟨Z2367,Z5830,Z2367,Z2367⟩,⟨Z3218,Z7112,Z3218,Z3218⟩⟩,⟨⟨Z717,(R (R Z4380 u26 26) u90 90),Z717,Z717⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5173 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6104 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,(R (R Z7398 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z967,Z4706,Z967,Z967⟩,⟨(R u102 Z1975 102),Z5394,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2840 127),Z6443,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3849,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1154 u24 24),Z4893,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2229,(R (R Z5580 u26 26) u90 90),Z2229,Z2229⟩,⟨Z3068,Z6870,Z3068,Z3068⟩⟩,⟨⟨Z573,Z4138,Z573,Z573⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5037 u76 76) u106 106),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5850 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z7181 u82 82) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4415 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1653 u88 88),Z5197,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6162,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3405,(R (R Z7490 u24 24) u88 88),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R (R Z7522 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R Z4486 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5240 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2727 113),(R Z6227 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3690,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1038,(R Z4749 u76 76),Z1038,Z1038⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5481 u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2914 49),(R Z6604 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z3994 u26 26) u90 90),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1283 u90 90),(R Z4932 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,(R Z5725 u106 106),Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z6973,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4226 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,(R (R Z5074 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R (R Z5976 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R Z7244 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3539,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4624 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5295 u106 106),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2776 u38 38),(R (R Z6358 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3749,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1075,(R Z4792 u106 106),Z1075,Z1075⟩,⟨(R Z2134 u106 106),(R (R Z5534 u26 26) u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2976,(R (R Z6734 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),(R Z4060 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,(R (R (R Z4967 u26 26) u76 76) u90 90),Z1376,Z1376⟩,⟨Z2345,Z5751,Z2345,Z2345⟩,⟨Z3200,(R (R Z7068 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z705,Z4300,Z705,Z705⟩,⟨Z1535,Z5140,Z1535,Z1535⟩,⟨(R u113 Z2539 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3299 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,Z7696,(R u1 Z92 1)⟩,⟨Z935,(R Z4668 u106 106),Z935,Z935⟩,⟨(R u102 Z1957 102),(R (R Z5335 u26 26) u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2798 102),(R (R Z6386 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u102 Z289 102),Z3813,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1122,Z4856,Z1122,Z1122⟩,⟨(R u44 Z2151 44),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3025 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,(R Z4106 u76 76),Z512,Z512⟩,⟨Z1412,(R Z5001 u76 76),Z1412,Z1412⟩,⟨(R u102 Z2376 102),Z5835,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3223,Z7127,Z3223,Z3223⟩⟩,⟨⟨Z721,(R (R (R Z4396 u26 26) u90 90) u106 106),Z721,Z721⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5177 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,(R (R Z7402 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z158,Z3639,Z158,Z158⟩,⟨Z973,Z4714,Z973,Z973⟩,⟨Z2001,(R Z5400 u106 106),Z2001,Z2001⟩,⟨(R u127 Z2849 127),Z6512,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3866,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1174,Z4900,Z1174,Z1174⟩,⟨(R Z2237 u108 108),(R (R Z5584 u26 26) u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3087 44),(R Z6894 u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4162 u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1452,(R Z5042 u76 76),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5856,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7194 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4422,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1657 u88 88),Z5204,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 Z2684 116),(R Z6172 u82 82),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3417,(R (R Z7502 u24 24) u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R (R Z7527 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),Z4502,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1787 u36 36),Z5260,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),Z6246,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3703,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1052,Z4757,Z1052,Z1052⟩,⟨Z2084,(R Z5493 u106 106),Z2084,Z2084⟩,⟨(R u49 Z2932 49),Z6628,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4006,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1341,Z1341⟩,⟨Z2316,Z5729,Z2316,Z2316⟩,⟨(R u127 Z3164 127),Z6990,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z680,Z4242,Z680,Z680⟩,⟨Z1504,(R (R Z5104 u26 26) u90 90),Z1504,Z1504⟩,⟨(R u113 Z2527 113),Z5998,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R (R Z7276 u82 82) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,(R (R Z7555 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z877,Z4638,Z877,Z877⟩,⟨(R Z1893 u38 38),Z5301,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,(R (R Z6363 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R Z273 u38 38),Z3761,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1083,(R (R Z4818 u26 26) u90 90),Z1083,Z1083⟩,⟨(R u44 Z2139 44),(R (R Z5539 u26 26) u90 90),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2989 u26 26),(R Z6752 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z472,(R Z4070 u76 76),Z472,Z472⟩,⟨Z1389,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1389,Z1389⟩,⟨Z2351,(R Z5819 u106 106),Z2351,Z2351⟩,⟨Z3210,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3210,Z3210⟩⟩,⟨⟨Z709,(R (R Z4314 u26 26) u90 90),Z709,Z709⟩,⟨Z1542,Z5146,Z1542,Z1542⟩,⟨(R u49 Z2547 49),(R Z6076 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,Z7341,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,Z7755,(R u65 Z115 65)⟩,⟨Z949,Z4682,Z949,Z949⟩,⟨(R u102 Z1967 102),(R (R Z5339 u26 26) u90 90),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2808 63),(R (R Z6395 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z294,Z3827,Z294,Z294⟩,⟨(R Z1126 u88 88),(R Z4883 u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2155,(R (R Z5572 u26 26) u90 90),Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4114 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1420 u26 26),(R Z5010 u76 76),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u102 Z2383 102),(R Z5840 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3227,Z7136,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4404 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,Z5186,Z1606,Z1606⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6122,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3378,(R (R Z7407 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3645,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z995 u24 24) u52 52),Z4724,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2016,Z5406,Z2016,Z2016⟩,⟨Z2859,Z6547,Z2859,Z2859⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨(R Z1180 u88 88),(R (R (R Z4907 u26 26) u76 76) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2243 44),(R Z5601 u106 106),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u116 Z3106 116),(R (R Z6918 u24 24) u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z622 15),Z4172,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1471,(R Z5046 u76 76),Z1471,Z1471⟩,⟨(R u44 Z2465 44),Z5865,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3253 127),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4442 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5208 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u100 Z2689 100) 116),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3451,(R (R Z7506 u24 24) u88 88),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R (R Z7513 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4456,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5227 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 Z2695 116),(R Z6200 u82 82),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u100 Z180 100),Z3663,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4735 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2028 u104 104),Z5415,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2883 u24 24),Z6571,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z3885,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1259 u26 26),(R Z4920 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2252 44),Z5661,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3120 u108 108),(R (R Z6947 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4186,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,(R Z5055 u76 76),Z1482,Z1482⟩,⟨(R (R Z2505 u104 104) u108 108),Z5955,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3259 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R (R Z7537 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z793 79),Z4530,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1798 100),Z5267,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2750,Z6328,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3737,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1064,(R (R Z4770 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2121,(R (R Z5517 u26 26) u90 90),Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z6670,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4038,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1361,(R Z4946 u76 76),Z1361,Z1361⟩,⟨Z2327,(R Z5736 u106 106),Z2327,Z2327⟩,⟨Z3182,(R Z7041 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z692,Z4262,Z692,Z692⟩,⟨Z1515,(R (R Z5112 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u113 Z2532 113),Z6022,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z7305,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3577,Z7584,(R u65 Z63 65)⟩,⟨(R Z889 u26 26),(R Z4650 u106 106),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1901 102),Z5309,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2790,(R (R Z6372 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u102 Z282 102),Z3771,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1094,(R (R Z4823 u26 26) u90 90),Z1094,Z1094⟩,⟨Z2144,(R (R Z5561 u26 26) u90 90),Z2144,Z2144⟩,⟨(R Z3012 u106 106),Z6777,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4090 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1399,(R (R (R Z4978 u26 26) u76 76) u90 90),Z1399,Z1399⟩,⟨Z2360,Z5826,Z2360,Z2360⟩,⟨Z3215,Z7107,Z3215,Z3215⟩⟩,⟨⟨Z714,(R (R Z4374 u26 26) u90 90),Z714,Z714⟩,⟨Z1550,Z5168,Z1550,Z1550⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6096,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3326,Z7360,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,Z7839,(R u65 Z127 65)⟩,⟨Z964,Z4696,Z964,Z964⟩,⟨(R (R u102 Z1972 102) u104 104),Z5370,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z2826 63),Z6410,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3842,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1142,(R Z4888 u106 106),Z1142,Z1142⟩,⟨(R u44 Z2197 44),(R (R Z5577 u26 26) u90 90),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3061 127),Z6828,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4126,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5032 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u102 Z2394 102),(R Z5847 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3235 63),Z7169,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4412 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1631 u24 24),Z5192,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),Z6140,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,(R Z7470 u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R (R Z7518 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z761 15),Z4470,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5233 u26 26) u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3680,Z194,Z194⟩,⟨Z1027,(R Z4745 u76 76),Z1027,Z1027⟩,⟨Z2040,(R (R Z5429 u26 26) u90 90),Z2040,Z2040⟩,⟨(R u116 Z2896 116),Z6587,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z400 u88 88),Z3978,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1277,(R Z4926 u76 76),Z1277,Z1277⟩,⟨(R u44 Z2261 44),Z5694,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3140 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4202,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,Z5062,Z1495,Z1495⟩,⟨(R u49 Z2512 49),(R Z5963 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3264,(R Z7227 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R (R Z7544 u24 24) u88 88),Z35⟩,⟨(R u49 (R u1 Z821 1) 49),Z4548,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5291,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2764,(R (R Z6352 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z250,Z3742,Z250,Z250⟩,⟨Z1071,Z4781,Z1071,Z1071⟩,⟨(R Z2130 u106 106),(R (R Z5528 u26 26) u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4052 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1370,Z1370⟩,⟨Z2342,Z5741,Z2342,Z2342⟩,⟨Z3196,(R (R Z7054 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z702,Z4290,Z702,Z702⟩,⟨Z1529,Z5135,Z1529,Z1529⟩,⟨(R u113 Z2536 113),(R Z6036 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3296 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3585,Z7651,(R Z87 u82 82)⟩,⟨Z925,(R Z4660 u106 106),Z925,Z925⟩,⟨Z1923,(R (R Z5329 u26 26) u90 90),Z1923,Z1923⟩,⟨Z2794,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u102 Z286 102),Z3791,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1110,Z4851,Z1110,Z1110⟩,⟨(R u44 Z2148 44),(R (R Z5565 u26 26) u90 90),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6794 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4100 u76 76),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1403,(R Z4987 u76 76),Z1403,Z1403⟩,⟨(R Z2369 u38 38),Z5831,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3220,Z7117,Z3220,Z3220⟩⟩,⟨⟨Z718,(R (R Z4390 u26 26) u90 90),Z718,Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5174 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),Z6107,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,(R (R Z7399 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3633,Z139,Z139⟩,⟨Z969,Z4708,Z969,Z969⟩,⟨(R (R u102 Z1976 102) u104 104),Z5396,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2841 127),Z6456,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3854,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1167,Z4894,Z1167,Z1167⟩,⟨Z2230,(R (R Z5581 u26 26) u90 90),Z2230,Z2230⟩,⟨Z3071,Z6880,Z3071,Z3071⟩⟩,⟨⟨Z579,Z4142,Z579,Z579⟩,⟨(R Z1445 u76 76),(R (R Z5038 u76 76) u106 106),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5851 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),(R Z7186 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4416 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1654 u88 88),Z5200,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6163,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3408,(R (R Z7491 u24 24) u88 88),Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R (R Z7523 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),Z4494,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5245,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2731 113),(R Z6228 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3691,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1046,(R Z4750 u76 76),Z1046,Z1046⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5488 u106 106),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),Z6608,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z3996 u26 26) u90 90),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1285 u90 90),(R Z4933 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2301,Z5726,Z2301,Z2301⟩,⟨(R u127 Z3154 127),Z6974,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,Z4230,Z669,Z669⟩,⟨Z1500,(R Z5081 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z5978,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R Z7246 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4630,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5296 u106 106),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R Z2777 u38 38),(R (R Z6359 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z270 u38 38),Z3756,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1076,Z4796,Z1076,Z1076⟩,⟨Z2135,(R (R (R Z5535 u26 26) u90 90) u106 106),Z2135,Z2135⟩,⟨Z2977,Z6736,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4066 u26 26) u76 76) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,(R (R (R Z4968 u26 26) u76 76) u90 90),Z1381,Z1381⟩,⟨Z2347,Z5752,Z2347,Z2347⟩,⟨Z3201,(R (R Z7083 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z706,Z4302,Z706,Z706⟩,⟨Z1536,(R Z5141 u106 106),Z1536,Z1536⟩,⟨(R u113 Z2540 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3300 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3594,(R Z7705 u104 104),(R u1 Z100 1)⟩,⟨Z941,(R Z4672 u106 106),Z941,Z941⟩,⟨(R u102 Z1958 102),(R (R Z5336 u26 26) u90 90),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2799 102),(R (R Z6387 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z290,Z3817,Z290,Z290⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4876 u106 106),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u44 Z2152 44),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3036 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4108 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,(R (R Z5005 u76 76) u106 106),Z1413,Z1413⟩,⟨Z2377,Z5836,Z2377,Z2377⟩,⟨Z3224,(R Z7130 u104 104),Z3224,Z3224⟩⟩,⟨⟨Z722,(R (R Z4398 u26 26) u90 90),Z722,Z722⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5178,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2619 u52 52),(R (R Z6116 u24 24) u88 88),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3365,(R (R Z7403 u24 24) u88 88),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3641,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z978,Z4716,Z978,Z978⟩,⟨Z2002,(R Z5401 u106 106),Z2002,Z2002⟩,⟨(R u127 Z2850 127),Z6527,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3868,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),Z4901,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2238 u108 108),(R (R Z5585 u26 26) u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3093 u52 52),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z586,(R Z4164 u106 106),Z586,Z586⟩,⟨Z1464,(R Z5043 u76 76),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5857,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4426,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1659,Z5205,Z1659,Z1659⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z6176 u82 82),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3418,(R (R Z7503 u24 24) u88 88),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R (R Z7529 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),Z4510,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1788 u36 36),(R Z5261 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),Z6264,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3704,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1053,Z4760,Z1053,Z1053⟩,⟨Z2104,Z5499,Z2104,Z2104⟩,⟨(R u113 Z2940 113),(R Z6632 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4018,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,(R Z4939 u76 76),Z1343,Z1343⟩,⟨Z2317,Z5731,Z2317,Z2317⟩,⟨(R u127 Z3165 127),(R Z6994 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,Z4250,Z688,Z688⟩,⟨Z1508,(R (R Z5107 u26 26) u90 90),Z1508,Z1508⟩,⟨(R u113 Z2528 113),Z5999,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3560,(R (R Z7556 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R Z885 u26 26),Z4640,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1894 u38 38),Z5303,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2782 102),(R (R Z6364 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z275,Z3762,Z275,Z275⟩,⟨Z1084,(R (R (R Z4819 u26 26) u90 90) u106 106),Z1084,Z1084⟩,⟨(R u44 Z2140 44),(R (R Z5540 u26 26) u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2990 u26 26),(R (R Z6757 u82 82) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4072 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1390,(R (R (R Z4974 u26 26) u76 76) u90 90),Z1390,Z1390⟩,⟨Z2352,(R Z5820 u106 106),Z2352,Z2352⟩,⟨Z3211,(R (R Z7089 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z710,Z4356,Z710,Z710⟩,⟨Z1546,Z5147,Z1546,Z1546⟩,⟨(R u49 Z2548 49),Z6079,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,Z7343,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z7758,(R u65 Z116 65)⟩,⟨Z950,Z4686,Z950,Z950⟩,⟨(R u102 Z1968 102),Z5341,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2811 63),(R (R Z6396 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨(R Z1127 u82 82),(R Z4884 u106 106),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2156,(R (R Z5573 u26 26) u90 90),Z2156,Z2156⟩,⟨(R u127 Z3050 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4116 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1425,(R Z5011 u76 76),Z1425,Z1425⟩,⟨Z2384,(R Z5842 u106 106),Z2384,Z2384⟩,⟨Z3228,(R Z7154 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4406 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),Z5187,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6123,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3380,(R (R Z7409 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z173,Z3647,Z173,Z173⟩,⟨Z1004,Z4726,Z1004,Z1004⟩,⟨Z2022,Z5408,Z2022,Z2022⟩,⟨Z2862,Z6548,Z2862,Z2862⟩⟩,⟨⟨Z357,Z3879,Z357,Z357⟩,⟨Z1181,(R Z4909 u76 76),Z1181,Z1181⟩,⟨(R u44 Z2245 44),Z5606,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u116 Z3108 116),(R (R Z6932 u24 24) u88 88),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z630 15),Z4174,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1478,(R Z5047 u76 76),Z1478,Z1478⟩,⟨Z2478,Z5869,Z2478,Z2478⟩,⟨(R u127 Z3254 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4444 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5215 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u100 Z2690 100) 116),(R Z6182 u82 82),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3452,(R (R Z7508 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R (R Z7514 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z758,Z4458,Z758,Z758⟩,⟨Z1712,(R (R (R Z5228 u26 26) u90 90) u106 106),Z1712,Z1712⟩,⟨Z2700,(R Z6203 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u100 Z183 100),Z3665,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1023,(R (R (R Z4737 u26 26) u76 76) u90 90),Z1023,Z1023⟩,⟨Z2029,(R (R Z5420 u26 26) u90 90),Z2029,Z2029⟩,⟨(R (R Z2884 u24 24) u52 52),Z6572,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R Z379 u24 24),Z3886,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1260 u26 26),(R Z4921 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2254 44),Z5662,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3124,(R (R Z6948 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4190,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1483,(R Z5056 u76 76),Z1483,Z1483⟩,⟨(R u49 Z2509 49),Z5958,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3525,(R (R Z7538 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z794 79),Z4534,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1799 100),(R Z5285 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2753,Z6343,Z2753,Z2753⟩⟩,⟨⟨Z244,Z3738,Z244,Z244⟩,⟨Z1065,Z4776,Z1065,Z1065⟩,⟨Z2122,(R (R Z5519 u26 26) u90 90),Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z6672,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4042,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,(R Z4948 u76 76),Z1364,Z1364⟩,⟨Z2329,(R Z5737 u106 106),Z2329,Z2329⟩,⟨Z3191,(R (R Z7046 u82 82) u104 104),Z3191,Z3191⟩⟩,⟨⟨Z693,Z4266,Z693,Z693⟩,⟨Z1516,(R (R Z5113 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u113 Z2533 113),Z6023,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,Z7633,(R u65 Z66 65)⟩,⟨Z917,(R Z4652 u106 106),Z917,Z917⟩,⟨(R u102 Z1905 102),(R (R Z5313 u26 26) u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2791 102),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3773,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1095,(R (R Z4824 u26 26) u90 90),Z1095,Z1095⟩,⟨Z2145,(R (R Z5562 u26 26) u90 90),Z2145,Z2145⟩,⟨(R Z3013 u90 90),(R (R Z6779 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4092 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1400,(R Z4980 u76 76),Z1400,Z1400⟩,⟨Z2361,Z5827,Z2361,Z2361⟩,⟨Z3216,Z7108,Z3216,Z3216⟩⟩,⟨⟨Z715,(R (R Z4376 u26 26) u90 90),Z715,Z715⟩,⟨(R Z1551 u90 90),Z5169,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6100,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3327,Z7375,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z965,Z4698,Z965,Z965⟩,⟨(R (R u102 Z1973 102) u104 104),Z5371,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2834 127),Z6420,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3847,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1150 u24 24),Z4890,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 Z2198 44),(R (R Z5578 u26 26) u90 90),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3062 127),Z6835,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z567,(R (R Z4134 u26 26) u90 90),Z567,Z567⟩,⟨(R Z1442 u90 90),(R Z5034 u76 76),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2397 u106 106),(R Z5848 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3238 63),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4413 u26 26) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1644,(R (R Z5194 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u113 Z2636 113),(R Z6144 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,(R Z7472 u104 104),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R (R Z7520 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z4482,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1736 u36 36),(R (R Z5234 u26 26) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2707 49),(R Z6210 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3686,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1031,(R Z4747 u76 76),Z1031,Z1031⟩,⟨Z2050,(R Z5436 u106 106),Z2050,Z2050⟩,⟨(R (R Z2909 u88 88) u104 104),Z6595,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z401 u104 104),Z3982,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1280,(R (R Z4930 u76 76) u106 106),Z1280,Z1280⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5706,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3151 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4206,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,(R Z5066 u106 106),Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R Z5964 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R (R Z7231 u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,(R (R Z7545 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4550,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1848 100),(R Z5292 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2768,(R (R Z6354 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z258,Z3745,Z258,Z258⟩,⟨Z1072,Z4782,Z1072,Z1072⟩,⟨(R Z2131 u106 106),(R (R Z5530 u26 26) u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2961,Z6729,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),(R Z4054 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,(R (R Z4959 u76 76) u106 106),Z1371,Z1371⟩,⟨Z2343,Z5747,Z2343,Z2343⟩,⟨Z3197,Z7056,Z3197,Z3197⟩⟩,⟨⟨Z703,Z4294,Z703,Z703⟩,⟨Z1530,Z5136,Z1530,Z1530⟩,⟨(R u113 Z2537 113),Z6042,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7669 u104 104),Z88⟩,⟨Z926,(R Z4662 u106 106),Z926,Z926⟩,⟨(R u102 Z1955 102),(R (R Z5332 u26 26) u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2795 102),(R (R Z6378 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z287,Z3792,Z287,Z287⟩,⟨Z1111,(R Z4852 u106 106),Z1111,Z1111⟩,⟨(R u44 Z2149 44),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z6795 u24 24) u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4102 u76 76),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1404,(R Z4989 u76 76),Z1404,Z1404⟩,⟨(R Z2370 u38 38),Z5833,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3221,Z7118,Z3221,Z3221⟩⟩,⟨⟨Z719,(R (R Z4392 u26 26) u90 90),Z719,Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5175 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),Z6110,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3355,(R (R Z7400 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨Z970,Z4710,Z970,Z970⟩,⟨Z1977,(R Z5397 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6460,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1168,Z4897,Z1168,Z1168⟩,⟨Z2231,(R (R Z5582 u26 26) u90 90),Z2231,Z2231⟩,⟨(R u44 Z3074 44),(R Z6884 u82 82),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u44 Z580 44),Z4146,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5039 u76 76) u106 106),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5853,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4418 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1655,(R Z5201 u106 106),Z1655,Z1655⟩,⟨(R u116 Z2682 116),Z6166,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3412,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),Z4498,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1765,Z5247,Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R Z6232 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z218,Z3697,Z218,Z218⟩,⟨Z1048,(R (R Z4754 u26 26) u90 90),Z1048,Z1048⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5490 u106 106),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),Z6622,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3998,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1286 u90 90),(R Z4935 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2303,Z5727,Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R Z6975 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,Z4234,Z671,Z671⟩,⟨Z1502,(R Z5095 u106 106),Z1502,Z1502⟩,⟨(R u113 Z2525 113),Z5982,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R (R Z7250 u82 82) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3542,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4634,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z5297 u106 106),Z1871,Z1871⟩,⟨(R Z2778 u38 38),(R (R Z6360 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z271 u38 38),Z3758,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1081,Z4797,Z1081,Z1081⟩,⟨(R u44 Z2137 44),(R (R Z5536 u26 26) u90 90),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2986,(R Z6741 u104 104),Z2986,Z2986⟩⟩,⟨⟨Z455,(R (R (R Z4067 u26 26) u76 76) u90 90),Z455,Z455⟩,⟨Z1387,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1387,Z1387⟩,⟨Z2348,(R Z5817 u106 106),Z2348,Z2348⟩,⟨Z3203,(R (R Z7084 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z707,Z4310,Z707,Z707⟩,⟨Z1540,Z5144,Z1540,Z1540⟩,⟨Z2541,Z6062,Z2541,Z2541⟩,⟨Z3316,(R (R Z7319 u24 24) u88 88),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3595,(R Z7714 u104 104),(R u1 Z101 1)⟩,⟨Z943,Z4678,Z943,Z943⟩,⟨(R u102 Z1959 102),(R (R Z5337 u26 26) u90 90),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2801,(R (R Z6388 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u102 Z292 102),Z3823,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4881,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2153,(R (R (R Z5570 u26 26) u90 90) u106 106),Z2153,Z2153⟩,⟨(R u63 Z3037 63),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4110 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,(R Z5006 u76 76),Z1414,Z1414⟩,⟨Z2378,(R Z5838 u106 106),Z2378,Z2378⟩,⟨Z3225,Z7131,Z3225,Z3225⟩⟩,⟨⟨Z723,(R (R Z4400 u26 26) u90 90),Z723,Z723⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5179,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6118,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3372,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3642,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z984,Z4718,Z984,Z984⟩,⟨Z2003,(R Z5402 u106 106),Z2003,Z2003⟩,⟨(R u127 Z2852 127),Z6536,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3873,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),Z4902,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2240 u108 108),(R (R Z5586 u26 26) u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u116 Z3099 116),(R Z6906 u82 82),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z618,Z4168,Z618,Z618⟩,⟨Z1465,(R Z5044 u76 76),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5858,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4428,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5206,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u100 Z2687 100) 116),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3420,(R (R Z7504 u24 24) u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3510,(R (R Z7530 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),Z4512,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1789 u36 36),Z5262,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3706,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1057,(R Z4761 u106 106),Z1057,Z1057⟩,⟨Z2105,(R (R Z5510 u26 26) u90 90),Z2105,Z2105⟩,⟨(R u113 Z2943 113),(R Z6652 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4022 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1355,(R Z4941 u76 76),Z1355,Z1355⟩,⟨Z2318,(R Z5732 u106 106),Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z7018 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4252,Z689,Z689⟩,⟨Z1509,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1509,Z1509⟩,⟨(R u113 Z2529 113),(R Z6002 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R Z7289 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,(R (R Z7562 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R Z886 u26 26),Z4642,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1896 u38 38),Z5306,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2783,(R (R Z6366 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z276,Z3763,Z276,Z276⟩,⟨Z1085,(R (R Z4820 u26 26) u90 90),Z1085,Z1085⟩,⟨Z2141,(R (R Z5541 u26 26) u90 90),Z2141,Z2141⟩,⟨(R Z2991 u26 26),(R Z6762 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4076 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1392,(R (R (R Z4975 u26 26) u76 76) u90 90),Z1392,Z1392⟩,⟨Z2354,(R Z5821 u106 106),Z2354,Z2354⟩,⟨Z3212,(R (R Z7091 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z711,Z4364,Z711,Z711⟩,⟨(R Z1547 u90 90),(R Z5165 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2549 49),Z6080,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,Z7345,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,Z7765,(R u65 Z117 65)⟩,⟨Z951,Z4688,Z951,Z951⟩,⟨(R u102 Z1969 102),(R Z5345 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2814 63),(R (R Z6398 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3830,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4885 u106 106),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2189,(R (R Z5574 u26 26) u90 90),Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4118 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1427,(R (R Z5029 u76 76) u106 106),Z1427,Z1427⟩,⟨(R u102 Z2388 102),(R Z5843 u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3229,(R Z7157 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4407 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),Z5188,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),Z6132,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,(R (R Z7410 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3649,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u116 Z1005 116),Z4732,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R Z2024 u104 104),Z5412,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2880 u52 52),Z6555,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z366,Z3880,Z366,Z366⟩,⟨Z1235,(R Z4910 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2246 44),Z5643,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3110,Z6935,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z631 15),Z4176,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1479,(R Z5051 u76 76),Z1479,Z1479⟩,⟨(R (R Z2501 u104 104) u108 108),Z5870,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3255 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4446,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5222 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2691 116),(R Z6184 u82 82),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3455,(R (R Z7510 u24 24) u88 88),Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33199 ok33199)
