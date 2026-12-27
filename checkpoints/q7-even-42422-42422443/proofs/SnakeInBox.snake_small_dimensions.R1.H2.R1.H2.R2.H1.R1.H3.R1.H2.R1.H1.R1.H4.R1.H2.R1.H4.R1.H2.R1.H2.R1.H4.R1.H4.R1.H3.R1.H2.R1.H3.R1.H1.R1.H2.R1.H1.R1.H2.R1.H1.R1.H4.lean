import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s24780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265060158517142978576) (lf 57349) (lf 57349)) (node (lf 129204361715851) (lf 119861129461846) (lf 129204361715851) (lf 129204361715851)) (node (lf 6510206993) (lf 891813885987192844) (lf 6510206993) (lf 6510206993)) (node (lf 2039929) (lf 9003002018643323879512) (lf 2039929) (lf 2039929))) (node (node (lf 13624500363) (lf 9298167905236374257692) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573461) (lf 9298167939321234718810) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526963769429) (lf 6936804515414115024916) (lf 66526963769429) (lf 66526963769429)) (lf 3326217)) (node (node (lf 12282159251) (lf 918834384642424876) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860077) (lf 990900776048754758) (lf 68723570860077) (lf 68723570860077)) (node (lf 12986944728738600517664) (lf 9002812842170206535722) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293511)) (node (node (lf 270363) (lf 12214501430) (lf 270363) (lf 270363)) (node (lf 12027736550504384708614) (lf 7231952413996934955016) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 972878681830260792) (lf 1925227) (lf 1925227)) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 9150666003643397701648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 9150512914241415659596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222074355730) (lf 1098981670956531724) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16712016057)) (node (node (lf 11745239183) (lf 864790088797028392) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 108858027065356) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 7748515297854340235284) (lf 121510733373595) (lf 121510733373595)) (lf 3326229)) (node (node (lf 14564139157) (lf 13825065004) (lf 14564139157) (lf 14564139157)) (node (lf 139100906021045) (lf 1098997064119607384) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876131) (lf 9003056036550084984874) (lf 1876131) (lf 1876131)) (lf 3408215)) (node (node (lf 4362346525) (lf 12482936890) (lf 4362346525) (lf 4362346525)) (node (lf 120410282221707) (lf 882780301003620360) (lf 120410282221707) (lf 120410282221707)) (node (lf 110016824881924623630630988) (lf 909830486070214716) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 1008895936393117712))) (node (node (node (lf 2617319431) (lf 6862999529118679597084) (lf 2617319431) (lf 2617319431)) (node (lf 32439284441139) (lf 1008919572671791182) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 990907372917112844) (lf 46734814781461) (lf 46734814781461)) (lf 16980549821)) (node (node (lf 5570453523) (lf 13825065000) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119913) (lf 990873288258060308) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605853) (lf 8560262109091584475156) (lf 68725718605853) (lf 68725718605853)) (lf 3309867)) (node (node (lf 6107389979) (lf 123151745450028) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 990866690986311688) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564549) (lf 9003001997752602951730) (lf 7852564549) (lf 7852564549)) (lf 3408225)) (node (node (lf 3557138473) (lf 9150503900445091135552) (lf 3557138473) (lf 3557138473)) (node (lf 59928551710733) (lf 801722100888010764) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 8117477227315245695044) (lf 7852679219) (lf 7852679219)) (lf 1008918477656555596))) (node (node (node (lf 1188959098322862084) (lf 138548935098396) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3825639475) (lf 1135024762163740756) (lf 3825639475) (lf 3825639475)) (node (lf 103366625961301253300994070) (lf 747678909252026388) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1974497)) (node (node (lf 10182981059645083369476) (lf 1008923970718318632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916399583387) (lf 1044936275599810616) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890977949) (lf 9002839861568947552294) (lf 123709890977949) (lf 123709890977949)) (lf 3375425)) (node (node (lf 51131384569869) (lf 112162266251316) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 6936723444023752441864) (lf 1613893) (lf 1613893)) (node (lf 127558852591782) (lf 9002893914660080746552) (lf 127558852591782) (lf 127558852591782)) (lf 3342697)) (node (node (lf 3825541159) (lf 131955086458956) (lf 3825541159) (lf 3825541159)) (node (lf 14765629636) (lf 91266713174028) (lf 14765629636) (lf 14765629636)) (node (lf 112434676557187077582258228) (lf 990900776921169990) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 1008885487811002384)))) (node (node (node (node (lf 90119) (lf 9150512881256066826256) (lf 90119) (lf 90119)) (node (lf 1053944578863022218) (lf 123159932829786) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583932433) (lf 990893079265738764) (lf 7583932433) (lf 7583932433)) (node (lf 66528305946681) (lf 9003056064037875679324) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 42333143965709) (lf 105557411594280) (lf 42333143965709) (lf 42333143965709)) (node (lf 846777897163571348) (lf 882780300131205128) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1549304248956297302) (lf 7748461254658811691028) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3244301)) (node (node (lf 14429905047) (lf 864793387331960876) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311925) (lf 972888576562495562) (lf 68723839311925) (lf 68723839311925)) (node (lf 843877) (lf 7969822195638356869162) (lf 843877) (lf 843877)) (lf 3178833)) (node (node (lf 221199) (lf 7896125297933001785398) (lf 221199) (lf 221199)) (node (lf 1035941177349128326) (lf 7969822176946659196936) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960523) (lf 9003002001051137835064) (lf 7449960523) (lf 7449960523)) (lf 3539321))) (node (node (node (lf 73733) (lf 810733698323644444) (lf 73733) (lf 73733)) (node (lf 96218677297294) (lf 1008918473160163404) (lf 96218677297294) (lf 96218677297294)) (node (lf 981902380672499858) (lf 1044942872669356044) (lf 981902380672499858) (lf 981902380672499858)) (lf 8389615707)) (node (node (lf 11745222791) (lf 864791188308672552) (lf 11745222791) (lf 11745222791)) (node (lf 101167352135830) (lf 120952655151116) (lf 101167352135830) (lf 101167352135830)) (node (lf 120960977551514) (lf 882786898073387028) (lf 120960977551514) (lf 120960977551514)) (lf 3490077)) (node (node (lf 14564139145) (lf 15033172012) (lf 14564139145) (lf 14564139145)) (node (lf 139101174472861) (lf 127550597431391) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 8560118010396182773810) (lf 1990891) (lf 1990891)) (lf 3277145)) (node (node (lf 6510092321) (lf 138550948364346) (lf 6510092321) (lf 6510092321)) (node (lf 8043708269824413548682) (lf 9002920909869565952008) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016824868412175078228012) (lf 9002956967253887303740) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 1335340))) (node (node (node (lf 9597689991) (lf 8264979100320919928860) (lf 9597689991) (lf 9597689991)) (node (lf 11289920813158069854226) (lf 8043744299713359953998) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 51133264076821) (lf 990910671452045324) (lf 51133264076821) (lf 51133264076821)) (lf 1007735)) (node (node (lf 12013707411) (lf 15033172008) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 1098959680724262932) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057741) (lf 1044916484659019796) (lf 68725987057741) (lf 68725987057741)) (lf 3162419)) (node (node (lf 14698127515) (lf 1135026961187029036) (lf 14698127515) (lf 14698127515)) (node (lf 1441187619047669792) (lf 6124985639985762959368) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15638241477) (lf 7453331383668640809016) (lf 15638241477) (lf 15638241477)) (lf 3539297)) (node (node (lf 1315106070263595012) (lf 9298086860234290741312) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 7315628109) (lf 909808493555515404) (lf 7315628109) (lf 7315628109)) (node (lf 16443662515) (lf 8560235113882099269700) (lf 16443662515) (lf 16443662515)) (lf 1080987066810892384))) (node (node (node (lf 9731907719) (lf 8265060165114212745244) (lf 9731907719) (lf 9731907719)) (node (lf 64324987412501) (lf 1117015860944044116) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748119) (lf 6936741465019331723284) (lf 119311441748119) (lf 119311441748119)) (lf 3187075)) (node (node (lf 12147925139) (lf 1135043453861691432) (lf 12147925139) (lf 12147925139)) (node (lf 103366643826842) (lf 1044938474623066172) (lf 103366643826842) (lf 103366643826842)) (node (lf 139103322218701) (lf 846767996659007526) (lf 139103322218701) (lf 139103322218701)) (lf 3522881)) (node (node (lf 103914386186389) (lf 119858847760436) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940565910645915652) (lf 8560036922513145774088) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044900) (lf 9002902921859335503928) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309933)) (node (node (lf 57727112241161) (lf 117661569302606) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214671) (lf 891806189405683724) (lf 5302214671) (lf 5302214671)) (node (lf 136905641320629) (lf 8560280153176907939914) (lf 136905641320629) (lf 136905641320629)) (lf 102264245534736)))) (node (node (node (node (lf 1106053) (lf 1080943082922999824) (lf 1106053) (lf 1106053)) (node (lf 7315234859) (lf 131956428636256) (lf 7315234859) (lf 7315234859)) (node (lf 1513271052682756112) (lf 882808885621522444) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 13872496543862660726840)) (node (node (lf 81000834017446539126980612) (lf 5637505064) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098981675520925844) (lf 972852292678778888) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16711950553) (lf 828743702544842772) (lf 16711950553) (lf 16711950553)) (lf 3408145)) (node (node (lf 12416376969) (lf 1135009369000722476) (lf 12416376969) (lf 12416376969)) (node (lf 33538661785629) (lf 972892974609006674) (lf 33538661785629) (lf 33538661785629)) (node (lf 942183) (lf 8560136020396645777450) (lf 942183) (lf 942183)) (lf 3293521)) (node (node (lf 1319067) (lf 1135007169977679926) (lf 1319067) (lf 1319067)) (node (lf 50032947060747) (lf 9002839845076273135624) (lf 50032947060747) (lf 50032947060747)) (node (lf 15772237994) (lf 7748515319844572790844) (lf 15772237994) (lf 15772237994)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 810733698323677212) (lf 4630618117) (lf 4630618117)) (node (lf 16174817425) (lf 9150548943038434689100) (lf 16174817425) (lf 16174817425)) (node (lf 51133264076883) (lf 1044943972181000204) (lf 51133264076883) (lf 51133264076883)) (lf 68727329366109)) (node (node (lf 1140957193) (lf 1116992771199516712) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558581) (lf 747678908379611156) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555817037) (lf 909808495837659156) (lf 53332555817037) (lf 53332555817037)) (lf 3227941)) (node (node (lf 972878684649324680) (lf 112155823800364) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1135012671898730652) (lf 747672307484426248) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 8560136024794692288562) (lf 1876069) (lf 1876069)) (lf 3539291)) (node (node (lf 15100813469) (lf 113262583201856) (lf 15100813469) (lf 15100813469)) (node (lf 1679437) (lf 9002956938666584981512) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 9002983988851651575868) (lf 7449731119) (lf 7449731119)) (lf 12080930868))) (node (node (node (lf 11208351879) (lf 9298023790048298139676) (lf 11208351879) (lf 11208351879)) (node (lf 133602945179827) (lf 8265123242996786741326) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045637) (lf 120953527566348) (lf 64327672045637) (lf 64327672045637)) (lf 14093861976347205419070)) (node (node (lf 12013756563) (lf 927853678659469352) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 882798991828877354) (lf 16711688377) (lf 16711688377)) (node (lf 51132995575837) (lf 9002812839971183280166) (lf 51132995575837) (lf 51132995575837)) (lf 3424567)) (node (node (lf 14698111115) (lf 98967723868206) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 6936642379230459625480) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 846777892263657528) (lf 7449944167) (lf 7449944167)) (lf 3342691)) (node (node (lf 10847144912192706764806) (lf 8265123235300205346880) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 51132458639373) (lf 81371108376588) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528306159669) (lf 9002983993249698086980) (lf 66528306159669) (lf 66528306159669)) (lf 79167790317584))) (node (node (node (lf 2885787659) (lf 9150512887853136592924) (lf 2885787659) (lf 2885787659)) (node (lf 4094074901) (lf 9150566962934502342742) (lf 4094074901) (lf 4094074901)) (node (lf 972895731106496662) (lf 6789203541226405904404) (lf 972895731106496662) (lf 972895731106496662)) (lf 3285391)) (node (node (lf 810733704834072708) (lf 837768490630152236) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738222026805) (lf 909834883244310596) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520860) (lf 8560235097389424853030) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3227973)) (node (node (lf 121506840682645) (lf 138550545711156) (lf 121506840682645) (lf 121506840682645)) (node (lf 112163408068740) (lf 6936741458422261956616) (lf 112163408068740) (lf 112163408068740)) (node (lf 13282196226605860044840) (lf 909828287046959160) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3482023)) (node (node (lf 57728185999369) (lf 136353267253326) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893189830) (lf 1044928579017981964) (lf 13893189830) (lf 13893189830)) (node (lf 9298276040563618513076) (lf 972892975481421906) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 113259361976336)))) (node (node (node (node (lf 1204359) (lf 9150548910053085855760) (lf 1204359) (lf 1204359)) (node (lf 7315234829) (lf 138554572243056) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020456222141603906) (lf 972880879511109644) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16712114361)) (node (node (lf 3154255887) (lf 138546786959400) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 1098953083654496264) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 7969840197942238478356) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195157)) (node (node (lf 12416458901) (lf 1008911876090232876) (lf 12416458901) (lf 12416458901)) (node (lf 106115557187765) (lf 1098993765584724050) (lf 106115557187765) (lf 106115557187765)) (node (lf 1892581) (lf 8560235099588448108586) (lf 1892581) (lf 1892581)) (lf 3277139)) (node (node (lf 1269903) (lf 8265006138411358617658) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 8117414143935113560072) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930637) (lf 9002893916859104002108) (lf 68727060930637) (lf 68727060930637)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 85767544471580) (lf 10000343173) (lf 10000343173)) (node (lf 131954281660560) (lf 9150593979034708475980) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995625029) (lf 990902974870536204) (lf 51132995625029) (lf 51132995625029)) (lf 14020088513050675347516)) (node (node (lf 87970662170760) (lf 1008911876090232872) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524816023607) (lf 882786897200971796) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 8560235087493820203028) (lf 68725718605909) (lf 68725718605909)) (lf 3162407)) (node (node (lf 3959660571) (lf 1080977167783411756) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 882780298318807048) (lf 516155) (lf 516155)) (node (lf 860261) (lf 9002920932959310135346) (lf 860261) (lf 860261)) (lf 3293533)) (node (node (lf 15100813457) (lf 131954281152576) (lf 15100813457) (lf 15100813457)) (node (lf 51132458688581) (lf 9003056017858387312648) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657386792662171752) (lf 1044938474891575356) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 13691805772))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 9298239990318203011150) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974708232082422267924) (lf 134148204101644) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2072769)) (node (node (lf 1220629) (lf 1135020364117164072) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1044932977064927282) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105180088500219139439820828) (lf 7969822193439333613606) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3391803)) (node (node (lf 18143888187405) (lf 7084369478396991160372) (lf 18143888187405) (lf 18143888187405)) (node (lf 1614019) (lf 8559955857719852957704) (lf 1614019) (lf 1614019)) (node (lf 108203214782563847118569510) (lf 7969876246530466807864) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3178857)) (node (node (lf 1035927981531652258) (lf 13690896460) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960038027460) (lf 846767993437601804) (lf 120960038027460) (lf 120960038027460)) (node (lf 66528305913909) (lf 9003056050843736145988) (lf 66528305913909) (lf 66528305913909)) (lf 1008885487810969616))) (node (node (node (lf 11476787339) (lf 8265105201110486532124) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447603) (lf 9298167937122211463254) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777753) (lf 7969795161945964691476) (lf 1777753) (lf 1777753)) (lf 3457287)) (node (node (lf 1237139) (lf 1008905279020367916) (lf 1237139) (lf 1237139)) (node (lf 33539064504365) (lf 1044942872669577284) (lf 33539064504365) (lf 33539064504365)) (node (lf 778331) (lf 9003001991155533185062) (lf 778331) (lf 778331)) (lf 3162439)) (node (node (lf 990879889489084564) (lf 7527136373262611120182) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 6789203534629336137736) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 8560235107285029503032) (lf 131957033582820) (lf 131957033582820)) (lf 3178869)) (node (node (lf 10994736881380318609451) (lf 15033172052) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 6510207053) (lf 846774590507466764) (lf 6510207053) (lf 6510207053)) (node (lf 1135043461982748852) (lf 9003056058540317540434) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 131951059927056))))) (node (node (node (node (node (lf 90117) (lf 9150503874056812068880) (lf 90117) (lf 90117)) (node (lf 837765199679471754) (lf 123159664394326) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7583948817) (lf 909828284765110284) (lf 7583948817) (lf 7583948817)) (node (lf 66528440393833) (lf 1044953868054364248) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 909820593553129611) (lf 98959536521256) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 103916265447573) (lf 9298240000213807661152) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900407449987498068) (lf 7231952420594004721684) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3440907)) (node (node (lf 14429642899) (lf 1008906378532012076) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 1044943972181205062) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305049) (lf 6936804527508742930474) (lf 15101305049) (lf 15101305049)) (lf 3342663)) (node (node (lf 270359) (lf 123157516910646) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 7305739390291907379208) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 9002983986652628320312) (lf 8255283307) (lf 8255283307)) (lf 3424633))) (node (node (node (lf 1089541) (lf 9298239956233342550032) (lf 1089541) (lf 1089541)) (node (lf 11745452199) (lf 9298086866831360507980) (lf 11745452199) (lf 11745452199)) (node (lf 133605361377491) (lf 891820483057057804) (lf 133605361377491) (lf 133605361377491)) (lf 16711884985)) (node (node (lf 13892722831) (lf 12080021544) (lf 13892722831) (lf 13892722831)) (node (lf 100617327796375) (lf 111057050353676) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 7969876226739257507860) (lf 120410684874907) (lf 120410684874907)) (lf 3391773)) (node (node (lf 12416458889) (lf 688172) (lf 12416458889) (lf 12416458889)) (node (lf 139100906021021) (lf 1044956066809110620) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 1098971775352274986) (lf 1925351) (lf 1925351)) (lf 3424599)) (node (node (lf 6509830173) (lf 123157785346106) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 891787500258377736) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630956) (lf 7969939299124273365052) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 1080953530431176720))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (node (lf 32439150206995) (lf 1080977167783460942) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327135158293) (lf 1044950569250865164) (lf 64327135158293) (lf 64327135158293)) (lf 16980353213)) (node (node (lf 82814444134824463330082835) (lf 688168) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023593) (lf 1044916484390510612) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555767885) (lf 972858890620960788) (lf 53332555767885) (lf 53332555767885)) (lf 3326251)) (node (node (lf 10537361555) (lf 136347495596076) (lf 10537361555) (lf 10537361555)) (node (lf 1441187619047702584) (lf 1044909887320064008) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 958565) (lf 9003056040948131495986) (lf 958565) (lf 958565)) (lf 3440993)) (node (node (lf 1315106070263595048) (lf 927847081992372288) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 6241755205) (lf 828743699054886924) (lf 6241755205) (lf 6241755205)) (node (lf 7718199347) (lf 909834884116725828) (lf 7718199347) (lf 7718199347)) (lf 1008919577168183374))) (node (node (node (lf 9740061023700435124228) (lf 918820091528314908) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4094074931) (lf 1008926169741606996) (lf 4094074931) (lf 4094074931)) (node (lf 103367511432038939215151126) (lf 9002758786880050085908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1974465)) (node (node (lf 83418980840616371454885892) (lf 1008926169741606952) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816351084699) (lf 101162318291000) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766861) (lf 7969840207837843128358) (lf 139103053766861) (lf 139103053766861)) (lf 3408193)) (node (node (lf 85835946946058649289785356) (lf 113261777895476) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953940565911115702338) (lf 7748380183268449107976) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1908841) (lf 7453376419664914595896) (lf 1908841) (lf 1908841)) (lf 3178861)) (node (node (lf 2751782921) (lf 136353133035596) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 828755793682972684) (lf 1695823) (lf 1695823)) (node (lf 112434528969722038816768052) (lf 1044943972449714246) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 1080943082922672144)))) (node (node (node (node (lf 155655) (lf 9298086833846011674640) (lf 155655) (lf 155655)) (node (lf 8633913991695749628042) (lf 131956025983066) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7584096273) (lf 1044936275599491084) (lf 7584096273) (lf 7584096273)) (node (lf 66527500640313) (lf 1099005860212736104) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 42334217707533) (lf 360488) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098981675520925874) (lf 891787499385962504) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 136904298930391) (lf 7969822183543728963604) (lf 136904298930391) (lf 136904298930391)) (lf 3260685)) (node (node (lf 10134659209) (lf 12482723884) (lf 10134659209) (lf 10134659209)) (node (lf 35738221912093) (lf 1044946171204460618) (lf 35738221912093) (lf 35738221912093)) (node (lf 876645) (lf 8560118005998136262698) (lf 876645) (lf 876645)) (lf 3211601)) (node (node (lf 778267) (lf 9150503894947532996662) (lf 778267) (lf 778267)) (node (lf 1035945575395639430) (lf 8117396129536604045320) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255266891) (lf 1044936275868319800) (lf 8255266891) (lf 8255266891)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 837755296490520604) (lf 4630585349) (lf 4630585349)) (node (lf 12953444497) (lf 1135019264605585484) (lf 12953444497) (lf 12953444497)) (node (lf 1089988771729391762) (lf 107759387836428) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8389615675)) (node (node (lf 13892706439) (lf 12214255656) (lf 13892706439) (lf 13892706439)) (node (lf 101167352037526) (lf 127550328922124) (lf 101167352037526) (lf 101167352037526)) (node (lf 120410617757850) (lf 9002893894868871446548) (lf 120410617757850) (lf 120410617757850)) (lf 3522845)) (node (node (lf 828750302433935496) (lf 16107044908) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 139100905971869) (lf 1099005860212703327) (lf 139100905971869) (lf 139100905971869)) (node (lf 1925283) (lf 9002839868166017318962) (lf 1925283) (lf 1925283)) (lf 3359067)) (node (node (lf 1319069) (lf 8043744288718243676218) (lf 1319069) (lf 1319069)) (node (lf 8634004080183119200394) (lf 8117513223126915891208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623227781164) (lf 8117540273311982485564) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 1597484))) (node (node (node (lf 10134560903) (lf 9297996768450533867548) (lf 10134560903) (lf 10134560903)) (node (lf 11289920815357093109778) (lf 8265105228598277226574) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 64327403610181) (lf 1044953867785797644) (lf 64327403610181) (lf 64327403610181)) (lf 1007711)) (node (node (lf 14161191059) (lf 16107044904) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 882796792805621798) (lf 16711622839) (lf 16711622839)) (node (lf 53332555702301) (lf 9003056024455457079316) (lf 53332555702301) (lf 53332555702301)) (lf 3375413)) (node (node (lf 12550627475) (lf 1080987063388209196) (lf 12550627475) (lf 12550627475)) (node (lf 12953559225) (lf 6272559592575707807752) (lf 12953559225) (lf 12953559225)) (node (lf 16443547845) (lf 7969840217733447778360) (lf 16443547845) (lf 16443547845)) (lf 3162467)) (node (node (lf 1368103) (lf 8043744292016778559552) (lf 1368103) (lf 1368103)) (node (lf 6241755149) (lf 945837291111350284) (lf 6241755149) (lf 6241755149)) (node (lf 16309182643) (lf 945863681135755332) (lf 16309182643) (lf 16309182643)) (lf 7084252365015470014480))) (node (node (node (lf 9731907717) (lf 9298077833243826683932) (lf 9731907717) (lf 9731907717)) (node (lf 4094107701) (lf 1135030259721961556) (lf 4094107701) (lf 4094107701)) (node (lf 119311441649815) (lf 8560054943508725055508) (lf 119311441649815) (lf 119311441649815)) (lf 3195139)) (node (node (lf 10537312389) (lf 11677319212) (lf 10537312389) (lf 10537312389)) (node (lf 103366643761306) (lf 103361341546556) (lf 103366643761306) (lf 103366643761306)) (node (lf 123709890863261) (lf 9002857875967457067046) (lf 123709890863261) (lf 123709890863261)) (lf 3547567)) (node (node (lf 121506572230805) (lf 123157382692916) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115943859833552900) (lf 747672312182259720) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751488355205487820840) (lf 7748542339243313807416) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342701)) (node (node (lf 3825541129) (lf 119860592590926) (lf 3825541129) (lf 3825541129)) (node (lf 7449731143) (lf 945849385739436044) (lf 7449731143) (lf 7449731143)) (node (lf 139104933028021) (lf 1044946171472969802) (lf 139104933028021) (lf 139104933028021)) (lf 105562780467216)))) (node (node (node (node (lf 1138821) (lf 1116971880478834704) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 136354475212896) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513271053890715664) (lf 891816085010481164) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 13872496542763149099064)) (node (node (lf 81000834017453136398098442) (lf 123151745122344) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1499191) (lf 990866691188293640) (lf 1499191) (lf 1499191)) (node (lf 136354476007638) (lf 9002839851673342902292) (lf 136354476007638) (lf 136354476007638)) (lf 3490065)) (node (node (lf 14563860617) (lf 12885426220) (lf 14563860617) (lf 14563860617)) (node (lf 68723570810925) (lf 990907373118521426) (lf 68723570810925) (lf 68723570810925)) (node (lf 942187) (lf 846770195682263082) (lf 942187) (lf 942187)) (lf 3342673)) (node (node (lf 1319063) (lf 8043744286519220420662) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385855918146) (lf 7231970428395444469768) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930667) (lf 7969876248729490063420) (lf 68727060930667) (lf 68727060930667)) (lf 3416479))) (node (node (node (lf 172037) (lf 837755296490553372) (lf 172037) (lf 172037)) (node (lf 12886327440) (lf 9298122895628379537484) (lf 12886327440) (lf 12886327440)) (node (lf 48933972369477) (lf 108858899480588) (lf 48933972369477) (lf 48933972369477)) (lf 68727329366077)) (node (node (lf 10035172900632860393480) (lf 12482723880) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772813353) (lf 801722103908155412) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057755) (lf 9002920916466635718676) (lf 68725987057755) (lf 68725987057755)) (lf 3260709)) (node (node (lf 972878685320429704) (lf 1117004865827602476) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1135011022429913244) (lf 765686706262343688) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315726437) (lf 9002857882564526833714) (lf 7315726437) (lf 7315726437)) (lf 3178845)) (node (node (lf 1319057) (lf 12885590080) (lf 1319057) (lf 1319057)) (node (lf 5167996997) (lf 8560262102494514708488) (lf 5167996997) (lf 5167996997)) (node (lf 1974385) (lf 8560280145480326545468) (lf 1974385) (lf 1974385)) (lf 12215148598))) (node (node (node (lf 13355835527) (lf 112160655638556) (lf 13355835527) (lf 13355835527)) (node (lf 102816619585683) (lf 9150593980134220103758) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 1098999263142838284) (lf 51132995510293) (lf 51132995510293)) (lf 2072825)) (node (node (lf 14161240211) (lf 1008918473160097832) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780468) (lf 1044928579018416170) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725718556701) (lf 6936804525309719674918) (lf 68725718556701) (lf 68725718556701)) (lf 3473719)) (node (node (lf 14698373275) (lf 112161863598126) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 7453151213295266594824) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 9002857885863061717048) (lf 7047274567) (lf 7047274567)) (lf 3424615)) (node (node (lf 100617059360903) (lf 9150593972437638709312) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 1098959680723648524) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329415221) (lf 990899677409542212) (lf 68727329415221) (lf 68727329415221)) (lf 9664004112))) (node (node (node (lf 5033271307) (lf 981870486714220572) (lf 5033271307) (lf 5033271307)) (node (lf 7852236853) (lf 9298140915524447191126) (lf 7852236853) (lf 7852236853)) (node (lf 118761685926038) (lf 6936777493816350752788) (lf 118761685926038) (lf 118761685926038)) (lf 3293443)) (node (node (lf 1237015) (lf 864790088797028396) (lf 1237015) (lf 1237015)) (node (lf 35738222026797) (lf 945863680263340100) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135028616763637916) (lf 8560262118987189125158) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3260741)) (node (node (lf 121508719763613) (lf 1135006070466052148) (lf 121508719763613) (lf 121508719763613)) (node (lf 1026932878448541828) (lf 7748398197666958622728) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196226605860028456) (lf 9002920936257845018680) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3506545)) (node (node (lf 10920940896786378440712) (lf 138552290541646) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 113813011087502) (lf 93465736462348) (lf 113813011087502) (lf 113813011087502)) (node (lf 1135043461982863540) (lf 9002984000946279481426) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 9664364560)))) (node (node (node (node (lf 1335431) (lf 9298122862643030704144) (lf 1335431) (lf 1335431)) (node (lf 59927477723149) (lf 138555109113976) (lf 59927477723149) (lf 59927477723149)) (node (lf 102157552558725185994768402) (lf 990895278289027084) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 136905641238745)) (node (node (lf 5301985295) (lf 11677319208) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 81370235961356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 8560136008302017871892) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227925)) (node (node (lf 14563942549) (lf 1116998268757737516) (lf 14563942549) (lf 14563942549)) (node (lf 106115557187741) (lf 990910671653404760) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925349) (lf 972870985248866346) (lf 1925349) (lf 1925349)) (lf 3293523)) (node (node (lf 1237135) (lf 9298023806540972556346) (lf 1237135) (lf 1237135)) (node (lf 120410416455883) (lf 8560136001704948105224) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930605) (lf 8560181066288524214332) (lf 68727060930605) (lf 68727060930605)) (lf 3539327))) (node (node (node (lf 13221568645) (lf 981870486713892892) (lf 13221568645) (lf 13221568645)) (node (lf 131954281660560) (lf 9298167931624653324364) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045651) (lf 1044946171204288524) (lf 64327672045651) (lf 64327672045651)) (lf 14020088513050675216444)) (node (node (lf 1204243) (lf 1116998268757737512) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 891794096455729172) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294557) (lf 945837292856688660) (lf 51133398294557) (lf 51133398294557)) (lf 3211559)) (node (node (lf 6107144219) (lf 1135020364117164076) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 891787497707765768) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 9002956961756329164850) (lf 7852630117) (lf 7852630117)) (lf 3342685)) (node (node (lf 1368227) (lf 136352327729216) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 1098953083654602760) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974505) (lf 9003056046445689634876) (lf 1974505) (lf 1974505)) (lf 13825761358))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (node (lf 8929061900174174208146) (lf 9298276019115222040654) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761367) (lf 6789149498030877360148) (lf 1761367) (lf 1761367)) (lf 2040049)) (node (node (lf 46732801187861) (lf 136347495596072) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550600218) (lf 97863783407666) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105181121531399715726917660) (lf 8117396146029278461990) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 3440955)) (node (node (lf 33537050976269) (lf 100067638165556) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 666607518889443336) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 8117450199120411656248) (lf 15638257863) (lf 15638257863)) (lf 3211625)) (node (node (lf 1035923583015338118) (lf 117661435084876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758972100) (lf 891803990382395404) (lf 13758972100) (lf 13758972100)) (node (lf 68727329169461) (lf 1098986069003436100) (lf 68727329169461) (lf 68727329169461)) (lf 1116971880478474256))) (node (node (node (lf 13624270987) (lf 8855401011470265925660) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 9298239994716249522262) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348821) (lf 8560090972305744085012) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 1237127) (lf 1135006070465789996) (lf 1237127) (lf 1237127)) (node (lf 33539064504349) (lf 107759388057668) (lf 33539064504349) (lf 33539064504349)) (node (lf 778327) (lf 1044926380263669798) (lf 778327) (lf 778327)) (lf 3211591)) (node (node (lf 990895282853224602) (lf 8265006136212335362102) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12027736550504854511682) (lf 6936777487219280986120) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136355080093924) (lf 9002956965054864048184) (lf 136355080093924) (lf 136355080093924)) (lf 3277173)) (node (node (lf 10994736874783114616842) (lf 16107044948) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7583948877) (lf 1098976173398310924) (lf 7583948877) (lf 7583948877)) (node (lf 8121147479) (lf 1098993765584830546) (lf 8121147479) (lf 8121147479)) (lf 136349106503696))))) (node (node (node (node (node (lf 155653) (lf 9298077826646756917264) (lf 155653) (lf 155653)) (node (lf 1053944579064422562) (lf 136353804124246) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7584096333) (lf 945857082320945164) (lf 7584096333) (lf 7584096333)) (node (lf 66528306077785) (lf 9003056061838852423768) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 24740152582155) (lf 100059182366760) (lf 24740152582155) (lf 24740152582155)) (node (lf 134702859493557) (lf 74773166129160) (lf 134702859493557) (lf 134702859493557)) (node (lf 1549291054346977364) (lf 7305739396888977145876) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3178765)) (node (node (lf 12282159239) (lf 1116992771199516716) (lf 12282159239) (lf 12282159239)) (node (lf 35738221977645) (lf 108858899685446) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101304993) (lf 7231952432688632627242) (lf 15101304993) (lf 15101304993)) (lf 3162443)) (node (node (lf 778273) (lf 131953610063926) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 7453313342881852227592) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 8560280143281303289912) (lf 7315742795) (lf 7315742795)) (lf 3449251))) (node (node (node (lf 872488965) (lf 85764860084252) (lf 872488965) (lf 872488965)) (node (lf 11745452175) (lf 963882476215369804) (lf 11745452175) (lf 11745452175)) (node (lf 120410953375891) (lf 909834881834975244) (lf 120410953375891) (lf 120410953375891)) (lf 136904835801273)) (node (node (lf 11745222795) (lf 98961684070440) (lf 11745222795) (lf 11745222795)) (node (lf 828762948696850582) (lf 115455096930316) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 120960977617098) (lf 8117450179329202356244) (lf 120960977617098) (lf 120960977617098)) (lf 3440925)) (node (node (lf 14563942537) (lf 14362001452) (lf 14563942537) (lf 14563942537)) (node (lf 106115557138589) (lf 120953527591004) (lf 106115557138589) (lf 106115557138589)) (node (lf 1990887) (lf 6936804531906789441586) (lf 1990887) (lf 1990887)) (lf 3211609)) (node (node (lf 4362346513) (lf 131953878499386) (lf 4362346513) (lf 4362346513)) (node (lf 120410416439435) (lf 9002902895471056437256) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016382146554406048989228) (lf 8117513251714218213436) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 1335336))) (node (node (node (lf 4765048839) (lf 7084387479601361141788) (lf 4765048839) (lf 4765048839)) (node (lf 63225878454323) (lf 1117005965339295822) (lf 63225878454323) (lf 63225878454323)) (node (lf 51133264076869) (lf 115455969345548) (lf 51133264076869) (lf 51133264076869)) (lf 139104664395965)) (node (node (lf 10134659219) (lf 14362001448) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 81371108728852) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725987057749) (lf 9002983966861419020308) (lf 68725987057749) (lf 68725987057749)) (lf 3359023)) (node (node (lf 10537361547) (lf 138546787287084) (lf 10537361547) (lf 10537361547)) (node (lf 11806208975238779568160) (lf 74774038544392) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 827461) (lf 1098976173398786098) (lf 827461) (lf 827461)) (lf 3490145)) (node (node (lf 1315106069726691332) (lf 7896134310629814681664) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 7315497029) (lf 846758097832804364) (lf 7315497029) (lf 7315497029)) (node (lf 111830139851395719213236274) (lf 7969939303522319876164) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 1080977171206242382))) (node (node (node (lf 1188972292462395396) (lf 7896125283639350624284) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3557187605) (lf 1135026961187029076) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215052822) (lf 6567806583544469602324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1843393)) (node (node (lf 10182981059645553156100) (lf 1080987063388209192) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 846779546229620890) (lf 1098979471933562936) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733389981) (lf 8117414160427787976742) (lf 121510733389981) (lf 121510733389981)) (lf 3440961)) (node (node (lf 85837127663781805736280084) (lf 12080283700) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953868503918561476612) (lf 7969741112153366380552) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66527500754985) (lf 7969885253729721565240) (lf 66527500754985) (lf 66527500754985)) (lf 3195245)) (node (node (lf 7046766631) (lf 138552156323916) (lf 7046766631) (lf 7046766631)) (node (lf 5302214727) (lf 846770192460890124) (lf 5302214727) (lf 5302214727)) (node (lf 112434676543674628493180980) (lf 9003056051943247773766) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 98965710602256)))) (node (node (node (node (lf 155659) (lf 963849490866536464) (lf 155659) (lf 155659)) (node (lf 4094009387) (lf 136354072559706) (lf 4094009387) (lf 4094009387)) (node (lf 1513271053890732108) (lf 101162317971468) (lf 1513271053890732108) (lf 1513271053890732108)) (lf 13872496543863466164280)) (node (node (lf 42334217805837) (lf 112155286667304) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098979476296319124) (lf 909801897895477256) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272279) (lf 8117396136133673811988) (lf 15101272279) (lf 15101272279)) (lf 3293453)) (node (node (lf 12416376981) (lf 102260219002924) (lf 12416376981) (lf 12416376981)) (node (lf 68723839311917) (lf 111057922941002) (lf 68723839311917) (lf 68723839311917)) (node (lf 942181) (lf 828755797172748330) (lf 942181) (lf 942181)) (lf 3244369)) (node (node (lf 778263) (lf 7896134305132256542774) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 8560117987306438590472) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 9003056044246666379320) (lf 7181262891) (lf 7181262891)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 10469310492) (lf 1409392645) (lf 1409392645)) (node (lf 16174817455) (lf 8043744298613848326220) (lf 16174817455) (lf 16174817455)) (node (lf 1089990970752647314) (lf 1098986069003108364) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8255135803)) (node (node (lf 13892968591) (lf 918834384642424872) (lf 13892968591) (lf 13892968591)) (node (lf 100617260679318) (lf 7248535564) (lf 100617260679318) (lf 100617260679318)) (node (lf 1810525) (lf 891794097328144404) (lf 1810525) (lf 1810525)) (lf 3178789)) (node (node (lf 972865490509791368) (lf 16643981356) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 864795044787683484) (lf 134148204101727) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1990819) (lf 7969840214434912895026) (lf 1990819) (lf 1990819)) (lf 3391835)) (node (node (lf 10805813393) (lf 9298167921729048674362) (lf 10805813393) (lf 10805813393)) (node (lf 8634058123378647646346) (lf 8560235080896750436360) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211023) (lf 8560262131081817030716) (lf 7584211023) (lf 7584211023)) (lf 123151745310764))) (node (node (node (lf 11208302727) (lf 105563585773596) (lf 11208302727) (lf 11208302727)) (node (lf 102816619602099) (lf 9150548944137946316878) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972254741) (lf 118754504278028) (lf 48933972254741) (lf 48933972254741)) (lf 974943)) (node (node (lf 12013723795) (lf 16643981352) (lf 12013723795) (lf 12013723795)) (node (lf 12953526453) (lf 91266713640998) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057693) (lf 1098959680724369428) (lf 68725987057693) (lf 68725987057693)) (lf 3359031)) (node (node (lf 14698111123) (lf 1117015860944044076) (lf 14698111123) (lf 14698111123)) (node (lf 1581245) (lf 6567707497755597504520) (lf 1581245) (lf 1581245)) (node (lf 134155989721284) (lf 8117414170323392626744) (lf 134155989721284) (lf 134155989721284)) (lf 3260771)) (node (node (lf 30239724216359) (lf 8265105220901695832128) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315496973) (lf 990873288056143884) (lf 7315496973) (lf 7315496973)) (node (lf 2007157) (lf 9002956971651933814852) (lf 2007157) (lf 2007157)) (lf 85771570872336))) (node (node (node (lf 79174032212100) (lf 927827290783072284) (lf 79174032212100) (lf 79174032212100)) (node (lf 3825639445) (lf 8265123247394833252438) (lf 3825639445) (lf 3825639445)) (node (lf 118211661586583) (lf 765693307761541140) (lf 118211661586583) (lf 118211661586583)) (lf 3219847)) (node (node (lf 12147990677) (lf 918829986595848236) (lf 12147990677) (lf 12147990677)) (node (lf 102816283967642) (lf 1098981670956818492) (lf 102816283967642) (lf 102816283967642)) (node (lf 139103053652125) (lf 8560172046994641551398) (lf 139103053652125) (lf 139103053652125)) (lf 3178821)) (node (node (lf 121508719730843) (lf 131953475846196) (lf 121508719730843) (lf 121508719730843)) (node (lf 125907840311429) (lf 9002758780282980319240) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282160193960349040680) (lf 7969903268128231079992) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3285391)) (node (node (lf 7046897705) (lf 123159127523406) (lf 7046897705) (lf 7046897705)) (node (lf 5302181903) (lf 972870983906312204) (lf 5302181903) (lf 5302181903)) (node (lf 136905641205941) (lf 9003056054142271029322) (lf 136905641205941) (lf 136905641205941)) (lf 8265006115321614434320)))) (node (node (node (node (lf 1204357) (lf 8265105194513416765456) (lf 1204357) (lf 1204357)) (node (lf 4094009357) (lf 138553498501216) (lf 4094009357) (lf 4094009357)) (node (lf 1728595) (lf 909830483788398604) (lf 1728595) (lf 1728595)) (lf 16712114409)) (node (node (lf 81000834017453136196747268) (lf 131948911886376) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339772796967) (lf 1044909887320743944) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 7231970434992514236436) (lf 1794139) (lf 1794139)) (lf 3490067)) (node (node (lf 14564139159) (lf 918839882200645676) (lf 14564139159) (lf 14564139159)) (node (lf 68723570810909) (lf 1044950569250971730) (lf 68723570810909) (lf 68723570810909)) (node (lf 942147) (lf 882798992701292586) (lf 942147) (lf 942147)) (lf 3162451)) (node (node (lf 1319055) (lf 9150593966940080570422) (lf 1319055) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 7305757404690416893960) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722712109) (lf 8117450201319434911804) (lf 62129722712109) (lf 62129722712109)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 864776894657429532) (lf 4630683653) (lf 4630683653)) (node (lf 16107700398) (lf 8265123241897275113548) (lf 16107700398) (lf 16107700398)) (node (lf 64327403610195) (lf 1098987168514752524) (lf 64327403610195) (lf 64327403610195)) (lf 68727329235005)) (node (node (lf 9731956873) (lf 12885426216) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136309) (lf 828743701672427540) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 7969939277134040809492) (lf 53332555816989) (lf 53332555816989)) (lf 3309861)) (node (node (lf 972878685320413320) (lf 1135019264605519916) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1135012671898681500) (lf 828737101985054728) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7852597349) (lf 9002893911361545863218) (lf 7852597349) (lf 7852597349)) (lf 3244381)) (node (node (lf 1581217) (lf 119859653066816) (lf 1581217) (lf 1581217)) (node (lf 7315497035) (lf 8560280116893024223240) (lf 7315497035) (lf 7315497035)) (node (lf 62129856946281) (lf 990895279363031100) (lf 62129856946281) (lf 62129856946281)) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 113260167282716) (lf 11208417415) (lf 11208417415)) (node (lf 6863008549520194945170) (lf 9298167932724164952142) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672045589) (lf 127550597431308) (lf 64327672045589) (lf 64327672045589)) (lf 2072817)) (node (node (lf 14161436819) (lf 1117004865827602472) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 93465736896554) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 7231952430489609371686) (lf 68725718491165) (lf 68725718491165)) (lf 3522871)) (node (node (lf 8043618171440365453450) (lf 11677630510) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 7748299118475156291592) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 7453367412465659838520) (lf 7047274535) (lf 7047274535)) (lf 3506535)) (node (node (lf 127005875298439) (lf 9298167925027583557696) (lf 127005875298439) (lf 127005875298439)) (node (lf 59929625468941) (lf 765703198936973324) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727597867093) (lf 9003002007648207601732) (lf 68727597867093) (lf 68727597867093)) (lf 918813493921382416))) (node (node (node (lf 5033517067) (lf 1008892084881096732) (lf 5033517067) (lf 5033517067)) (node (lf 7852171285) (lf 8855446079352376918102) (lf 7852171285) (lf 7852171285)) (node (lf 118761685827734) (lf 7231925398996240449556) (lf 118761685827734) (lf 118761685827734)) (lf 3318163)) (node (node (lf 3691175955) (lf 12080021548) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026781) (lf 972885278027612228) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232406172) (lf 9002983976757023670310) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3293509)) (node (node (lf 121508719730837) (lf 7084387493895012302902) (lf 121508719730837) (lf 121508719730837)) (node (lf 125357547602052) (lf 765686710691774472) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117024664621465828) (lf 7969939296925250109496) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3539313)) (node (node (lf 1400875) (lf 14362001492) (lf 1400875) (lf 1400875)) (node (lf 13893189774) (lf 1098971775351734284) (lf 13893189774) (lf 13893189774)) (node (lf 1117027414004498612) (lf 9003002015344788996178) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 119856431841296)))) (node (node (node (node (lf 1204363) (lf 9150593946049359642640) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 927853679062138956) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 1044938474622779404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 136905641238713)) (node (node (lf 9731956875) (lf 819754091852234792) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 97862910623756) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 846758101054357524) (lf 121510733439179) (lf 121510733439179)) (lf 3277077)) (node (node (lf 12416360585) (lf 1135012667535654956) (lf 12416360585) (lf 12416360585)) (node (lf 139101174472891) (lf 1044953867785855064) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990885) (lf 990885383758381098) (lf 1990885) (lf 1990885)) (lf 3342675)) (node (node (lf 87971266216078) (lf 112162668904506) (lf 87971266216078) (lf 87971266216078)) (node (lf 129206509478091) (lf 846751503984590856) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722466349) (lf 891816087560699964) (lf 62129722466349) (lf 62129722466349)) (lf 10939924496))) (node (node (node (lf 13221666949) (lf 1008892084880769052) (lf 13221666949) (lf 13221666949)) (node (lf 16107700368) (lf 9150666036628746534988) (lf 16107700368) (lf 16107700368)) (node (lf 51132995624981) (lf 111057922768908) (lf 51132995624981) (lf 51132995624981)) (lf 14020088513050138345532)) (node (node (lf 3422724115) (lf 1135012667535654952) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542185) (lf 945837291984273428) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605901) (lf 9002956945263654748180) (lf 68725718605901) (lf 68725718605901)) (lf 3424553)) (node (node (lf 3959644179) (lf 117653516222508) (lf 3959644179) (lf 3959644179)) (node (lf 516143) (lf 909801896485683208) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 8560262125584258891826) (lf 7315693637) (lf 7315693637)) (lf 3318163)) (node (node (lf 1400995) (lf 138551351017536) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 747678904554258444) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 1098981670956924988) (lf 1990771) (lf 1990771)) (lf 15033720928))) (node (node (node (lf 22541129293831) (lf 131951865233436) (lf 22541129293831) (lf 22541129293831)) (node (lf 8929061901273685835922) (lf 981902372551442516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587207) (lf 6936723450620822208532) (lf 48934106587207) (lf 48934106587207)) (lf 2040033)) (node (node (lf 10182981046450943836164) (lf 138546787287080) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648939) (lf 882806688410271800) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977997) (lf 8560118003799113007142) (lf 123709890977997) (lf 123709890977997)) (lf 3522875)) (node (node (lf 51129237020685) (lf 102266661453876) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 9002677715489687502856) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 8560172056890246201400) (lf 15638257831) (lf 15638257831)) (lf 3228009)) (node (node (lf 1035927981061849222) (lf 119860458373196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14765629642) (lf 945847186716147724) (lf 14765629642) (lf 14765629642)) (node (lf 112434676557187077582389332) (lf 909835983628353606) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 9664036880))) (node (node (node (lf 11476885643) (lf 8265123215508996046876) (lf 11476885643) (lf 11476885643)) (node (lf 103915996995733) (lf 8855446081551400173658) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426882133) (lf 801722104780570644) (lf 66526426882133) (lf 66526426882133)) (lf 3211529)) (node (node (lf 1499287) (lf 864791188308672556) (lf 1499287) (lf 1499287)) (node (lf 68723570860085) (lf 1098986069003329604) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 9003056034351061729318) (lf 778319) (lf 778319)) (lf 3227975)) (node (node (lf 990895282651873428) (lf 9150449851752004452406) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027664488512300269574) (lf 9002812823478508863496) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136355549880550) (lf 8117540271112959230008) (lf 136355549880550) (lf 136355549880550)) (lf 3309941)) (node (node (lf 10994736881380184383498) (lf 16643981396) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 5302231057) (lf 846777889042399244) (lf 5302231057) (lf 5302231057)) (node (lf 8121147447) (lf 8560280160873489334360) (lf 8121147447) (lf 8121147447)) (lf 138548129792016))))) (node (node (node (node (node (lf 548869) (lf 927820693713305616) (lf 548869) (lf 548869)) (node (lf 1053937981793255562) (lf 138552827412566) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6510190609) (lf 972878680487821324) (lf 6510190609) (lf 6510190609)) (node (lf 66528306077753) (lf 1044956067077619804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 24740957921293) (lf 102258474057768) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460757) (lf 666607518017028104) (lf 134702859460757) (lf 134702859460757)) (node (lf 1549304248486510676) (lf 7453313349478921994260) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3195149)) (node (node (lf 14429642887) (lf 1135007169977434156) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977629) (lf 1098987168514957382) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709823844512) (lf 7453313361573549899818) (lf 123709823844512) (lf 123709823844512)) (lf 3195211)) (node (node (lf 221207) (lf 136351656640566) (lf 221207) (lf 221207)) (node (lf 963883583311200390) (lf 7748461248061741924360) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742763) (lf 990893080339775544) (lf 7315742763) (lf 7315742763)) (lf 3506553))) (node (node (node (lf 1409359877) (lf 783712100156768284) (lf 1409359877) (lf 1409359877)) (node (lf 11745419407) (lf 981896874993287244) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954113218) (lf 990899676335603724) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1121530463204868280)) (node (node (lf 13892706443) (lf 1135006070465789992) (lf 13892706443) (lf 13892706443)) (node (lf 101167352135846) (lf 118753631862796) (lf 101167352135846) (lf 101167352135846)) (node (lf 120960977617050) (lf 8560172037099036901396) (lf 120960977617050) (lf 120960977617050)) (lf 3473693)) (node (node (lf 14564139169) (lf 14630469676) (lf 14564139169) (lf 14564139169)) (node (lf 139101174472885) (lf 1098999263142862940) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892515) (lf 7969822200036403380274) (lf 1892515) (lf 1892515)) (lf 3227993)) (node (node (lf 6509830161) (lf 136351925076026) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478226456770) (lf 909801898767892488) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630434348) (lf 8560235109484052758588) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 10939433000))) (node (node (node (lf 79187223900077411688054791) (lf 102265050841116) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11289920815357227335731) (lf 1135020364117213262) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 64327672078421) (lf 1098993765584617484) (lf 64327672078421) (lf 64327672078421)) (lf 139104597278908)) (node (node (lf 10403094675) (lf 14630469672) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 81371108990996) (lf 12416639157) (lf 12416639157)) (node (lf 53332555767837) (lf 9003001981259928535060) (lf 53332555767837) (lf 53332555767837)) (lf 3440943)) (node (node (lf 12550643867) (lf 1008926169741606956) (lf 12550643867) (lf 12550643867)) (node (lf 1441187619047702560) (lf 1098953083653816328) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16443580645) (lf 7231970454783723536440) (lf 16443580645) (lf 16443580645)) (lf 3514795)) (node (node (lf 1315106070263562244) (lf 9150512907644345892928) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 5167947789) (lf 891794094777597964) (lf 5167947789) (lf 5167947789)) (node (lf 16443662547) (lf 8117513256112264724548) (lf 16443662547) (lf 16443662547)) (lf 1008926174237950042))) (node (node (node (lf 1188972292932182020) (lf 8043699236229295472668) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 7852171315) (lf 1080987063388209236) (lf 7852171315) (lf 7852171315)) (node (lf 119311441748167) (lf 6789167512429386874900) (lf 119311441748167) (lf 119311441748167)) (lf 3162371)) (node (node (lf 10537312403) (lf 1117015860944044072) (lf 10537312403) (lf 10537312403)) (node (lf 103366643826858) (lf 990895278490615868) (lf 103366643826858) (lf 103366643826858)) (node (lf 139103053766813) (lf 8560136018197622521894) (lf 139103053766813) (lf 139103053766813)) (lf 3506497)) (node (node (lf 85837127663781805736280076) (lf 117659824472116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940561512599404548) (lf 8117315064743311228936) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642281) (lf 891813888537444408) (lf 66528037642281) (lf 66528037642281)) (lf 3244397)) (node (node (lf 57728185999399) (lf 13825114190) (lf 57728185999399) (lf 57728185999399)) (node (lf 7449731147) (lf 882798990016725004) (lf 7449731147) (lf 7449731147)) (node (lf 112434676557187076642734132) (lf 1098987168515063878) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 100065222246416)))) (node (node (node (node (lf 9518817189505810874372) (lf 1008885487811330064) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 3020251149) (lf 138553095848026) (lf 3020251149) (lf 3020251149)) (node (lf 1513262256589733904) (lf 1098979471933243404) (lf 1513262256589733904) (lf 1513262256589733904)) (lf 13872496543863466033208)) (node (node (lf 81000833945388945089052676) (lf 113254932512808) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1098981675319574676) (lf 945830694914506760) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711885015) (lf 8560117993903508357140) (lf 16711885015) (lf 16711885015)) (lf 3326221)) (node (node (lf 14563860629) (lf 1008908577555300396) (lf 14563860629) (lf 14563860629)) (node (lf 68723839311901) (lf 1098989367538212938) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 8117414162626811232298) (lf 876647) (lf 876647)) (lf 3260753)) (node (node (lf 778255) (lf 1116992771199762486) (lf 778255) (lf 778255)) (node (lf 58829174317131) (lf 828737105475076104) (lf 58829174317131) (lf 58829174317131)) (node (lf 15772246187) (lf 1098979471933669432) (lf 15772246187) (lf 15772246187)) (lf 3375485))) (node (node (node (lf 106501) (lf 1116978477548240924) (lf 106501) (lf 106501)) (node (lf 16174669969) (lf 8855401037858544992332) (lf 16174669969) (lf 16174669969)) (node (lf 8929206034056095482002) (lf 909835981346619404) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2072701)) (node (node (lf 1187857) (lf 1008906378532012072) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 134148203995148) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 9002902902068126203924) (lf 53332555817045) (lf 53332555817045)) (lf 3195173)) (node (node (lf 972878685320429716) (lf 16912449580) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1135012671898730676) (lf 666607512983797768) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8929278100447367282850) (lf 8117414167024857743410) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490139)) (node (node (lf 12953329821) (lf 112163071557696) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 945830695786921992) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 972880880853516348) (lf 7584210991) (lf 7584210991)) (lf 11678277678))) (node (node (node (lf 13355786375) (lf 8265006121918684200988) (lf 13355786375) (lf 13355786375)) (node (lf 100617462112403) (lf 9298122896727891165262) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327403610133) (lf 1044956066809085964) (lf 64327403610133) (lf 64327403610133)) (lf 909407)) (node (node (lf 14161207443) (lf 16912449576) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 1098969576328912934) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556749) (lf 765703203366191142) (lf 68725718556749) (lf 68725718556749)) (lf 3408183)) (node (node (lf 12550627467) (lf 1135030259721961516) (lf 12550627467) (lf 12550627467)) (node (lf 1581241) (lf 6789068426640514777096) (lf 1581241) (lf 1581241)) (node (lf 1892455) (lf 8560136028093227171896) (lf 1892455) (lf 1892455)) (lf 3309923)) (node (node (lf 10847144907794660253702) (lf 8855401031261475225664) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 59929625468997) (lf 1044916484389896204) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867123) (lf 972885278900027460) (lf 68727597867123) (lf 68727597867123)) (lf 8264843985735028801552))) (node (node (node (lf 1138699) (lf 7896134290838605381660) (lf 1138699) (lf 1138699)) (node (lf 7852204085) (lf 8855419057754612645974) (lf 7852204085) (lf 7852204085)) (node (lf 118761685926086) (lf 9002776801278559600660) (lf 118761685926086) (lf 118761685926086)) (lf 3252619)) (node (node (lf 12147925125) (lf 819754091852234796) (lf 12147925125) (lf 12147925125)) (node (lf 1548349) (lf 891820484734795844) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520908) (lf 891803992932794406) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3195205)) (node (node (lf 103914654638229) (lf 136351522422836) (lf 103914654638229) (lf 103914654638229)) (node (lf 125358017388738) (lf 6789167505832317108232) (lf 125358017388738) (lf 125358017388738)) (node (lf 13282196222757368004648) (lf 8560199078488010473528) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3457393)) (node (node (lf 7046766601) (lf 131955220676686) (lf 7046766601) (lf 7046766601)) (node (lf 113813078204559) (lf 990885382684229644) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982863588) (lf 8117540285406610391122) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 112159850332176)))) (node (node (node (node (lf 1138823) (lf 8855401004873196158992) (lf 1138823) (lf 1138823)) (node (lf 7315365933) (lf 136355548954736) (lf 7315365933) (lf 7315365933)) (node (lf 50033618231379) (lf 945859281344233484) (lf 50033618231379) (lf 50033618231379)) (lf 16712114393)) (node (node (lf 81000834017453136398098436) (lf 136347495268392) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 93696104730989123407855654) (lf 74774039224328) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 7305757411287486660628) (lf 51133398278219) (lf 51133398278219)) (lf 3178773)) (node (node (lf 10805747849) (lf 105558753935404) (lf 10805747849) (lf 10805747849)) (node (lf 68723570745373) (lf 115455969452114) (lf 68723570745373) (lf 68723570745373)) (node (lf 13060808272824844976194) (lf 891806191956049962) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3227987)) (node (node (lf 1269911) (lf 105565599039546) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 7453331357280361742344) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792478765) (lf 8560172059089269456956) (lf 68726792478765) (lf 68726792478765)) (lf 3359103))) (node (node (node (lf 565253) (lf 10469343260) (lf 565253) (lf 565253)) (node (lf 16107552912) (lf 9298140910026889052236) (lf 16107552912) (lf 16107552912)) (node (lf 48933972369429) (lf 945866977925742604) (lf 48933972369429) (lf 48933972369429)) (lf 68726792364093)) (node (node (lf 10805715081) (lf 918839882200645672) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558569) (lf 846758100181942292) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294605) (lf 8117513229723985657876) (lf 51133398294605) (lf 51133398294605)) (lf 3326245)) (node (node (lf 1269787) (lf 1008919572671741996) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 846751500762972168) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 9002902918560800620594) (lf 7047258181) (lf 7047258181)) (lf 3277149)) (node (node (lf 1843361) (lf 123158187999296) (lf 1843361) (lf 1843361)) (node (lf 5167996941) (lf 1044909887589253128) (lf 5167996941) (lf 5167996941)) (node (lf 7584194665) (lf 9003002003250161090620) (lf 7584194665) (lf 7584194665)) (lf 1080969471201927232))) (node (node (node (lf 13355901063) (lf 10469670940) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273753084066) (lf 9150666037728258162766) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135043605) (lf 1099005860212703244) (lf 64327135043605) (lf 64327135043605)) (lf 2072801)) (node (node (lf 7748434236364146507923) (lf 1008919572671741992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 1098971775352168490) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 105181121531399715726983244) (lf 7453313359374526644262) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3359035)) (node (node (lf 1286173) (lf 123156980039726) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 8117233999950018412552) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 7748515317645549535288) (lf 6912794663) (lf 6912794663)) (lf 3539303)) (node (node (lf 819750800901554310) (lf 113263388508236) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 828753594659684364) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727597867061) (lf 1044942872938086468) (lf 68727597867061) (lf 68727597867061)) (lf 927820693310341136))) (node (node (node (lf 80396297311661228071944203) (lf 8043744272225569259548) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 93091568025198314593337364) (lf 9150593984532266614870) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211594469526) (lf 7748434233061047418900) (lf 118211594469526) (lf 118211594469526)) (lf 3326211)) (node (node (lf 5838921751) (lf 98961684070444) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 990899676537126980) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 8560280133385698639910) (lf 794719) (lf 794719)) (lf 3342661)) (node (node (lf 846764701413228692) (lf 105565330604086) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1026932878448541828) (lf 9002776794681489833992) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117024664621465828) (lf 8117513249515194957880) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3539315)) (node (node (lf 32438747504683) (lf 14630469716) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893157006) (lf 828760191729549324) (lf 13893157006) (lf 13893157006)) (node (lf 1135041812513980596) (lf 1044950569519480914) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 123154966773776)))) (node (node (node (node (lf 1597579) (lf 9298167898639304491024) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852366) (lf 8265069198701746569292) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 103361341259788) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712016089)) (node (node (lf 9731956871) (lf 837768490630152232) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957911) (lf 107758515421196) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 9002857866071852417044) (lf 121510733439131) (lf 121510733439131)) (lf 3293461)) (node (node (lf 14563844233) (lf 13690830892) (lf 14563844233) (lf 14563844233)) (node (lf 103916399665309) (lf 118754504335448) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876163) (lf 1044928579286925354) (lf 1876163) (lf 1876163)) (lf 3424597)) (node (node (lf 2214830097) (lf 113262180548666) (lf 2214830097) (lf 2214830097)) (node (lf 113813212455051) (lf 9002857859474782650376) (lf 113813212455051) (lf 113813212455051)) (node (lf 68726792233005) (lf 8560199080687033729084) (lf 68726792233005) (lf 68726792233005)) (lf 927831143100301328))) (node (node (node (lf 1105927) (lf 1134992876326191132) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 963883575726997582) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 1098989367538040844) (lf 64327135158341) (lf 64327135158341)) (lf 16980549853)) (node (node (lf 5570207763) (lf 13690830888) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023605) (lf 972858889748545556) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398229021) (lf 8117540251321749930004) (lf 51133398229021) (lf 51133398229021)) (lf 3162411)) (node (node (lf 3959644171) (lf 119852807913516) (lf 3959644171) (lf 3959644171)) (node (lf 1581121) (lf 945830694041518088) (lf 1581121) (lf 1581121)) (node (lf 893029) (lf 9002983983354093436978) (lf 893029) (lf 893029)) (lf 3375457)) (node (node (lf 1466531) (lf 7896125303430559924288) (lf 1466531) (lf 1466531)) (node (lf 59929625469003) (lf 765693303332175884) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679251) (lf 891820485607211076) (lf 7852679251) (lf 7852679251)) (lf 16107462768))) (node (node (node (lf 9740061023700435124228) (lf 136349911810076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1482805) (lf 1008923970718318676) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 8560036929110215540756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2040001)) (node (node (lf 10182981059645553156114) (lf 981902372551442472) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 103916399648923) (lf 990893079467360312) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 828753598149492774) (lf 139103322218715) (lf 139103322218715)) (lf 3350935)) (node (node (lf 51131384569877) (lf 105565196386356) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 6789149491433807593480) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 882806689282687032) (lf 15503777959) (lf 15503777959)) (lf 3309929)) (node (node (lf 8486322024707295297670) (lf 123158993305676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120960038027460) (lf 1044926379994693644) (lf 120960038027460) (lf 120960038027460)) (node (lf 112434676557187077582389300) (lf 9002920943954426413126) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 927820693310373904))) (node (node (node (lf 13624369291) (lf 9298140883638609985564) (lf 13624369291) (lf 13624369291)) (node (lf 134702859460787) (lf 9150593986731289870426) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526963769431) (lf 9002812830075578630164) (lf 66526963769431) (lf 66526963769431)) (lf 3293449)) (node (node (lf 1761431) (lf 12214255660) (lf 1761431) (lf 1761431)) (node (lf 33539064438813) (lf 909835982755938374) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 1098969576329019430) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 990895282853224596) (lf 113261912113206) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12027736546106338197510) (lf 6936804508817045258248) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355549880548) (lf 8560262128882793775160) (lf 136355549880548) (lf 136355549880548)) (lf 3252619)) (node (node (lf 102816082649227) (lf 16912449620) (lf 102816082649227) (lf 102816082649227)) (node (lf 7584096335) (lf 882806686598234124) (lf 7584096335) (lf 7584096335)) (node (lf 7986667575) (lf 990910672525819992) (lf 7986667575) (lf 7986667575)) (lf 918813494458548240))))))
set_option maxRecDepth 524288 in
private def p24780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8474480bb191600cc6c085310a3614647438e6303b6342410e85870422072435686b30cd219c435f877b03f63a3403a8d7d0e3335b41eb87189d1316fc2e08d7501aa349a743c0bb191600cc1298d831cf219d429881c70d6619c43bd86b10cde1d9c1de8d591b023a241d88e8d1d0e35f2746c63108aa1792744c2531b0639e433a851f077a356401d83708e331c641d640bb9cf2148428f82531b0619d41de8d590076008405d8d810a62146c0648d270b823a3435686690d92092c16a8e8f1a12082c744822319b13a261298d831cf219d4290851f077a356401d80210192349c05d85c10a62360474686ad0cd2032c6ba8e89087635f43a583570aaa145c2c28d6d07ae0dc2747c2531b0639e4290851f0cea0ef46ac803b0042032469385c1017614c46c08e8d0d5a19a436482490526032c6ba874b06ae14642c385170aaa077466c4e8d980e3a2e017821903913a261ab86ad0d621acc334866f0ce21c543b3877b083e179473984950c5e18c46a58d7d02ea13cc1d88e8787ae301c6b682190b6e394e2c285a48ceb148428f827504ce322c6938039019200821dece870762094c6c1851f0a363a2435686690e2a19d401c8c0719160ef41e884571ada35f472983ac8ceb3a2435a86750dea00dc1a88e7904a6360c29885210a3e00847458c8b08ae0da2745c6b50cea1bd41a882531b0614c40658d75087e0da2744c0371cf214c40e381c91cc63a346844e87806e0d4473c82531b0614c47438039180e322c13a8e5b0dea19d435a8e57038e083c7318d089d0f00dc73c82531b0614c4290851f00423a1c37a86750d6a3a2c6848e63038e09d47444e8b806e3a2c746c20f180d3a2e0e48e571d13099c64580c91a4d3a1e1a88e5b06d6322c21f80cb1ae93a162c382130b493a0e319850a9cf339e40178c069d030d9c2d48e7f8de239f63bf87669cf339e40268e7519b139ee2d982369ceb094c6c185310a42146c6c081e5038a071c108821704ce39d46844e79803200fc0278d651b021ab4334874b0d7e1ae40268cd90aa60d4c1298d830a62148428e81e503a20a4c73c8d090b0e084428b85c11a4e097416a81fd00e2301a73cc04f1aca154c0268cd90d5a19a435c803f03ca073c10e85210a36081a739c2730c661792738c553054716dc2b642539b0239c4739854b1ab200dc6c085310a42146473b81c9038a097c0f281ef19b22e240268e6303ba076c68482271cf2322c13282711a4e352c15182530b0e0d4429885210a3a005412d8c0705aa0f4c03881fd06ce399673286be84a7148428f802104a604bc0d581b5065939e6290851f0072008408b80c49cef39846c04e758412352c16e8d269cc7148428c81e51cc539ce2a58d59006e0d446c085311ce60d9c6c08e6100de005c2a58d59006e14c429085190dda1bd433486750d7e1ad40e281e519b2076c111821d1c723422739c3d3180d39c635a86750dea152c6ac803706a214c41e283668e331c6422a84431afa12746ba47198e321dec72985e50c6235f2737c6710ef61792736c5491afe14c4290851f0a3a146472b81c50392322c0f781e504be09cc01e80c91712336412d82591a96013415181db05be0084052811703391c1610c802f1b0614c4290851d06a20d841e9854d0e0a39b472b81c91a4e322c12f82730192096c6a582d505ba3424038858703fa1afc33486ed0ec60dac2ed85a88e0b0f4c1a885310a3e147435686b50cd219d438286f506d6396c228843f191635f46ba80cb085a125424e8d6d00e616141cc4e6d8a62151c6c1821904ce0722735c109055139a61098d809ccf1c14732c78b0dd9398e66c822303b5007e6c08e610a9235fc298851900de0d542db801f0b4a38b41cb4e618432301a00fc01f002e0f8c1f283891ac9397e00b801300d9397608b810b0339396e2a0803508ae0daa72cc443017e038a72bc54304ea072272ac10908e5394e24a849d1aea0d5c2df80bf083d3946359869d8eda1a72727c7050f161a121eac15d07aa025a724c6111c671b343cc87808b570ed471945a786ba3922285c5ab0a16169a726c119021a0672725c585077e16a2724c58f01020eaa063c50f0ad9031606380c50339391e1ac83709c3f06fc1408e1e9c67001c0018e329c8b03f4163812a8e031cf43804e43844608da720c5b30af138ae71586be9c7f1e2c3824e3d86b20dda37cc6690df138a61ac8e289c771e2c35f46fb8df61c1a71cc58703f538de07f819c9c6b19c438c4001800e00042a9837e8eb719b43ad46fb8cda1bea719c585072d38c61ac83749c5f16a4716c7051c571e2c3b146bb8f1a1aea714c54b06ed389e06480f09c4b1e2c35c45dd819603c2083c5dd090a1842081c103020e0082082c10502020082711c0fb01f200824bec05903b922ee1cd83f4868f0cdc1a348b184f6032412c45f9810e02ca2f9c5f90a3a17ca454c8a9057e0ac415e88b0915322a44be82b3117522a615a82c111513886409880f08fe203270fc0c90b92096270dc1ab01fa04ca6aace1b1ae20f4c6aa4e1b87820ef46af4e199c36386413782611a65386e1358e1a9c3b051c1744e199c32386e13982631a55386669282671aa5385e4ef840b0fdd385650884070ff1384e20283fb13d9384602880550339383e1a8844d06c938360148033005e2cba1a2c1a90689) (q (ReplayFast.packedGroup 6 0xb6619c82d885b70ce416d449989f2126222fc4fb08bd118e27d846288c313ec230446589f611921cac35507290e661aa839887270d541c9441f86ae107a77bc1bd1ded3c0e0d4850086eb0d641ba4ed383763b4a76dc1bd1db53b5e1af8ed69d13157c7444e8786ba3a1a72dc3511cb53a2e29f8e8a8ceb0d4c33a437386b20dca780c5491c61080e0de8202840f06f41034205837a08121b7c35906dd0ebe1ae83ae87530d741d443a786ba0e9a458c1bf1161109e1af842683bb06ec0ee41d9837607620efc1bb03bd08260de820884ab06fc12a4259837e0962217c35f085d10a61af842883af06ec0eb438b86b60e2a12ec1bf04b9095e0df825684b706fc12d420b837a082a1c4c35b07110e1e1ad838687570d741d543ad86ba0eb2216c35f08593bfe1658dc49d7f06f475f417f837e05fa714c03d1c513bf62628edc8d7b1e1435e46d18f0a1b4277dc14702ed1df61b486f50ef93be605e8ea29def089403c82069deb02a4052802086d30d441b44dc581fa0aa2280c4f70a01328e6518435089e112c6504ca39b8a110c21f8ca29b8b32d422b8dc488570d7c2154ef386163bc62638edc9ddf068417a813902c9371e2218dc69b93115c2218dc89ddb054404e819c9dc313ec77584170e561cb43cc87930e7e1c8474f818308c51d2624084c71dc2068c3a481650d571bac3554edd83523b72775c1410c5a105c24c4ee9836604aa470c48108fa23821bac03b06e93b9e2ae857a9dcb03f41524ee38e861e0e3c287829dc313dc0d184c70a0137466558dd1086e37326eaccc71baa11046fa4ea386a200d40708ea306d110ae2e5842a9dbf327c6d484411b3110ae06a842a9dbb13dc2808745068d3b6e1ae858f0a5d3b660c8819702551b0e36f86c286ef0f5c1bb4ed7819610b276ac25d004207fc0a782ea9da701340ee4ed1835604aa767c35f019610aa766c35f08553b2e3af867f8e7a19fa764c1b302653b1e07e82aa9d8b0d6c2ad83889d8706ec2ae81d89d83051c0bd4ebf8b1e02041044ebd8bae18ea75dceb71d590d961a883649d5b01c40fe4c398fde214c043891e877f084c75643b998720ee461383bb18a10ee661c83bf077230aa1dfc3bf187330f461c83cf184937061e583c7076e370275cc58700e23a6c0fe8eb79c761a1275ac0ff08e53ace0188eae9d6306440cb812c9d5f14f41b54ead87a614f42c3835100e200c40fe8e6506d51bd639e86f49d5706440cb81329d5302fc01982750886395c753ce5101c11a7e39e869e9d4b19142f94ea38dee1a8636f86a092fb157c4be4ea181b6059274fc4810a0116be05183f4813316bc19e8099043d3a761a883c50a7a0d9a400c3c70162200274dc07107793a6629f858700e23a2c0fd8e979c761ab2364c78b0d913a560d98e93814602e209ac1eb03c63352098c131032604d214cc33b05313a4612986ee8e0b0cdc3824e8f80560d9a744c29d12f93a1e0a48145075139b637086c58f321b12351c7930d4539860da8d7d81fe04ca0edc1bb03b525f60dd897c8ecf02b41fa47458dce1c663a387448e0b06a41a446bf81fa06d4164813286e700f41b9417f8b96035412c417d82fa06440bf46b984d2115c05e80e28cfb14e40e346758aae01141c0466f836602e2336c1c50cd3018c2e7c6af04a71e3433e40bb84e6085c0e4401f803e35fc2a48d590a8e36043828c06803f02ec5c481ef005219b46b682531b0614c46c085851cee071400f86b11a9619bc3198767076a16a200fc0bb1712007c66c80410aaa158c0f782530c4e00a43368d6d1b0614c4290851d038a1ab433486b90e96074474382930b823a24693825904ba0c8444b85cf11310dc60218064803f02ec5c481ef005214c46c08e61038a1ac433786890cda35b400f8d0900ea301c1e08370803f02ec5c480290cea36043368d6d0a42146c111801f040d19b635f80bb1712094c6c185310a3e146c38c8d591b0207bc6be83ab180e0f8c0f78219038a1abc336870b079a39b26bec3b107ae35f46038631043216dc0e2850b1d1b39f43584e79878a3602736c0b11cd316dc2084e2d83de071235fc0bb1712301c01280811a1239a403785311b0207bc28ac1c50d6219bc34483bd804a0f341b8c0b1012102ee1298d830a42147c28e85190176005c00e806f06e2144428985bf0b8235d469387191ab2360473085151ada02046848c07005e39b435686690d721afc0fe83bd05aa336412e81e5052607440228d65071611b415545158176360473082531b060dc42df8d750a2a144c037801d0a62147c28e842d092a0ed42db83991c5a169273ac6f10b6e19bc3b385a49cc71be4376471986c219d612985630a990dc66c080bb04a6158c2a6801f06e119c628b87630f161d2a00fc585076a007a1b8c56304a615347308d830a6235b4603802f06e233641de86bf0cd21ab47368e8b04ce349a1dec0bb1ada020468485871cc201bc00b85210a3207ec10e81da86e302ec603802f010234242c3856304a615347308017002614c428f85190aaa07940e286ad0cd21d2c28b83531aca0e241cf83708177094c6c185310a42147c28d8e790cea0ef46ac803b1b02008405d8c8b00663a247318cd90aaa39d435686b30cd219c43a5877b1d1a35f438c8e8786aa161428b4e6384a6360c73c85210a3e19d41de8d590076) (ReplayFast.packedGroup 6 0xd5259cc02f00522ce27facff5038d3fe624e8ed69fef0d047f6860e9feb1b243564ff3850a17ca354c1a10d511a960b386110f061a927f8c0c10b86107a7f7c5550b6e15aa7f6c6e90f113fae30787890dd20cf27f4c51b0a5217ba7f3c6f701c31a840704fe59c4a073a7f1c5870b493f86292851d0af53f7e1b58e7f0b493f7610c81c49fb7154c021856d00c6100c1bf41c383863f6674685a49faf018c7eacecb0ad91bee37c837e8b571a341de400187ca16ac37d80009fa7154c2b64fd183b214640eb80111c613f3e2e38ecc9f5f3ebc0e34fcd84de071a7e5c6f70d0201927e4c75b0ad53f1e24e84269df3115c77c4f6d806607ac7b6467380e219ca7e2cf25038d095e12b82550a4a00640ef4fc380e202422e7c0430b9d1c6e38d841c9f8300a4133867c9f7f0ed42d24fbd9e3215b27ddc5870d053ee62c683549e3714e478d867c8b9f173c032471b8e361ad2339c6730d693c9e79389ed07fa1fda7dbc55f00b2077a728c03304da39427dac03d1c8d3ece35686b50d6238fc3468e7d06aa024420185a49f63151401b81c91f5f1ad437a83669f5b154c1bd4fab8162018a7d4c4671f4f013c1c54fa58b8e17ba7d1c54906dd3e8601d8e3c9f3f39f42d14f9d8d1202427cdcf1d01293e6603880948d131a243584e5181c2394433e43818aa6010c1c04f9780663e560708e51038d3e4e2338ece9f23119c7c7c55b07153e363a786b29f17152c1ba4f898a923e1e01e8e309f0b15241ba4f838b8e3b5a7c0c04d03ad3dfe18483409efb3df44af82f712b93df617e8309132d3dee37486508fe33dec3f889ed08061fda3f8c40b07fe1fc27bdc7f913de10045084f79806e0d8c7bbcf0f03893dd6333869701c13dce0cb84aa9ee306b40bd4f6f805207ac2a1826f1edb01942e781c69ed7054c2534f69813a027c0104f67828a050c7b2c06b00d200827b1c1390c560b627b0c5ff01ee0a6a3a9c54506d104160828021049e0aa2353c7530d4d3d7e50b83ff13e13d761ff885c907720ec4a484b5107d20ee25984cd10753d6e08484769eb3050c0bb40cf81a6033c0ce487f8992132c258887e9eaf0b340954f55828e0c7c0bb4f539ea620741fc88089ea7101c1fe8a52948b051c0ce4813948a10044094f51815a0fda74cc0a71d313cf607b8f3c9e9f0bcc0fb81409e9b102c509421f9cda087a7a5c1a9068d126e316849a9e93138c7884f3b94261fec20089f09e4f0fe420387f09d4304ec25d8ea08aff3cec0a98f2705d515f62be85190afd3d1e02081d08c7b18a431e4f45819209527a1c10908e93d0607f84748d871404361863a9e7f0a6436a86509e7b17fc14c4f3b874205442544f3987363cd279bc14d03393cd6254819907e93cce35581669e631a3c37b4f2f8eb61bba796c039009600826c9cdb11932115c6c94f2b8076391a794c0fd025d3c9e10382030b1e3a022fac5470be91aa61a381670d521b9a792cf0f06d13c8e07f84769e43050c0a280209e3f051c1754f1d8d1e1daa78dc56f1e331d6c357409983ea026278bc54b1c613c563a886e29e1b03ac7864f13891a35f2788c1491d5d3c3e35b86f68f2b066c09544658bfe03dc23246ab8d561e520a0c1410c5a0b6a5f6cbed0432346a24dc14109353c3607380209e1706540cd812c9e131574783c04d03b53c160cd812e9dd715740ed4ee1829212a276ac55f07153ae60cc80b89d6718a424d4eaf873612a274dc53f04323a2c74685a89d330e7c0414e8f87361d9a740c153095139ce0d083469caf151c2bd47758dd21dd2707c04b00d937462d882208f37157476947998a92156c2bd47979c6a1bca3c9c62909311e460cd81328d871d443a046778dea19da33cc6c30cf11e361f083db073613c2025c049009606723c5c0d50b96096a3c2c011003203c23bfc1bf1da91dee1a88e808eef17ec7704771994637421eac02d07a91dbe2a18e728bf3067c2fc476d89f23baa3abc2131d711d561e98eb286ef0d741bb474786a23aba39ec2191d311cbe1a88e8e8d73084c74d43978066395a1a4c0350d710cf619b8348843f0cf410f437b86a60dea1c0c35307010a6e19d829a84430cf4110435586aa0e5a14bc33b052d0b5e19c82d6868b0cdc1a24343866e0d0a1a0c33706810d9e1a883668dd700d4707436386a20d8a1b5c35106d510761ab841c86fb0d4c1be437f86a60dfa20cc357083110861ab842088370d5c20d449b89f2126a374c6eb0dd11b7637586dc8dab1bac36a40c38e8e030a354c7470d511b7e3a3872e8d271d1c349400f8dbe003a35bc6df0d6d1a3e36f868e8d031b7c34046738e7a19ca39cc73d0e711c4639e87108d1b1cf4346471b8e7a1c6a023c771008d1d4e3b8876e8e971e143a5471f8f0a1c7a391c7850e451d463c987908e5b1e4c39646d98f261b623a6c7990e991cae3cc872a8daf1e6436b46cd8f321b323a7c76d0ef51cde3b687368e531db439447358efe1cd2386c77f0e191a263bf86888e4b1e34392470b8f1a1c2a341c78b0d05199e3c586668e2b1e2c38a46518f3619423a6c7970ca117163bb85c48ab31d5c2ac474b8ea6156234ac7550ab1145e3a685168d071d2c28b46798ea2145a33bc74f0a2d030e34a80c280ef1a0c03b40478cf2011a007c677001d19ce339800e8cd719ac00746678cce003a05dc53b0175))) (q (ReplayFast.packedGroup 6 0xeac24a842108b60e2c5d28f511ce207940ed8b6c847f00440098015004603042218127047e092c62c43718446076a125c4430a6207bc28d824b038a1abc3ad851906e21444151437183de092c0e286ad0df21ad433f86af0eb63f6c61a838b08b61ac473e8715017e108424a83ad071e30fa125c0bf0422085c5fa8c2104120b5416e824b17f508fe0088013002a008c0608443024e146c29881ef047e0dc40e286b50cfe02c40334371817e008c0098215041e36f4691820905aa0b746a2824b8b8609947fa824a847f0044009801500460304221812703de14c428c8219038a1ad433f823f06e207bc0118219038a1ac473e86b50e2200441c78ddf07120f3405885b707c6104220ec3cd0162025a11fc1ef004614c410c81c50d6a1c44058851b00260eac1f183cd1cd1049e05f851d0a3614c428c83571c16315c5dc82190ce6049a105c07307820242093c01104163a2c35687151c4a02fc011801306ae049c67e80410cce01c40398d211bda0eb424a823f043a073c28885570842379422d838a847f004c10341278022049a105c1e319fa049e0ed821d04461cf469040c18a3a14c428c80c11992332c5ac8bcf2006086474586b50cfe1a3409381e318be076c10e82230e7a31aa093cbcf01620ef40048062818314641ab80c116b62d7459782190b7e145c74586b10d5e39f43ad856f03ca2d240ed821d04461cf45a54115824e04540ce40c18a3a146c2988519083a03041058531047d15be29883cd0b6e142c2ea85728acb13bc0a484f4847f07bc10c81c50d6a1a3411f849780120ef211fc1ef0432071435a867f1f55082e6668cb10b7e07bc2b283ad07561ab435a849507c61be438a867f1ca232b41c5845b084202c4005806281830d5c0398497199a16fc2b286ad0d92173c28785890b161634636823f18fa099c060824b0cce0b54020820b0446318211fcccd0aca1abc3ad86b30e9e1ab471281ef0b7e2b1c5628357047e177c02086bb0cce0a4c07a825904ba0b7414882af0ade180c79f45df999a19ac0f78c610bbe15bc630823f158e2b1430386030baa3244328829d0daa096414b8279193a085448345df999a18bc2ef860719fe3242335c25f04e6096c16e8c9c8b9f15943568e3f0b7e01cc1ab86830aa632b41c483e3076e0d522b2c1ef167a3f0463e45158446081a24bc07303de086428a441d8a3614c428c8bd117a607bc33586ad0d6a1ac433f8e7d083a173c5e3441d9c4a1c6c38a85bf03de0e2c22d838f17920eb424a8421001601921c7c5850b6e3efa070c51b0a6214640118015002600441ab80e1092e15941c78bd117a616fc33586ad0df238fc38a876f179216143418553178e0e241c583e308b6107400683b506a91dbe1d683ab092a0f8c20c8e5108b60e2c5e3471b83de08445df8207043a088c5de85550082073a335c1ef0a3a14c405d8fc1038a19f45e28bc10422097c3b78bbe871f147428d85310a320d5c8028ccd0b7e07bc3358cad008627641c7867b0d5a018c04581c4871f154c37c86831ca20e3c1f183ab196119ae0f785bf0716116c38d8c7d167a3a5c3568cb10e2a19ac1d6471b83de16fc060871b1f812cf60e2867d042a083c12f8c9d18da1dbe16e825a8cf301cc2c28ea68cd7125420c45658a3a146c298835716b62d7459782190b7e145c74586ad0d6a1acc71d87150d1a1d3c2f285e30ede18bc318860716a22d5c5a78565169a3fc424a83ad09e62d4c0ab8073078202522b2c27904b60b5416e8de71695145e28e853104be099c139826f169a2d445a7825904b60a7416a82dd16922d2c2aa85870cf2379a24bc51b0a6214640118013002219ac7ba85bf017e0d5c13a8f47168a159420e841f08b612541c583ad16762cf42a98585092e145c5a0874f0d3a179472c85978c5e055c279456584ea1c7471a87150d6e1de433e83970bca178c2b285970a2d3d1e13a8f470e3a1a8435b8e59072e02344ec4f479ffe16fc05f841f092a0eb45d38e97876e2762728c55300860dfa6f3c58704263ab267fc29d03b91aee2aa8f468cd719ac7ba8b468cd702fc28e85310a32008c00a8357200a2eec0f78e511b1e379c6a28f9504be09c412c825b1b7a0a4c14e82dd19fe348c2aa804100e2074435d866a9bcf07bc05f80230022170c13281c70d5a1ad435786f90e2a19fc3ad841d08b60e2c7ed8de696ef086412f826504e22df45cf900104b62db416a82dd03ca3a5c5bb500184be09b412c829d17213dd60f788c29d4f0f041aa43918b3227ea070c51d0a620d5c80380bf01c2382c62b8bb904320e44339c023002a097c132827104da40046a18dbb1b1a0a7412d8cfd05ba078c0208d210ce607121c8c0bf00463a9a070c0bf0a361464011801300220e445db8c5504ea03842df80bf0046004c008841d083e116c24a838b075a378c6f5804300e63dd21c8c5bf017e146c28c9005168609d48048f752016107c24a83ad18760e444ec500b84ea0382804c0bf008630c41c5845b01c210727bac275017e0d5c7ba40e181c21c72803ccc9179e40161e689d8a007086412f826704e609bc8018c7b1936323c12d829d05aa0b7462f8c6b03c63a5e2c381c51d2e3ab2801c25f04ce096463d4ea79d4e3a2a800c25f04ca09646a14fff84323aa27fec0ff08e13fee01b81c89c5f01cc2c283c11c5e) (q (ReplayFast.packedGroup 6 0x32924d8c9b7136226e27b0c5451ec1411e1ff89d6a08b260c4c283ff12fd384e70989de93630ffc4d84fab8b721dd41a34689841e1a220c9c193033602e27a7c9a314123d3c4ab49ad88963eaa424c9ad05ee0c3c42449ad935a0bd444046dd832e066c0418e228c07180c7874651867217f415a82410ca21b5436e90439e1e41060c382d8a07f0a3428e825c9b83175424084c50d850ee66e083b8a07b10044d846139fda184a367cfed1f65180e30186cea0771a843b04d259902099469240d581aa10b281cd02f08ed1fbe79387eea06f03b47684ea1849a3a8417450358bfa0ae43084ec585f6265a4eac1471d8a0ba24ccc84f13320c0c4ea503385ee211a818c5c904b119b6014866c92d325c44b584b312d11f5e0ae900e8fab12d426389f689ab13542608a3488c7118c3eb83f90fa940be02983889f831a747e0502d80fa0672419ce2310660082815c1a31fbd40a6296842c9d43065c15448f1860e3a823d5c7ab0f5214ba00dc01b071120ce074812a84a30b1c128483183420c3c1a08fed0c1d1d063a0883105ea23c23a0c30705e220ca0b2c4d302c914060d18500854f06ec0df82a68a030c5426685d70e821402307c5d50c1d32a665d84331951409e18a883486b70d7c1ad846e812f0ae404b502581fa0b2c764425184a23712811c14902f123762ea863a8f97068c3e545d98bb2175c46e4ebd8986131449a47418e861d043c187510c1e192475e502180f2081a355ca1b13fe17644b841658c761aac0b2501f8bb625ba80ec92912420fe448f501b811220da20ac41508ed23461268e6a82130424156446389fe101c46840f781ee118a3efc40b07fe1f7a1a2c4cd061e0d12765ced71d6935560218ecb1fa50eee6aa8c0d17fe0eec60150198c6e18cc6c44e758a42147c73a501782a6052c2164669805230d40218668a02b00dc0178c2aa02704241554fe59fca1ab27cfc029005e2d127b0c037202539267cf86b0839f155c0e74d3d9c923d82660ccc104ca34f27edc0d11fb5404e7bb8f94a0230ffc4494689805e1a247e1500f805e024c344c68903893cce09d8f330c794036312857ca0170b741465009806607123a4c0db0e91401e13a845716a5401616e833080ab01540ee500385a215f2800c59b0b3a27927fdc15305d93fd602c81da9fe33a440334fc580aa3f12308c3411fda18427efc5fd0db13f7602b846b07153f6e16f825a9f67175c30742b19f662414158891a9f8b0a840ee4fc18252044423a4fbf81fa371413e812a8f131e043c486cd0dd20a6c0c183409f770b841044fb3856a0afc47e4745819209621a2cf030e8a0d12765cecb00c5025e2fe86108127025c00180929d8b09ec0bb4939809e3b12488c40112712426484830905e22442484c90905fa247233dc67b00c51a76027838881c71a741b3400d81c6003404a4143802e081a06bc14301ad070e29f81c28b9f0ed42e7477b8a7a1dea690c53f1a41038601780e09f5714dc66442a38a660a8a20ec02508393db61368f6c8eef11fc3bb4b538a8a2d4a67fc53919fd3e860178fdc9bdb00cc6f643d180620f42738c5331ce10e3e299838e9eaf06d47ab4e9f89ee3a7a7cac5451ebd38e61098e389ce70c2c7394c35805230d259cc03716713d8e1818f629d5f138c7574f13836e3c4a788c4e51e211d561a887549eeb028c1fb4f5f806e0d9a7aec32f066a051c17648d191a210044694e3980e238e27a3c49d07593cfe06280f09e6f0e7c05383f29e6315741b84f2f8a923e8236cc4810db13c3e2fe82988feb28243fa840113d53bb60a484a69dc706c42834ed580ae0e1a75cc197032605e2753c4e508591cd6029819c8e2f1cd438b4277848209da751c4dd1e713a5e2e485ee96a700dc5a94e7f83663bb479b8f649ceb388c09542498b820922734c60b169539461ff89209c6b02f41328ea29c5b14e42b640e184320382705c22305ba3c1c29182049bdb09b40e348119486299c20088109bcb0b741994ddf86960b4a380c7010d69348610c838e8bc7110c2f14cff83de071a33dce250cf5332601b8fc4996339d41b34cad8a663eea63ecf2f06cd31b673f836698d708541398bba98c30f945ac436b86d6317e7988094987f0f943b18e3f0cf130d629c8e2c97a314e40e24bc984de25ba5e3c34b05060cd25e0c1a9067a1d147814bbf869608f25dec0c904b52eee29c8bb9805e07225d4c5c901920a0412d4ba58a8a3fea5adcf991e621d1a5acc0450aae0dfa5abc54b1f0d2d4e1b58f0f1ff52d36040858f075d2d2e7af8a1296930b7419643d187a20daa5a3c48516831c94377421f813616c410f4b3d9e2a18ea597c0cb08512b1613a81c6920f013c1c3476f8a7a3f7a38dc0591da91b6627b84c50baa3a7c771860e8d773d7442a469d9e5e15b2345c1911d71073e02281ce8ce7157467f466b84320e5a301c6d905b1177e1078b748b9f01cc2c28fb28b87038c34e868a8b1b14a4104458b85ba3afa2c4c69f01b915be060836e8a2f09cc10a81c888431814241424b844608fe103852303b5049e2c783ac81c314cc7388f190389030601d803d0046005400980110a3214c428d851d0a960db42a480e10182110c093823f17762d1c5bb82191d161ac473e824b0a260f342db85a484973a2c357875b0d6239f43568715043202fc1c78ba9075a) (ReplayFast.packedGroup 6 0x2c6427e84f909f613dc22c86ed0dde1be4385840d0b662cb42db8b2b0f8e0dec583846714061374500437b89fa13ec1bd854f0af11f1e27b850313bd1c7e039839488b3040c56480352191106e01a844106ca1e5c27c84fb017e106a081d0bf15fa040c7c48b2a8207040c58790d109fa13e45968585072638fc3b18d21155d040e85f8afd020610c61eb8fb486e308647d08c351fc6079454c8ad7159e433c1b84103a17e2bf40818fb482df032c010410389fa13dc081839b02de27b220ac4f709fa27b20b7c4fd09f642e424689e88207040c85c8b2d217e2bf47c48b2b0b6e040c27c84fb091a19845374103965a2c9c85f8afd007a0d6406c84fd09f2061427d84f714da29443e38a63073e040c21884791f122cac2db8a7d0caa198c54089d109a618dc1a3887d15da1b940b4816f0e3e067422c83ef082910c601e8b2108622c6484e8ed6a1ab278433089dea1a7010c1be50d1955e0f3459650cd89fa13dc86650bfa17e4342861d0c3165543468688a9909fa13dc7ca86ef0e16430420750d1a17e00e427e84f71f2a1bb437786f90e16103c057806d219f13f427d803f009e0df458350cd9f2a432e858840ea16b13f427b90b4a1933a7459650c78dde1c2c862c40d218716dc59650c181622aba7e5c54500563f2c1b350bf878e2aba85ec49f1e8210a285dc1171e593c9e0348ec88c6716141cc45a38c6614ec2d147ef8fde3c9c4ef840113ad049e04081268abf01642af50b9836e141a85bce1103bd31d613a826718e9406e045901a8abf157c1c4501f8a46146c2bd46ab8d56407c4b285d713f9407e2ea901ea16b3e54858840ca167104c858c70d0de142be0d282f3068d374604d8dd0a15b1a8c37183409b0735d46c1843f1ab142ae167857ca1530b2c7634e4f8416393c33c4d279a4e099c6c1509b80ae0e2a5adc3d316b523a648982c3125917662ec88e8a1233df484d414581d6039c77a819d028a3c32474c96f11b6176c47443df89d606c485090a5014202e48488507023e044c0bc8a45028a3d9c1ef90a7837608a2852c66521490f7e75f82090a360dd41ef50a58cc208f2851c5191c61428633086650469427e0d28346a13b1474718509b937a0bc44d4412b81fa04aa848c35d06b20f62820c51905330a641f84dd98a4a15d268dcd1b1bb1006e293801a9e673ccc4af830d12e13cce18283131379180e0368049009e0fda14cc38b00a60fd210fc04f00d9060e0cf8317010e3cca0c0c1830302180a072c6e50dc21b4436b90410531037e10f8f4a800b039400280dea113400c11e49998ab615e2424c8491331418e50a89b7061e216a7fac1b301da3d9c0bb4777895e1dda67fc02919fd3e8629f8fa096ef157c7fa49c1864638724c5c02f16ed25e68489063142611ec50248ad915a262c4bc89c093170adc161898a92f30aec4bc4987a11225de4c382bb058625da84ccd7f03ca33624c3c987056e26ea84bcb4b058626c284ac1ed03c233ca6e1c3cd076a300a612cc251b85424e84983c5079a2ffa849cd5f078e3032670c1e519c1336e66d81e51b09344e5f28d12a0c742442409062a12327e44fe847f13e92f9e10c821117cd1af635e86e497cb085c5f2508f843208445f84d1f9a3e31526e1d08f076e0f1c6e1508f98560ecc61e4be5843208445f2508d99d207946dc508b9196232420288be9f5f1dc4651844d086632f2671cdad03ca338a704c4bf0996298a44ac545006e3eba447c88f1129346e6fc8441199533e66dd81e519d52fb670481e519f11df62a0803508ae1df42f3499597da346a4bdc97b056e0b0c4ca4b6796ce07bc0f18cf68eeb1dd419e5089916a233415c88aa9ca324ac7288928a023404459948d5842a2fca45bc889112e0ae444248ad91aa22dc15c88aca10f421c0f581e116d5421e5c781e319bd3436606820f1a19404610c9010a0bb2ecc0f28b6496670864599501183c64172447d011111d30961da83cd078a309268dcd1b041e313275bc6b91d6e38e2842d08519f6078c5db508583de07945b5508383263b22840c8c111920ffc46547758eea16e24e9c8b511160c2c416497b93a60aec4bd48e7917222bc15c88e6a08f411c4f04fb980ea3ee26fac437089237d265bc44f088e10d465b490d922e20e417a890c96cf2d9c0f28bb4a0ff078c5ef507d83d6078c670507b966207945a14f25974a151401b8f24a0f3320c649843f191141ce16182bb11f92da683c907303da07845b45073a0e62e3283cc1eb03de078c66e507787660f145d350758a7214fc2a28dd6a0e707945af5071a0e2115c2208d7aa0e335842218d56a0df17042f2506d8b7e1792835d06b173607945b0506b83c607bc6735069834217ec308c2c30c21419e4fd89e707fe27e2832c5671425418e23e8a02a0c32e240f18cd89e473c8c24948e1919a23844614e139c2628421fcc3f913dd417e46688c309022322599c211166541761088bd49a3f083c68f45df8bbe2d125f6c21117d9416e71181329fe31cbc0158ff081ab172c06a50598a7e071a033c02900cd415e1088b6e9a0b08446825053a0a6213448982ff132d415625a8a26a0a7414c18582f51215414e41b82f3108d4146095813101fe124a827cc0d076e35c2826c2191b15412e10c8c1c9a27307c1078d128c27184c19e5049819e10a2652ccb7087e)))) (q (q (ReplayFast.packedGroup 6 0x1bfc037818f06ce3a741e18b24831f1bb437786f90e1629b40838b25162e2c141e18451163e119c213816389fa13ec04283d9073628fa083c4fd09ee0f142db840c80df13ec27b844b0c0a01bc1b440c384ea33fa042c4fb1449017600281030a3a14c427e84f700ba0f1c01880770dfe0d9c37686ef0df238fc3858a6d001e10342db8b17160a2c3458f849d08ce109a02ec00500ba040a03bc4fb09ee112c302836300df2d04241405d8a3a14c427e84f7155a0f142db840d0e121c2c37c86ef14da396c1b1844b087e0d22007c4fd09f21c7a002c1030a3a01bc0b186ed0dee021471f86b7000a2a5c1e28393006e07c45468a8f093a3b5c542866b150d0016377870b09fa13dc1ca83c5081e103405886ed1c7e0e4c298802b0dfe1474002805d112a09d455284d71535001601586f70d6e02ec25686f30e521a84298864d0316061427d84f7001e115c13a83971eda166c3be8005090a1a92007c4fb0dda1be427e837d015e38fc1c9853100561bfc37987290e9e1bdc340851d0b263dbc03281e306ca1b6c27d86f909fa0df435b80bb0d920d44298864f0c9a192c0c5818d001e099c5d282110b2a0b6c34182470ab21b5414d400f8d8e063c32782210db613ec37c84fd06fa1adc05d8e3f072614c437f8e3b06a2192c0c5818d05b216e408380c3001e01dc2c381f8820f193c32687870d2a041a2dcc64f0c9a062c0c6818f0422165403b86830cce030c34a4593815e1e0c27d86f909fa0df471f83930a6200ac37f86b70d020d4428e864f0c9a3dbc03281e30e96041c2ca868306cb17041b28aa509af3fe4551436595762ad45598e8915610d265528a9b15423e4c5534107817616cc71f83930a621bfc1a8851d174a0d2426b86830b26041c1b28aa51f262a82083c64d09f613dc08344d78a26174c3bd400588ae09d400242478b82099c12343958e2e43340588aac82c714c40b1802b0e5e3a7438b4163952e00dc74e40858de61cdc0428a9715260f1422880b2810b1bb437c851d0a6213f427d802b0dfe0214225845108ae2c6c5898ac11f26434c58040858a621bcc39b864f09f2062c0c284f7010a0e5438b8b25219a42d426b84d9016218d40b186a70b710e563798737078a02cc31280b11551021601586ef0e161bcc39b86f70d6e14c427e84f7010a0f140598625081a02bc2d980bb04ea2b9c44a81eb177e2b7a042c4f909ee1c5c59290cd216a09d426b80af0b66225431a81eb15d62efc571406f820601bc1e280850dda3e52042c715010a10fc20c408580de0f1471f83930a3a14c4042811f06ca0d8c1ca86f286cb112c2288364872b1cdc39484fb09ee1214059836596362c447fc8b0882cf13e449340b389f213dc1b2408580de0f143a390cd216a00dc7ca86f70d6e02ec37987370d4216cc02d84f9031606140c784f7072a02cc34886a30692166c0428a9b08ae135c0b38004810b09bc13a808486933e5437b86b7174a0e5c1a44395806e02ec745866b069309bc042cab7177e2ad2037c05b0a62193c27e84f9030a063c01b86ff0e2e43347ca90b50dda1bdc71f86a10d6e1be458b8a6900de2b1c1cb85b90ee61a4c05985f9010a083c10a8349072a2b545758adb0b162c32037c5210a3e13f427c80390196008403783950f2e2c32534c4fd09f600fc027837d16091e5e03f807b1cb91bfe21f86fe8e8f02bc3a383c521991d1e057853109fa13dc01b871721960d9a38bc3c715591bfe1b48797083313e427d85bf0831189627e84f7081e42c41b1441b9f4e119c57984f7023e04a4247848d15722b74221860714d10f560268f3086f713e427d85bf08760dec38b841886f713e427b86310876135a1b8c11f15e907c627c84fb087e16fc0f8874686cb18c426b41f18f2e1062081d0d106e22b940f88b2b03da040a0f8c36515fa07c47c28a9882070dc45728103159213f427b8b2d0b6e14cc20687130d6e37b20f8c37115ca0d9457e8103159213f427b81f116560f5420685b308361c0c2a4837a87ab0dc457281eb07a9106e35b802704da07ac82c8b2c83e313f427b90c506e22b940f883d58e261a04860806686e30d9457e8103159213f427c837115321894595841b0e121c4c71f868f155e02c437583d50e3e2c3a1eac3d7164e2cb410c83d48dd707bc45f439389fa13e42c283928837189420d8b2a80c7018c34087128c4b13f427b86eb0dfe1bf4394870d0c4a10342d9857c8dd70d9457e854909fa13ec27b837b0b66103438787290c4a3b9c2bd8acf0ab619d4583462589f613dc300862509122c821bdc37b0af2156c583437186ca2bf41b88f8516550dc637587090df21c2c3b287130d6e0d9457e803b165a16dc2998e310a320dc45574a6d89fa13ec7d64a51807601b2375c36515fa00ec27e84fb09ee103420785b3015e106c5958549025215f44cc81110cba11d43018a4a883713dc27e90c486cb040c564803509fa13dc20d8b2106ca14c41b386f70dde1adc385840d0b661bac5958b2d201a2b946f681e104da07ac5678ba515320134798821115ad1bae27b84fd02062b2401a841b16420d9429890c706cd11660f68dec8837040c56484fb09ee11345a386ea86cb040c564841b163200d427e84f708b22c9c22983650dda1bbc37c870b081a16cc86184fb06f62c1c3e3c46713e911660818ac90836) (q (ReplayFast.packedGroup 6 0x214081800f00ee16dc27e84f7081a1c4c388868f0ebe02cc54486b915a2163c04080c10aaa145456540c1854607a456580bb84462dda059c53506fa04a42b4860715b902560078103000a0dd41b783b1016614d404a40b38a6a02cc542405d8206003c03b85b709fa13dc02e80bb15ee2bbc1e48a6d07b2103205dc00f0b6e01740818535000a13f427b837500de103438486f914da02cc545406f87920f34554405d8206003c03b85b70a6a001402e80bb15de2bfc1eb809500dd02ee00785b7020601dc00284fd09ee29b437e870d081a0ec41e68a9f00df0dcc1ba806e810b040c00785b7010a13f427b80bb081a1c3c39480c08177003c0818077079a2a7c1d8818e810b003c04283cd154d0216081800f00ee2bd4002808506ea2a42042c103001e14d405940778a6a0f1408380770e121c2c37c86ef14da396c1b18e9d0e5e10fc0188348801f040c29a80850762003c57d8077163e02ec2288457087e2c945638b170196119c5828a6d0df21bb47af40cb819613ec27b842909ba280a05dc53515f60ec403b8b1f09f613dc1b186ed0df21c545368419160a2c5c23380bb02c6137452f40bb89f213ec52e400f955a003c05d8b1f010a0ec4002810309fa13ec27b8375152e02c420787090df21c541c08419160a1f1c58b400f955a00141ba8a97010a0ec408184fd09ee02c420787091c7e003c58683d71c622c9401e8455158d02ee04283b1000a040c27e84f70176111c59283d7155a2c3400787070e16108420740bb810a0ec4002810309fa13dc05d87270e1a103c556842181620dd454b441d9582113c58d441b888e115455f406f95362a14550806f01850f6638686fc86cb0f2c5564085810a063e002836e810b040c29a84f909f62bec55683c7006201dc1b286ff06ce2c7c5868b170dda021437c8b2514da127458284671459021629a807709f212b42288363010a063c2118a2686cb00c40078e6706cd0d26552834915422a14292836486fb153c20d43659f522a9a059c1ef0b6e13f427b840d0e261c2c38886b70eca1d7c67f85730ada175c28785a080bb13f427b83b5072610343858706800b017408180b30009030630284fb09ee122205dc4fb09ee1082059c51d0a3614c41b280c10b6e02cc1d8837c816713e427b80b305b6277c27089dc81672ab40ab84fd09f22c9405d80b307ba275c79a89dc817713e427b86ad0d6a1be439c8a6d09b22c1422a844708762b1c58f8f93162d02ce0178c6b016602ec5758ae304be09d41338ac715b6032412d825905ba0a7456a8acd041e07940e240c187b20e541be851b079a0f241da8aa91546391c00980c11e8e2a921bec37d15590f661b281570a3614c427e84f909ee0ec420682db0e261c3c1ee86b70e6e0f645568b2509b613642ed80ba87b313e427b8095155218c426d439589ee43521b2c51d0a6214641b28aad0b6e0e5400a803d0076030454d8a85154a09d40f78ecd19fe1ab435786f90eb629b42b98aa10c0a119c5534395955a16dc27e84f909ee0e5472383b1081a1c2438986f91c7e1adc536839319fe2a845518a850d3a0e6c504866114150e5613a8a9b04be099c07880c915390d96298809506ca0ec41bec3cb164a0edc5868e470a36004c0608f47162d0d96298809509fa13dc1b286ad0d6a1be43888a6d081e2c1405780b1152e0dee01d821e86cb14c404a802f09fa13dc63580b315d62b8c1a583650e12103c20680af0b6608f21b2c5310a3638fc0078b0d0176097c13a8267158e0d9456d437187de40ba05dc02f039219f410781e515aa2b340408514812b13f427b85b7079a086420687130e161c4435b87650ebe3a2c2d2850b0a1e175c2b4405d800a15240818aab00ba14c42a48095165202ec745866b04be099c5618ad906cb00f471340bb8a922ca41e684fd09ee1ad4388840f01620d9204acb2904320f340ab8095164602ec35a868d083a0d967958a94817700bc33580bb158605d4574409582ae00bc10c84fd09f213dc3188e2f09b62c2c39d868f0d6e3e6405d8ad315d23afc191893480bb1524555802f165208641e685210a3e147429884fd09f213ec27b836d00ba055c16d8b230c62136c399873b0df21a3c04a841d0126002454a80af06fa087c58142db89f213dc27284eb14110176555802f165208641e684fd00ba0f5c58585cf1c9e3a2c33580b104de2b0c54a811d15c101765558b2909fa13e459183dd06f62c5402e88550736216202ec4fd09ee05840ae8ae91586032c7678ed701e20e6c1d084a3050627b485d8f12800b001402e829b95f6059e1e68a9e816707b47e6405d800a2bec02e8a9f0166059c1ed41f984363a0a0b3c21909fa13dc0b3839b09ba24da059c54d09ee16ec0fc405d800a040c27e84f715ee017457c8afb07922a7c1f0829b0ed21dac38887390d6e103c059866b0162111c55c837115110a6e57d8219079218c428585b3048f0f2427b81f98afa19744ef405d800a2bdc081805d03e30f2457d405d95ee147402e8afa80df1c04536405d89fa13dc2db837b081a2bcc384870f0df21cdc53680b315de11542238ab91f262bd2002c1030a3a14c4002805d00de00d40f883c308a201dc1b186ed031e1c5420c41f18a3a14c45928ac1078a041c03b87090e162c6c37c86ef14da0d8c580843f1f262c4a037c51d0a62) (ReplayFast.packedGroup 6 0x13e404a8a6f0cca272c1c88005088a151c594856711bd025633084f914161234332841d0112001427c89b5088a152c1c8809513ed0e4600285cd0c9a06142db8390888b195c20e8601011217bc0024423891a03fc0db8ecb025d107627c80c10cba2832059c1b90a0d022600285cd0b920224059865d0cae199420e8479091a193427c818509f629cc4e58a7108463fdc27d84f9088a272a20ec0b30cca195c32e8089000a17242e6864b09f2061427d841d14e6272c53890b9095a108c2108445855e0ae46e28992884713e427d82ef061e0bdc43b8e1d1355108631d8f150681107604c8004816713dc04484f91411022605980050b8e0d1c1cd8089020607c2059c41d000a171c1a3839b0165107600285c7068e0e6c0448eed094e064432e86570cca141c2f98479020607c4246864d09f628945198a3110ca26fc20c82511311022627d84f7083a280c2818088868f0fc41a483f481131074002863f095a171c0c584fb0cc2199475184e108460fc41fb80a3088a0d1c4e78a2f10f6022440b4347800a1734325818509f6108443289bf061e2cf41a34421800a13ec204859908422032222c81b14f610245194423800a141420e85c70a4a0d241fa84a121360672210c077163e2c5c7148437158d107600285c7048e0d241fa84a107363ad4042c63f0a06021427a4247848e0fda042c1ab0109106e4e582c311bd106615c883086cb13ec4ed406f80de0d94592440f82a60ba2206c55b1f4d0e4619e8fed0c190df64ef87f70812284216dc5210a5a17ba0c7c71715f5040e2a5836e8197151c2f740998b8e3ad204acafb163e11342198ac71dae2c5a03bcafb163e10cc2228b17093a2c9202ec3c50b6e2be2007c0050a960b6c58683b315f5001604c80772172025404c80050cae1984332800f0c9e13f40c284dd09c201744e18a47148621b450e85990195017604a809909ba001432b86610cba040c27e805d06fa063c2cc859d1275063e27e81030132197432b80050cc20df4332800f031e272452d88d90c9e06141618774831f13f408180990cba195c002809509ba0174330837d09c21994007818e86fb29642ea8a5685b70ed41e28af0831f193c27e81850baa16644e3887101970c3c7d54005800a01dc0c781630132198432e85750195058e1c1840c8197001404c8661012a3a8c32b8103001e01dc0c7865d01962ca44ff839113b1032e0b183f107060dbc2ba80ca82c70b6c0b1435f89f627d216dc39b1c7a00f420d841d093a0b6c227844316210b6e55f8435157905360a6802082c7058c2258447086a2bdc24e8af282c72bd421f84511622127458d40cb81962c7204cc4fd09ee27b404a8077000a040c27b837d06be058c21187bd13f210341c1852f07461d9c1fa89570332028c25487f7081e284420489df05b63abc50a85d51426197c4db9063213e1b842c886c50131103e27b86550cb628542ea8a12881b0fdc0cd847486fb13ec27b837d14050e4e7b9847286fb03fc03b8472869306641f784aa81130c3c04486a8812b13e408180c10cba195c04a40cb88962be203bc0cb09f213dc03b8a08848f066c23b4077848e032c03b816702c50a6e2e78e8a848f1054065c65d091a13ec12380cb09be27d41a481030baa0a6a1a4c4fb14090a6e27d8a06848f123427c84fb140201dc79a848d020613f427d8a3f09fa13ec52685d50cae293a0b3c3f107ea119c0cc84aa80ef063c246816700ee003c08184f7048e2c8c14d8af907861144514429b848e003c5558077001e091c5918167000a040c27b83cb145238f422a803d1585091e0b3800506de059c27b829b00ee040c123837d09fa13dc0b38a1f09f228d41d287c1031e01dc1ae810308ce10942518a29069211441fb8ac11552065405188011e5a2a4a1beca29087e11445894247820601dc0b3829b09ee2bdc57d863114761954123429b85360f241b2429b82ce00141b78077053507c60f8829b95ee0f1459241f1878607c20c7c16309f627d408184fb031e13ec32e8a04831f175432b8a0682cf13f427d8167031e0e6c14d8a4d09ee292c0818657149e175451f429b89f613dc27e865d1495059e0c7839b09fa059c14d848b13e10a6e27e84f7031e0e6c4f64167831e0e6c03b800f000a040c14d848d09fa13dc0b38a408693115c22a8af68537063c27b84fd07361234300810305362954151c6550af90a6e27b839b09fa1754520418f8196123427c84f714c613dc27c8103031e29fc2ea8a8100ee11e4007865913a213dc27c864d030a191c177861111c5063e24780ca82cf2c8c228845515f23e1c561416389f6041e27b8a0280ef01dc27d84f70a06280a065c4f909f62802060c4f909ee282203bc07709f213dc2468a08812b27dc50785d51419021623583ef033901de2468103001e01dc04a849d010a10fc58b83c5016713dc4ef4095893a13f427b84dd09c60e6c5208a55087e175404a8b1480ef003c08184fd09ee01dc1eb84dd09c60e6c57c8a4114aa175404ac61f14a501de246809509421274002810306de2bcc2218ab901660a6c03b40b3891e046c71b83ef1e450256281808589ee27e203bc4fd09ee287c26f848b143a017651185d51441003e081800f00ee02540b380950206003c03b8a9f012a040c007807700ba2bc41c98e3f0ec6348202ec09500ba))) (q (ReplayFast.packedGroup 6 0xcfc11e4591998a11046f943cb88f23eba1e1c3cb07850d760f7907e85af0d7416b435986b20d741ed45898b1236d41088d0e8b13083410b8d1c8aeb06ac760456f85963ca22acd00b052115460d58a448a9b06ac811451f9d4e05e228bd0b1082114562f686268a0f0d144164505839a337227ec8b3008e233a27dc3ff118113e625884cb098621ca27bc07f075d0da62a2836889d733141338c7889d3127427844e18fc624444a544df8ca617da1b4c0371eee0da226dc1ab028a04ba26ccd9309b232542258c9e89b311342278d9889af029403f819c8957355c21a8d6089530f1c018836685170a2c62a828b078a30a2251c0730121122e74b828889130ff446b4485806214dc2aa80e289071514664446d8ade391a235c0ff091e11ca222c2bb12b1109607e80548847406c3ee441f8102163c103441d8a4a14742ba441b87623ed220ac54b0bed0f4624e842c8797099c139827518e50f0e1e1826504e234ca1e1cc9f04c631fa1d1c25f0bb10e161c283f6872b146c29485f6872707bc334439188a20f421bec0351fcd0d9670c896e86bf0b7c12e435b8a86145a0b7c03902dd04ee09d84c10d510bf628c85250bed050e0ec81d70a46050a023c2fd008d0d1e101834180f240b2120c53f04810b6e8389078852f0a5c62c83c518590b6606a8f5a85af0d64612429b87960f246154297878e0f346ed428b878e0f346eb41b1841a2fca0a8c3c502a1063606a8f830515041e08381b100d6063407f835b08e611d402781b70527034c8148f2084ef31d469a82651955091e6ac8d750882322a120c02f04320a6a0dbc0b50339063677184eb036219943308107031a049c0db83a91d0e0e9c04e819d0a4608d407e81f19da608a20dbc6650cc2028c1fb871b045208d20c7c5230a3615d20c6c6611dc613ac32b8f2b0362041c32e8c25031a10a405a80ce831b276c4f189d9123e27844ee847d2002105c6f8418b837a429a0c4c219123d061612782a483033c840bb416597ce34541078c2a82c714fc7ec8fa082a30f1c1e18c50829b186c72b413f827e330c6e784411be104fe654844d086e372a09ec5870b5103d678e8f9881e701c433340e58aba15e206ec403126d030610e8eb6813302fc22185bf083d025604a8c7f087e31da04ac457088234ea044cfe50389011e15a82410bfa18ac2eb80e50112025436587810f1e0d0413b8fb30c1a18ec31c8033089214cc04c86db1ec60b6416b8189030e062c09e813f0b0e084478786510da61b542da8551018207bc0f280dd0d2e1a6c34c8e7d0e4a1694264848501e61a0c33385c508ba011a079c7ad0cca19843db40c1806607142c486b48133175c3158241056a02243c786390c7617f43c0860d0a661b2c13b8fb308f200cc06c80e5012a0d0412f82930c021b4414b8f0f03ca1554079818d01ea19442da80c10132199416981b7025d030622484cd01ba40ec2b6409991ca198c45c4095856a09040c040898d9a1b5c821407796ee02b42af405d899a068c361400f8e5a1c82002c05d000a123427d84fd001e27a2002c05d000a01dc04c809509ba022204ac6570a96141c0c8865d1f4a129a044c05d0132041c32b800500ee152c332800f0c9613f40c284fb0112271443780c10129022600280770a96017404c8e3d0026003c0a680890a52171c1d583928133017432b8077000a152c0a884f909fa003c02e84fb1492026471e803b1c5201bc279409989d2197404c85ee80ef003c27e84f900ee27aa0a8d0b900b901de02e81b700ba003c27e850709ba01dc4eb414d836e0172083c4e11dc503065278a3f0b9a134c187865d0be6293412884210572263204ac1b70113141c32e863f0bdd01de03b818e810b05440a64077879a0f1454f406f81fe06ac096405d882a003e00284f7018202142a5800f000a021402e806f020e16cc2a5809507360e540f8849d1d6901760378085000a151c2a580c1012a13dc50880890736277c02e807713f1022604280c109ee00142a5800f801e0f6c4ef408580de041c1ad80c1012a022427b816302ca02143de852f07460fd4051837c810b0224042800482cb041c06080950112001427b8f3907363c4431f83f107ea0d1c2f785f708da06640ca865f0c3227e450a84f70182216c00285cd0c96062c0c2824701b20a04143816505d22122123c06f025d041e27d80c1020d021632d86550bdd01be06080950112001432684fb09ee11e430b806f1e720e6c788863f0be60fc41fa83470bde06540cd80a708ce3e4c28c8a5f10f229dc53c8ecd1f52005473a8f57055e20c44e6406f89ee03044ef80050c2e030404a808900de18fc2b285ef001e12742498085048d030604480050cba195c060850305b607c42a585ee85b70254060848d1d460d92060c0951d4613ec06089db0182025433286570cc21974044800509f617bc2a58547001e07c427082db14c229ec02e807685b700140f8849d0b9a192c0c5818509f60d7c03b8599078a21ec4e78af315ea0c3c21b81648183030400280890cae197404a85ef1d4619942e6864b030a42e475a84ad09c212740078853135e279418784208183001432b865d012a0b6c1ad82af01fe06dc85c8f131d6a04bc212849f2176029c71b40958182199404a841d011213e427d841b055e108a04ac4f909ee282420e84fb0cc2) (q (ReplayFast.packedGroup 6 0x1f3246bc10f02360672384cd531a9e18146a5449989323072341c68100cd144628888d710991446186830b10c1104620887090df238fc288868291bf16cc7e943d987b2104246ec1ab1c6d23666a9827519011b5637783e50da9235e18b89bc81c714dc07148d5824622e6088819c913b01042aa8fd68e87044c092819c8933181c61044618e5a067222fc0c90041061e3a1873f0e461cac22f84610c92061c24c487f8a7214fc62a487b9d763f0a158c2b111de23cc15c896e90e721cc3ee4879866a40141464877810a129a006c02d0d3e1a3400648739242100449447e38a8600cc56247a39d1a1bf2251c02f09451a1610c87a28a8315044b745c38bfa1f8a079cfc301e61a12049c02d0b86024a438c2751b6121be4378c33041e345a437c21104322fa231bc6370a151fa63f4899f0802268a436c40111811f9e3f3840112fd07ce15b81cd03e521ae81e87ea90cf01cc3d1486587ca393a431c2171093085462643a1810a0e840414833829e0082275c4eb04ea099469f44db925a24bc492891309b624a2418c6550669206e4b6896307fe25aa40bc92d124a11fc494480d899a12cc42c4801829e1fb60a580208527052414947e3839a0aec69e47c98e2602e23e3c19302591e560ca87948f8b03f40ce470581d203bc36546bd836602840ce41f383e61af438247c39eea180a27dc8cb0fa623247ba84fa8f830b1c81b42c586320b123dfcedb07b51ef616e878a8f77134c46e43638a8a0d8a3dcc223083d1ede2a28e348c1b0aec2b38f3d1c66183221cc7b7087232f42288ca0887310e421d8caa8f6f3294663405d8c560c0c02e41af835e051c18d81768b331edc495891f0b3224ba3dbd00113c2167c50c47b59bb217ba3d9c8a9113a25bc15c88a08f63068417a90ad1ddd1a9e0d08307215a1a9a3d7c1ab1d7204ba031c3e50086018c208438980ae0e223bfc87f0efd1eb62ad8fa88f57107c74043558a1e0d52288c5130a220d54004837e8f5316dc74247a79ea62884401840114711e8e745802f1f391e86292851d0af115064b5847f12cd09a62a082688ea700a43a98e9100c91e7e10c83d31ec119ce026867280cb00a402081e300c91e761098b5a8f2f00e4078426984d23be23c7c21102790ca6194823c88bb117433a47738a86099c83745fb88fe281a2f6c77310c10df61be8e5a8b6317b452044db835211fc2fd84da8137026c2d882208f132514259893e8f0f131425789488f030794470477d8efa28d451d84b914511df63be84c5095e28da3bfc4b510d612cc433477d945612cc51344b5896a133451b477b8ef6131c82a477b90ce12bc43147759c8e0dbc008851907111dce819884c858b0b14750477198b2083c69145ed8802100c53345e98bda17a4297476d84ea31c2368c6d10f491d7e36887a68e9713940a4873a8e6b259c4b5847b12c9015e02b8734830713040c147478e5a05e239dc1ad02f11ce612d8e188e6f02ac0104733858e3ca2367c1a71b8119a60d5819702ed15ce5bb87670abd15c604b82b90bfa1e22284c0e70cd103de2b985090ae1009e0138064801f003c07b44db857e1b3c7bf42d785ae136a149c2d7052505be16b816e810b0b5c042418185ae0602396c2d71e41051616b81448e4f0b5c82d46dd85ae1b72392c2d710651c8616b8e7e8e3f0b5c7b2471785ae3d9a389c2d71ed1041616b81048e230b5c786470f85ae3cb2386c2d70efd1c1e16b8e2280430b5c010452f85ae14ba37ec6310a151b463d4869383161a4c3688707039a06ec0de87010df91c1e16387b28d27062c38381cd0d251c1e0df81bb1dca1eca349c1bb037a1a4c380c21104322f5237fc5210a4e15e2349c1bd0d261bf60dd81bd0db7333c1078be08dab1c2c20846d397ae079460546d183821ec2366c30d0685170629e85c0870b02ac1c2435f81a20d7a1adc02f06b50e462a0839088b314e422c418581f63c9a080c10103091b2e16b821d03163bd2363c53913151b1618f89d48d87134470446a9889e37d2353c1a111e11a6e34d86a7037e06f417387b48d4f1ea40c581f7037a2f9435342219e9639b411046a7837a235234dc69b0a5714b4290852b0a4e1eaa352c0fd05591a8e33182368d3706f46894697843a39ea348d0952131062e3d7818b045e1e743d786970d221a6c3de46a185da0cb234dc4010f75062e0c586a10d2e1ebc34886a30d361e82351c6970f5e1a4420584030f851a863d7818b0d2e1a443d187c508021f2234dc3ff0f3d062e0c587ae8d33337c0f28d8a8d2f1ebc34b818b8142062a34bc7af0d2219843dd879d08061efa1aec35d20f51a565eb81e316691a4e0f08d0c8d2302b40c5400f801e1db233cc1e5183919ae6db82671a5d19a616b81b301d63da405c466785ae3fd2328c2230469193e50a885b098228222c8c71b1d8d0f2e651877107961642326cb3d0685192e25d84d3098e2a020cfc1a30342067c3f640a3815a028c119463fa0ae2e3a07bc5ff01ed18ee59985de8c73197c32d823886b313145e042d786b20b5c3dc40f7882e03da312cc6504ce31ba09dc30f027512ae255844b086635ea308c1ab02ee17e60cb812e8bb3078424145d387b613ca2e2c22f00d917061f284a91cce19e22dcc5451ef116d613982711989168633284f08b3b00a429f8fd9038916560f18cf28b27) (ReplayFast.packedGroup 6 0x21bc1d5863a80c71a2c05780631bc62e8c29c8f9f07ce06b46774063815e018c62a83ab1689018e20f868b015e06b48428063082237ac67d83b707b1018e4ea8a008003018c04785bb045e08c432a865b0b6602bc000886f0c76084429f821917e207bc15040018d16000414b43e783d2227214bc0af0a7e086459d8c31005207bc44e8bdb035b0f9c0d9895880030a5c20f868b032602bc10c8001035a0ab41f3c1b30f8a384403c823e852f1a2c0c980af05a606cc12f834712b21b1410b821907ce0d7429f829720b10f9e0148e0d178e2cda14bc6b50d5e19fc3ad80671fa62d0a031c08f0b7608bc11886550cb616cc057829707ce018c68f886f0c7607ac208cf9f13850aa601e871280c702bc1f38193083e261c15481ad00c630cc10a8d9c80c7018c0f581ed176d018e7cf806318aa2d1443f8d5480c708546d08b9d076e018a1f3cd67171e362c1d5c5391f3e0eaa14bc08f0b7608bc11886550cb616cc057829710de18ec4e481eb043221fc150c211005235545f84297832602bc20f8297054206b41548986854308642508001842e307460a8b3703de00041da8062835b0b740d68346852f273410c8c031802302c43f8001075506c668982150361023e14b808f007602d405b822f05420a5c047803b0747195411884131a26271478f8510854306f40348111033a0d1c03e87ec852f0e8c05a80b7045e08c47ba865b07ce0a5c619886f1ace08544c382a11b390a5e1d180b5016e023c11782310caa196c2d98411052e272468989871e663a844e242978d3600ec0578a1d00d2214403e87c5130e0a5a208c3a3011e00ec2dd822f0462196c33085071392261c05a80b708221f12283c0b5016e141a14bc95913a20a5a283c911032e0a8450e898712b23d046c08d8b0f02337a250c2171825104e05a80b708250e8e2d985bb045e08c47ba86550cb6198404783a3043212845f280b5143a141c7a185df11c20b1c2f7c1c10a81177e4318c188a0f1a6c15782d300d2199c7a081d70a22141c33c8bd8894316cc2dd822f0462196c7ba808f016e02d41d1803b082704440ce84118caa08c434983ed80d21c5c1f4c80106610e8e05a80b707ce0e8c43783e9043230021f4c9870432085c1508c1287cf107c4e48987054e3b1c78380fd0f8a1c8429184f687470d4c05783a313a208646018c0b10fe16141f2855308210e8e4c3803b1d8e428c78342a19d8e382c6e242979ae20f6466f408f8b6616ec11782311eea195432d8661011d0886763898681bf146429285ee811f02bc06f808f044221bc6f1841f052d088683a901504420a5c20f83ab0bbd0a5e1ed8c250dd6280a047c0df202a41d405780b7016a0a5c4378c331b7e107c10a84a9078e0f6c6ee8d9d0dee1bbc039868f0e16023c2098157066226246f08e810efd0a5e80a9075015e08842a983e7083e05941f482a101c615b43b086b7038e097c1d185f3052d0a860f681e5181a0a845f043e9883e059410783c711ca07b40f289c90542333a1f3c0af20ea08841ed8c2507ce30ac4cd8c3c87cf08541f642219a3e31546eb828b083e12a436a8dea81bf02bc108821904420f9c6118c3116760f140f780de87cf2ce410c8217042241d41f3841f0c760eac5f843e787b630944eb43ab83de3552110c219042202dc05a8221083e21bc0b28bf1006e0f142a980e303da07944e48bd505433c1c02681d70542148c0ce807f07560ebc25083e084430f6c6128a230432085c0578c2f184630c401b8f950a2e1bbc1f483e70e16104c4a989af044222fa511c219042e02bc4ebca2307db275c4a989af13be22fc1f683eb044307941104a23985230ec01b83e50a2d287e03f8085075d287650382070a360dd2503c07d0e8508361068b9c9407281c5014517878a145c74e40df81be097c44a4a07a0ee2e82501cba31742266c5d34a0196d62e8c5d383d998c20f941ec4279866a0cc413c8ffa93370f9428b8f949097404c4c347a59096344a349c6930f4921463838021018a04ba425c99b10962114180885093e30f1c7ca49eb939207ac31d49e9a03e3bda424c8491b5d27565a283b7174d27466e1904e939f086460449cd966a08645c749cb842a3032460c21704322ff244dc2191abd037e45188b51192230444d830501bd1ece46288c308f62322222c7b312de0b0c22249c99a1a08641088be2938f074c010484b85e60c34425499b86160c5c17f899a938b27144de8301132d271618682f31351270e29c8d54937f0c14188831310a126ae7ea8066815306540cd80a9026604bc01c806c933f01f47dd44dd87c213745a6498d9db204ac4c64993836a1afc755898c86fb115c1be498b866a262c19841ad835a0cc24c6c55d216d1c960778724922324441a3498b84f20bb24c4c3db09e925fe1cf83f480af015c1c549599c22075a20cc5fd0831141e47088b5119e141c4644957858e37124a5c17f08dd25262298438901f10e422b8dd48db3069c36786490db1201e40383ff101d24fe24e8b4c9277033c76644e989ea13a41ed4937926e114c22a8d60926f356c22b8d88926b32346c484431aed249e10e818b03fe0b84383819c924b0824294825c92230b840ce47098e0e1af2304c709122236ec3048dac9223181c3058db091e306ac0bb48e58062038a471c9f90faa215a046c08d0116))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4049809720d502f60e58b771eea02f2158c45708863642154cb5103c631720c2c0ef01d20082049c65b012606147ba901f1f0a02d405b80010a560444390819d09ee30941ed891e830b04a4049865b0ab615ec2a38f85012e000408e84d91245024e0948092817b244c47589211ba239b41a14093830a3dd432d8097000208c411780af0cc20abc04d8f43102e338c60c901d023a0a741d88655193234b44898929106a136c49780bd068a13140494185825219841178b77016a02dc32d8097000214ac6718817022238dc39081850d3a149475a81f3819e10b20c2c5af00fe1c7c0698eb4826b052c38f409b922623ac47f892901362482095c0011115025e000888b012e141c000852b046208bc2d9865b055207cc0d9812b07621bac0c283350c5e195c0c980b91d92027c23c8f891dd60f8484384ad0a160fa43b486f5026a0b0416188f2826b1bac7c48134825706cc28382a903e608bc15880fd02563b24185809f1dd63b1a158c507012e0aa40f985630cb60004118822f1d860ac484381930d2a3b241e6847911da24544998571120104d634a9087026a0e1e0188e9c83e70aa432d80970a0e02dc05a822f1e123f840f987c51fb63b92154c0970a0e0aa40d980010a5608c411783ed0256142441842a98cb6025c28383870caa08bc7c0823100020ac40358069016a06cc295832f074a1dec71b8661102e42620e6cc07079a36020c2c1b302ea039c15440978a0e06142178001039a141c32d81850ac606cc44b8231111214ac3e0880d012e0ae43e48884812f0d0c3728783012e3efc442480d8366198420947c18002225c11888890a5608bc05b80b51e121f0415c88850202200461283db11191f06000822f1e1202d405b852b212622341ed880d03e507360c28507039a10be7c28f890dd507360e68507000214ac21741cd839a061428380010a5608bc05b80b51e120f6c3e0880d820220063e2807f0e3d0ade839891b056e24123e0c18503e71984000822f0462158c0f941cd830a196c28380010a5608c411781b3039a1f043e4c0fd02563b2407780e90e260c2a3e0c9771d8604d484383c5123d073632d81850a0e08bc7848ec7045e3c240008231130e424c4768901039a33544068bd68f570a5c3b44135826a2e02232cd7f03de2e220c2c18508ca06141c3c655000214ac11880b7016a01ac1c344658caa08c407e87c109f1061628380010a560614217c1b30dd603bc07487c887db2da4345895887d3246c76e894c830b0614089806b016a02dc000852b0462067432a83ec874b1cb41f441858cb6141c0c290830caa198412f80010a5608c411785b3016e02d47c0803b07da38dc40b83a5212a22da1d2cd7f180e336429c8bbb0aaa07947de41858cb6141c0c29083045e3e0405a80b70caa0ec433080010a5608c42d9806b07da38dc40b89871afe33641108d58830b195428390830cb600042958231016e02d40c2806b07da38dc3d580df1f4d061605a80b70cc2196c28380010a5608c40c2806b07da214471b8e5d003a205c3d5890706f23e9c2d783a50a4a10bc1e584648f57198400087aa83e7016c489888b11d624a40f988fe8f8f07ac0f08b648f573dd480e46799ed610ac7fd4571839a15c2154c0b905520f82283c6550cc219e423c82310a0e0cd416382cf06620abc11780010f8e2004256883b0f5609e23e3c94f1232240c41e894d0832250233cc1b30a0e2f1c11880010a561f1c0d980b500d60fb445c4507855e000411886610a0e11e40948121109619e2420c5d70c521932283c0010a562104283484b895a20d2420c1b3016a1c5c45c483592262f04494480d878e247a400cbc111fa246c48e8917205620d2283c1930a0d12e625c894688cb24c44a0891708ca3b72007c8b31156231c462800f11851f5646788c9099a20b20dcc1b901711e0666981e51a9d1dee400874282f71a6c0bd817d00721cb239dcb9903de36ca391c42b07950c2e34588d685e70bcc18588408e17133442b46eb83263ba236acb8b0d8b07bc6c246798d161cea327c53718fa15a2232cf4b09921b944c88a610e461192283c1b31d9204b42848bc689f30cd4198824d849a255a250c445146a28a425d8868888b13e43bd441388f235f447043a393b60e8c4f1441199aa07946ae43d983c233f2041c0830e5a053c198409b839a026a1d1c47f13bd0e1e1f687c4841b22a422241ad842e084468841658c9e20343ea8860804708345ba40018cb616ec1178001004605945bb81ad210a3a540d980b90c7602bc03386810ec2347c2d9902f0a9e38b20d6c165045e00045bb8231035a01ac1d1816583660004117841f0b5e0e1c1ec40238b7608bc0008b770b6602bc011868b02ca4044599908f0a663a540d989ab0a9e0e220b2c4110047196c117800116ee08c41c38be5004600ec2094023870e05941c38be50cb608bc0008b77046216cc05784a1120e0f8c28b80230827104c0d644a18cb608bc0008b770462128442589c8894301ac1d14411845e000420f85af03660f6634580b90712148c77b43878002013c05a80b7045e107c2d7869d070e148c103807d1c6d0eae1da8c3a854312a41e390b2844300dc2aa8220852f1bd47ca422183ca038a0d6c2211391023e108821716e1018e12f85f2800316ec11785b3015e023c00080631a3e) (q (ReplayFast.packedGroup 6 0x249c1964055869a02a41f4813300aa06d420984dd111504ce337823c8153196c09880a90356000436880eb0e4e0fa475588dd0c1a015447087c7132a3a6444940a98cb602a402a888b00aa417c4ca40a98cb6015444586630466088c09880a904fa3b9409940a99d8e0154445805501511f1e09880ed00aa0fa475588dd11c2386c3e381430cc608cc106821d1cee2e246bf8cd91b0214cc014855500820222480cdff04323122449c88d1126101c3e847c787d219bc48087c707d20154755823d036a179c1fb908092031f1c07f8e611d9208f23e3c65b0f2316ec2be42b5912e221415a88828c1b0154000886c88cb233445582b511450fa60ca87908267015482f89871ced02a626e87ed07d2239a02ac4650152189c5b4860d0262386c0d580ed0266137c02a460d8c1a08cc054813108ca189c5b482231d561f1c11e90251c3e0bb4329833120a6072a3e3c65b08c902a630684651d5602a42ae82bd101502a630687c70152000448440a9846602a411447c788ca183411982250cde202a306c65f08c9179e2ad8056856f0adc4dd82c112bd11963068465016e1f1c11985e7044627aa3e3c60d1cc225e4232460d8afa183411985e71dce088c4f587c711d2007a3e3c57d0c1a08cc2f3822313d602da13ec27d1691179e3e380b70bce421a306ce61045a18344bc87c6866b194c19a45e79202179a100c2010451241616082b312091f1e3e390609237404c76a82aa9233232c3e9840b119122fe45f87d3080e2322476c0b10fa5119623281ed11d92456056822890db1f4c43688c88a2f088c0a18233058a081428b8202921f3e1c1ed41438446050a484c233047a0284114490183c207ac10c8b309183112c2268c9284d3323c6ae8d8d04d234a22bbc5470aed1fb646089cb0fd91a56066825c82ab0b8c0aa45e784321a522f0c223139114362f3850d0bc1060e2cd818291ef08b45bb48ed83d62eca475c65904792396130826f1a7d11be237871a91a700043f2446f9caa25f423748b9971618c45c7480b8cb608f212dc0cd04b51fb65fe82191aa10b9e17382e903fe1fb211ac80b13f108ce11a82328c4b189413282751a0122de75f87669153085462a489d989608647014875a09636e2424c9bb0ace26e240fc9bd136e12cc4da480b978226ca2efcf7d212225c226ec8490432177a14dc4dd07b505460a8829b1ba60f3461344fd89fa37e421b8cca89fb10d42278cb887ff13f41ff881f080629521ffc3ff0816202a361c6c310e906c65f281b083e3148c0f8482383ca36ca11ac00104691c36066870c8ae3049c3b3417382e605b40ce44fd90462a0c2008a58887322ac27e88cc884b109421c84550ae1137e28c852509bd21fe445892d0ace24aa433cc8f04ca34a21e8cf470a520f42068d031019b0344066819c90c725bc451856712d913ae39184ea909710a41e5480f901e107a04bc0971225139e273817c8f7f148c28d85290f7d20d646788b31192017441645798a46146c2bc480f9ea2169a406c4c7098a21823e4c4e907c11f067318b588f53411c4ef479d87b624fc1f046bb8d76216a187c30f132d1e3e45f89e30ace27823c0cdb1193211546d547418e8209c41318c7a8e8334c41328c9a8c1b3c244c945ff8bfe1832375c5330f51060634d8180828b06ac0a242f385e61d02049c9bf01250bce18282f2899714fc3c744b5899612d2363c0310f39199e24e83d70a360eb400e851d08590a9e13a86c682c708640b140d381a642f2082c2a70209165623188d28aff09c41398c92886710cc64184371aad10ce219844d19110d7e146835f052115c621e89491b99145e291801703b514266ac8d65180e36042e08d6c8417082c78e8e528a0f1a6c38944f797020f4c5c744db85ea26a2217c3c110cd10966ea880f1b8e10e21f4c8c3090223321d4c84312be0c3c4b84359922624b415f88f4857324b448982b911fd0c2e18488988127024c813891c857b10940d98e110d7a076a118c28d06420972117c07f075104ae1f4812e812338440ed40018256198411880011226195404840b7924624a4240892c81230244000830b012e196c0488231045e000405b8359056f0af4161896e816f196c0d9809105de000429582310cce03b472282b7016e253c17b8f55121d02de1778bc1095a02da185c0910002025c23c809105de0004295830b0366199c076866902590d661778359129e251447d8bc11d7a2424256857f0f0d0d6618488f906b223da185c92f061223d2150d05d03de165205bc68b1ee1025e497830f106d024e1848307107d0246000888b012e08bc04881b3016e024c1f68eeb013e02e204dcfb11725024e0498091016e06cc04b822f000216cc5bf8d510136078c6698f89131902de048830a81372dfc6a3802b0a7a0f1474e86f11cfa3f8c729842e8123196c000823111d2024c04b80911f0a351c01b8d510a7a424c5fe822f1e1202d405b80010a5608c42d980af0a2e247c15083e307b613fc04d88010f8a034477240918cb6000411888e90126025c000822f015e2ff46a780911a8e02f4783851906e902461e380310a6e12a437b868f01223f0c039842f9a06107c6a443ed83d607845b043e98c360a42185c0970126072e0e581ed03d62e6a0e5cd4f03de2dfa05ec78103da078467340938b760abc118822f0002) (ReplayFast.packedGroup 6 0x11e0d98047017202848504047808e187c36a80478fa2064c77481b3017202840239021083e146c0d9890f029d011e0d980b90142011c048c65f0465011e0d9814f0926116c0d980b90142027c04e87d103263ba4749868b0466024428c85230a4a149c4878725075e3e1c1f08ff909c63c8c03b80a9069a2da43a281b105ca011a048c1b3000202bc1c4809107022da444746d5800215f2062c10f037a031446b8833068d133e26786d4870327ac1c04883a02642a424948679146230c46688c90e9220b2341c0010cb224221c0c87d0c7621bc3418380829708740c5814a90c30b34440484d91c608d2423c07d019a0b8c49247d1869e06cc440458d80fa0b8c2c6825a8b873b14426454192de218c4ad8967114625442a085c2808f011c44144138826222a173c2e705e715f410687d110ce3494179887e8fa315f443182f51a9d0c063e888ef10c20c0442347d18fa224ba456c57d0f1e22b41be48e7800202bc4e4881b09f60acc82248e590fa2724734899491b302d43a148b187ea020448e414f8002053a438c87111910df66ae8d8d1af20df4647489f83c233b21bec0bf06f90b7e1968233026a08740c541c984ce07220a5c14b05a5053e74983f882970cb40a5814f05be271c15642f385e60bd2188c6bb0622394244cc24f0fc120ee6c28c8f02ba302a2f7c627107623842f788169077206c4728d268d4320ec66d4133846604cc3504703869608ca341c6830e05055603e8154910f18842be442f989e381c2178de89103220405c48858ace2842440c0a10465201e4038dba90fb423c68f42e78d360b9c119483b83c233da260c83b098104d60a7813490e34194508486984222fd242cc8fd1782240a415cf43129512f653584bd14c51dfe4798bc111f10be6166823c808f221c44c8885008e225a0eac31105f220aa082c1d50209117e22f877f10d2220425e887c90472d440f78c9a9023208c672480799363aa46d348019b62368c2218c988e0b12a41e388588dd706540cd8705025d122e2458290899f07ac0f68bb48977072c33744b78cfa14e47de44b18962132453244b5898612dc2678a8088bf12d425d442f843210ba100c3cd0dd502960528200837f06fc22f4083802e020a095c2cf02551f860d988008fbf25ec473464b80f2281a2d8c83b0c9620f2260c94f128e130441e44e1902216c440344cd8afe1d1470c4161899a250206ec4e10fbe03743f0415f905205840af8bc2908b2f346298443188116c620585b085f70bec44342f386220bcc17c8844905332046a6815d17f915c62b8891485ff20a444182ff113d033e06a8427085a042411380ce90432ef43a280fd0aa115fe410857f11b121660188c5e8f97069c3e5482184da09ac1378c9e887f2e445c0843f170d16d6066825489ab16d441044bb89aa12ea425c403144120864388c98901325244b647f7809a29423d4c76716ee0fc2204c7a908120ff452b47a990420fec4044773886e113c6d445ed997e38042218dee89b7029c1fb40218042029c4bf44d193f6159c4fe44bf802a00e442544bb947612fc54042eb85d60952202c7731c2a102420287f68943128442989d909762772250c4a113ee12fc42b44a1896e134442c444583a60b4a1fcce130f5210141fc4257853a095a17ac95d12be0bd4421430f888a22c42504177833206540bb43038bda136c18782d5060617b239bca1b062a217a053c0a70e6d253602883f685e30bc442347739c2e27820e4cb390a8607247c687728d4b1a9416949498fca102c4b5417182e205ac0ce493f8786206a17bc2f70c99136e26d89bc8d873ec46ca44a1888a1b0c2504931835624c2499c46b1caa0b4a458c4a1096e134443e412d9162096407c812c926305f47608bbc8cd719ac13982631a8124860668258923b3d444be891492371c44768490b98da1692482c525177a3712477c2ff062e26a245ecd1b1b9232e421f8ca68617196c18548a78d9608ca450c663046522260d58ed902f1215642d840110a91836278842486173b1c1858663130d0c2e2dd830a8bcb1834445459f8b3e17923d8c8530f622672288c4c717810ad615a890512de0aec477442385820acc4c7408d811a30e204bc511012d02360468422861b0f1464e430b96d20c32182c30511060c2c444489382e613d231ad0191b1e18d46c3486b93e61ff42008a14881f103c27747d1906e0c0c4854023811e008a1d4c5871031024e04983a889ef13dc59a476f8b0e1dba242c86b136d0c3600085b321261f4c3e884850619209e2aa8b5e890b02c45c0848516bd0c3659a8bff00560c345eb47d1971a02c4605430d8aaa0c322cac0b10fa10c3660580e317fd0c1618688bd060a229a0fbc82703ee20aa189ce6509510c36189830d1141118e2318594903b34146af423184620a42255c4ab1b05206629f8fd9039120565c88275169d12267108489102a11f440e481384de09845be42bf80220e2a15bc2b7116a228c15f88cc8fb31fcc4fc840113cd1e8e29f87a3038911fe200847f090211ec5264489890211ec40c447f9026100423f8a3e88c7118c24487d88f8f39240e2466f9ec2351a0dcc2871d49015602a83e90cca19840dc823c8c1b1f4c043882c8827232c2cd88ce84fb413460540a98abe246a02ac3e90cde02a411e865f00aa02a4841823c8267))) (q (ReplayFast.packedGroup 6 0x3c1c389871f0e42397403f807d07ba08cc34185a0834308cc32f8247025a08cc32c8665027202d472e80e90216097c00080af0da21c7c390807f09e20f741dc81a08273091c00d812d008e06cc097873301f204e41ba8f8b0a3a0a44146825d063208ca09cc12d048e06cc023801b000202443998f81025e03fc07c813905163f3c0db814b0cca19644bc9095082604fa145c723051904e646189fd13020aec09c4247825a006c0358069008e06cc000828b025e091c0cb819b01fe03f479583751f16146428e852100ae248442882331e6e19942f7428b825a01ac0d980b51e7d091e096801b0122091a13bc001015e425427d42698296419a123c047036604bc07e8f8101fe000411981f78cca15044bc81f709d619642f941f79186108c09c41f389e20e8427a41b7825e1ccc07f8f81130e3f3c09c814b8866091a09cc8c312aa0754282898081bf26bc25087b0810b09a443181d51a4e230413b401b800204b40a582cf058e0b3408881b70d7a01ac034821d0316021409a86a705ca011c050801b03e63ff482982af05160a1409c86572172037c2798ed312123e2c14d4139827225e40fb8dac85cb248c42b89fb13fa26044d989f71342279c7398005067617f431685ad1ef50a2e023812d00d201ac08e814b022206dc35e821d03160b1c09a86a7059a02840d9801b010a07cc7fe82cf07963cac1ba85190a3614747698a1f07ba0a2c32b83310e1a0a3a145c0011ca225e4145864309b907ce08881b303e641242928fc0836f052c1668232829704b40db814b0142044435e821d031604d416586a705a20cb40d985b50cba04740008619127d052e0968111036e1af410e818b026a01ac0348085026e0284157804703660004115814b05a6414c27182e505d217cc32b82f1036213742c68651021225e2178c83711ea24b43a4892885d3044408e81b3000213641ba851d03e6096c40083c310c613f2172c923038225920dbc1b705a208ca0dbc12d0222047402381b3000206dc0cc82330e061b441648665026a0d1c2da81b105e10a2e27881650bda417c65b8bec8037241c34e801b0a4a0bd20dbc12d036604440db412d808e01540d98861025904e641688c31192417c4e9828a825b0c1c02381b30002220474980b903261a2c16482d10cca08ac04f812d03ae0ba4172831120d60e24416813911650c1e0d9834b11010ba6174834685ff03fc17ac1f308e50af626f82bc85e718542be42eb85d20baa178c87f11ea02dc66042eb85ea170c18382f085bf10742fa412d9e1604b4064852920420baa145cef1116907de06688490a2221c20ddc5191f0d0686187878f085d05660398632819b20b442f856710b9011e02380b502b2197c023806b00d20334295877b02b212442478129000208cc0d08f511ca1068648385910d4d033602380b50199055650f814f87b60fe2066c69302b2197c0d9804702b2044c390806b00d21dec3a1811f025206841d2814f051203340aa87a4829f124408f812908f2053c1ca87a50c9608220a7c57f029d0686329815982b2199423c804702b212340d0800110fe01ac03480b50a561dec0dd81b302261c8482487430afa047c09481f70cae0e9416f88bd0be6037c14582891da6247c44c83da85bf3e2c17f857f05ea201a0fbc479008e056424681a1000221fc0358069016a14ac3bd81bb0366044c39090490e8615f408f81290cae0e940fb88bd0be60a2406685c91d8e09720fbc047016a1d0c03481a10a5601ac0ac81130cae0e943bd811f025206cc718852705fe147412d82a48377250c4868891122e20e4834893c8343056433281a1008e0004328806b00d202d40dd874303ee0e940d841f78cae05620d0c1590cca06820eac4d11185068602381291d8e011c094806b00d202d4119821d031605643a18657074a261c3f641598002011c0948113092607540d0887f08f2047c441806b00d21b4405a877b02b2248c44587210afa19642d884f10d41056643f857d04660ae43538c0b191e26c435d8b4b02b205740ad903510b1075605a81bb00d21c840ea81dd12fa14940f9847683ab06ec0d98e6b05b203343f0857283431b4402381a1045602d43a18129110600042be811f022601ac034847903661dec1a382df03aa19640fb85cd106907560d9822b068e00042be81d503ef27240f6887c83ab00040d9822b068e1c8409b857d05e607dc0ea887c83ef0a3432c80d50c1907562da81d510c618940fb88c90e922332179c06b1c62272428e835f08c90b7e0238113036608ac0358069016a1dec1a380010afa230c268887c8343011c05a8129110601ac0348479000208cc10e818b0ef61a9c16f85cd20ce2d2c4d886bb03423bcc3ef86131fd622142fe88ae85bf011c119806b00d202d410e818b0ef61a9c3a1811f0252000426385250d3a3c8c2e5828d05be0bca353c8b71239131e05a81b30002131a293c04700d601a405a8233043a062c3bd8743023e04a40d980011f1638c428e84c786be0b7c49082f283e706cc39081f285b30b6473542fb85f6131c262883e89c7138c45143fb930e097c146842b05b622b44fd83fb13cd138e45a882d11861a9c4634389a0d6219a1c0c91d04650bfe14882890a963a5a17dc94f09a620f20eac2ff03aa0bec41243118622206a0a7c84311ea257c4b58ef312c9) (q (ReplayFast.packedGroup 6 0x424013801b03120dec1ed4109804e31fc01f8cd103fa0ec40ea8b7d003610341bd845b021234d42a2836317f61bdc37986b70e5207cc69581291a7e35142438e8b0c02097c6ef83c283ab07f41d88c7f007e33440f181d51a6a07fe1eb8bfb1a8a3504058853f04321f5a0fec18916fa07540fbcfa31a69075601f875319a106267978d3517f60f1c0c48d4480bf00cc251868704a6017a013c5bb03aa34d40fb8d3718fe3e145be80271a560a3413688a2804f00fc668804518fe009c12986af03fa14fc6a241fd807e33440228c7f0066071c1e187030696087411e81cf015e19ea0fbc03f19a2078c7c28b7c83ab006c0ea8d4483e707846f641d583aa08645fd41d5807e33441b48f2503c20f0c5df8d2a807f07541118d01043a351429f803f16fa013400d8a511a6a2fec0eec3131c7100fe5fd81dd007e350a0f8c2111a8907766a281d50446340410e8bfb1c7238ec3b1820083ab08cc0ea8b7d1f020b246e241d583aa350c5bb8d3703e230d41c986af015e07720f8c1df17f507763ad81dc83bf08646a241dd83aa350c0f7853916ee34dc46f823683ab07545fd41d9803608da0eacf0916fa00fe6a2853f043207547758091007e34ac0f580b10cd907566a2821d04463adc68040918aba0242036c01b00d90216058808483a33e1469a41c59f42058c357850f1f9106f633186a4806b00d40dbc03117a5035e07380d683673ad44bc41a18a7e1f1a0c9c6d1002a00643a3418b86de391c28c82be83031524072406980d206720bdc0a91eb504f67cc8f1d027905c601c812e82ab336c0f686a0829f042c0a2406b948a01aa0a5c01b047904fe5088bc1137104e644d8bfe826b161c0fe41338a8e1ed2096c5470c3a15ea083c02f0389037e0de870701bd031608780eb01ce06ac0de80df002e01e40a280c481bf082410386cb0aa103463fd808710bd033e7db894d03bd02e649587dd081624a205ac9e708061fca059c015003201b2052c5170541027e31889fe813b192430740858b6e0f9a03fc29f0b1a0672035c25b055901a6234893a808f15540e8401b8036027c02380010dfe1c5c03480850166027472e81b31c6e01ac2be865d00fd027600d81b303360274388812e810b006c00080470dfe027c38b88d8808f027c0358069003606cc042810b01ce011c0bd8169016a3972042c0b3013e01ac034801b036600040c080851eaa0c9405a8233043a062c38b87090e861f1471b801d1162041c48380b91f1604e405286511ca226544e4887d03da1eca05cc627027240fc1ba4085813e01a40d9801b00d602cc000808506ea3e2c795851d0a420f7c38b874707ae02d43a187c51c6e0fd449085ee810b027c03481b3003601ac0c080b3000202d404280b90e2e1d1c3a187c5033a38dc322810701f20bf47e781dd1f4e1f0c8338269027e09dc2cc87b30e6a1d2c1ed82b3169a239c47f40b98a4214b40c585f7043a19641194085813e02d403481b3003601ac0c080b3000202e4097862701fe03f4042822b1f0207da042c12f01fa189c119820d043a062c04288508173027c03580690036044c3a181730e2e0a4c212875e8167027c0d9801b022202d40ce86d10e2d02862228232813f006c0d980b90326027404f87d10da2246a048c2330592076203ec9c1081d011e0ba850702e1006e04880a100fa01ac0348047043a062c0598e5d003600042be87a105fe10347a885790cba3e140aa40b38122006c03e8047014208740c580010afa1e8417f840d1ea206cc32e8f8500d601a42b7879b016621441148081029d02ce00d807d008e00042be81b30ade0244050821d03161e8417f840d1ea2197408890032156187435e8921026a0cb449f409180360004041c0910af901fe20687a112763e1417983cb0f86419a03ec04700aa006c00081b32006220200dc047036604b4034806b003601fc10e80a1031621440678f8b0456020c0858e5d09ae04d403e87670c4e000482980df0cae0e9430481b11259020e03f80a1036604b4034806b008e006c10e818b10a2033c795822b1f16189c1ba851d003a000409780fd11620344148823110f2020c1eb80b301bf239472840d1808e06cc09780fd032e189c28e8001124204cc17340cf836604b4034807f014201ac023801b043a062c42880d104be08ac0a5810b1cba1c8426b813500fa414c067865d0c4e17ac14381f302ca0ee42c486c2819f011c096814b021601fc05081b300d201ac00d821d0316214426b87671cba04d439080d901a208ac06f8251019e06841408dc48343011c00081a10cae174c85c41a1a0ce420484b84aa81bf261c1dd83db01bd052e03f80d1045606cc0968069014201ac023801b043a062c428801d000204bc39980ff1162241c09c865d0c4e17ac7e780a50ca207c436e81f310ee0f841d340a5843a062c2b080a50bd104e64c381390b9a3f3c0a581d5118627ec4fe898113ea357464787b70bfd04e64c3825f051a0a2c1fd842b03aa0ec41be40d1836604b4034807f014201ac023801b043a062c42880011e7e04bc0cb80fd116208ac09c865d0c4e4204068833505d60af405e4139808e06cc09780fd01fe0074000820d010a17cc7e7865704d1021609780fd01fe007404282550e4607fc0ea887d124501fe096806b048e04e408580e903423cac1ba85190a42) (ReplayFast.packedGroup 6 0x3ca17ac53709510ace2c382b285e7029c1f942f197320f5c5cb42ed8d4e08ca158c2b11dbd01ee03d86a908aa10f46f940d38036087c0698e0e85d71e0422784491b6d0ba62b387f880c302c401286810d1e125c03042e79c5607ea172c219166d0b2601d8296857f0dd428c8fa881330f3415f83b10792313c04c8c43024f199c71e8013002a0f4204cc3b10132040c62b409988362f3c01983c9189e14fc15f83b104ea02642218495024e21f41cb86b50d661a7c3a78e590b2e41b204cc2750a7616fc22180990e3a1c5435b87790b3e0e5a15fc3cd075507ce0cc81f2857b03b441040f9898612c206bc0f901ad06a60d4801b0f950ace29e890a854302bc23f429f83d61b1213bc0a91e8509a64b5896310361004469425d807a17720dbc439114505864228161006a10f46234161887611545e5415f82be20a4604815b1919038e41b82fb02c22512070c4ad07ba117a048c5af0ece0a1a03dc6a90bd900d666680e119562f4c3cf8035199609dc0488b5c806b33340708cab17a61e7c1e982191f6200d40f781ed03ca2d746498c6301c63e0414e83c3069601ea071c0e11956038c666853d17a60f4c1b386ed1c7609a2071c0e1036e32aa048c1e303d6318c0488c9281c3038400d80e317a609dc4768b5c81c7038413b8b5d0a9200d40f180e518c5038600d80e316ba03840718b5d199607943fb8c6281c733345e98ccb011708640f78c350d5e1d6c06340358116333401a8b5d00022f4c10c8594811700d45ae808b03d6324a045c08b199600d45ae809103c6318a045c03503de2d7201ac00104ee332c01a804f009a32bc631808b03ca038201ac035195e0a4c0454035800200d45288caa806b2f4c01a879f199900d613b8ccb0a7200042d981e506f6318c65580bb18de038c01a8ccc81c709741d88f2a811732ac01b8277199614e400085b30aa60a7c7e980e30ec21adc5e887d301162f4a14fc5b304ee332c655855306f214e40f68c9304ba3e54377875b0ad218040948111198a11d402f425d84ba32aa048c27716ba024410e822318de333475b8bd2853702c44324297809a01b2149c03b00d90a2e30f862100a9031e29c85b7079a031c0b140e186f62f4c13b8ccb195e038466642878d4608ca01ac58717a600d4109890a84ef3e14655825d1f0a32ac666827717a60a1c6318f09017608746378e39052e1b02143c01b050e3e146558f6103c2324c2dd908884ef09dc1f18f851956151401b8caf1ea23c241b387c118c50a1e666821917a509de7c28cab0a8a00dc49c8caf04ee32cc1d983e506ce1bb437c8e3f18c23ee463183d518dd09de7c28cab04ba3e146558939195e151401b83670dda1bdc37886f90d1e39f46668277025233141438c6316b2117465e8ccd195615145e9828b18de3a1420181d485171e742d342879f0a32ac01b854506ce1bc473e801b009a3cc43398c6f04223f8c7d885b3177e0f0a13bcccd1f0a32ac01b854506ce1bb471d827718c63c240268f31043a31bc71c8bd284ef324c0f0879f17a509a6111821d1c7231ba12ec3c51999094e2aa84b6848f0e2c1fb4195833206540bc42399c7e1be402183e506aa0dfa118c229046507fe31a8d531a9a18c46a841af8f0e12e44a7419380620daa00bc65b002e06bc0a5414f844a1c0a03ec2d10295005e07380eb002e0b4408688a70aa1015e1e08e5300e63e6a00bc147032606ac02b80e701d601f400d86d1002e053c31c419380ae015203ec6d10e1e1c9a03dc01b0471015e03d849100361b4402b80e7028e235c07580a70fdd015e03d8491003608ac02b807d0636202a02bc01b03fe015c7a8863880af08ac03d849100ae194c277405783fe123c0a381ab00ae149438d90a9092201ec0c983490c2e188c490831f052108ae0d5814702f1064e0a3842b138208ac0c984291d9a3fec770852500ae203a115c42b09de1274176876707e2015c291902107e907fe03d849103fb006c3f7407b80f60c6c062c65b029501ee0d58efb028e1b4407380eb11ae029c0fe84e5018a123c075814711ae039c36586d1014e01ec78f40c5969a031428d890e83fb123c075814711ae039c36586d1014e15d403dc17507ba01ec20f8679075e0f8428d8f8683ef07b420841f3832e24420f8cb9104ce2de20efc1df0432085c5ec41df99d208545f041d5805e083c7e141d183ca03820e7c5870ce23f8a0c4c25f1bca15fa0c3c47b082e12bc0c38f02821316fc2f140cf8e363d440674095832a3c1202fc66112f100fe0ad8836804f2fec0138d43007e33440f285550a72017c2b687610d6e3e846a2405f804e350c2db8d44804f00fc668805f16fa01040f18027021234d2013cf89004d017e0e88027007e334402f81e1023a34aa02fc02700be3e543768e250df200e401f8cd11ec2011469b8c61039e34e410e841f03e23402022c01b043d009e01f8cd118fe009c0c48b7d00363e1469a8545089a025469f81290f5a34ac1468d3703c209b46f68557008a1f94356889507fa1bea0c4c03f19a2078c02081d5076206247e58d34831307541d8803f19a201040f18c7f03be34e40c48bfa83bf0ec401f8cd103c607fa0eac1f7007e334402081e302133f2c02fc3c51a89009e63f803f19a2042469c802716fa078c0208bfb01620edc02f41898162017e0ef805e804f)))) (q (q (ReplayFast.packedGroup 6 0x36042db8f9504421bc466c8e7d060e342405d87b90a11037600d801f0b76266411e82371ea2199473b80dc818702cc3cb40858cba1fc2012c0250a660212058c61505bd019e7d18fb5031605840818f2b08da31146fd8cbb1bee2ebc06181ef0d6a19fc05880668317119c0c541a184220ea20b0c10306de391c23687751f6a3e8c7958e0d0a3214c428e80111fba0e2c233828b054e06842db81610116082a0b0cc4102c20f244ec41a1854e06840638b3e834316dc0638c471796030c13a86b10d5e094c73e875b17ba15b428781a1042202ec5f541a1838606842d1837f0c5e305c1f7850311250a9e6218bad04320022145c015051607bc2db81e5167e2d541538b6304320f3405d83a916e50a2e04c8c4319722eb46fc80b104ea078c3428cf100e202ec68c420b97562ec410c83cd0f45077612f8738835f06bc3c4894081c32d3407041d186760cdc19c89748327123c76640f58e021b6a044c0f51fc501ce74286971c7101065e18089191e01045a78c9100e6320c01d82a9190a074414b8c5a811301045a780731f0a320a020cc91043214fc0ee8c87079a01cc6418193191e152405880250416319c20f821d0082088c62d81e3201e22341eb815e8083016c1748c5b0082078c044828b0a9e15ea105cc910a7e0f340398c830326323c2a480b10d721a2434781e30ed6316c74285b301c9077664883cd0326323c058802500e6320c29f82190416393c2d983e505fe32120c9c08b192101ce6488bc3078a064c2db8c8f1f2a1bdc35b85b3003608dc10e823d06c208640ee8e8b18ce01cc2a3899900ca199406e42878c2a15da0c9c1931785092e1e282b28327064c6478c91043216ec495419386c20bd43788e7d05b6324410082870326319c640804d04360e3c643808104950b6e5a781ef0a6e02c41e38ff0850f0bd43788e7d0402319c1b082e90327320c1108c5a8313006c111828680e7320c01a85430afe009c12f821907a60efc63382dd0f7a3afc16d8c870eaa01cc2c286f1032639f40ab85a90c5e06221dfcc8307a6086401a85430afe009c12f858700e20efc2d487630ed238ec37a81350eaa0b543c582da877f097c31785db0d8e0efc0ab82d506650ef61de84f487e709ec40a4009816214fc083866d0d6a00242d543e7832217e21f1cc3f071d0f7e6708d8c87ab10ac809817e865b38a401e85c9065a0a04276841482df006c36880ff1afa3ad4097804f1cbe05ba1e8cf8b0c4d0f3e5a28217166d0f2e368802087831acc2898e6e82cf0e6c0b343bd917613c20ffc1ff11f50ee60498f1f0bbd09ee136827a876f0f4c2dc43b38c361954065434190aa1f32101c2250405043e32a88ea821b0434085810f00a905160868144800b00143a640df83560d0406f4359818a0d621d7c6551eb90eae43980011ca10c8e1918a1510b6134c4fc4323901a1c2c4ff412d97520a042e4832d025a0c8c00b85f280d3127c03443a5914207621d0c01b1cbd0e4e5c783cd16690b7e16f85f28713010c3b9880085d70bac021437f879a0ed461b437d803642921b5c21910310d1e1a381f682e303fc0d5831102e235f216fc65505bd0d7e75f83dc80f70d7c03d8cb70069009e1b5803504ca009a1b5c2670ed90da63b1876b1c761adc71c8d0b186a2dba1afc07b0bda00d421d8cb486930d2436941f7882207dc44f435583c207b467d434983c207b45ef4347868e1a641e986d2868f07840f68bdf07a633ea19ac7f31246021c42b40cb9fc2032a196c2811c4d0c967f482088627006c48c427b84de00d20cdc19b2071031632f80c480ff188413d811900fe09ec1a782d280ff27a403f43118356118216bc0fd05ad0c3e1e78b52855300ec022418184c62ee2096c9311c4d03ce7a8823280cb3d4420f83f08087019464d802b192a2f140218f8516a1010e0328c9b005632540218c970b760bfa021cc9d03023e840f58c8100b60aa474580651936010c0968c688087010c1a980b1193a0f340c08fa103d63204745825f00b60aa410c802f0b0e1d5c75b80f305aa087412b8c72825b15741118ec3053a04b41e141818d6a1a3464e8219077a002429f80b10cda016c0158c9500ca326c2a482a91dce196c0c040658ac601944118c9d178a031e0638f191f4101965e2802b192a006c64e837b0fee325c0e88c5c805732741878c9b178a0bd43788e7d040231a4377875b0dee1adc2db83c500562d44032804d0a7a08643cf8e8b0b4a142c0f6825f0446143c3178c8103b63e042b485190a4a0a7430085f107850c3e64e802b16a20194784821d009a3cc46348bc503bb14f40ee4221878a0882032cc5d193a0f140328c9b044316dc110406598ba32745e2879f03c232042dd8886805700ac02d882300c900ae00d85bb00560d3c11e402b80560c3602d8054805716ec015430784223f8a032cc9d0f3e2f12015cc9d061a00ac74e83071ec2084463486f70d02006c721806518b90c1e0f5900d19010bfe2a4899885fb006c04642fb978a09b45fe42e984460d3411941838306085410c8dbc8307316410b8c20816b0ba432b83df003627fc42b89fb016a3a8c4fb818312450ba600d87f2827b0f0c4b240d1805e14fc09e40cd90fe033404385e505d20342121c4590d661d3c136860708aa18c428641098d661d3c084412787ae049a079c87b0486) (q (ReplayFast.packedGroup 6 0x26da073c86d04d2070443940df948a16d2050c0e701d6043405080df0aa103b60c6821104322fba050c10d0356039c07580a1033a037e36583a48143028407586d10e5a051408480df03a63b1a06fc10f01da05a40a2865f0be60284331814902d6043407380eb06fa3d1470c896f12d206bc0d887ed01ee060c06f8607031e085c70341af856a07fa0a2c14902d205ac08780a101da0df42ef80f706b206bc6a640f7829205a40b5810f0142043407680e701d60df40d880df0a520e540ee896901ed043e00d810e81430d3c07680e701d6006c3688233047a1b2c0a28e4d018a0284118827b0379085650a8a0f095e27fa01fc21b007d00966698d4f16fe00946a84203842e412a0f9c53f060d060610a818080f301e41014191832207ca13fc19904fd09ee0cc827a852314dc658428f86aa1a62143c25f09990a0601d84be84ff0644423427b8322163213cc39b0f5107b61ef81ed07b109b632d8ee684c3006c27f84050caa098420389e5098a2762130c26109921ff2130c805098a1ffa12acfa70e360c2a107c20f0cc23cac0008fb50fde1e541fb420f8002083a124c1311f0a189a121c243020609247da847913be2764130896104aa15fa130c9d913be11e4148825585de194c32f89e51dfa26ba124c49104873e8c0818626841f019c1bd805483cf0d2c13c41c7879e086410a8b9c838b007c2268040805709b4135802a831b31441078d1c804f09ec013409f888e027a048c3ef012100ce01980408257006c301411d93fe26cc42b813b13ed042e5bb83f68213006c35140f79b6a086460d40d38002180a05ac53f0389017e00d87f0808f122c2f9400b880629d2001c01b0016000c01d8e310a3a3e2c091812900da383c0248047051e0b1c34a82e3202e0e240d88922808f1fdc154800b0252011c001803b1c8e3e2c7c280b505d6034c1e1882b00bd034e32388a512e633e44088631211902d601d82a9001604a40918111008e000c7238f8b01a611c41c4896500bf135402f80b512f1011e15480031f16002c16782cb007638c428e80b304b20f0c723869b008e0f5c179865d04d1011e005803b1c620b2c0018f8b059e1474059825907860b3c09482eb12c9002e0018043007638c428c8f8b1f0a15fc08486010c4e03dc0058d9d1b7235442a9803303da3c6a005c03b0212391c00583d7008d03de15f846b1f4d011e7c28f8b0c4e000c2bf80f7008e30741208d9e81ef2ff41208d48808f00ec72386010006010c1d88e310a6207b422c86af0eb616dc73881c5008e304a005c00300863e2c2bf82911f0a042401d8e310ca614c4300810b01ee36cc0058d4c81ef18c422a89728017000c02180331f0a3e2c01d8e310a620424300810b052215fc0f6867d048603dc3568da50fee33941ea800b1a5d042e6de8d531b7611640f686af0eb61fdc7f78cea82133e2c7c28003052215fc4b7810903061fb4303887482130a442bf88f480073e2c7c281090036047c08e86090c4e047408f87f7017a20bc3ed8897010e000c26e41099f1600ec718851d1f0a01b4024811d023e03b415e86090c4e0d92023cf8b18420afc60b804701ef04243f14047823e010a001c0471f1630745fe860b08f2308431380031791011e00d80f7019a08f432d80f7019a011c15b8bfc81ef3e146088047023e010c17d814d1842115c4b24047808e047c0928113052204ac1d9857c808f011c1488c191f0a30440238c210896097c00d8e5f17fa1a6c0c2804d0bb22f62023c01b1cbe2ff434d804700860a040c2810b17f201341528bd903c20a544554047819a306412f8f8518222ff422684831e4a07841198bd9044606c2001c25f183a2ff40f689ad1822173414885350932011c22384351836305c093818d183e305424a8585076a16dc07b87590ec238fc35b83990006071a023cc1d17fa07b42e684790c4e126446d400b8d92389414a81e70492002c0234253808609b469241b790ea054e10b88a8819b03340db8610819b198c332865f019a054c00f857d1b5a07b41894153836a199432f8252819b01543318665019a02e600d80b8819b006c32f866304aa06d43328659046e0c0437580cd1c6e25e426e40cd803615f41f3815301de0594278821f1e8225e462480cd1bf9095632f865904aa06d433186650cb209fc00d816f04c109fe4b88843062e23d2130c261062a216c3e6840b10b909864678a15058217ec00f42558e6e25ba129c97902df03fc0b78474836f06d4075825301ce03b400d81b704aa051c7078054836f197c331857d01d6094c07686590be61aac3328e1d036e0154075801b00da087c0268f4112f233d400f81e71c0907ae13f85c90c8217da029c467165e127c7c8805311ad053630d82a3019502c610c83b681370fb40f582af03960534143809b04c202c45bd428783d60fb415781cb029a2e7c137809b973a0b945c983c5013505367d182870aba0abc0a68054850f2e7c1378b370aba2e741d882191d161ac473e828717320f5c1208b96850f152472086fc816302c414080430066097c2ae85470d3617242978581173a0a1c2d9828b1032145c011428b879a2cda129c6bf052e3b1a110cf4d142d082e0d4819f109d058611980dd8ae2088c48e401f81ba35fc00f81611ab1007e00f830d06ea2e220c5cf5103b105861b085371cf2) (ReplayFast.packedGroup 6 0x17cc152802701aa05ec12c80df0a4a066a079c00109da03bc04a81130142005c330860300760f6c07d857f01e605cc18d80a281f7196c2f940f38afe009c0b9878b07de196c79140f181ba0004078860300760f82078c001010e198443940ef810e005c47a4095814206ac33086d107ce025400f804b02e2196c4bc40dd810e247a026c66301e5005e00b80dd1d8e013206ec001010e198443980ad11410136330865b010e02dc064801f0226000443986630aa20bb200bc65b0da201343318233044e03740898311010e00ec23c8661002e24a44898bc1095a0f8413040dd8cc608cc368804d05ae196c06e808705710376368804d0cc6196c1198517044e05c400f86611392205a067c04d0446397c11f40c98cb6005a046c22d0031021e32d8013002f198c00c40139392196c00087ed05d2023400b80130cc2019432a866310da0cc4119834905c208941a08743010e007c7a08488811b004c000865b203e397c3f689c9133e3bdc07282070caa39741168878802f196c33180130cc2023400f865501920a9408f801700261984000846702ce0c8c3c684f1023a00ec78b8934819319840008341015221ac79d848503a60d1420c89f8802f196c00b81b5024a007c04680ce81230fdc0fe40178122010400b866103fa196c009800107ee01240568a510fda272477b80790466107c28d8529063a0c641dd84f50be224dc4ec40918cb6047c064801e802f19840fe801301ba00ec3f689c90122005c07f8e3712220b8411680e98caa0cc200bc65b0cc20954291899f2126005a06ec001043d004e0098f2b0026033c4e487ed05d23b1c33081fd0cb606ac04880dd002e1d0c71b81bb068e23840e640dd829203740c840178e8638dc1d1801e802727243f680130a360dd407440138356198477b899f0e8638dc025801f12f2005c102820900261712074c7bf1391033e33081fd00ca2722046c479019202541f38661011a23744bc408d800227243f682e91d8e08cc15480c9008211e433080cf03fa02345ff81c50f6e2fdc16e86a6819f0aa423c8661019e035e32a878c819f241c07f86550f9211ca064c0010072087c23c86611e8225e2055c5f31e2e0c7c0098324814f0f5c081401d815a245413d87c48033000400887eb1376261c15b824d132e198432a8019136e27144de862b0d9e26ca00cc8e9111500563688f3707ee02ac0c24011930e0abc1be801b0da20adc05380c914263cec20389e3002a004400c83850156136c50288bb06f228340c389fc802b006c79d80cf002a007405980e90202093c08287951cd6091a067c01b1e76284c1e580ef019e16441fb84930129033e12689a704a203f480982790f5228341c689fd085a12bc239849b08f21cac39f8f0281930df400d8987056e094405382af0586232443681af049a03247359013070a093c13c83cb05b21ea41ce838d04f2231c45986d1070614bc1b683e1095a126c39886e9215e222a064c8c50b22093445983f10736231c3bb88c2814f1f4c16187fa810b0284444407d8142153203dc25304d609c402040558042045c08d811900a9008603e8021007a00ec03d81310f2a123c32e801b014e0fdc38d8b69123101ee010803d007604c403d865d00360534146802710110086780807b1dfe00847188f170a32189c24780670cba006c04280cf02aa2462010c07b0cba38c47238f170a3214743298627091e008405382990736109c06b8164814f006c0424021891e38c428c8e470cba006c04286d1014e008426d88bb01f63e9c0ff816480f7019c32e801b00f600f405080c901e2389c7da8f871f1205fc28e85150ca6064c0b284a5073602120bfc07b014200f471380f100ce197400d8f871f12145408f817e81e301ec06480a1007a0b3c078407b80f6188c03d848f0036088401d83750a323e9c707801b03320fdc04242498036383a110c0671db205e4033807b091e10ac76c84a70cba006c110861f02fd088632e865302c905fe267891880f701ec30c829500f709242b78067059e05fc03d801b0441019e32d806680a33d44028406780fa019a0ddc1ab11ba179a033c0670376189c5ab82958a960dd409841bb80ce15247c382a680cf123c14a82b305621e540dd83f707ae019a158cf8705623ed20ddc3f5053206ec3ca42b39e560dd4158c3d720810a9e0988f8507a10a964bc8493003d00d621b843500690a8e158804283c307845b642a18126051c2ef406980d210b2136c6632005027604e87ba8267006c05940e58a8e03942ad86150af503962a3813304da039212ec0cb04b904ce065814d02660a8c04a83f705410a8e00d80b30da200e426d82a18f220a5600d865b010904ce00d80cb029a04c41f48b57061604cc1fb87f08267197432b813281971874065801b083a0be42fa40cb8caa18740654185830a1e5212ec14d00a908f63298fe0844319744fc89fb08161fca10bc01b0b2507fe0508ed0801711f400541dd8142097209dc09720d604ec416411d866a047209dc8c7116a233c2f2813a83a71f9c4c141af917e0004845419d814205f2085c65d09c101460eb80510215063e0d888f4831b08843fd416b8cba15f20b4c0a10f5d002e00d84890542002c52540c38142006c0614145843221a2087c60310d904360b28d4c8213032405080f081ef18ac17b40eb86fa))) (q (q (ReplayFast.packedGroup 6 0x1ae3c5842908ce136409e405d835624cc237838b0a4a01aa01ac0a111e20df400286550ac90016050817d06fa00d41958004806b00d43318655065d00d6050822a800b0254050866302fa06ac0bc8147065e0b3c16381d100fa0abc061800501d626ec057805d137900160be828505de051c09b8195055e0d0c00d86e70dc21b8c38c86df000a1d4478187931d6618f401a838d076a0f744ec40c385da030204ac0a10cc605f40d58179028e0cbc16782c703a20bbc03e8195055e207c1a1801b0dc2001413084b307ba030475f8380800b1b5c50989291e9e268c50489830d4e18ac0a085fd13da00140fa83eb045225f44374061818606a4030810480a325f4028407f858e0252030c1a500fd006e00d80608243006c1a0411d80361fa208dc01b0319046600d81d2822f006c435410b8036042a089c01b0275039e00d80e6821f006c087410780363cea082c01b0415040e00d84848203006c20440ff8036202207dc01b0fb103e600d886c81df006c3d340cf8036118a065c01b07fd030e00d819e8183006c3fa40af80361faa04dc01b0ff9023e00d87dc8117006c401407f80361f3a004c00103de0022039c2751ac1010e6b785b71ae1008e5b480e520fa07845c8400d896a03e425e4007879a0daa000c001000e2e4c5ce83c5001a2dfc0658b9f038e008c5bd82671f61008e000800717262e741e2800d16fe032c5cf81c7200e010c59b854500461bb437b86f11c761a3c73e807f16e207540578072806f172c7fc4023800e2e4c4f88b36801b0004060809b000e2e4c1378894800f2e7400080e5173e001c000854906e62cdc10c80e5173e010c1cb827501861ad2003cb3704320f3429f802f0002001c021839704ea1ad42e7800d05e1001e7c480018002001c0e38037166e008c5ce4037a0d6088c3dc87a9046619944394023818e0022000c00100122e742db81c71255001e0048b71000e2e4c01b8b9d004616dc1254007973a2dc400485b7011e161c1458007019e072c00480ef172a022c59b40ef81de0022067c0090a7216dc2d2876b0d6e033a077c0ef166d001e00485390b0e16943b2875b0ed61adc8358b61038640245e885550086001c0e7856b0ba22d5c5cf40f3878a0a42045c07106a6154c04540f186a219dc1c3408b879a16dc0458219005e14e42c382010342073c3b1825f1c7607ec6f3821d05aa091412b8b7a81df2ddc05d821d16e201c42c382e70401037e10e81d8819f14e461a8107166d030e0218b37079a09045cb800d17320f5c7d1400d838e2cdc0ae800d08aa03060728b9e816705143b8409f8f0a24140ed40998cc60b4a04ac0fd002e07fa030c0610ff901d623c884c80c3196c0308075067e0004330886b1d1e08ca03ac1a5067e006419e86e70e32286c3308a1500ea3a7c4ff40758cc20852030c0010cc21ff44f284071429017617786d9136500460628010805706d4247816e8023018433289fb142e004442e8a11090200ac03a896d0cb228642ea805d134a0b1404c4075942e00ac16088ca805700ac32c8a188057199450b89fb0baa004442e8a110902068c280805d1fbe25b44d2824d1309004650b802b13f6006c1be80a103561fe45089051034e120420089ef0022025404f865900ea28647ef8984813f28444fd813f098a12bc1308a191e92282a04ac9fb06fa284400d87f905de1b641948a188023025450c8659002226e204ac9fb142e0df4508848100361fe4262809505de1b3c76e862b13720c6c4d24095942e025404cc9850576232a04ac02b014206ac1be905100eb0df401581ab014203f40978883003624ac06781b0805700ac1668061842e26e2015c96d12560704465402782ca13c45b34025804a2ff2004c0090006365c60e83c7004e06dc7d880291a9e02840154029804e028460e802702ae00240018d970a8a06dc38280711a220f1c7d8825f018605dc3a08dbb0b920182013c0090006365c60e83c7036e3ec400480031b2e30741e380270052214c02180db13b1018609188d505c6096a014c1b71b7200240018d97183a0f1c01380370a8a006c1b38fb10dda1bc412f802b0e8238ec73e8d4f00e634443df827b1dee2352013c0090006365c60e83c7036e02cc7d840099b7201d45cd8027183a080c0044027804e2e6c00d81cb183a00a468880c1046d00a600d8223069e08ea013cb9b1b7214fc0138d97078a018439740279b72026401380290b0a367c3dc8075a0d6027a014cdb90132009c2d98203173616740c4906a804f01d46dc85b3173600a468881ad0b0e06842ce80270e8101d60db8db9013216cc5cd80751b3e307404f906b0f72344435c8f1d03e501d66dc853f0b662e6c2c28e530b3a1d8c0e5906b012a3a246888d9b00ea08e2061c043036e401a059c25f0185027e6dc8c1d036e027c00180091735027e60e879f1b2d025614e8142804f009c5cd8d971b7200a474e80618dee06dc0308c1c804f2e6c8358db9004e2ddc05d821d1a223adc60e4027807a2e6c0148d9b004e391c6dc83d7036e307414d8d9e804f000c6dc803d0e76009c6d68f170c8e027c6dd4027800604840e54017802e009c1d88661000207f4301803b2125005e450822d002e021c1ac4027810e009c00b866306b1009e06e809501de03c427684e501e6196c0898001016606ac05080170cc2) (ReplayFast.packedGroup 6 0x7c1be8f410c02014c0059066800f008c0008f85008e0aa400380431ade358c4e88c030a7e08640638553005a15a43b0875d0d6e39f45dd8e850a16097c683862f05d2088c0018f0706b6149420a8d72800f00ec00380d30cb6198408340079f0a014c00383d700ce04040254007803e05a485c8b4b0d76189c3298055021600842e680cb008200cc41d815f089206d406d85b705de30244d880070b061932029c2a90315012e1078a3d1096022a023c2a9071a011c33083f10cb6041a023c38d0296197c33283f1169500be017804700763e140258e4707620f5c6058d85006e047c02040378c6209d401b404b80763e142db82c9023e010400886611e56005c069810f07ae04841a4815d02a9011e7c58f851b1a16dc7c5803b1f0a0044164866103da043a017cf8b005e35cc6078f851b1a08641f182a91ad100be0178f2b07ba00c61ba851d02660a4c092804900d100be08f80411f0a14fc13a802f1ad60904602402f84ea3ffc05f84431d523e5c4e489650a2e0d22016ccd703ca35ba011c0011f0a00ec164828f06fa043a000c02317022e3c1c9802d171600040188047171a16dc029802f00822cd44e6804b02ba02d449588370c021954055402f800200c4023802317022e3c5c685b700a600b45c58393166a273401787a316ae2e42029c2e916d1011e12e8b35008e012e0168b9111722e2c1c98b8f00820fcc01bc455009500c659a8b8f0a7e2dbc0168b8b072600bc018804102ba01ac03e88b90b6e2e4412e8b8c8063008c5c08f89005e008c5c0863f171e2dbc2c38393171a16dc100800702c61d8c1b4825f16d238ec10e81dd16ee3ab45c38b8305aa0d5c2a98cad0b7a09145de8b78800300040168b8b0726008c5c08b8f0062010401e8b350436011c5c685330b6e18dc3b586b7006e2e44096818116f100de5c7821b005a2e2c1c985b70c6e00dc3b5404780463e245c040378d6e0d6a018c001005a03645c78b3502fa00fa016c39300462e045c7803104ba152c59a8b8d0a6616dc01b8041005a014c000821b02b601f402b8b6f170a02042c783d7075a090c42984e7008d014e0118b810062014c0538b8480a7008c5c080310a9607ac5bc803700822cd45c78265048100de0188023170200dc0008067037100de0118b810062152c01e8377170a0cb45bc8b35171e098c12040318062008c5c0803d006e2e3c59a824108622e1201bc25f021201e2018cb3500822e441c9802317022e3c1f98241170a0f5c0938b8708862762011cb8f06c2020c59a8031171614f44e68071004622e4228839103920c3c3788b7904e639f40008e4b05ba3afc5c24031813e00c404f80a31722112c00f80950a7a0d8459a8037170a16142e08b8300a63e4c5c685bd0b6e03c4031882681470d842e68071004500c601b8b850b0a2cd40188361087e09745c689cd01e500de1b084f7012a273403880230b9a10fc01b80791f61008e59a80230f3d027e1b0809e812b0d844e6804117022cd427b809500e202c48038022813f020c27b8b81139a01c42dc8b5316d2008c12f827304ea0394000804100f20b740508333047a2ef204ac0d9166a2e04018853d09ee115c2208453038a2e445c38b8b0b8e0d9c37686f91c7e025422d8467170619d40388b5e812b109c7e3849502b22e12041cb35170200c45b782130b0e020c5c8825d01e62e32041cb3516de2e0427b8071012a0c2c06f4071970213dc59a80630b6601c40728b9101062dbc06f80959c721cf43608e3b0dea1d8c1b185db0995020e111808280e316dc5c6406389ee2cd44e68b8100e22dbc018853d05d2000404a850b0b4a07e4317850f172209745c6864f1f62180403140958f562e02038c0310a7a01c4742807d0ede06843b1815704be036c71d80411c7204d43c2821d05aa027c0eb408f923e24a4203808e811306ac1be9050801b00343be402b85a200aa03ec213011101e640981f080df198c1d7406b8422034202ec65b0379012e29f8e8b07823a6a002c035000a0c7c163837d001e07f433182ec800b0df400780c5000a00d40b681ab013201f43e2400f8096003c0628005006a05b40d5809900ba1f12025c00f006a0b1c18f86a70e05003e2dd837d006a01ac00284ad07560c7c16384e5009603140b6800f022a03e403c863b03de21f2007c37d014201bc4bc800f014a2652035c00509ca13b4062803505de12b433182af06fa01aa025c005006a05b446a866306fa012c05181fc809700d404a8285035600140b6804b052609240998129018a12b433182af06fa13940578111025211cc7a08005006a05b446a81ab0142147c292837107b502560d58005006a05b412488d5022204a406284ad0cc60abc1be8099012a13b427280c308ea395403b80d50559030e2f980af92f20a0411a4095806a0df403ec1fd00bb02b438140358cb60df402e81fd006a0b1c050866311e205240b0405d806a001405081ab06fa3bec27682c7095a198c15782330d4e041c081811701f604742ea80f6806b0014050866306fa06ac01a84ed09ca017477d81770bbe12b415783f700d709a408381030182210408b405d8132001401a84ed0be602841be81ab11e23d6477d817700ba0f5c1fa80e680bb001427680a10cc60a8427284ad055e0df403582a300ba11e411a405d81fa0284758804f00b9)) (q (ReplayFast.packedGroup 6 0x4a400b8015055609fa006cb690005001e1be800d0ca6003c1d28005000e000c7a88019002e421413690868033001400b82d1009e00ac7c7828e802f00141a6818903610056144807b0011004e1be800680230d34002400986fa0022007c00f0b360002007c00f06fa2852007c0010816026a000c00100210036000811a8017000405c4009800203fa003c00100bd0016000814a80070c4c000c5bb0002000c0038087000a198400680d7075500063308003000e021c32d80b71116000416482a90d2200c479140078002003c0018661001a2284003888b0012050c18583d70ece03e2004c22d0006196c00c89c8800f000c00780090cc200345b4897d0286005401740019142196c0468003000e000c330801b0026002c000829f0caa038a009c00b001e000c00e80130bc22da2005c0030cc2006c4458009001a272400587ed0faa0c841af40139fa22da2007c01f00121984009865b0006032415288830a2e008416c800f0006198400b4021803e002433080130cb601fc00180c9054a234444180a911ee003c32a83310606043200fc0090cc2004c03f80031106032400f80a900ee19541de401f8006198432d88830012145c152800d05b2059c00bc9c90755004e06480030cb6198400682a51cd6404c13b8eb504f20352007cf390019000e0068663001e004c11980170592048c149803b009208c40018655003d000e3318017001a003c0098655012e000a00bc0170caa008c331802500120084006800f0b76044a011c0250012005c0d886630466089400688bb0042071c33081df03c603e200bc00d0cc6003c01386550662079c0118025002e050c013800d00120a0c78588bb0cc203e42dd835d04324212011c14f0045009e004802d06420bbc33180250466003432d8017001e0abc330802700661d9c48e80ad0b1e267c08a403388f2045c08181070d9a1b9437181210f061d4404e8074804f16ec004802d06420a0c17786630cc2003432d800f00c20abc758898b0066009c08b810301f2041c06080e10c52108430280a4804f009400b81430cc608cc006865b001e004c330876707ae0594013905f120100ce0168663004a003432d8017001e002419085bb05063ac44c581430cc22274013905e805b198c006800f01d100963318233001a196c00b800f002619841d5888b00a21d9c7478f5107ae0aa43cc865509822d9a009c6630caa198400683e1095a00cc23c82af046a196c00b800f004a00b40094033801a0f8432d8017001e198432a80130f1a13a408181070242046407d81b308310096006800f0cc21e3200fc9270661005e1638009801a005c00786631062002200bc6630012005c418865b003605d404440178012001400b400780b6001c1b0801d87c2003200bc6631061002600680170b76195433180250012007c07e82ad1d8e08cc00e8e8f0246044a00fc0050142007a004c5bb001a00cc01e865500720f8401b82790cc600d4004819d0125002600488a2806b19543308e190cd600d40b240378caa198401b4039807a19540198661001a00e41eb87a9006d00e632a8661006e003432a80250cc2371401a878c80130b2400440338cb600e4019403d8cb600e632a85f2806700cc01c80bb031d00e60198661009a09a2019c655004a0a742bf80390caa01340194039804a0a742dd800d076202ec2af80590ae623dc0d883b9073e06fc1ac8039007a12ea01bc2690067196c3308107022e0eac2eb8182803f19a400f40258cb602643308025010e00dc1d54025807e00cc32d80990cc2009402880f90caa072c33181170612040a012c0330cb602645b486550cc608341828024807f00cc32d80990cc209a4028803716d2228a01bc65b013200cc0068663041a1fb432a8051076200140958093007602f433740338cc2196c7f0809901ca0a1c134805111ea021c0d8830b0f320192017c9eb0755008628b81b08037001401040178cc2039a009c01b137900363308663046600343b381fc801b0034330808e801b005c2dd800d1d7e1ee433081af16d20d74842821b20d6162c02e831f05f900362dd8017036218ec43e800d0cc206bc33189eb03d208cc07a8f51123a3a24163806e801b005c00689eb0cc2033a006c5bb10fa005c31d81b10e06198432d8655019e07a407a8227001a079c7438ff30cb61984077887d022a004a006c5bb03621c0c00b863b10fa198406781e901ea089c1a58655074e08bc291898b1f8a05cc00680ec802f005c01d802f00660324849403381ba00be32d802f006600dc4f18663005e26bc1578bc10902276201bc661005e277a019c661005e09844ef402f8cc2001400b803b02a2195427a401780da01240228661012100160028016805b041c081811908320482011c2e1022900860028084803f00140ff4013816618144ca400b939e361a003c00b000e0004009881d0b7605ac05c40138272008400f80130172196c05b40218026424c09c8bff1abe03946b08479023e02e448f83a100821efc104820700e600dc2ac822d0efd004e330816a8017001c0008d5d0016004c6af85b70021002e00080071aba002c05c865d10fd002e3308017001607dc0d780d701f1002e6af80170cc20a5c32a803917fe010433183ab007e014427c8d46800f0004011802f000e180400582a91e821984152400b8552) (ReplayFast.packedGroup 2 0x37d00160e9400080050cca000a000c0050012001c30087910002159c1a581530051002600b8009122a004a004c0070c0200143c88009001a0332004c001000e159c3008791002e0a3c13e800f05820c9c004400d802200541578017000a19940064015800a0d3c3f64011844a047c3a181970022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24780 : (runProg 6 (evenMask 217) (s24780,get4 s24780 0) p24780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h40 h70 h76 h82 h84 h86 h88 h100 h104 h106 h118 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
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
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s24780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4872,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1065,(R (R Z5774 u36 36) u100 100),Z1065,Z1065⟩,⟨(R u40 Z2039 40),(R Z6973 u70 70),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3071,Z7845,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z239 65),Z5189,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1324,Z5865,Z1324,Z1324⟩,⟨Z2254,Z7107,Z2254,Z2254⟩,Z3359⟩,⟨⟨(R u79 Z550 79),(R Z5343 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1509,Z6587,Z1509,Z1509⟩,⟨(R Z2477 u64 64),Z7422,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3649⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1789 u36 36),Z6819,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,(R Z7680 u118 118),Z2700,Z2700⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4901,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1154 u24 24),Z5794,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2109,(R Z6991 u70 70),Z2109,Z2109⟩,(R u128 Z3115 128)⟩,⟨⟨(R u79 Z334 79),(R Z5224 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,(R Z6067 u70 70),Z1375,Z1375⟩,⟨Z2330,Z7131,Z2330,Z2330⟩,Z3420⟩,⟨⟨(R u76 Z607 76),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1533,Z6687,Z1533,Z1533⟩,⟨(R u113 Z2529 113),Z7487,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3718⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1906,(R Z6846 u118 118),Z1906,Z1906⟩,⟨Z2774,(R Z7710 u118 118),Z2774,Z2774⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5103,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1236,(R Z5819 u106 106),Z1236,Z1236⟩,⟨Z2145,(R Z7023 u70 70),Z2145,Z2145⟩,(R u128 Z3216 128)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1409,Z6155,Z1409,Z1409⟩,⟨Z2358,Z7164,Z2358,Z2358⟩,Z3524⟩,⟨⟨(R u15 Z634 15),(R (R Z5399 u86 86) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),(R Z6727 u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2549 49),Z7629,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3759⟩,⟨⟨(R u18 Z875 18),Z5723,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1934,(R Z6888 u70 70),Z1934,Z1934⟩,⟨(R u49 Z2921 49),Z7744,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4606⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5156 u36 36) u100 100),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u18 Z1290 18),(R Z5842 u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2211,(R Z7066 u118 118),Z2211,Z2211⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R Z483 u12 12),(R Z5299 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1481,Z6483,Z1481,Z1481⟩,⟨Z2378,Z7342,Z2378,Z2378⟩,Z3614⟩,⟨⟨Z691,(R (R Z5542 u36 36) u100 100),Z691,Z691⟩,⟨Z1712,Z6768,Z1712,Z1712⟩,⟨(R (R Z2645 u119 119) u123 123),Z7651,(R (R Z2645 u119 119) u123 123),(R (R Z2645 u119 119) u123 123)⟩,Z3800⟩,⟨⟨(R u18 Z972 18),(R (R Z5758 u36 36) u100 100),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z6930 u70 70) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2988,(R Z7792 u118 118),Z2988,Z2988⟩,(R Z4795 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1074 u86 86),(R (R Z5779 u36 36) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2046 40),(R Z6978 u70 70),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3087,Z7850,Z3087,Z3087⟩⟩,⟨⟨Z262,(R (R Z5197 u84 84) u86 86),Z262,Z262⟩,⟨(R Z1335 u82 82),Z5991,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R (R Z2267 u12 12) u36 36),Z7112,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3375⟩,⟨⟨(R u79 Z557 79),(R Z5352 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1513,Z6611,Z1513,Z1513⟩,⟨(R u49 Z2509 49),Z7429,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3689⟩,⟨⟨(R u15 Z732 15),Z5619,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1814 u100 100),Z6824,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2712 49),Z7684,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5059 u84 84),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z5798 u106 106),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z2131 u106 106),(R Z6998 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z343 79),(R Z5236 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z6087 u70 70),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7135 u118 118),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3456⟩,⟨⟨(R u76 Z611 76),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1542,(R Z6703 u118 118),Z1542,Z1542⟩,⟨(R u113 Z2534 113),Z7575,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3729⟩,⟨⟨(R u15 Z768 15),(R (R Z5671 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1919,Z6862,Z1919,Z1919⟩,⟨Z2778,Z7722,Z2778,Z2778⟩,(R (R (R Z4274 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5134,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1259 u17 17),Z5823,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2149,(R Z7027 u70 70),Z2149,Z2149⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1426 76),Z6167,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2362,(R Z7170 u118 118),Z2362,Z2362⟩,Z3553⟩,⟨⟨(R u79 Z648 79),(R Z5411 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1631 u24 24) u64 64),Z6732,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2570 113),Z7635,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3764⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z5731,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u40 Z1938 40),(R Z6893 u70 70),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2947 113),Z7756,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4710⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5161,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1298,(R Z5848 u106 106),Z1298,Z1298⟩,⟨Z2219,Z7071,Z2219,Z2219⟩,Z3318⟩,⟨⟨(R u76 Z488 76),(R Z5312 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1496 u95 95) u125 125),Z6523,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2388,(R Z7351 u118 118),Z2388,Z2388⟩,Z3619⟩,⟨⟨Z703,(R (R Z5546 u36 36) u100 100),Z703,Z703⟩,⟨(R Z1736 u36 36),Z6776,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2668 u36 36),Z7659,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3816⟩,⟨⟨Z980,(R (R Z5762 u36 36) u100 100),Z980,Z980⟩,⟨(R u40 Z1981 40),(R Z6937 u70 70),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2995,Z7812,Z2995,Z2995⟩,(R (R Z4839 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4886 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z1083 18),(R (R Z5783 u36 36) u100 100),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z6982 u70 70),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,(R Z3096 u64 64)⟩,⟨⟨Z270,(R (R (R Z5201 u84 84) u86 86) u106 106),Z270,Z270⟩,⟨(R Z1340 u82 82),Z6011,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u76 Z2287 76),(R Z7116 u118 118),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3393⟩,⟨⟨(R u76 Z599 76),(R Z5362 u86 86),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1517,Z6655,Z1517,Z1517⟩,⟨(R u49 Z2515 49),Z7441,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3694⟩,⟨⟨(R u79 Z742 79),(R Z5637 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1880,Z6828,Z1880,Z1880⟩,⟨(R (R (R Z2750 u118 118) u119 119) u125 125),Z7691,(R (R (R Z2750 u118 118) u119 119) u125 125),(R (R (R Z2750 u118 118) u119 119) u125 125)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5074 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1228 88),Z5805,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2137,(R Z7006 u70 70),Z2137,Z2137⟩,Z3194⟩,⟨⟨(R u40 Z366 40),(R Z5245 u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1395,Z6107,Z1395,Z1395⟩,⟨Z2350,(R Z7150 u118 118),Z2350,Z2350⟩,Z3491⟩,⟨⟨(R u76 Z615 76),(R (R Z5383 u86 86) u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1550 u86 86),(R Z6715 u70 70),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2541,Z7585,Z2541,Z2541⟩,Z3741⟩,⟨⟨(R u79 Z788 79),(R (R Z5709 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1924,Z6873,Z1924,Z1924⟩,⟨(R u63 Z2826 63),Z7726,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R (R Z4382 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5147,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1265,Z5828,Z1265,Z1265⟩,⟨Z2153,(R (R Z7032 u70 70) u118 118),Z2153,Z2153⟩,(R (R u63 Z3247 63) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z5277 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1439 76),Z6311,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2366,Z7331,Z2366,Z2366⟩,Z3575⟩,⟨⟨(R u79 Z659 79),(R (R Z5421 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6737,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2595 49),(R Z7641 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3774⟩,⟨⟨(R Z941 u17 17),Z5743,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1942,(R (R Z6899 u70 70) u118 118),Z1942,Z1942⟩,⟨Z2969,Z7762,Z2969,Z2969⟩,(R (R Z4768 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5170,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z1305 18),Z5855,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2237 u111 111),Z7095,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3324⟩,⟨⟨(R Z510 u106 106),(R Z5328 u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1501,Z6539,Z1501,Z1501⟩,⟨(R Z2397 u106 106),Z7385,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3635⟩,⟨⟨Z710,(R (R Z5550 u36 36) u100 100),Z710,Z710⟩,⟨(R (R Z1760 u100 100) u106 106),Z6782,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2672 u36 36),(R Z7665 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3830⟩,⟨⟨Z990,(R (R Z5766 u36 36) u100 100),Z990,Z990⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R Z6943 u70 70),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,⟨Z3013,(R Z7835 u118 118),Z3013,Z3013⟩,(R (R Z4860 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4892,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1095 18),(R (R Z5787 u36 36) u100 100),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2104,(R Z6987 u70 70),Z2104,Z2104⟩,(R u128 Z3110 128)⟩,⟨⟨(R u15 Z308 15),(R (R Z5207 u84 84) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,Z6027,Z1364,Z1364⟩,⟨Z2318,Z7123,Z2318,Z2318⟩,Z3413⟩,⟨⟨(R u76 Z603 76),(R Z5369 u86 86),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1527,Z6671,Z1527,Z1527⟩,⟨(R u113 Z2525 113),Z7476,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3703⟩,⟨⟨(R u79 Z748 79),Z5659,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,Z6835,Z1896,Z1896⟩,⟨Z2767,Z7696,Z2767,Z2767⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5081 u86 86) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5812,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2141,(R Z7012 u70 70),Z2141,Z2141⟩,(R Z3199 u64 64)⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z5264 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1401,Z6131,Z1401,Z1401⟩,⟨Z2354,Z7160,Z2354,Z2354⟩,Z3498⟩,⟨⟨(R u15 Z621 15),(R Z5394 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6721 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7611,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3747⟩,⟨⟨(R u79 Z793 79),(R (R Z5714 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1929,Z6882,Z1929,Z1929⟩,⟨(R (R Z2881 u24 24) u64 64),(R Z7730 u118 118),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩,(R (R Z4556 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5152 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1285,Z5836,Z1285,Z1285⟩,⟨Z2160,(R (R Z7036 u70 70) u118 118),Z2160,Z2160⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z459,(R Z5291 u84 84),Z459,Z459⟩,⟨Z1470,Z6439,Z1470,Z1470⟩,⟨Z2370,Z7338,Z2370,Z2370⟩,Z3591⟩,⟨⟨Z682,Z5510,Z682,Z682⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6745,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2619,Z7647,Z2619,Z2619⟩,Z3793⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5754 u36 36) u100 100) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6921 u70 70),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2981,Z7767,Z2981,Z2981⟩,(R Z4780 u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5179,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1315,Z5859,Z1315,Z1315⟩,⟨Z2242,Z7102,Z2242,Z2242⟩,Z3345⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5336 u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1505,Z6559,Z1505,Z1505⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7394,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3642⟩,⟨⟨(R Z719 u70 70),Z5599,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1765,Z6806,Z1765,Z1765⟩,⟨(R (R Z2696 u84 84) u100 100),Z7675,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3842⟩,⟨⟨(R Z1045 u17 17),(R (R (R Z5770 u36 36) u100 100) u106 106),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u40 Z2032 40),(R Z6960 u70 70),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R Z3017 u106 106),Z7841,(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R (R Z4865 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1070 u86 86),(R (R Z5775 u36 36) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z2040 40),(R Z6974 u70 70),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3073,(R Z7846 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z5194 u84 84) u86 86),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1326,Z5870,Z1326,Z1326⟩,⟨(R Z2263 u36 36),Z7108,(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3365⟩,⟨⟨(R u79 Z551 79),(R Z5348 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z6591,Z1510,Z1510⟩,⟨(R u128 Z2492 128),Z7423,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3651⟩,⟨⟨(R u15 Z727 15),(R (R Z5613 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,Z6820,Z1808,Z1808⟩,⟨(R u49 Z2705 49),Z7681,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3860⟩⟩,⟨⟨⟨Z35,Z4902,Z35,Z35⟩,⟨(R u88 Z1156 88),Z5795,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2121,(R Z6992 u70 70),Z2121,Z2121⟩,(R u128 Z3116 128)⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5225 u36 36) u84 84) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1381,(R Z6071 u70 70),Z1381,Z1381⟩,⟨Z2339,Z7132,Z2339,Z2339⟩,Z3452⟩,⟨⟨(R u76 Z608 76),(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1536,Z6691,Z1536,Z1536⟩,⟨(R u113 Z2530 113),(R Z7488 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3719⟩,⟨⟨(R u15 Z762 15),(R (R Z5668 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,(R Z6854 u118 118),Z1911,Z1911⟩,⟨Z2775,Z7718,Z2775,Z2775⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5105 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1241,(R Z5820 u106 106),Z1241,Z1241⟩,⟨Z2146,(R Z7024 u70 70),Z2146,Z2146⟩,(R u128 Z3219 128)⟩,⟨⟨Z429,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z429,Z429⟩,⟨Z1412,Z6159,Z1412,Z1412⟩,⟨Z2359,(R Z7165 u118 118),Z2359,Z2359⟩,Z3525⟩,⟨⟨(R u79 Z645 79),(R (R Z5401 u86 86) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6728 u70 70),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7631,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3760⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R Z5725 u106 106),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u40 Z1935 40),(R Z6889 u70 70),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u49 Z2932 49),(R Z7746 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4634⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5158 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u18 Z1293 18),(R Z5843 u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2212,Z7067,Z2212,Z2212⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z484,(R Z5303 u84 84),Z484,Z484⟩,⟨Z1490,(R Z6487 u118 118),Z1490,Z1490⟩,⟨Z2382,Z7348,Z2382,Z2382⟩,Z3615⟩,⟨⟨Z692,(R (R Z5543 u36 36) u100 100),Z692,Z692⟩,⟨(R Z1733 u36 36),Z6773,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2647,Z7652,Z2647,Z2647⟩,Z3810⟩,⟨⟨(R u18 Z973 18),(R (R Z5759 u36 36) u100 100),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1977,(R Z6934 u70 70),Z1977,Z1977⟩,⟨Z2989,(R Z7794 u118 118),Z2989,Z2989⟩,(R Z4796 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1075,(R (R Z5780 u36 36) u100 100),Z1075,Z1075⟩,⟨(R u40 Z2050 40),(R Z6979 u70 70),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3091,(R Z7852 u118 118),Z3091,Z3091⟩⟩,⟨⟨Z263,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),Z263,Z263⟩,⟨(R Z1336 u82 82),Z5995,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2274,Z7113,Z2274,Z2274⟩,Z3376⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1514,Z6619,Z1514,Z1514⟩,⟨(R u49 Z2510 49),Z7431,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3690⟩,⟨⟨(R u15 Z734 15),Z5623,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1815 u100 100),Z6825,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2717 49),(R Z7685 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5061 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1216 88),(R Z5801 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2133 u106 106),(R (R Z6999 u70 70) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z6091 u70 70),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7136,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3458⟩,⟨⟨(R u76 Z612 76),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1545,Z6707,Z1545,Z1545⟩,⟨(R u113 Z2536 113),Z7577,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3733⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5693,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1920,Z6870,Z1920,Z1920⟩,⟨Z2779,Z7723,Z2779,Z2779⟩,(R (R (R Z4276 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5137,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1260 u17 17),Z5824,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2150,(R Z7028 u70 70),Z2150,Z2150⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1430 76),Z6255,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2363,Z7171,Z2363,Z2363⟩,Z3563⟩,⟨⟨(R u79 Z656 79),(R Z5412 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1643 88),Z6733,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2575 113),Z7638,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3765⟩,⟨⟨Z917,Z5738,Z917,Z917⟩,⟨(R u40 Z1939 40),(R Z6895 u70 70),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2958 113),(R Z7757 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4757⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5164,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u18 Z1299 18),(R Z5849 u106 106),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2224,Z7079,Z2224,Z2224⟩,Z3319⟩,⟨⟨(R u76 Z496 76),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z6527 u118 118),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2389,Z7352,Z2389,Z2389⟩,Z3620⟩,⟨⟨Z704,(R (R Z5547 u36 36) u100 100),Z704,Z704⟩,⟨Z1737,(R Z6777 u118 118),Z1737,Z1737⟩,⟨Z2669,Z7661,Z2669,Z2669⟩,Z3817⟩,⟨⟨(R u18 Z984 18),(R (R Z5763 u36 36) u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u40 Z1983 40),(R Z6940 u70 70),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z3004,(R Z7815 u118 118),Z3004,Z3004⟩,(R (R Z4849 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4887 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1086,(R (R Z5784 u36 36) u100 100),Z1086,Z1086⟩,⟨(R u40 (R Z2056 u36 36) 40),(R Z6983 u70 70),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,(R Z3097 u64 64)⟩,⟨⟨Z271,(R (R Z5204 u84 84) u86 86),Z271,Z271⟩,⟨Z1341,Z6015,Z1341,Z1341⟩,⟨(R (R Z2289 u100 100) u106 106),Z7117,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3397⟩,⟨⟨(R u76 Z600 76),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1518,Z6659,Z1518,Z1518⟩,⟨(R u49 Z2518 49),(R Z7442 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3696⟩,⟨⟨(R u79 Z743 79),Z5638,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1892,Z6829,Z1892,Z1892⟩,⟨Z2755,Z7692,Z2755,Z2755⟩,Z3875⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z5076 u86 86),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5806,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2138,(R (R Z7007 u70 70) u118 118),Z2138,Z2138⟩,Z3195⟩,⟨⟨(R Z374 u24 24),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1396,Z6119,Z1396,Z1396⟩,⟨Z2351,Z7151,Z2351,Z2351⟩,Z3493⟩,⟨⟨(R u76 Z616 76),(R Z5388 u86 86),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R Z1551 u86 86),(R Z6716 u70 70),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2542 49),Z7587,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3742⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 Z1925 40),Z6875,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2859,Z7727,Z2859,Z2859⟩,(R (R Z4430 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5148 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1273,Z5833,Z1273,Z1273⟩,⟨Z2154,(R Z7033 u70 70),Z2154,Z2154⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u65 Z450 65),(R Z5281 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1442 u84 84),Z6339,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2367,Z7332,Z2367,Z2367⟩,Z3577⟩,⟨⟨(R u79 Z660 79),(R (R Z5464 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6740,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z7642,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3787⟩,⟨⟨Z960,Z5748,Z960,Z960⟩,⟨Z1943,(R Z6900 u70 70),Z1943,Z1943⟩,⟨Z2972,(R Z7764 u118 118),Z2972,Z2972⟩,(R (R (R Z4774 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5173 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1306 18),Z5856,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R Z2238 u111 111) u123 123),Z7096,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3325⟩,⟨⟨Z512,(R Z5329 u86 86),Z512,Z512⟩,⟨Z1502,Z6547,Z1502,Z1502⟩,⟨(R Z2399 u106 106),Z7389,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3637⟩,⟨⟨Z713,(R Z5571 u106 106),Z713,Z713⟩,⟨(R Z1761 u100 100),Z6787,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2673 u36 36),Z7666,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3831⟩,⟨⟨(R Z995 u24 24),(R (R Z5767 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z6944 u70 70) u118 118),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z3014 u106 106),Z7836,(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R (R (R Z4861 u36 36) u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4893,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,(R (R Z5788 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2105,(R Z6988 u70 70),Z2105,Z2105⟩,Z3111⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z6031 u70 70),Z1366,Z1366⟩,⟨Z2319,Z7125,Z2319,Z2319⟩,Z3415⟩,⟨⟨(R u76 Z604 76),(R Z5371 u86 86),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1529,Z6675,Z1529,Z1529⟩,⟨(R u113 Z2526 113),(R Z7481 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3704⟩,⟨⟨(R u79 Z751 79),Z5662,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1899,Z6836,Z1899,Z1899⟩,⟨Z2768,Z7702,Z2768,Z2768⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5083 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5813,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2142,(R Z7013 u70 70),Z2142,Z2142⟩,(R Z3200 u64 64)⟩,⟨⟨Z406,(R Z5266 u84 84),Z406,Z406⟩,⟨Z1403,Z6135,Z1403,Z1403⟩,⟨Z2355,(R Z7161 u118 118),Z2355,Z2355⟩,Z3500⟩,⟨⟨(R u15 Z622 15),(R Z5396 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6722 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z7622,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3749⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5715 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1930,(R Z6883 u118 118),Z1930,Z1930⟩,⟨(R u128 (R u88 Z2903 88) 128),Z7731,(R u128 (R u88 Z2903 88) 128),(R u128 (R u88 Z2903 88) 128)⟩,(R (R Z4558 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5153 u36 36) u100 100),Z141,Z141⟩,⟨Z1286,Z5837,Z1286,Z1286⟩,⟨Z2189,Z7056,Z2189,Z2189⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z478,(R (R Z5296 u84 84) u106 106),Z478,Z478⟩,⟨Z1471,(R Z6443 u118 118),Z1471,Z1471⟩,⟨Z2372,Z7339,Z2372,Z2372⟩,Z3593⟩,⟨⟨Z688,(R (R Z5511 u36 36) u100 100),Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6746 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z7648,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3794⟩,⟨⟨(R Z966 u84 84),(R (R Z5755 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6923 u70 70),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2984,(R Z7768 u118 118),Z2984,Z2984⟩,(R Z4782 u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5180,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,Z5861,Z1317,Z1317⟩,⟨Z2243,Z7104,Z2243,Z2243⟩,Z3351⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5339 u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1506,(R Z6563 u118 118),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7395 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3644⟩,⟨⟨(R Z721 u70 70),Z5604,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1786 u36 36),Z6807,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2697 u84 84) u100 100),Z7677,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3847⟩,⟨⟨(R Z1046 u17 17),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u40 Z2033 40),(R Z6970 u70 70),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3024 63),(R Z7842 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4866 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1071 u86 86),(R (R Z5777 u36 36) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z2044 40),(R Z6976 u70 70),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3085,Z7847,Z3085,Z3085⟩⟩,⟨⟨Z250,(R (R Z5195 u84 84) u86 86),Z250,Z250⟩,⟨Z1327,(R Z5955 u70 70),Z1327,Z1327⟩,⟨(R (R Z2264 u12 12) u36 36),Z7109,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3372⟩,⟨⟨(R u79 Z555 79),(R Z5350 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1511,(R Z6595 u118 118),Z1511,Z1511⟩,⟨(R u128 Z2496 128),Z7424,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3661⟩,⟨⟨(R u15 Z730 15),(R (R Z5614 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,Z6821,Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z7682,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5057 u84 84) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1158 88),(R Z5796 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2122,(R Z6993 u70 70),Z2122,Z2122⟩,Z3117⟩,⟨⟨(R u79 Z340 79),(R (R Z5228 u84 84) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1388 u95 95),(R Z6079 u70 70),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2342 u111 111) u125 125),Z7133,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3454⟩,⟨⟨(R u76 Z609 76),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1538,(R Z6695 u118 118),Z1538,Z1538⟩,⟨(R u113 Z2531 113),Z7567,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3726⟩,⟨⟨(R u15 Z766 15),(R (R Z5669 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1912,Z6855,Z1912,Z1912⟩,⟨Z2776,Z7719,Z2776,Z2776⟩,(R (R (R Z4214 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5127,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1242,(R Z5821 u106 106),Z1242,Z1242⟩,⟨Z2147,(R (R Z7025 u70 70) u118 118),Z2147,Z2147⟩,Z3222⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1421,(R Z6161 u118 118),Z1421,Z1421⟩,⟨Z2360,Z7166,Z2360,Z2360⟩,Z3536⟩,⟨⟨(R u79 Z646 79),(R (R Z5402 u86 86) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1629 u64 64),(R (R Z6729 u70 70) u118 118),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7632 u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3762⟩,⟨⟨(R u18 (R Z887 u17 17) 18),Z5726,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u40 Z1936 40),(R Z6890 u70 70),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2935,Z7754,Z2935,Z2935⟩,Z4638⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5159,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u18 Z1296 18),(R Z5846 u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2214,Z7069,Z2214,Z2214⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R Z485 u12 12),(R Z5307 u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1494 u95 95),Z6491,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2383,Z7349,Z2383,Z2383⟩,Z3616⟩,⟨⟨Z694,(R (R (R Z5544 u36 36) u100 100) u106 106),Z694,Z694⟩,⟨(R Z1734 u36 36),Z6774,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2656,Z7655,Z2656,Z2656⟩,Z3811⟩,⟨⟨(R u18 Z974 18),(R (R Z5760 u36 36) u100 100),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u40 Z1978 40),(R Z6935 u70 70),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2990,Z7795,Z2990,Z2990⟩,(R (R Z4816 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4883 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z1081 18),(R (R Z5781 u36 36) u100 100),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u40 (R Z2051 u36 36) 40),(R (R Z6980 u70 70) u118 118),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,(R Z3093 u64 64)⟩,⟨⟨Z267,(R (R Z5199 u84 84) u86 86),Z267,Z267⟩,⟨(R Z1338 u82 82),Z5999,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u76 Z2275 76),Z7114,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3378⟩,⟨⟨(R u76 Z594 76),(R (R Z5356 u86 86) u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1515,(R Z6623 u118 118),Z1515,Z1515⟩,⟨(R u49 Z2511 49),(R Z7432 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3691⟩,⟨⟨(R u15 Z737 15),Z5626,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,Z6826,Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z7686,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1217 88),Z5802,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2134 u106 106),(R Z7000 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z346 79),(R Z5238 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z6095 u70 70) u118 118),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2348,(R Z7143 u118 118),Z2348,Z2348⟩,Z3488⟩,⟨⟨(R u76 Z613 76),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1547 u86 86),(R Z6711 u118 118),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2538 113),Z7583,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3735⟩,⟨⟨(R u79 Z786 79),Z5704,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1922,Z6871,Z1922,Z1922⟩,⟨(R u63 Z2814 63),Z7724,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4299 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5138 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1262,Z5826,Z1262,Z1262⟩,⟨Z2151,(R (R Z7029 u70 70) u118 118),Z2151,Z2151⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1432 76),(R Z6287 u118 118),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2364,(R Z7172 u118 118),Z2364,Z2364⟩,Z3572⟩,⟨⟨(R u79 Z657 79),(R Z5413 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u128 (R u88 Z1647 88) 128),Z6735,(R u128 (R u88 Z1647 88) 128),(R u128 (R u88 Z1647 88) 128)⟩,⟨(R (R Z2593 u82 82) u118 118),Z7639,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3771⟩,⟨⟨Z922,Z5739,Z922,Z922⟩,⟨(R u40 Z1940 40),(R Z6897 u70 70),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2965,Z7758,Z2965,Z2965⟩,(R (R Z4758 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5165 u106 106),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u18 Z1302 18),Z5853,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2230,(R Z7080 u118 118),Z2230,Z2230⟩,Z3320⟩,⟨⟨(R u76 Z497 76),(R Z5318 u86 86),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R Z1499 u95 95) u125 125),Z6531,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2394,Z7359,Z2394,Z2394⟩,Z3632⟩,⟨⟨Z707,(R (R Z5548 u36 36) u100 100),Z707,Z707⟩,⟨Z1757,Z6778,Z1757,Z1757⟩,⟨(R Z2670 u36 36),Z7662,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3823⟩,⟨⟨(R u18 Z985 18),(R (R Z5764 u36 36) u100 100),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u40 Z1984 40),(R Z6941 u70 70),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z3006,Z7816,Z3006,Z3006⟩,Z4855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4890,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1093 18),(R (R Z5785 u36 36) u100 100),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2083,(R Z6984 u70 70),Z2083,Z2083⟩,(R u128 Z3108 128)⟩,⟨⟨Z272,(R (R Z5205 u84 84) u86 86),Z272,Z272⟩,⟨Z1343,Z6019,Z1343,Z1343⟩,⟨Z2295,Z7118,Z2295,Z2295⟩,Z3408⟩,⟨⟨(R u76 Z601 76),(R Z5364 u86 86),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1519,Z6663,Z1519,Z1519⟩,⟨(R u49 Z2521 49),(R Z7451 u118 118),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3697⟩,⟨⟨(R u79 Z744 79),Z5648,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1893,Z6830,Z1893,Z1893⟩,⟨Z2757,Z7693,Z2757,Z2757⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5077 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5807,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2139,(R Z7008 u70 70),Z2139,Z2139⟩,Z3196⟩,⟨⟨(R u88 Z385 88),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1398,Z6123,Z1398,Z1398⟩,⟨Z2352,Z7158,Z2352,Z2352⟩,Z3495⟩,⟨⟨(R u76 Z617 76),(R Z5389 u86 86),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1552 u86 86),(R Z6719 u70 70),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2543 49),Z7596,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3745⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5712 u36 36) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u40 Z1927 40),Z6878,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2860,(R Z7728 u118 118),Z2860,Z2860⟩,(R (R Z4474 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5149 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1282,Z5834,Z1282,Z1282⟩,⟨Z2155,(R (R Z7034 u70 70) u118 118),Z2155,Z2155⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u65 Z452 65),(R Z5283 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R Z6343 u118 118),Z1447,Z1447⟩,⟨Z2368,Z7333,Z2368,Z2368⟩,Z3579⟩,⟨⟨Z669,(R (R (R Z5466 u36 36) u100 100) u106 106),Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6742,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z7644,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3791⟩,⟨⟨Z963,Z5749,Z963,Z963⟩,⟨Z1944,(R Z6917 u70 70),Z1944,Z1944⟩,⟨Z2977,Z7765,Z2977,Z2977⟩,(R Z4775 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5174 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u18 Z1308 18),Z5857,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R (R Z2240 u111 111) u123 123),Z7097,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3326⟩,⟨⟨(R u15 Z524 15),(R (R (R Z5330 u36 36) u86 86) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1503,Z6551,Z1503,Z1503⟩,⟨(R Z2400 u106 106),Z7391,(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3639⟩,⟨⟨Z716,Z5587,Z716,Z716⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6791 u118 118),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2694 u100 100),Z7673,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3832⟩,⟨⟨Z1023,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1023,Z1023⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R Z6945 u70 70),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,⟨(R Z3015 u106 106),Z7839,(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R (R Z4863 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4899,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R Z5789 u106 106),Z1129,Z1129⟩,⟨Z2107,(R Z6989 u70 70),Z2107,Z2107⟩,Z3112⟩,⟨⟨(R u79 Z328 79),(R Z5222 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1369,(R Z6051 u70 70),Z1369,Z1369⟩,⟨Z2326,(R Z7126 u118 118),Z2326,Z2326⟩,Z3417⟩,⟨⟨(R u76 Z605 76),(R Z5372 u86 86),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1530,Z6679,Z1530,Z1530⟩,⟨(R u113 Z2527 113),(R Z7484 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3706⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5663 u36 36) u100 100),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1900,(R Z6837 u118 118),Z1900,Z1900⟩,⟨Z2769,(R Z7703 u118 118),Z2769,Z2769⟩,(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5084 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5814,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2143,(R (R Z7014 u70 70) u118 118),Z2143,Z2143⟩,(R Z3201 u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z5267 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1405,Z6147,Z1405,Z1405⟩,⟨Z2356,Z7162,Z2356,Z2356⟩,Z3510⟩,⟨⟨(R u15 Z630 15),(R (R Z5397 u86 86) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6723 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z7624,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5716 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1931,(R Z6885 u70 70),Z1931,Z1931⟩,⟨Z2912,(R Z7732 u118 118),Z2912,Z2912⟩,(R (R Z4574 u36 36) u100 100)⟩⟩,⟨⟨⟨Z147,(R (R Z5154 u36 36) u100 100),Z147,Z147⟩,⟨Z1287,(R Z5838 u106 106),Z1287,Z1287⟩,⟨Z2191,Z7057,Z2191,Z2191⟩,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R Z481 u12 12),(R (R Z5297 u84 84) u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1478,Z6455,Z1478,Z1478⟩,⟨Z2376,Z7340,Z2376,Z2376⟩,Z3596⟩,⟨⟨Z689,(R (R Z5522 u36 36) u100 100),Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6747,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z7649,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3795⟩,⟨⟨(R Z967 u84 84),(R (R Z5756 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6926 u70 70),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2986,(R Z7774 u118 118),Z2986,Z2986⟩,(R (R (R Z4789 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5183,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1320,Z5863,Z1320,Z1320⟩,⟨Z2245,(R Z7105 u118 118),Z2245,Z2245⟩,Z3352⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5341 u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1507,Z6567,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7396,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3645⟩,⟨⟨(R Z722 u70 70),Z5606,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1787 u36 36),Z6817,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7678,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3848⟩,⟨⟨(R Z1048 u17 17),(R (R (R Z5772 u36 36) u100 100) u106 106),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u40 Z2034 40),(R Z6971 u70 70),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3025 63),Z7843,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4867 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4876 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1072 u86 86),(R (R Z5778 u36 36) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z2045 40),(R Z6977 u70 70),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z3086,(R Z7849 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z261,(R (R Z5196 u84 84) u86 86),Z261,Z261⟩,⟨Z1333,Z5959,Z1333,Z1333⟩,⟨(R (R Z2266 u12 12) u36 36),Z7110,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3373⟩,⟨⟨(R u79 Z556 79),(R Z5351 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1512,Z6599,Z1512,Z1512⟩,⟨(R (R Z2502 u104 104) u111 111),Z7426,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3663⟩,⟨⟨(R u15 Z731 15),(R (R Z5615 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),Z6823,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2707 49),(R Z7683 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5058 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1161 88),(R Z5797 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2130 u106 106),(R Z6997 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R Z3121 u123 123)⟩,⟨⟨(R u79 Z341 79),(R Z5234 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z6083 u70 70),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z2344 u111 111) u125 125),Z7134,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3455⟩,⟨⟨(R u76 Z610 76),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1539,Z6699,Z1539,Z1539⟩,⟨(R u113 Z2533 113),Z7573,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3727⟩,⟨⟨(R u15 Z767 15),(R (R Z5670 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1918,(R Z6861 u118 118),Z1918,Z1918⟩,⟨Z2777,Z7720,Z2777,Z2777⟩,(R (R Z4226 u84 84) u106 106)⟩⟩,⟨⟨⟨Z113,(R (R Z5128 u36 36) u100 100),Z113,Z113⟩,⟨(R Z1257 u17 17),(R Z5822 u106 106),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2148,(R Z7026 u70 70),Z2148,Z2148⟩,(R (R Z3228 u118 118) u125 125)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1423 76),(R Z6163 u118 118),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2361,Z7169,Z2361,Z2361⟩,Z3539⟩,⟨⟨(R u79 Z647 79),(R Z5408 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z6730 u70 70),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2569 113),Z7633,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3763⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z5730,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u40 Z1937 40),(R Z6892 u70 70),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2946 113),Z7755,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4694⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z5160,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u18 Z1297 18),(R Z5847 u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2217,Z7070,Z2217,Z2217⟩,Z3317⟩,⟨⟨(R u76 Z486 76),(R Z5308 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1495 u95 95) u125 125),Z6519,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2384,Z7350,Z2384,Z2384⟩,Z3618⟩,⟨⟨Z695,(R (R Z5545 u36 36) u100 100),Z695,Z695⟩,⟨(R Z1735 u36 36),Z6775,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2665,(R Z7658 u118 118),Z2665,Z2665⟩,Z3813⟩,⟨⟨Z979,(R (R (R Z5761 u36 36) u100 100) u106 106),Z979,Z979⟩,⟨(R u40 Z1980 40),(R Z6936 u70 70),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2991,(R Z7796 u118 118),Z2991,Z2991⟩,(R (R Z4828 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4885 u106 106),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z1082 18),(R (R Z5782 u36 36) u100 100),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z6981 u70 70),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,(R Z3094 u64 64)⟩,⟨⟨Z269,(R (R Z5200 u84 84) u86 86),Z269,Z269⟩,⟨(R Z1339 u82 82),Z6007,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u76 Z2278 76),Z7115,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3380⟩,⟨⟨(R u76 Z595 76),(R Z5359 u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1516,Z6627,Z1516,Z1516⟩,⟨(R u49 Z2514 49),Z7440,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3692⟩,⟨⟨(R u15 Z739 15),(R Z5636 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1874,(R Z6827 u118 118),Z1874,Z1874⟩,⟨(R u113 Z2745 113),(R Z7687 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5071 u84 84),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 Z1218 88),Z5804,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2135,(R Z7001 u70 70),Z2135,Z2135⟩,Z3177⟩,⟨⟨Z353,(R Z5243 u84 84),Z353,Z353⟩,⟨Z1394,(R Z6099 u70 70),Z1394,Z1394⟩,⟨Z2349,Z7144,Z2349,Z2349⟩,Z3489⟩,⟨⟨(R u76 Z614 76),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R Z1548 u86 86),(R Z6713 u70 70),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2540 113),Z7584,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3739⟩,⟨⟨(R u79 Z787 79),(R (R Z5708 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,(R Z6872 u118 118),Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z7725 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5144,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1264,Z5827,Z1264,Z1264⟩,⟨Z2152,(R Z7031 u70 70),Z2152,Z2152⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1436 76),Z6291,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2365,(R Z7305 u118 118),Z2365,Z2365⟩,Z3574⟩,⟨⟨(R u79 Z658 79),(R Z5414 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u128 (R u88 Z1650 88) 128),Z6736,(R u128 (R u88 Z1650 88) 128),(R u128 (R u88 Z1650 88) 128)⟩,⟨Z2594,Z7640,Z2594,Z2594⟩,Z3773⟩,⟨⟨(R Z940 u17 17),Z5740,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1941,(R Z6898 u70 70),Z1941,Z1941⟩,⟨Z2966,(R Z7761 u118 118),Z2966,Z2966⟩,Z4764⟩⟩,⟨⟨⟨Z194,Z5166,Z194,Z194⟩,⟨(R u18 Z1303 18),Z5854,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z2236 u111 111) u123 123),Z7081,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3322⟩,⟨⟨(R u76 Z499 76),(R Z5327 u86 86),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1500,Z6535,Z1500,Z1500⟩,⟨(R Z2395 u106 106),(R Z7368 u118 118),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3633⟩,⟨⟨Z709,(R (R Z5549 u36 36) u100 100),Z709,Z709⟩,⟨(R (R Z1759 u100 100) u106 106),Z6781,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2671 u36 36),Z7664,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3829⟩,⟨⟨(R u18 Z986 18),(R (R Z5765 u36 36) u100 100),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2016,(R Z6942 u70 70),Z2016,Z2016⟩,⟨(R Z3012 u106 106),Z7833,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R Z4859 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4891,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z1094 18),(R (R Z5786 u36 36) u100 100),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2084,(R Z6986 u70 70),Z2084,Z2084⟩,(R u128 Z3109 128)⟩,⟨⟨Z273,(R (R Z5206 u84 84) u86 86),Z273,Z273⟩,⟨Z1363,(R Z6023 u118 118),Z1363,Z1363⟩,⟨Z2300,Z7119,Z2300,Z2300⟩,Z3412⟩,⟨⟨(R u76 Z602 76),(R (R Z5366 u86 86) u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1520,(R Z6667 u118 118),Z1520,Z1520⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7459 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3701⟩,⟨⟨(R u79 Z747 79),(R (R Z5653 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,Z6831,Z1894,Z1894⟩,⟨Z2762,Z7694,Z2762,Z2762⟩,Z3880⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5810,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2140,(R Z7010 u70 70),Z2140,Z2140⟩,Z3197⟩,⟨⟨(R u88 Z396 88),(R Z5259 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1399,Z6127,Z1399,Z1399⟩,⟨Z2353,Z7159,Z2353,Z2353⟩,Z3496⟩,⟨⟨Z618,(R Z5393 u86 86),Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6720 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),Z7604,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3746⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5713 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u40 Z1928 40),(R Z6881 u118 118),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u40 Z2871 40),Z7729,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z4543⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1283,Z5835,Z1283,Z1283⟩,⟨Z2156,(R Z7035 u70 70),Z2156,Z2156⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z455,(R Z5288 u84 84),Z455,Z455⟩,⟨Z1469,Z6347,Z1469,Z1469⟩,⟨Z2369,Z7335,Z2369,Z2369⟩,Z3589⟩,⟨⟨Z671,(R (R Z5469 u36 36) u100 100),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6744,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z7646,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3792⟩,⟨⟨(R Z964 u84 84),(R (R Z5753 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,(R Z6920 u70 70),Z1955,Z1955⟩,⟨Z2978,(R Z7766 u118 118),Z2978,Z2978⟩,(R Z4776 u84 84)⟩⟩,⟨⟨⟨Z218,Z5178,Z218,Z218⟩,⟨Z1311,Z5858,Z1311,Z1311⟩,⟨(R (R Z2241 u111 111) u123 123),Z7101,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3327⟩,⟨⟨(R u15 Z531 15),(R (R Z5333 u86 86) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,Z6555,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7392,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3641⟩,⟨⟨(R Z718 u70 70),(R (R Z5598 u36 36) u100 100),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1763 u106 106),Z6792,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2695 u84 84),Z7674,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3841⟩,⟨⟨Z1025,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1025,Z1025⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),(R Z6959 u70 70),(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,⟨(R Z3016 u106 106),(R Z7840 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R (R Z4864 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4900,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1153 u24 24),Z5792,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,(R (R Z6990 u70 70) u118 118),Z2108,Z2108⟩,(R u128 Z3114 128)⟩,⟨⟨(R u79 Z331 79),(R Z5223 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1370,(R Z6063 u70 70),Z1370,Z1370⟩,⟨Z2328,Z7127,Z2328,Z2328⟩,Z3418⟩,⟨⟨(R u76 Z606 76),(R (R (R Z5373 u36 36) u86 86) u100 100),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1532,(R Z6683 u118 118),Z1532,Z1532⟩,⟨(R u113 Z2528 113),(R Z7486 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3710⟩,⟨⟨(R u15 Z760 15),(R (R Z5664 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1901,Z6838,Z1901,Z1901⟩,⟨Z2773,Z7709,Z2773,Z2773⟩,Z4018⟩⟩,⟨⟨⟨Z88,(R Z5087 u86 86),Z88,Z88⟩,⟨Z1235,(R Z5817 u106 106),Z1235,Z1235⟩,⟨Z2144,(R Z7015 u70 70),Z2144,Z2144⟩,(R u128 Z3215 128)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5268 u36 36) u84 84) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1407,Z6151,Z1407,Z1407⟩,⟨Z2357,Z7163,Z2357,Z2357⟩,Z3517⟩,⟨⟨(R u15 Z632 15),(R (R Z5398 u86 86) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1606,(R Z6725 u70 70),Z1606,Z1606⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7626,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5719,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1932,(R Z6886 u70 70),Z1932,Z1932⟩,⟨(R u49 Z2920 49),(R Z7739 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4578 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5155 u36 36) u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1288,(R Z5839 u106 106),Z1288,Z1288⟩,⟨Z2210,Z7065,Z2210,Z2210⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R Z482 u12 12),(R Z5298 u84 84),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1479,Z6479,Z1479,Z1479⟩,⟨Z2377,(R Z7341 u118 118),Z2377,Z2377⟩,Z3613⟩,⟨⟨Z690,(R (R Z5532 u36 36) u100 100),Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6767,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z7650 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3799⟩,⟨⟨Z969,(R (R Z5757 u36 36) u100 100),Z969,Z969⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6929 u70 70),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2987,Z7775,Z2987,Z2987⟩,(R Z4791 u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5186,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1321,Z5864,Z1321,Z1321⟩,⟨Z2248,Z7106,Z2248,Z2248⟩,Z3357⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1508,Z6571,Z1508,Z1508⟩,⟨Z2454,(R Z7397 u118 118),Z2454,Z2454⟩,Z3647⟩,⟨⟨(R Z723 u70 70),(R (R Z5609 u36 36) u100 100),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1788 u36 36),Z6818,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2699 u84 84) u100 100),Z7679,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3854⟩,⟨⟨Z1063,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1063,Z1063⟩,⟨(R u40 Z2038 40),(R Z6972 u70 70),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3037 63),(R Z7844 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4869 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24780 ok24780)
