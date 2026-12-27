import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37422 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 118757188665364) (lf 90117)) (node (lf 1318945) (lf 12483657786) (lf 1044946171204288572) (lf 1318945)) (node (lf 16040714443) (lf 122608834625572) (lf 16040714443) (lf 16040714443)) (node (lf 16443662515) (lf 666607517815701512) (lf 16443662515) (lf 16443662515))) (node (node (lf 92918464454791) (lf 131954482970736) (lf 107758314094628) (lf 92918464454791)) (node (lf 128105521160329) (lf 116562057658446) (lf 1098997070428012626) (lf 128105521160329)) (node (lf 12617996332616565440534) (lf 1098983323848310826) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298289549712696230074) (lf 74772965195784) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 26939175837705) (lf 1134992876326060056) (lf 8560118005998136262698) (lf 26939175837705)) (node (lf 12550824083) (lf 74773166325768) (lf 12550824083) (lf 12550824083)) (node (lf 1153045214564909216) (lf 122609640030268) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3318163) (lf 747674511205515276) (lf 3318163) (lf 3318163))) (node (node (lf 10330320810210796666888) (lf 138548935098396) (lf 134148203970608) (lf 10330320810210796666888)) (node (lf 516143) (lf 1044957718492545036) (lf 516143) (lf 516143)) (node (lf 132506789388457) (lf 122610043732050) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326259) (lf 81371108507668) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1335431) (lf 3375473) (lf 91265639432228) (lf 1335431)) (node (lf 1466531) (lf 1008922876307046484) (lf 9002902928456405270596) (lf 1466531)) (node (lf 50033618231379) (lf 14966161444) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681428) (lf 1098953083654012936) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10403029131) (lf 16913031292) (lf 115455969345572) (lf 10403029131)) (node (lf 129205167038635) (lf 131956025983066) (lf 129205167038635) (lf 129205167038635)) (node (lf 123159866687700) (lf 122609640030256) (lf 123159866687700) (lf 123159866687700)) (node (lf 140754468946164) (lf 9002902895471056437256) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5570453523) (lf 1008901980485435416) (lf 118759201587248) (lf 5570453523)) (node (lf 31339772796967) (lf 945830694914506760) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892547) (lf 945863680263340100) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 7231952416195958210572) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 1008892086491807772) (lf 1098979471933276216) (lf 14698111123)) (node (lf 15369674949) (lf 122605479002132) (lf 15369674949) (lf 15369674949)) (node (lf 15772246187) (lf 127557845188703) (lf 15772246187) (lf 15772246187)) (node (lf 3260741) (lf 909808493555744788) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 14495907876) (lf 4630683653)) (node (lf 100617059360903) (lf 138550008840312) (lf 107759388033092) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 1004413778718703654) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 801715503818473480) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321394720907) (lf 981879286431170576) (lf 1044926379994775590) (lf 86321394720907)) (node (lf 26941189349415) (lf 9298239990318203011150) (lf 26941189349415) (lf 26941189349415)) (node (lf 1126021967331803290) (lf 882803389875388466) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105567) (lf 1044909887320719368) (lf 2105567) (lf 2105567))) (node (node (lf 83418980732527781374738436) (lf 1008926169741606936) (lf 127550328635440) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 105012755988492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852564517) (lf 909835982755938374) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 882782500026875916) (lf 3473695) (lf 3473695))) (node (node (lf 86322065875085) (lf 7896026211044618059816) (lf 909828285973217336) (lf 86322065875085)) (node (lf 7047012421) (lf 1004418175557320724) (lf 7047012421) (lf 7047012421)) (node (lf 7449731119) (lf 134155384815708) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 828743702544842772) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355786375) (lf 1597464) (lf 1044936275599491108) (lf 13355786375)) (node (lf 57728185999399) (lf 119858981978166) (lf 1098987168514932806) (lf 57728185999399)) (node (lf 134704470319301) (lf 1098983323579875366) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710125199416) (lf 8560090965708674318344) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3154255887) (lf 131951059927056) (lf 891803992932794406) (lf 3154255887)) (node (lf 26941189333009) (lf 1135030259722158176) (lf 26941189333009) (lf 26941189333009)) (node (lf 794719) (lf 1004410481391730744) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 666609717912698892) (lf 8658067553) (lf 8658067553))) (node (node (lf 3691192343) (lf 963864888726962204) (lf 945866977925742640) (lf 3691192343)) (node (lf 102816351084699) (lf 1004410478438940684) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257831) (lf 945866978798223434) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 1044912086343974924) (lf 3195179) (lf 3195179))) (node (node (lf 86441664369572614215221262) (lf 8265123222106065813544) (lf 1098979471933669432) (lf 86441664369572614215221262)) (node (lf 15772377291) (lf 105014769303588) (lf 15772377291) (lf 15772377291)) (node (lf 13577312605488510992432) (lf 7453115184498247565320) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3359063) (lf 9002893894868871446548) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 90119) (lf 3260771) (lf 1044916484390486036) (lf 90119)) (node (lf 2214797329) (lf 14631141466) (lf 14496268348) (lf 2214797329)) (node (lf 8781650092016033906830) (lf 115461539381284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 747672307484622856) (lf 16846315699) (lf 16846315699))) (node (node (lf 756683911430455428) (lf 13087752250) (lf 909835981346619428) (lf 756683911430455428)) (node (lf 1044936279962468488) (lf 131955220676686) (lf 1044950569519480914) (lf 1044936279962468488)) (node (lf 135804250415315) (lf 122607492284464) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732019293) (lf 7305793433487435923464) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10035244966473436872712) (lf 954855485616750616) (lf 8560172049193664806954) (lf 10035244966473436872712)) (node (lf 133603213598867) (lf 105012487651336) (lf 133603213598867) (lf 133603213598867)) (node (lf 827427) (lf 6376095804) (lf 827427) (lf 827427)) (node (lf 3178765) (lf 801717702841729036) (lf 3178765) (lf 3178765))) (node (node (lf 10330428900450345582600) (lf 8265069172313467502620) (lf 972878686527619122) (lf 10330428900450345582600)) (node (lf 1597507) (lf 1098983321835044876) (lf 1597507) (lf 1597507)) (node (lf 128108541542568) (lf 1044950575089516626) (lf 128108541542568) (lf 128108541542568)) (node (lf 3522871) (lf 747678906030800916) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3506545) (lf 93462515236900) (lf 1597579)) (node (lf 10773348921001831055364) (lf 1008923975818674262) (lf 909834884116725828) (lf 10773348921001831055364)) (node (lf 102158438002440724053245970) (lf 860280998456541222) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 7231871349203642138632) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624270987) (lf 954842291477086224) (lf 14496399396) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 15033368672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1794139) (lf 6376095792) (lf 1794139) (lf 1794139)) (node (lf 17181942004) (lf 8560199052099731406856) (lf 17181942004) (lf 17181942004))) (node (node (lf 12013707411) (lf 12482723864) (lf 882806686598234160) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 105012488011784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990851) (lf 107764958068804) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 972878683977482252) (lf 3408153) (lf 3408153))) (node (node (lf 8043618171440365453450) (lf 783720904437121064) (lf 972885284000137272) (lf 8043618171440365453450)) (node (lf 6912860231) (lf 81370236289044) (lf 6912860231) (lf 6912860231)) (node (lf 13429788193594314408036) (lf 14496399455) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 1044916484390125588) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 134148203610148) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 113261375242286) (lf 1098986069003436100) (lf 8486322024707362447522)) (node (lf 51132995624981) (lf 118758396649510) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 891787497708060680) (lf 16577880247) (lf 16577880247))) (node (node (lf 11610988683) (lf 1135001673762045968) (lf 972878685722312742) (lf 11610988683)) (node (lf 25841409253391) (lf 9298140914424935563348) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332555816989) (lf 118760075051058) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 9003056017858387312648) (lf 2056415) (lf 2056415))) (node (node (lf 10182981046451145187332) (lf 123153356161048) (lf 909834881834975280) (lf 10182981046451145187332)) (node (lf 31339772715033) (lf 747674510333100044) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443547845) (lf 122610043633734) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 9002902897670079692812) (lf 3195173) (lf 3195173))) (node (node (lf 87971467575444) (lf 119858042454056) (lf 945857082992246840) (lf 87971467575444)) (node (lf 180324605132808) (lf 81370236551188) (lf 180324605132808) (lf 180324605132808)) (node (lf 16175194287) (lf 1099005860212703327) (lf 16175194287) (lf 16175194287)) (node (lf 3359055) (lf 909808493555843092) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 927833893154439208) (lf 108856349261860) (lf 13355901063)) (node (lf 57727649128485) (lf 138550679928886) (lf 972892981789605962) (lf 57727649128485)) (node (lf 119311307415701) (lf 105014769451050) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389615707) (lf 7453313342881852227592) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956871) (lf 927820696129224720) (lf 1044926379995136038) (lf 9731956871)) (node (lf 1369121227842846736) (lf 12818571312) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1843423) (lf 1004418177973239864) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 828739301008506892) (lf 17249050865) (lf 17249050865))) (node (node (lf 3691175943) (lf 95667980976156) (lf 1098989367538040880) (lf 3691175943)) (node (lf 1126004372998078634) (lf 909832137485139980) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16577781927) (lf 111063492952138) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 1098955282677858316) (lf 3326251) (lf 3326251))) (node (node (lf 1564833) (lf 9298239969427482083368) (lf 118760409694268) (lf 1564833)) (node (lf 1663173) (lf 105015306240036) (lf 1663173) (lf 1663173)) (node (lf 16175194345) (lf 8559919828922833928200) (lf 16175194345) (lf 16175194345)) (node (lf 3490139) (lf 891794097328144404) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 9003056024455457079316) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 16912842876) (lf 127550328897596) (lf 15100813469)) (node (lf 16175079631) (lf 14967046180) (lf 16175079631) (lf 16175079631)) (node (lf 68727597867123) (lf 882780298319003656) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1138699) (lf 14631329882) (lf 108858899480612) (lf 1138699)) (node (lf 10994520702000933650442) (lf 131955623329876) (lf 134154915053660) (lf 10994520702000933650442)) (node (lf 9076798002144061571270) (lf 107764957872176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926889492541) (lf 882780299929878536) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88520417976457) (lf 116559775957016) (lf 909820589391822890) (lf 88520417976457)) (node (lf 16443138197) (lf 74773166522376) (lf 16443138197) (lf 16443138197)) (node (lf 106994141370981130044981282) (lf 14966161468) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 909804095509233676) (lf 3326221) (lf 3326221))) (node (node (lf 6107144219) (lf 9298113862040845713436) (lf 882803390747803698) (lf 6107144219)) (node (lf 680003) (lf 81370236092436) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 1098993770618060882) (lf 7449976939) (lf 7449976939)) (node (lf 3178813) (lf 9002758786880050085908) (lf 3178813) (lf 3178813)))) (node (node (node (lf 872488965) (lf 3277173) (lf 93465736462372) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 1008926174841929818) (lf 8560235113882099269700) (lf 88858040197222780681601030)) (node (lf 133605092925651) (lf 860288695038050342) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980549861) (lf 747672312182259720) (lf 16980549861) (lf 16980549861))) (node (node (lf 7453250302387237781643) (lf 9297861653864642740240) (lf 134148203970596) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 16912449656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104576584825608357357895706) (lf 7248535600) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 945830694713180168) (lf 1007735) (lf 1007735))) (node (node (lf 12013756563) (lf 14630469656) (lf 118759604289584) (lf 12013756563)) (node (lf 135802102669491) (lf 1044909887320743944) (lf 135802102669491) (lf 135802102669491)) (node (lf 7315726437) (lf 1044942872669577284) (lf 7315726437) (lf 7315726437)) (node (lf 3522841) (lf 9002839847275296391180) (lf 3522841) (lf 3522841))) (node (node (lf 33537050976269) (lf 963864889532268584) (lf 9002893914660080746552) (lf 33537050976269)) (node (lf 127008023109831) (lf 1004410478975811604) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441399517284) (lf 134155385634932) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342663) (lf 828743699323617300) (lf 3342663) (lf 3342663)))) (node (node (node (lf 882786900221427845) (lf 3383707) (lf 97863783039012) (lf 882786900221427845)) (node (lf 1384489) (lf 131953073193006) (lf 972892981521170502) (lf 1384489)) (node (lf 64327672045637) (lf 122606687322150) (lf 64327672045637) (lf 64327672045637)) (node (lf 1112522164304265398) (lf 74772965097480) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10537279629) (lf 100065222246416) (lf 118758396362790) (lf 10537279629)) (node (lf 91277957943850287122137102) (lf 9298140915524447191126) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68725987057749) (lf 122607492628530) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023615) (lf 6789068428839538032652) (lf 2023615) (lf 2023615))) (node (node (lf 10537312389) (lf 92369446043676) (lf 1044942872669356080) (lf 10537312389)) (node (lf 12416639145) (lf 76972189679628) (lf 12416639145) (lf 12416639145)) (node (lf 7986815079) (lf 1044943978019749958) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 9002920912068589207564) (lf 3326245) (lf 3326245))) (node (node (lf 270359) (lf 138549740404776) (lf 1044953873154637880) (lf 270359)) (node (lf 58829979639883) (lf 105013293449236) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 5460866824533992112136) (lf 16040911023) (lf 16040911023)) (node (lf 3539279) (lf 1044916484390223892) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13745036271623) (lf 1409187) (lf 6174507044) (lf 13745036271623)) (node (lf 31339370061833) (lf 9298167919530025418806) (lf 118760812675146) (lf 31339370061833)) (node (lf 972894631594852500) (lf 891817740988891178) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16980599019) (lf 8560117987306438590472) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706443) (lf 9298140877041540218896) (lf 828755793683021866) (lf 13892706443)) (node (lf 1466419) (lf 127556167467103) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 1044940129259290680) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 118756651335692) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 8264961085922410414108) (lf 115455969345584) (lf 12282159239)) (node (lf 68723570860061) (lf 1004418175020449804) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642343) (lf 1044946171204460618) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178801) (lf 81367887282196) (lf 3178801) (lf 3178801))) (node (node (lf 1564827) (lf 1080959579624177710) (lf 1098986069003108412) (lf 1564827)) (node (lf 13557596300) (lf 4228349988) (lf 13557596300) (lf 13557596300)) (node (lf 7852679251) (lf 666607514862911496) (lf 7852679251) (lf 7852679251)) (node (lf 3293533) (lf 8560199058696801173524) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1335429) (lf 3260781) (lf 91263491948580) (lf 1335429)) (node (lf 352291) (lf 1080977171810222158) (lf 7453376426261984362564) (lf 352291)) (node (lf 1974417) (lf 127556167467044) (lf 1974417) (lf 1974417)) (node (lf 68727597867093) (lf 118756382900232) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5033287691) (lf 1335416) (lf 111057922768932) (lf 5033287691)) (node (lf 102816082665643) (lf 131955757547606) (lf 127550597431388) (lf 102816082665643)) (node (lf 9076798001593970114710) (lf 108858027065392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 7453376393276635529224) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 720655664502898824) (lf 11543707672) (lf 1044928579286925354) (lf 720655664502898824)) (node (lf 134152768077972) (lf 891787499385962504) (lf 134152768077972) (lf 134152768077972)) (node (lf 1876163) (lf 909834889686761540) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 1044912086343614476) (lf 3490065) (lf 3490065))) (node (node (lf 10537361547) (lf 8855419025868775440412) (lf 118759604322360) (lf 10537361547)) (node (lf 1728707) (lf 1004393986301149204) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 14497079388) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 828743699055116308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 107756703318052) (lf 1409392645)) (node (lf 96218610196615) (lf 123156846018656) (lf 1044953873959944260) (lf 96218610196615)) (node (lf 8929206034056162730178) (lf 1004410480183771174) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 7748398197666958622728) (lf 2023543) (lf 2023543))) (node (node (lf 1206973497100812292) (lf 819749699845537808) (lf 828753594659766310) (lf 1206973497100812292)) (node (lf 11611226252) (lf 8265105228598277226574) (lf 11611226252) (lf 11611226252)) (node (lf 138003407790235) (lf 134155384815664) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138689183988937637950) (lf 118756383358984) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1220629) (lf 16912449560) (lf 1098979471933243440) (lf 1220629)) (node (lf 135801968418983) (lf 1098953083654496264) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852630117) (lf 1098986074036666436) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 76973062193164) (lf 3490077) (lf 3490077))) (node (node (lf 85835946946058649289785356) (lf 94569275260968) (lf 8560181064089500958776) (lf 85835946946058649289785356)) (node (lf 963883583311200390) (lf 909808494965243924) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211047) (lf 7248535644) (lf 7584211047) (lf 7584211047)) (node (lf 3490121) (lf 7748461254658811691028) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4765048839) (lf 1597475) (lf 909828284765110308) (lf 4765048839)) (node (lf 57727112241189) (lf 102266795671606) (lf 118760544239686) (lf 57727112241189)) (node (lf 12544308438262509879316) (lf 105014501408806) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515496) (lf 6789203534629336137736) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11610988677) (lf 113259361976336) (lf 7453367402570055188518) (lf 11610988677)) (node (lf 1071961176664260774) (lf 9298167939321234718810) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12839492374438441861204) (lf 1099000916571226162) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445859000902036996286) (lf 7453151215494289850380) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 954848892909928580) (lf 783720903631814684) (lf 108857825738800) (lf 954848892909928580)) (node (lf 67624059232307) (lf 860288693293219852) (lf 67624059232307) (lf 67624059232307)) (node (lf 6912794663) (lf 122608834936902) (lf 6912794663) (lf 6912794663)) (node (lf 3260711) (lf 118756651794444) (lf 3260711) (lf 3260711))) (node (node (lf 221199) (lf 8855392010868080934952) (lf 101162318266424) (lf 221199)) (node (lf 12175328513094792527882) (lf 1099000914557960212) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946225) (lf 630578717843881992) (lf 62129856946225) (lf 62129856946225)) (node (lf 3277139) (lf 972885281584218132) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1677860873) (lf 117659288232022) (lf 891820483057057828) (lf 1677860873)) (node (lf 89464347826474012186542088) (lf 131953878499386) (lf 1044946171472969802) (lf 89464347826474012186542088)) (node (lf 1098997070629994644) (lf 93464864456746) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16846315707) (lf 891787497708158984) (lf 16846315707) (lf 16846315707))) (node (node (lf 7600842263877932630150) (lf 10469212184) (lf 93464662769706) (lf 7600842263877932630150)) (node (lf 11289920815357025861650) (lf 860268901815189512) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12987084341976450695200) (lf 1099000916973879352) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3252619) (lf 6789149493632830849036) (lf 3252619) (lf 3252619))) (node (node (lf 31337759301653) (lf 119857237147676) (lf 14496399408) (lf 31337759301653)) (node (lf 173731159187484) (lf 76972190040076) (lf 173731159187484) (lf 173731159187484)) (node (lf 7584161833) (lf 1098989372571549770) (lf 7584161833) (lf 7584161833)) (node (lf 3195187) (lf 945837291111481364) (lf 3195187) (lf 3195187))) (node (node (lf 1826967) (lf 954863188104085558) (lf 108858899480636) (lf 1826967)) (node (lf 12322920488879339946054) (lf 107758515421220) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7718199347) (lf 7305577260705321746440) (lf 7718199347) (lf 7718199347)) (node (lf 3408225) (lf 945837291782946836) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 1044953870738718740) (lf 155653)) (node (lf 2214830105) (lf 13825835086) (lf 111057922768956) (lf 2214830105)) (node (lf 16040714439) (lf 111063492804644) (lf 16040714439) (lf 16040714439)) (node (lf 16577880275) (lf 8559955857719852957704) (lf 16577880275) (lf 16577880275))) (node (node (lf 92918464454789) (lf 11678277678) (lf 1044942872669356068) (lf 92918464454789)) (node (lf 101166412513416) (lf 117661569302606) (lf 1044950569250947154) (lf 101166412513416)) (node (lf 12618104422856248672278) (lf 1098971775352168490) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 1044909887320457224) (lf 2072701) (lf 2072701))) (node (node (lf 26940249612301) (lf 94569274605592) (lf 882798990016872490) (lf 26940249612301)) (node (lf 16308986035) (lf 122604673597448) (lf 16308986035) (lf 16308986035)) (node (lf 843877) (lf 14497079356) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 9002758782482003574796) (lf 3211529) (lf 3211529))) (node (node (lf 10330428900450345598996) (lf 7822347314543632957468) (lf 127550597431344) (lf 10330428900450345598996)) (node (lf 1564859) (lf 105012756578316) (lf 1564859) (lf 1564859)) (node (lf 131957033582820) (lf 115461539463250) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359031) (lf 1098959680723779604) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3441009) (lf 1044926379994693668) (lf 1597575)) (node (lf 1315073083908046852) (lf 1080980470345105492) (lf 972888583340376132) (lf 1315073083908046852)) (node (lf 63228026183699) (lf 134153237332004) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724918087124272316500) (lf 747672308155727880) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11476770955) (lf 119854821228579) (lf 1098993765584617508) (lf 11476770955)) (node (lf 129204227498123) (lf 14630715482) (lf 129204227498123) (lf 129204227498123)) (node (lf 14564376788) (lf 14497079344) (lf 14564376788) (lf 14564376788)) (node (lf 140754468946164) (lf 7748542312855034740744) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 82814444134824463330082835) (lf 1135002771930857496) (lf 97862709297200) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 118760074706952) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892515) (lf 1004418178778546244) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 7305739392490930634764) (lf 3293461) (lf 3293461))) (node (node (lf 12550627467) (lf 9298167905236374257692) (lf 7305793459875714990136) (lf 12550627467)) (node (lf 1026937276495052932) (lf 860285395295158292) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1126030764498567338) (lf 127558315868264) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293509) (lf 945837291111579668) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 6174408740) (lf 4630814725)) (node (lf 127005875364007) (lf 100067235512366) (lf 1098986069003305028) (lf 127005875364007)) (node (lf 1744981) (lf 945860936248999974) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 828737101985349640) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940491) (lf 1008900884195442704) (lf 828753594928267302) (lf 9731940491)) (node (lf 26941189349391) (lf 8265105231896812109908) (lf 26941189349391) (lf 26941189349391)) (node (lf 9224371956382669815962) (lf 1004410480989077554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 74774039199752) (lf 2105535) (lf 2105535))) (node (node (lf 10182981046451145187346) (lf 119854821228568) (lf 7248248880) (lf 10182981046451145187346)) (node (lf 9076653869361651826838) (lf 76972189581324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778560549) (lf 945864786217418822) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 972886380558991372) (lf 3490079) (lf 3490079))) (node (node (lf 88521223348365) (lf 102265856147496) (lf 909828287046959160) (lf 88521223348365)) (node (lf 4765294601) (lf 118760074805268) (lf 4765294601) (lf 4765294601)) (node (lf 16175194347) (lf 127556167499880) (lf 16175194347) (lf 16175194347)) (node (lf 3260747) (lf 9002839851673342902292) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 101162317971492) (lf 11208351879)) (node (lf 57727112241161) (lf 123157516910646) (lf 1044943972449714246) (lf 57727112241161)) (node (lf 117112149942421) (lf 1098969576328912934) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 828737102253850632) (lf 2056315) (lf 2056315))) (node (node (lf 5301739535) (lf 9664659472) (lf 909818390368567334) (lf 5301739535)) (node (lf 62125695688745) (lf 1135039055815180400) (lf 62125695688745) (lf 62125695688745)) (node (lf 778331) (lf 891817741928415288) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 9002677717688710758412) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838675991) (lf 981879287236476956) (lf 118760812396592) (lf 5838675991)) (node (lf 138001260109995) (lf 891817738975625228) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911047) (lf 118760813355082) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 76973062455308) (lf 3244331) (lf 3244331))) (node (node (lf 1319067) (lf 9298140890235679752232) (lf 891820483057057852) (lf 1319067)) (node (lf 14698504331) (lf 122606955348004) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242032) (lf 7748263089678137262088) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3424599) (lf 972886381095862292) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3309923) (lf 81371108966420) (lf 155655)) (node (lf 6509830169) (lf 15033794656) (lf 127557845188668) (lf 6509830169)) (node (lf 1843407) (lf 122609640030244) (lf 1843407) (lf 1843407)) (node (lf 16309182643) (lf 74770012209160) (lf 16309182643) (lf 16309182643))) (node (node (lf 92368171745412) (lf 13826023502) (lf 118760543928356) (lf 92368171745412)) (node (lf 1044936279962468488) (lf 13825409102) (lf 1098993765584830546) (lf 1044936279962468488)) (node (lf 119311441748119) (lf 105015708942384) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732019261) (lf 7453367386077380771848) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 79724190736521) (lf 981877083783626776) (lf 882798992701292586) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 860288693024784392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876647) (lf 127556167467068) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 828739301008605196) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 9298086840443081441308) (lf 882803388063383602) (lf 1269787)) (node (lf 565315) (lf 1098955282677751820) (lf 565315) (lf 565315)) (node (lf 131957033582760) (lf 1044950569250971730) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359035) (lf 7453232284685629177876) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3539313) (lf 882798990016725028) (lf 1335443)) (node (lf 1315106069256880132) (lf 1080981569856733270) (lf 9002920942854914785348) (lf 1315106069256880132)) (node (lf 102158438020455122562727954) (lf 105014500917286) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549875) (lf 972868788104249352) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476885643) (lf 85771570872336) (lf 134154915053604) (lf 11476885643)) (node (lf 8633913991695816810658) (lf 138553498501216) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51133398278219) (lf 14966030384) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 909801898767892488) (lf 1056887) (lf 1056887))) (node (node (lf 14161191059) (lf 13825064984) (lf 891813885987192880) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 74773166784520) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990819) (lf 107758515617860) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 828739303424589836) (lf 3424537) (lf 3424537))) (node (node (lf 1286173) (lf 819749701456150568) (lf 882806688208945208) (lf 1286173)) (node (lf 5302181895) (lf 122605479100436) (lf 5302181895) (lf 5302181895)) (node (lf 13429788193594314408036) (lf 14967046252) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227975) (lf 81371108605972) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 97860561813540) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 116559910174766) (lf 972888583474593862) (lf 8486285992611741450374)) (node (lf 64327135158341) (lf 122610043371558) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 909801896485978120) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720901) (lf 95667175669776) (lf 828753597075750950) (lf 86321394720901)) (node (lf 61026049810471) (lf 1008922872817385556) (lf 61026049810471) (lf 61026049810471)) (node (lf 68725718605909) (lf 122610043469874) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 1098953083654602760) (lf 2056383) (lf 2056383))) (node (node (lf 10537312403) (lf 1135030259721961496) (lf 945863679390810160) (lf 10537312403)) (node (lf 66524279136297) (lf 1004393985764278284) (lf 66524279136297) (lf 66524279136297)) (node (lf 134155989721284) (lf 108864469696582) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227941) (lf 7748542315054057996300) (lf 3227941) (lf 3227941))) (node (node (lf 87971467575436) (lf 123156577386536) (lf 945857084065988664) (lf 87971467575436)) (node (lf 180326886850568) (lf 122605479362580) (lf 180326886850568) (lf 180326886850568)) (node (lf 16040943823) (lf 134153237332076) (lf 16040943823) (lf 16040943823)) (node (lf 3440975) (lf 945837291111677972) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13356032135) (lf 963862690173468712) (lf 111055640952868) (lf 13356032135)) (node (lf 31338833158153) (lf 8265069186607118663734) (lf 945866978596896842) (lf 31338833158153)) (node (lf 134704738771093) (lf 882810541734133802) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389615675) (lf 7748461248061741924360) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745239183) (lf 9298113855443775946768) (lf 1098969576328888358) (lf 11745239183)) (node (lf 1369155862660497448) (lf 105015709261880) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1827035) (lf 118760075100216) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 76969840771084) (lf 17249050849) (lf 17249050849))) (node (node (lf 5838921751) (lf 7822203199355556839452) (lf 118761349333040) (lf 5838921751)) (node (lf 1126004372998078618) (lf 909804096918732812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15503777959) (lf 111057050501194) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 747678904554389524) (lf 3359023) (lf 3359023))) (node (node (lf 1826977) (lf 1134999473396580392) (lf 107758314094652) (lf 1826977)) (node (lf 1663117) (lf 122607492284452) (lf 1663117) (lf 1663117)) (node (lf 17248952553) (lf 630578721870413832) (lf 17248952553) (lf 17248952553)) (node (lf 3178845) (lf 9002902902068126203924) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1098959680724369428) (lf 1106053)) (node (lf 123156108116112) (lf 954876382243618894) (lf 7248511036) (lf 123156108116112)) (node (lf 15101190289) (lf 12818546724) (lf 15101190289) (lf 15101190289)) (node (lf 66528306159701) (lf 891787497707962376) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1812045835) (lf 15033720928) (lf 1098987168514752548) (lf 1812045835)) (node (lf 10994736881380318601250) (lf 14228062292) (lf 127557845221480) (lf 10994736881380318601250)) (node (lf 8191327264458147414166) (lf 107758515421232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366109) (lf 8560172030501967134728) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731940489) (lf 117659287601176) (lf 9002920928561263624234) (lf 9731940489)) (node (lf 16443187349) (lf 882810539452432392) (lf 16443187349) (lf 16443187349)) (node (lf 1892581) (lf 891820491177246788) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 945832893065068556) (lf 3375377) (lf 3375377))) (node (node (lf 3959644179) (lf 8043744272225569259548) (lf 8560181060790966075442) (lf 3959644179)) (node (lf 1614019) (lf 122605478903828) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 1098993765584724050) (lf 7315742795) (lf 7315742795)) (node (lf 3244349) (lf 6789167512429386874900) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1409359877) (lf 3309941) (lf 97859890708516) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1080983768879988826) (lf 945863681135755332) (lf 88859811084653856798556166)) (node (lf 118211795902611) (lf 105014501015590) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549845) (lf 9002758780282980319240) (lf 16980549845) (lf 16980549845))) (node (node (lf 1155085) (lf 774711504548462608) (lf 127550597431332) (lf 1155085)) (node (lf 11611226252) (lf 8043735292514105196622) (lf 11611226252) (lf 11611226252)) (node (lf 138003407855819) (lf 14966161456) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007711) (lf 8560235080896750436360) (lf 1007711) (lf 1007711))) (node (node (lf 14161240211) (lf 15033171992) (lf 101161244229680) (lf 14161240211)) (node (lf 101717107859607) (lf 105012488142856) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852597349) (lf 107764958199876) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 909804095509331980) (lf 3375389) (lf 3375389))) (node (node (lf 51129237020685) (lf 981879288041783336) (lf 7453376419664914595896) (lf 51129237020685)) (node (lf 118211393151111) (lf 891817739512496148) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441600868452) (lf 127556167467100) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3375433) (lf 7231952420594004721684) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1105927) (lf 3441023) (lf 101159096746020) (lf 1105927)) (node (lf 26940786663461) (lf 11677925422) (lf 9002956972751445442630) (lf 26940786663461)) (node (lf 51132995510293) (lf 1044940128051331110) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393833) (lf 1044909887320358920) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11611021453) (lf 7896026197850478526480) (lf 91265639612454) (lf 11611021453)) (node (lf 96218744414351) (lf 9298239994716249522262) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555767837) (lf 1044940128856637490) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958111) (lf 666609714691473420) (lf 1958111) (lf 1958111))) (node (node (lf 117108525670533) (lf 8043537106642709839900) (lf 107759387836464) (lf 117108525670533)) (node (lf 12416630952) (lf 122604942131212) (lf 12416630952) (lf 12416630952)) (node (lf 7047274567) (lf 1044943972181205062) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 945832893736435724) (lf 3162407) (lf 3162407))) (node (node (lf 270351) (lf 7822347321140702724136) (lf 118759604715576) (lf 270351)) (node (lf 50033081278475) (lf 81371108990996) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 630578717038575624) (lf 16040714415) (lf 16040714415)) (node (lf 3162451) (lf 81371108704276) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13745036271621) (lf 1409091) (lf 127550328635428) (lf 13745036271621)) (node (lf 57728186064937) (lf 113262180548666) (lf 1098997069891141706) (lf 57728186064937)) (node (lf 1098997070630109332) (lf 118760074985514) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980599003) (lf 828737105475076104) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222791) (lf 9298167898639304491024) (lf 882798990016774186) (lf 11745222791)) (node (lf 11289668611578869858322) (lf 860264503768612872) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1585337444088922204) (lf 1044936275599810616) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3187075) (lf 76971988254732) (lf 3187075) (lf 3187075))) (node (node (lf 14429642887) (lf 102265050841116) (lf 1098993765584617520) (lf 14429642887)) (node (lf 173726931304476) (lf 118756651819020) (lf 173726931304476) (lf 173726931304476)) (node (lf 8121032807) (lf 111063493083210) (lf 8121032807) (lf 8121032807)) (node (lf 3211569) (lf 882786895388770324) (lf 3211569) (lf 3211569))) (node (node (lf 1826971) (lf 95669055324206) (lf 118760543928380) (lf 1826971)) (node (lf 1695823) (lf 12818284580) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 6789068426640514777096) (lf 7852679219) (lf 7852679219)) (node (lf 3342685) (lf 909808495837659156) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 882796790993436708) (lf 1597573)) (node (lf 417827) (lf 113261241368654) (lf 972886384317087812) (lf 417827)) (node (lf 16175079569) (lf 127550328922148) (lf 16175079569) (lf 16175079569)) (node (lf 66528306045013) (lf 74772964999176) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2885902347) (lf 1597560) (lf 1098989367538040868) (lf 2885902347)) (node (lf 96218878664843) (lf 14362280022) (lf 1099005860212703324) (lf 96218878664843)) (node (lf 123709622509781) (lf 122608834625584) (lf 123709622509781) (lf 123709622509781)) (node (lf 114852675792889672658288700) (lf 972886380290555912) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1204243) (lf 138550008840216) (lf 828760191729549360) (lf 1204243)) (node (lf 16376021140) (lf 909832137216704520) (lf 16376021140) (lf 16376021140)) (node (lf 1876131) (lf 909834883244310596) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 76973062094860) (lf 3522833) (lf 3522833))) (node (node (lf 12550643867) (lf 981870488727535644) (lf 101161244262456) (lf 12550643867)) (node (lf 1613893) (lf 860280997248581652) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 14496292956) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 81367887380500) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 108856349163556) (lf 2483134469)) (node (lf 127005338443943) (lf 1135030262943416416) (lf 118760410021956) (lf 127005338443943)) (node (lf 8043744303020015894674) (lf 891803992060379174) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147507) (lf 972870987127537672) (lf 8121147507) (lf 8121147507))) (node (node (lf 1206980094371930122) (lf 11543904272) (lf 882796790993518630) (lf 1206980094371930122)) (node (lf 11611226252) (lf 8265123242996786741326) (lf 11611226252) (lf 11611226252)) (node (lf 1126021967331868874) (lf 860288695843356722) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105595) (lf 1044953869933412360) (lf 2105595) (lf 2105595))) (node (node (lf 15944596496389) (lf 1008919572671741976) (lf 107756703416368) (lf 15944596496389)) (node (lf 135801968418967) (lf 860268902083624972) (lf 135801968418967) (lf 135801968418967)) (node (lf 7315693637) (lf 1098986069003329604) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 7305793435686459179020) (lf 3522845) (lf 3522845))) (node (node (lf 85837127537679366701088780) (lf 1135001675372658728) (lf 891813888537444408) (lf 85837127537679366701088780)) (node (lf 1035941177349128326) (lf 1004413777510744084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 14966161500) (lf 7584211023) (lf 7584211023)) (node (lf 3539273) (lf 972878684514353172) (lf 3539273) (lf 3539273)))) (node (node (node (lf 9597689991) (lf 9663963152) (lf 945857082320945188) (lf 9597689991)) (node (lf 31339370061863) (lf 9297996782744185028662) (lf 1098997069622706246) (lf 31339370061863)) (node (lf 119311307530437) (lf 91266713640998) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528070710259515448) (lf 7231925392399170682888) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11611119757) (lf 116557896908816) (lf 972885282792177702) (lf 11611119757)) (node (lf 1071961176664260750) (lf 9298239996915272777818) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12839366271999406669852) (lf 105015708975160) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105473) (lf 7748299120674179547148) (lf 2105473) (lf 2105473))) (node (node (lf 1237015) (lf 11544002588) (lf 1044943972181000240) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1004403881369075724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040927463) (lf 1098987173548294214) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 1044953870201847820) (lf 3309863) (lf 3309863))) (node (node (lf 778267) (lf 8043744278822639026216) (lf 1098979471933538360) (lf 778267)) (node (lf 12175328519691862294538) (lf 105014500835364) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695729) (lf 6789032397843495747592) (lf 62129722695729) (lf 62129722695729)) (node (lf 3293523) (lf 882786896999645204) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2751602697) (lf 131952938975267) (lf 909834881834975268) (lf 2751602697)) (node (lf 101716168335497) (lf 12483231802) (lf 1098989367538319434) (lf 101716168335497)) (node (lf 1761367) (lf 122606955757610) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 909801896486076424) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187857) (lf 981870486713761816) (lf 1044928579018031146) (lf 1187857)) (node (lf 12550856883) (lf 666607518017028104) (lf 12550856883) (lf 12550856883)) (node (lf 1585337444088922144) (lf 107764957872188) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3260675) (lf 7231871351402665394188) (lf 3260675) (lf 3260675))) (node (node (lf 31337759301641) (lf 123155772080156) (lf 134154915053616) (lf 31337759301641)) (node (lf 1564735) (lf 122604942491660) (lf 1564735) (lf 1564735)) (node (lf 8121032745) (lf 1098989367538212938) (lf 8121032745) (lf 8121032745)) (node (lf 3227955) (lf 118757188206612) (lf 3227955) (lf 3227955))) (node (node (lf 1564815) (lf 1008906383632629814) (lf 1098987168514752572) (lf 1564815)) (node (lf 12322920488879339945998) (lf 122608700391460) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577896691) (lf 7453151213295266594824) (lf 16577896691) (lf 16577896691)) (node (lf 3440993) (lf 8560235087493820203028) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3162467) (lf 118757188796436) (lf 286725)) (node (lf 2214830097) (lf 14228488276) (lf 118761349333052) (lf 2214830097)) (node (lf 13893165199) (lf 111057050353700) (lf 13893165199) (lf 13893165199)) (node (lf 16577880243) (lf 666607518889443336) (lf 16577880243) (lf 16577880243))) (node (node (lf 756683911430455428) (lf 13087653934) (lf 107759387836452) (lf 756683911430455428)) (node (lf 127555698237606) (lf 119860592590926) (lf 115455969427538) (lf 127555698237606)) (node (lf 12618104422856248573974) (lf 1099000916034355242) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732084845) (lf 74774038937608) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10035172900632860393480) (lf 819747494782369816) (lf 118758664798250) (lf 10035172900632860393480)) (node (lf 16308920467) (lf 860278797419986952) (lf 16308920467) (lf 16308920467)) (node (lf 876645) (lf 14967046204) (lf 876645) (lf 876645)) (node (lf 3260681) (lf 7748398199865981878284) (lf 3260681) (lf 3260681))) (node (node (lf 10330428896601853558792) (lf 7896134290838605381660) (lf 1099005860212703280) (lf 10330428896601853558792)) (node (lf 1564855) (lf 76973062479884) (lf 1564855) (lf 1564855)) (node (lf 1080992019110461608) (lf 115455097012306) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424567) (lf 747678905225494548) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3457393) (lf 91266713174052) (lf 1204363)) (node (lf 1315106069458231330) (lf 116559776251988) (lf 909834883042984004) (lf 1315106069458231330)) (node (lf 102158438020456222141603906) (lf 134148203995172) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936101522781798484) (lf 6789149491433807593480) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13624254603) (lf 94567663861776) (lf 14496268324) (lf 13624254603)) (node (lf 102816082649227) (lf 138553095848026) (lf 102816082649227) (lf 102816082649227)) (node (lf 15034163414) (lf 14967046192) (lf 15034163414) (lf 15034163414)) (node (lf 17181942010) (lf 972888579313844232) (lf 17181942010) (lf 17181942010))) (node (node (lf 10134659219) (lf 12214255640) (lf 97863783039024) (lf 10134659219)) (node (lf 30239992635415) (lf 118756383383560) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990891) (lf 118760409915460) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 7453313345080875483148) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 9298239962830412316700) (lf 7453367412465659838520) (lf 14698111115)) (node (lf 1630279) (lf 860288693830090772) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 14496399423) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342661) (lf 118757188304916) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 127550328537124) (lf 9463472261)) (node (lf 127005875298439) (lf 8264961095818015064110) (lf 1044942872938086468) (lf 127005875298439)) (node (lf 51132995625029) (lf 945847187588923430) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 74770817613832) (lf 7986667575) (lf 7986667575))) (node (node (lf 95118293049483) (lf 1080958478233501712) (lf 7231952430489609371686) (lf 95118293049483)) (node (lf 61026184060971) (lf 8265123246295321624660) (lf 61026184060971) (lf 61026184060971)) (node (lf 53332555817045) (lf 891810589130145842) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 1098953083654471688) (lf 2056439) (lf 2056439))) (node (node (lf 10182981044251920580612) (lf 1135026961187029016) (lf 134148203708464) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 122604942032908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443580645) (lf 945864779774967878) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 891789698207891468) (lf 3522847) (lf 3522847))) (node (node (lf 720662262378037388) (lf 113260972589096) (lf 9002920936257845018680) (lf 720662262378037388)) (node (lf 7047012361) (lf 118757188689940) (lf 7047012361) (lf 7047012361)) (node (lf 16175194343) (lf 127550597431391) (lf 16175194343) (lf 16175194343)) (node (lf 3293515) (lf 882786895388966932) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355835527) (lf 819747502097350696) (lf 1098979471933243428) (lf 13355835527)) (node (lf 31339370061861) (lf 131953610063926) (lf 9003056051943247773766) (lf 31339370061861)) (node (lf 134704470319253) (lf 1099000915765919782) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615731) (lf 7231952413996934955016) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301985295) (lf 138548129792016) (lf 9002956955159259398182) (lf 5301985295)) (node (lf 62125695688721) (lf 105012756471820) (lf 62125695688721) (lf 62125695688721)) (node (lf 778327) (lf 891813887665029176) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 747674506507878412) (lf 8658034785) (lf 8658034785))) (node (node (lf 3691175955) (lf 1008900885000749084) (lf 111056849027120) (lf 3691175955)) (node (lf 138001260044443) (lf 891789698409218060) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911015) (lf 118760812568650) (lf 16040911015) (lf 16040911015)) (node (lf 3260715) (lf 1044912086612508684) (lf 3260715) (lf 3260715))) (node (node (lf 1319063) (lf 8855446054063609479208) (lf 909834881834975292) (lf 1319063)) (node (lf 129207314800843) (lf 12818186276) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323209264) (lf 972854494452875272) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3473751) (lf 891794096254402580) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 155659) (lf 3342691) (lf 1098959680724238356) (lf 155659)) (node (lf 6509830161) (lf 16107536496) (lf 14496399420) (lf 6509830161)) (node (lf 1974479) (lf 14497079332) (lf 1974479) (lf 1974479)) (node (lf 9224480056519836713138) (lf 828737101985251336) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 92368641532038) (lf 14228676692) (lf 108857825738788) (lf 92368641532038)) (node (lf 127555698237576) (lf 138552290541646) (lf 127557845188700) (lf 127555698237576)) (node (lf 135804250415303) (lf 122607894986800) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926889558109) (lf 7748515291257270468616) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 9731956877) (lf 95669054717976) (lf 8560181056392919564330) (lf 9731956877)) (node (lf 12416606357) (lf 828737104602660872) (lf 12416606357) (lf 12416606357)) (node (lf 942187) (lf 12818677820) (lf 942187) (lf 942187)) (node (lf 3260685) (lf 76969840869388) (lf 3260685) (lf 3260685))) (node (node (lf 1946378259) (lf 8043735265026314502172) (lf 7305793456577180106802) (lf 1946378259)) (node (lf 581699) (lf 1099000914021089292) (lf 581699) (lf 581699)) (node (lf 131957033566376) (lf 115455969452114) (lf 131957033566376) (lf 131957033566376)) (node (lf 3506491) (lf 747678908178284564) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 118758664650788) (lf 7158066364012550996100)) (node (lf 1368103) (lf 117659287879766) (lf 972892981386952772) (lf 1368103)) (node (lf 102158438020456222074355730) (lf 860285396503117862) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662549) (lf 747672311108517896) (lf 16443662549) (lf 16443662549))) (node (node (lf 13624369291) (lf 8043483056850111528976) (lf 127550328897572) (lf 13624369291)) (node (lf 8633859947400709554314) (lf 16107110512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 67626072694859) (lf 127556167467056) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056879) (lf 9002920909869565952008) (lf 1056879) (lf 1056879))) (node (node (lf 12013723795) (lf 14227767320) (lf 909828284765110320) (lf 12013723795)) (node (lf 101717107957927) (lf 122604674056200) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929278100447367282850) (lf 122608700588100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473689) (lf 8560117989505461846028) (lf 3473689) (lf 3473689))) (node (node (lf 15944730714125) (lf 11544100904) (lf 8560172056890246201400) (lf 15944730714125)) (node (lf 5839052807) (lf 882810540257738772) (lf 5839052807) (lf 5839052807)) (node (lf 1639371844329750628) (lf 134154915668084) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3260743) (lf 1098959680723877908) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 118759201587236) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 117659421818926) (lf 8560199086184591867974) (lf 8486322021408760414342)) (node (lf 46734814781461) (lf 105014501277734) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 945830694041813000) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940485) (lf 783705508053106704) (lf 8560118003799113007142) (lf 9731940485)) (node (lf 91277957943850287122169894) (lf 9298167936022699835476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51133398294557) (lf 105015306584114) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 666609713080860684) (lf 2023663) (lf 2023663))) (node (node (lf 117108525670547) (lf 131949449314328) (lf 118760409694256) (lf 117108525670547)) (node (lf 66524279136281) (lf 860280996711710732) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892455) (lf 108858027245638) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 909804096717406220) (lf 3260709) (lf 3260709))) (node (node (lf 86321998758028) (lf 131952670539816) (lf 9002956965054864048184) (lf 86321998758028)) (node (lf 180326886834184) (lf 1044916484390510612) (lf 180326886834184) (lf 180326886834184)) (node (lf 16040943791) (lf 134148204101727) (lf 16040943791) (lf 16040943791)) (node (lf 3457359) (lf 118757188403220) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 100067102187574) (lf 115454224334884) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 8265123229802647207990) (lf 118760812544074) (lf 57728185999397)) (node (lf 134704470204565) (lf 882798991828877354) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255332443) (lf 972878683709046792) (lf 8255332443) (lf 8255332443))) (node (node (lf 13892722831) (lf 963849493148254224) (lf 1044926380263669798) (lf 13892722831)) (node (lf 11216124826914795094032) (lf 107764958093380) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1827031) (lf 122610043519032) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 891789696731217932) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282159251) (lf 100066027552796) (lf 115454895603760) (lf 12282159251)) (node (lf 1126004372998013082) (lf 945860934504169484) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076870068535266164902) (lf 122609103241290) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 81367081975828) (lf 3506479) (lf 3506479))) (node (node (lf 1269911) (lf 11678351406) (lf 1044942872669356092) (lf 1269911)) (node (lf 13624713357) (lf 105015708942372) (lf 13624713357) (lf 13624713357)) (node (lf 140753663541480) (lf 9002641686692668473352) (lf 140753663541480) (lf 140753663541480)) (node (lf 3244381) (lf 972888580119150612) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 91262686642212) (lf 1138821)) (node (lf 303139) (lf 981897980007891022) (lf 127550597431356) (lf 303139)) (node (lf 1974497) (lf 6376095780) (lf 1974497) (lf 1974497)) (node (lf 68727329415253) (lf 909801896485879816) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2885787659) (lf 15033983072) (lf 118760812396580) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 138552693194836) (lf 1099005866923688040) (lf 10994736874783047434250)) (node (lf 9076798002144061571222) (lf 122608700391472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366077) (lf 882780301003620360) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805715085) (lf 123156845821976) (lf 9002956957358282653738) (lf 10805715085)) (node (lf 12349489300) (lf 882780300131205128) (lf 12349489300) (lf 12349489300)) (node (lf 1925349) (lf 891820484734795844) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 118756651433996) (lf 3440913) (lf 3440913))) (node (node (lf 6107389979) (lf 9298122869240100470812) (lf 882806686598266936) (lf 6107389979)) (node (lf 1630403) (lf 860278798225293332) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 1099000918718709842) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 765693304540315668) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483101701) (lf 3342709) (lf 101158828245028) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 1135026964408533082) (lf 9002956971651933814852) (lf 88859811120682653817520134)) (node (lf 133605361361107) (lf 882810541465698342) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443547861) (lf 765686706665242632) (lf 16443547861) (lf 16443547861))) (node (node (lf 15944059559947) (lf 92368640737296) (lf 1099005860212703268) (lf 15944059559947)) (node (lf 1417386) (lf 8265096221399022469198) (lf 1417386) (lf 1417386)) (node (lf 120410684874907) (lf 134153237332016) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 945830695786921992) (lf 974959) (lf 974959))) (node (node (lf 14161436819) (lf 16107044888) (lf 1044936275599491120) (lf 14161436819)) (node (lf 135802102669479) (lf 74774039224328) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047258181) (lf 107759388057668) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 118756651532300) (lf 3391773) (lf 3391773))) (node (node (lf 51131384569877) (lf 1008900885806055464) (lf 972886383511781432) (lf 51131384569877)) (node (lf 127008023044231) (lf 891794096455729172) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 127550328922204) (lf 1957999) (lf 1957999)) (node (lf 3424585) (lf 7305739396888977145876) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 882806686598234148) (lf 2617319431)) (node (lf 31338833174565) (lf 138550143057966) (lf 118760544108614) (lf 31338833174565)) (node (lf 64327672045589) (lf 1044926379995160614) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122665) (lf 74774038839304) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 95118293049477) (lf 819734305072136208) (lf 1044926379994873894) (lf 95118293049477)) (node (lf 131403384971431) (lf 8855446081551400173658) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057693) (lf 1044932977064927282) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 7231790286609372577804) (lf 1958079) (lf 1958079))) (node (node (lf 14295474325) (lf 8264898035527627112476) (lf 1098986069003108400) (lf 14295474325)) (node (lf 1531963) (lf 860285394758287372) (lf 1531963) (lf 1531963)) (node (lf 7047274535) (lf 108864469827654) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 945832894810177548) (lf 3211559) (lf 3211559))) (node (node (lf 778273) (lf 8043708250025619996712) (lf 1098997068683182136) (lf 778273)) (node (lf 12175328519692063694914) (lf 122605479493652) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8855513644349823500462) (lf 6124949611188743929864) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195219) (lf 7305793440084505690132) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1677795333) (lf 1597612) (lf 7248248868) (lf 1677795333)) (node (lf 57727649128457) (lf 116560715481146) (lf 1044946171204436042) (lf 57727649128457)) (node (lf 9002984002601856041108) (lf 122610043404330) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980598971) (lf 9002839845076273135624) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706439) (lf 1134986279257047056) (lf 945849385739485226) (lf 13892706439)) (node (lf 11289920815357227327522) (lf 630578720997998600) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1585320401457348640) (lf 101162318291000) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3219847) (lf 76973061996556) (lf 3219847) (lf 3219847))) (node (node (lf 14429905047) (lf 113260167282716) (lf 14496268336) (lf 14429905047)) (node (lf 173731159187514) (lf 122610043158540) (lf 173731159187514) (lf 173731159187514)) (node (lf 8121098345) (lf 111057922941002) (lf 8121098345) (lf 8121098345)) (node (lf 3244337) (lf 891794094777729044) (lf 3244337) (lf 3244337))) (node (node (lf 1237135) (lf 1135002775152721966) (lf 108857825738812) (lf 1237135)) (node (lf 61028197556295) (lf 6375833636) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896979) (lf 666607515668217864) (lf 7986896979) (lf 7986896979)) (node (lf 3318163) (lf 9002920916466635718676) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 891803990382395428) (lf 1138823)) (node (lf 1368227) (lf 963886880033259604) (lf 891820484533469252) (lf 1368227)) (node (lf 131956429406352) (lf 12818677796) (lf 131956429406352) (lf 131956429406352)) (node (lf 112434676557187077582389332) (lf 1044909887320260616) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5033517067) (lf 16912449571) (lf 118761349333028) (lf 5033517067)) (node (lf 129204361732267) (lf 138552827412566) (lf 134148204101724) (lf 129204361732267)) (node (lf 123159866687700) (lf 111063492804656) (lf 123159866687700) (lf 123159866687700)) (node (lf 114852675792889672121417788) (lf 891787499184635912) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3422724115) (lf 11677319192) (lf 882803388063301680) (lf 3422724115)) (node (lf 16376070292) (lf 909801897895477256) (lf 16376070292) (lf 16376070292)) (node (lf 1925351) (lf 1004413780731969604) (lf 1925351) (lf 1925351)) (node (lf 3391763) (lf 1098955282677366796) (lf 3391763) (lf 3391763))) (node (node (lf 14698127515) (lf 9298140883638609985564) (lf 1044936275599523896) (lf 14698127515)) (node (lf 5704818693) (lf 1004396185324437524) (lf 5704818693) (lf 5704818693)) (node (lf 16846250187) (lf 14967046236) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 882786895388868628) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 111055640854564) (lf 4630618117)) (node (lf 100616656707719) (lf 131952939040880) (lf 1098997069488488516) (lf 100616656707719)) (node (lf 8929188018558074372242) (lf 909832139229970470) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147495) (lf 8560054936911655288840) (lf 8121147495) (lf 8121147495))) (node (node (lf 1206980094170578948) (lf 927836090902626320) (lf 118758396264486) (lf 1206980094170578948)) (node (lf 1417356) (lf 9298140911126400680014) (lf 1417356) (lf 1417356)) (node (lf 999919527894007962) (lf 1004403883919212594) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105591) (lf 118756383490056) (lf 2105591) (lf 2105591))) (node (node (lf 46731190542357) (lf 113257751363608) (lf 14496006192) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 666609717040283660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693605) (lf 1099000917779185732) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 972885281047347212) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280084) (lf 95668786282536) (lf 9002902921859335503928) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 945860935041040404) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 134153237332060) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 828743701471100948) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10134560903) (lf 9664225296) (lf 118759604289572) (lf 10134560903)) (node (lf 26940786663433) (lf 113261912113206) (lf 1044943972181180486) (lf 26940786663433)) (node (lf 134704738771155) (lf 122606687453222) (lf 134704738771155) (lf 134704738771155)) (node (lf 13872496543863466164280) (lf 7305712368694143107080) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6346382602072256233604) (lf 117657408552976) (lf 882796793678037030) (lf 6346382602072256233604)) (node (lf 1071961176664227982) (lf 1135026961187274842) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492374438441861148) (lf 882810542673657912) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067577) (lf 972858892767887372) (lf 8658067577) (lf 8658067577))) (node (node (lf 1677910035) (lf 927836091707932700) (lf 108858899480624) (lf 1677910035)) (node (lf 94905178124558541550600218) (lf 882810539720867852) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577798375) (lf 1098987168514957382) (lf 16577798375) (lf 16577798375)) (node (lf 3424553) (lf 118756651925516) (lf 3424553) (lf 3424553))) (node (node (lf 188431) (lf 8855401018067335692328) (lf 1044936275868319800) (lf 188431)) (node (lf 14698537163) (lf 91265840758820) (lf 14698537163) (lf 14698537163)) (node (lf 70926084186161) (lf 630578718649188360) (lf 70926084186161) (lf 70926084186161)) (node (lf 3342675) (lf 8560172037099036901396) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2751668233) (lf 131952939393136) (lf 945863679390810148) (lf 2751668233)) (node (lf 128105521160359) (lf 138550948364346) (lf 118761349414994) (lf 128105521160359)) (node (lf 65426781003847) (lf 1044940128319766570) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250171) (lf 945830694041911304) (lf 16846250171) (lf 16846250171))) (node (node (lf 26939175854093) (lf 1008892084880637976) (lf 7231952432688632627242) (lf 26939175854093)) (node (lf 12282388627) (lf 1004384089891045384) (lf 12282388627) (lf 12282388627)) (node (lf 17248821465) (lf 107758515421244) (lf 17248821465) (lf 17248821465)) (node (lf 3285391) (lf 7748380185467472363532) (lf 3285391) (lf 3285391))) (node (node (lf 31337759285257) (lf 131951865233436) (lf 127550328897584) (lf 31337759285257)) (node (lf 516155) (lf 1044940126306500620) (lf 516155) (lf 516155)) (node (lf 108807751488355205487820840) (lf 1099000918181838922) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277107) (lf 81370034765844) (lf 3277107) (lf 3277107))) (node (node (lf 1826959) (lf 1080963977670688822) (lf 118760812396604) (lf 1826959)) (node (lf 12322920488879339913230) (lf 108864469516324) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846332147) (lf 7748299118475156291592) (lf 16846332147) (lf 16846332147)) (node (lf 3473761) (lf 945837292856688660) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 548869) (lf 3228003) (lf 1098997066267262996) (lf 548869)) (node (lf 6509830173) (lf 14362706006) (lf 1044950569250865212) (lf 6509830173)) (node (lf 131405532717255) (lf 122609103093796) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 9002677715489687502856) (lf 16846315731) (lf 16846315731))) (node (node (lf 79174032212100) (lf 13087719478) (lf 1098986069003108388) (lf 79174032212100)) (node (lf 127554691580040) (lf 123159127523406) (lf 1098993765584699474) (lf 127554691580040)) (node (lf 119311441748167) (lf 105015306240048) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732084829) (lf 1098953083654209544) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10035244966473436872716) (lf 11274616856) (lf 972885283060613162) (lf 10035244966473436872716)) (node (lf 133602945163411) (lf 747672311309844488) (lf 133602945163411) (lf 133602945163411)) (node (lf 942181) (lf 12818546748) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 9002776796880513089548) (lf 3293449) (lf 3293449))) (node (node (lf 10330428900450345598984) (lf 8043708243428550230044) (lf 134148204101680) (lf 10330428900450345598984)) (node (lf 1564847) (lf 122604942622732) (lf 1564847) (lf 1564847)) (node (lf 1080992019110461608) (lf 122609640112210) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506487) (lf 6789149498030877360148) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335435) (lf 3482023) (lf 93461709930532) (lf 1335435)) (node (lf 10773348921001831055364) (lf 1135023665873649748) (lf 8560199085085080240196) (lf 10773348921001831055364)) (node (lf 102157552558725185994768402) (lf 134155384815652) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250566740) (lf 747672308961034248) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11476787339) (lf 9663873040) (lf 127557845188644) (lf 11476787339)) (node (lf 129205167055019) (lf 131956428636256) (lf 129205167055019) (lf 129205167055019)) (node (lf 15034163412) (lf 12818546736) (lf 15034163412) (lf 15034163412)) (node (lf 16980590836) (lf 909801897694150664) (lf 16980590836) (lf 16980590836))) (node (node (lf 10403094675) (lf 100063611633688) (lf 101159096746032) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 122610043125768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925283) (lf 122610043617348) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 7748461250260765179916) (lf 3375385) (lf 3375385))) (node (node (lf 14698373275) (lf 1134992876326813724) (lf 7748515317645549535288) (lf 14698373275)) (node (lf 5839118407) (lf 105013293056020) (lf 5839118407) (lf 5839118407)) (node (lf 68727060930661) (lf 14497079404) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162439) (lf 81370034864148) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 7248150564) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 102266258800686) (lf 9003056050843736145988) (lf 6715398561535624495238)) (node (lf 64327672045651) (lf 1004418176765280294) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 882780298319101960) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537246859) (lf 94567664648208) (lf 7453313359374526644262) (lf 10537246859)) (node (lf 26941189316623) (lf 981901275053113428) (lf 26941189316623) (lf 26941189316623)) (node (lf 68725987057755) (lf 1004411580500721714) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 1044909887589253128) (lf 2056431) (lf 2056431))) (node (node (lf 10182981046450943836164) (lf 1080987063388209176) (lf 891820483057057840) (lf 10182981046450943836164)) (node (lf 1515577) (lf 860278797688422412) (lf 1515577) (lf 1515577)) (node (lf 15638241477) (lf 118760544133190) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 891789699281633292) (lf 3178789) (lf 3178789))) (node (node (lf 720662262378037388) (lf 116559507521576) (lf 972892980581646392) (lf 720662262378037388)) (node (lf 7046995977) (lf 122610043224084) (lf 7046995977) (lf 7046995977)) (node (lf 16175194319) (lf 1099005865245966440) (lf 16175194319) (lf 16175194319)) (node (lf 3342667) (lf 891794094777925652) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208417415) (lf 13087604776) (lf 107756703416356) (lf 11208417415)) (node (lf 26940786647049) (lf 12214796342) (lf 1098987168515063878) (lf 26940786647049)) (node (lf 134704738771141) (lf 105014769352746) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389615723) (lf 7305739390291907379208) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731956875) (lf 8265069165716397735952) (lf 1044953871946678310) (lf 9731956875)) (node (lf 62125695639569) (lf 105014501302310) (lf 62125695639569) (lf 62125695639569)) (node (lf 778319) (lf 945860937456959544) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 76969035464716) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838659603) (lf 1135001674567352348) (lf 111057922768944) (lf 5838659603)) (node (lf 855786745484361882) (lf 1004411577950584844) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577781959) (lf 122610043666506) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 9003056020057410568204) (lf 3309867) (lf 3309867))) (node (node (lf 1319055) (lf 9298167911833444024360) (lf 945863679390810172) (lf 1319055)) (node (lf 8634058124478159274122) (lf 14965669924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132188991536) (lf 630578720796672008) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3359067) (lf 8560181044298291658772) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3211625) (lf 1044916484659019796) (lf 286739)) (node (lf 10805813393) (lf 1409144) (lf 134154915053628) (lf 10805813393)) (node (lf 1695889) (lf 14496292900) (lf 1695889) (lf 1695889)) (node (lf 2007157) (lf 74770817515528) (lf 2007157) (lf 2007157))) (node (node (lf 92368641532036) (lf 14362894422) (lf 1044943972181000228) (lf 92368641532036)) (node (lf 1400875) (lf 123159530176596) (lf 14496399452) (lf 1400875)) (node (lf 119311441649815) (lf 12818284592) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889492573) (lf 972885280778911752) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 9731956873) (lf 1409048) (lf 891806191956049962) (lf 9731956873)) (node (lf 16443187379) (lf 105012487749640) (lf 16443187379) (lf 16443187379)) (node (lf 876611) (lf 7248535612) (lf 876611) (lf 876611)) (node (lf 3293453) (lf 882782497342357516) (lf 3293453) (lf 3293453))) (node (node (lf 3959660571) (lf 8265096193911231774748) (lf 8560172053591711318066) (lf 3959660571)) (node (lf 614467) (lf 105013292859412) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 122609640243282) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 747678909252026388) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3228021) (lf 93464662720548) (lf 1089541)) (node (lf 56628540203047) (lf 1135024765385277526) (lf 945863680062013508) (lf 56628540203047)) (node (lf 120410953392339) (lf 1004400584578973734) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461525) (lf 8560036922513145774088) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13624500363) (lf 8264843985735028801552) (lf 7248511012) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 138554572243056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033349713947) (lf 12818677808) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056863) (lf 972892977360420872) (lf 1056863) (lf 1056863))) (node (node (lf 14161207443) (lf 14362001432) (lf 945857082320945200) (lf 14161207443)) (node (lf 101717107957911) (lf 1044940126038065160) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876069) (lf 1044942878508122180) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 828739304498331660) (lf 3490073) (lf 3490073))) (node (node (lf 51129237069837) (lf 927836092513239080) (lf 882806689282687032) (lf 51129237069837)) (node (lf 98531217821735768159698950) (lf 882786897200971796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868458) (lf 134154915053663) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3293511) (lf 801722101559345172) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 1044932977064558628) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 123156980039726) (lf 909835983628353606) (lf 8486322024707295297670)) (node (lf 64327135158293) (lf 91265841201190) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 118756382998536) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293082253) (lf 9297942718657935556624) (lf 9002839861568947552294) (lf 95118293082253)) (node (lf 91277957943850287122169870) (lf 8265123247394833252438) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725718605853) (lf 97862910967858) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023647) (lf 666609713886167052) (lf 2023647) (lf 2023647))) (node (node (lf 14295408787) (lf 774711505353768988) (lf 107758314094640) (lf 14295408787)) (node (lf 66524279021593) (lf 105012756086796) (lf 66524279021593) (lf 66524279021593)) (node (lf 7449944167) (lf 122608834805830) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 909804097791148044) (lf 3309861) (lf 3309861))) (node (node (lf 87971467526284) (lf 11275272232) (lf 118759604584504) (lf 87971467526284)) (node (lf 1663051) (lf 81371108728852) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 134155384815724) (lf 16040911055) (lf 16040911055)) (node (lf 3490127) (lf 81370034962452) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 1409059) (lf 14496006180) (lf 1122313)) (node (lf 57727112224777) (lf 8855446061760190873654) (lf 1044953874362597450) (lf 57727112224777)) (node (lf 1098997070630109380) (lf 1004410480452206634) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16980599027) (lf 828737104401334280) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222795) (lf 8265123208911926280208) (lf 1098969576329019430) (lf 11745222795)) (node (lf 1369155862660448272) (lf 14967046207) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1827023) (lf 101161445851192) (lf 1827023) (lf 1827023)) (node (lf 141304157569248) (lf 945832893064970252) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 14429642899) (lf 8043600157037493141532) (lf 1044950569250865200) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 945832893937762316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908841) (lf 1044946177043005514) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 828743699055018004) (lf 3522863) (lf 3522863))) (node (node (lf 1269903) (lf 927837192293302318) (lf 107759387836476) (lf 1269903)) (node (lf 1613965) (lf 122607894986788) (lf 1613965) (lf 1613965)) (node (lf 1990771) (lf 666607514057605128) (lf 1990771) (lf 1990771)) (node (lf 3277149) (lf 909808494763917332) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 828753594659684388) (lf 1204357)) (node (lf 319523) (lf 1008919577772163150) (lf 1099005860212703292) (lf 319523)) (node (lf 1843345) (lf 14966030372) (lf 1843345) (lf 1843345)) (node (lf 68727597867109) (lf 945830694041714696) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5033271307) (lf 16107724912) (lf 111056849027108) (lf 5033271307)) (node (lf 10994736881380117200906) (lf 123159664394326) (lf 134154915053676) (lf 10994736881380117200906)) (node (lf 9076798002144061472918) (lf 108864469516336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329235005) (lf 9002893888271801679880) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10805715081) (lf 131952938975256) (lf 1098997067743658026) (lf 10805715081)) (node (lf 16376070322) (lf 891817738707189768) (lf 16376070322) (lf 16376070322)) (node (lf 1990885) (lf 1004411581708681284) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 76971988353036) (lf 3457297) (lf 3457297))) (node (node (lf 10537361555) (lf 8265123215508996046876) (lf 891813885987225656) (lf 10537361555)) (node (lf 1663171) (lf 747678908379611156) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 14496268351) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 9002776801278559600660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4026925092) (lf 4630585349)) (node (lf 100617059377319) (lf 1080987067414872160) (lf 118760409890884) (lf 100617059377319)) (node (lf 133605361377491) (lf 882796792805621798) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980628) (lf 7231889363602151653384) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9887580933094851559428) (lf 7822176171160722800656) (lf 134148204101668) (lf 9887580933094851559428)) (node (lf 11611226252) (lf 8855392031758801862734) (lf 11611226252) (lf 11611226252)) (node (lf 138003407855771) (lf 134148203995184) (lf 138003407855771) (lf 138003407855771)) (node (lf 909407) (lf 9002956938666584981512) (lf 909407) (lf 909407))) (node (node (lf 7748434236364146507923) (lf 983064) (lf 101162317971504) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1098983321566609416) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 122608700719172) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 1044912086343712780) (lf 3473693) (lf 3473693))) (node (node (lf 51131384569869) (lf 1080958479844114472) (lf 891813887463702584) (lf 51131384569869)) (node (lf 1035945575865442498) (lf 1004411578487455764) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211051) (lf 12818677852) (lf 7584211051) (lf 7584211051)) (node (lf 3457353) (lf 7453313349478921994260) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 891813885987192868) (lf 4764803079)) (node (lf 22542605918217) (lf 927837188803641390) (lf 1044953874094161990) (lf 22542605918217)) (node (lf 64327135043605) (lf 1044957720237375526) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 1098953083654111240) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537246853) (lf 102264245534736) (lf 91266713354278) (lf 10537246853)) (node (lf 855780147877691534) (lf 1008926171352268890) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725718556701) (lf 122607492759602) (lf 68725718556701) (lf 68725718556701)) (node (lf 1827007) (lf 7305577262904345001996) (lf 1827007) (lf 1827007))) (node (node (lf 14295408773) (lf 9297915703657241051164) (lf 118760543928368) (lf 14295408773)) (node (lf 33539064487979) (lf 1004400582834143244) (lf 33539064487979) (lf 33539064487979)) (node (lf 7986798663) (lf 108858899685446) (lf 7986798663) (lf 7986798663)) (node (lf 3227943) (lf 9002956940865608237068) (lf 3227943) (lf 3227943))) (node (node (lf 221207) (lf 927833890268758056) (lf 1044936275599786040) (lf 221207)) (node (lf 12175256455500754599946) (lf 1098983322371915796) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 6272523563778688778248) (lf 1974385) (lf 1974385)) (node (lf 3227987) (lf 7748515297854340235284) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541666230281) (lf 113261241720910) (lf 134148203708452) (lf 22541666230281)) (node (lf 57728185999369) (lf 123157785346106) (lf 1098989367538188362) (lf 57728185999369)) (node (lf 1098995421161226388) (lf 105014769713194) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315739) (lf 882780298319200264) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892968591) (lf 94568469200920) (lf 118758664699946) (lf 13892968591)) (node (lf 11289920813158002606098) (lf 1004379691844468744) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12987084341976450695200) (lf 1098983324787834936) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227907) (lf 1098955282677268492) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 116558702215196) (lf 127557845188656) (lf 963870385950048390)) (node (lf 1423205656064114716) (lf 105012756447244) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 66528037642281) (lf 122609103372362) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 909808493555646484) (lf 3162419) (lf 3162419))) (node (node (lf 1564823) (lf 12215222326) (lf 1044943972181000252) (lf 1564823)) (node (lf 43435743043599) (lf 107764957872164) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896947) (lf 7231790284410349322248) (lf 7986896947) (lf 7986896947)) (node (lf 3375457) (lf 972892978165727252) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 118758396182564) (lf 1204359)) (node (lf 1400995) (lf 981901278542774356) (lf 891820485607211076) (lf 1400995)) (node (lf 1728595) (lf 7248535588) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 74774038741000) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9597722763) (lf 16912449603) (lf 115454895603748) (lf 9597722763)) (node (lf 102815948431499) (lf 123159932829786) (lf 1099005860212736104) (lf 102815948431499)) (node (lf 123159866687700) (lf 115461539381296) (lf 123159866687700) (lf 123159866687700)) (node (lf 140754468946164) (lf 891787500258377736) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5570207763) (lf 927837185984806936) (lf 945853783786012720) (lf 5570207763)) (node (lf 1499191) (lf 945860934235734024) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 945863686705791044) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 828739301277106188) (lf 3178773) (lf 3178773))) (node (node (lf 12550627475) (lf 8855446047466539712540) (lf 101162318004280) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 105013292957716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 127557845901416) (lf 16846250155) (lf 16846250155)) (node (lf 3227973) (lf 891794094777827348) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 115454224236580) (lf 2483200005)) (node (lf 127005875314855) (lf 1135039059036438640) (lf 1044942872669552708) (lf 127005875314855)) (node (lf 8929206032956583854226) (lf 909818390569893926) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 765686710691774472) (lf 8121147479) (lf 8121147479))) (node (node (lf 1206980094371930116) (lf 963864887921655824) (lf 91265639514150) (lf 1206980094371930116)) (node (lf 1433647) (lf 1008919574282502222) (lf 1433647) (lf 1433647)) (node (lf 1126021967331868826) (lf 882810542271004722) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105583) (lf 1098997065461956616) (lf 2105583) (lf 2105583))) (node (node (lf 10182728842672787832836) (lf 117655797940248) (lf 6174507056) (lf 10182728842672787832836)) (node (lf 9076653869361651925158) (lf 1004384090159480844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564549) (lf 909835989198389318) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 8560172032700990390284) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736280076) (lf 100066832859176) (lf 972888582535069752) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 945837291984273428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927727) (lf 134148203995228) (lf 7449927727) (lf 7449927727)) (node (lf 3195211) (lf 8560117993903508357140) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 101161244229668) (lf 11208302727)) (node (lf 57727649128487) (lf 116560447045686) (lf 108858899660870) (lf 57727649128487)) (node (lf 119311307530389) (lf 1098969576328650790) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872528070710259417144) (lf 801715506637062152) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1171471) (lf 123154966773776) (lf 9002893904764476096550) (lf 1171471)) (node (lf 8781505959233624260750) (lf 9298240000213807661152) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826911) (lf 882806688410271800) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 666609716838957068) (lf 8658067569) (lf 8658067569))) (node (node (lf 1677910023) (lf 954857689472204828) (lf 1098987168514752560) (lf 1677910023)) (node (lf 94905178124557991190806554) (lf 882782499154460684) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15638257863) (lf 1099000917913403462) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 1098997065730392076) (lf 3162411) (lf 3162411))) (node (node (lf 778255) (lf 963862687287787560) (lf 9003056044246666379320) (lf 778255)) (node (lf 15772278987) (lf 122606686879780) (lf 15772278987) (lf 15772278987)) (node (lf 13577380161132323242088) (lf 7231754255613330292744) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3424597) (lf 882786898073387028) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79790579942186610048679940) (lf 131952938975299) (lf 118760409694244) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 8043735281518988918842) (lf 118761349546066) (lf 128104447402121)) (node (lf 47834326425623) (lf 105014769844266) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846119099) (lf 118756383096840) (lf 16846119099) (lf 16846119099))) (node (node (lf 26939175854089) (lf 85769960259608) (lf 972878685990748202) (lf 26939175854089)) (node (lf 16308953267) (lf 105012487553032) (lf 16308953267) (lf 16308953267)) (node (lf 15101272225) (lf 122608700391484) (lf 15101272225) (lf 15101272225)) (node (lf 3293443) (lf 747674510131773452) (lf 3293443) (lf 3293443))) (node (node (lf 84626873552489231146975240) (lf 10469965852) (lf 7248511024) (lf 84626873552489231146975240)) (node (lf 516151) (lf 1044912086343999500) (lf 516151) (lf 516151)) (node (lf 132506789404841) (lf 118761350226002) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309875) (lf 1044916484390027284) (lf 3309875) (lf 3309875))) (node (node (lf 8191210140627507527822) (lf 1135007173199233078) (lf 111056849027132) (lf 8191210140627507527822)) (node (lf 13893198023) (lf 108858027065380) (lf 13893198023) (lf 13893198023)) (node (lf 16443662547) (lf 972858892499451912) (lf 16443662547) (lf 16443662547)) (node (lf 3490145) (lf 9002956945263654748180) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p37422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4acc1838340a68713b40b7802d032e07fa9a0c8510ed54cfe27084f903764cf63fc873590961cd299dc5e525ae1f2299cc6710cde14b2125c21d04954ac610e92b0a66b19cc3525319832212c298bc677086a12fa3ffc8010ffd4c4e02592dd005914061c1867d0b861b620e7c4e90a0107360e681e3039d471e28891c70b614c3622b8817823a051a114c53704511c0e05585230a421474158819f00591c063a486f9908e1c0a379c113011100a6297802923a2151c82e91a9042a010c115874f0e021e8c01491d10a8e46a41c5905d0086151498c91d480531bcc736905d04de4cd498991bf0a5e474c2c992a70e961be440b8029261a16aa014d1d300524c5c8ea530fa61e39b299bc6750db14cd601a905ca6671ba434f5313a6264cc61f491a8a64316bc98ed3290e954c4e37983c71cd94c3e1e391a8a6171a4c2d846f38de6474a964c269254d1bce379905ca313146428983ba8de71bcc014856f0a964c2c8c451c79026211440251898de646fc0528f29015e43fc2ca82150a5e4c4c987874a8dfb176c2d646f380524754379851b0a32417496491a9009200b48c4931d0df946262f885f3238e04d48c446fda0ba4c847dd803f0052475410a852f04521d3437e883123a6473c992c69308aa1892990d05d00524754379851b0a324b248d48049005a04a48c485f30a5e474c99282250256471c9908447239d089610a8224a64b4c7482e5311842a4c42990c74d0dfa20c431293178d26473a968c5930b594b2682e80430716085401491d50a5e4b240238fbb25a24bfa964d05d00860854379802923aa14bc28d8519005a4b24968c7a30e021d3c99052c987164bfc1cf8fbb089604ac8e3475f8b2a16b23a9c6950b5d1bce8e9919900be4324379825f22611bce297802923aa014c02f90c900c246d42a9801f264a4c5c87f85950d2a1d4c37992c88ea7165400082170a36145c3a9875f0eee08d414b92d1063e0d541859188a62f017c86482170a5e417412c91d3262e0892993c0dd0382070c0ff532580be43249929326a65f0f048d4532d8b624cae3cf9329906e205a993c2170a5e417412c8228a64b41740298061236a1d1c379875300be432410b855304b208cc99290ff058244c2992d1d3262f145428d8061236a154c02f90c90e8e1bcc3a98053042e096411982bf05621d2c37c8793100a0e34014856f0a5e152c98b85110b260fa48df53238d2a189298bc355003e004c8ea85f1238e466418e869506ee118c0d58158805300a482e85492352010c10a852f262e4c8698e8228a63f204c2d640298a9200a48d4531d84d244c298bd3171f7615248d4854523a2146c28c851319d633b41e083c7236a39b403083bb008e101401692dd022e021a98bc74f0e021e8c2a491a9262e114c8e75317a0ba15248d48043071614bc1cf47bd8dfa20c431242278c9e05d41a04029805246fc98b87a30e021d3c3cf86f90e16029479487bd0a5e024411380b880531ef429780290f461c043a7931c8f7b00f401b931e80530e2c2978513012200a400e932123aa15148e991d120ba164c1e091b507760fcc1ec87bd0de61d1c40992a70af216b2990c38b263314bc98c839ea63f39b49818f28a63b417498dc21504554c5e1c5852f014a3ca401e839f262e46d41e091d10a8a475498cc451239d4c5e2898029003a4c5a98ac7bd108a1e6a987c6f9102e4c3a113c0a51e5200f405790ff04324c54113905ca62f0ffc1dd531581f6007400a825100f602247365313a0ba4c4601d822aa617474c2c9838f20ba15248ea852f0a2e0244014802526163eec98891cf0d264b7c40986f30f7a0f6c25484ab087e471a988d1d30b260e3c2a491d50a5e118c8e791c70d2612ac96f92c307b54c2e98583ef1e514c3e2d6930d8bb644c2985c03f0a924754048821525f61d2c37c91cf0e164c260d980bca60f007400a8086a60b1ef44228746a607007400a93018226021a97fc53f0082115c1cf52fd889e047c0a352fb8a8208aa97cc64f02ea125297bc20703c213dc39e88510fed4bd61c885f1023e10aa979c14725e31d34390c81f0e414bbe3de88450e114bb60d980bea5d7058c31f818725d3197c973c72f10022102972c5c905b94b8e1bf81610c820ca432f92e18f06214441c408f8ce612fa046c08f002602322d9c56104fa0ccc033824c8b5f16cc28285aea5bf164c2d852dd824e04940ff52db8eee211441652d9870e0b6a354c4ef0ba61022353c6a70d761aa2966c00700024b323d7c7f50f5d4b5e4288820a5ab21143de47a78de61e9a968c00500064b42969c8450ebd203e34a85b08fb31bf43ec46f58dea203a968c3570be60be23bec6fd0ef91ea637a87a8a59f102c25352cd8b260f62965c7c1106e1f5a3aac755108e1de2964c8130b614b1e3e28766a58b16c4961c7bd108a204a960c6df0bc94afe423875485af0e1c16b47c58e021f1295ec755108e1d8295dc469256d4ae64228752a56f0e4c1d1477b8ef61d8e41b8762a56b1ff438bc8270e2d05be0b7817300594ace0b8816d00594ac6035824ca55f0204041802ca55b07940f681caa55708740118521049d4aa60f381ef03953a6e1e083c71d354a9e10a8226a54b225c42f82e511094a8e031806703fd4a8695092a3006200d476652a3a54237bc01d8dd0a54300cc01c803f1ba5) (ReplayFast.packedGroup 6 0x1c4a9e1c5c925b14f062e992d8a77f170416853958a8e157c2c4538d82124cfc2f253718fb21e829b3d2b502114d7e13190448ed31da43a1534d8dfe1fda9a5c05b00ba07fa9a3c0110e814d160f0880aa67f1c6c4155327901a1442992c0e302114c6681c853f20914c3637084d527794c2e2e482d88f1f1e3c40152fb8d3614e434e52f780964c9a183c385060d4bb627092f685b7087416d52e3870e4d9a964c207267d215e7fb923c90ab4d1c9a244f78dca13da429c03925d9214629c9324909f1504991484b8a724c2a424c34d25c5211e1c09370908b4e549c6483d85ce4d2a41bc38b26bd20c6020930c904f165c9a6480189c64c623fac03f25f51fa62a0931a8453085411446f3808a1bca3ccc53725910bce10d82f28447085411142cf87020b3a149c21905250a5e10c8296852b086414a432986fe0ca211ac217046908ce10b82328463085c11842d187020b421ecc38f07b10cae1bf832a859b0e04166429184320a4217cc21b05f10bd610d82f4873f0e2c1cf4429872210a21d7c38d075d10961c88424885b0e4421644278722109a258c4e309610fee27383fa8e3b1e6438e478f8f321e3a3c4c7990f111dbe3cc876e8e631e64398471b8f321c6a0f0c80103c11ce640087388f9f20043e747b990021fa238cc8010e311e5e40087b88e5f200439747518f2e1d42388c7970e211e063cb878080231fd400847f18fea1fc2387c7f50e1d1f6e3fa87da904b209c41247cd904e1f323dbc8270f6d1f7e41e87de8fc720f43f147b5907a1ed2091c84b0245207e4258848900f214440346ff90a21bfa3f3c8510fcd1f8642887e08f9321443e4478b90a21e2a3c1c8510f05203640f88308fdf207c3f74795903e1e523f6c8370fd91f0641b87c08f2720dc3c94775906e1dd2385c8370e151dce42387728e8b21143a246f1908a1bc23e9c8450fa51ae642b86b89017215435c480990a61ae2403c84f0d7114464048510900b201c2884745900a14423a1c80d0a211d06405851083c31d0c0f0473d8e82078238ec74503c11bfe39e81e082471c7409140118dfe004237dc6fb00211bde37b80108de31bc4008422b842a14e4115435f86fa0d7a1adc37d06b50d761be835c89071394241448189ca1202242c4e509090fe627383f887fb139c1fe43d7871e0f5a1edc38f07b50f561c783d488570e4421553bd89c213da279c4e109e513d627084f4a7470e0c9d143a387260e8a047c4eb011d4e1e10e9386a71f087c9c7537d87064df29c5c399271513e610684f88f3b182c3ce52ff87164bfa9ddc53d26214ee610881cea31301848c4531789d64c5a972c38725c94ede2a392ba85b30e1c16c42df870e0b7a204c4ef08110aa610f82a8855b087c15642ab843e0aaa25dc4eb09750f9e1cb83e6867f0e1419f4343870a0d0a1a2c385068910e61cc843886df0e0c1b7436987060da21b3c38306cd093610e824c84930874124424f843a093a157c21f055d11061cc844088770e6421d4247843a091a1dec395077912662768498892f13b424b449589da125219ec38506790d061c283408617088418542b1843e0ac21ddc39507750ede1ca83b687730e541dc443f873210fa248c4ed0921124e2768492898713ac26144bf89d612fa25ec4eb0979130627584c0877f0e541df538587324e129b5c21f26d54be627692f8844f0e1411345b3843a16ca9dac18327671fec395c83d0e550b6e123824d0aca0b6a9d8d0490d26410a39fc73f03c11d7641e875c8f0b20f43c253af8b9217b29d6c72310650efe035856b077d4eae07980ef00594ea67d3913f03623c5a7fbcff7089e112c7ec4ff79fee115c91653a78ce61a8a21ec39908794e960c781bca45f113c917473b8f321cea9d1c67506d14dee9bd907d1ee6112484044fb89c213ea1d1c04907454e862b08588a73f48e480184532519170e2e285c30a594e7610384d32737138437284f70cb24e663fd883b907a20ea9cbc4e1040e134c27b5395a72a241c1a689bea72b0d3c1a58924a72715842c25287a01a490c2269286a7231af4362869e887b182c21e538da71a24da21ec13508794e3e1cb85a10a590dae1c1836a8ed31e5c3b4538d939e0d24533538b825610fa042c01b004602129c4d09d088a41fa250c4ed09d212829c3c05f04994e1627584ed08714e0e2b485650db10bde10d82f6a7030b94529537f873204ac21e537d8cea0daa9bdd37b1ef211147be537b88a6113484f5379873210f2383c7f50e0d4dde023808aa6eb0e542af83baa6e708742b08248a5af17943b5d2d70ed54dc607082d086db0e0c1b6536f870619d41b6536d8336072a9b5c5a1015e0aba16ec38705b94da610c809505214d9e16c93658ba2173429653638432025414b5257a4ae48e41e2921aa4af0f1c1e19256a6c300f49afc53b073d1e8e3fa87a28e471fd4391530d871606cc97f930d26bb1e94392c7970e494d6e7588ec508963a429acc51d0a3e1a029abc5150a2e1a02958c56b25614d562de838105ca038416744f989c21b9c27c53538a7200d498d480f8a72203a9a8c53d0b2a086404a9311052a4d3e9698746a69b027414a4777908a1dda9a5c2e311954d269a485410a7a49229a4d0850a72421a9a3c26704ba406a9a2d03904ae42ea3cec13508810c9e1bf83268df31be43ce4307805a)) (q (ReplayFast.packedGroup 6 0x30cc6188265044a1d1c3a592d3265253e4a6f82b5187a54342d854f9985631646198bdb07060e1c5a382bd007653e44f68a011852543c61e82e52a15544e1119511a9ee02e23bdc00100060a5c3bd82f8960b2c14615550f97b614f49dd8c3d0e9e1d2c3879329017e0dc42d8550b97b64eec3a5932928b714f42d6476f955a0d3453242cd8b7a0b343b786b8960b2f6c582803518662b9c1c181fb06f607a41c2838704ce088c3a587752a162d1c08c810111ae234446582ef06b216f445388e30c825264371945aaa1730cca6f82b518662f6c582803504ce088c3a593290ade0e0c1c380a318b20ac429e8c3d0a3a1454a85950d0b56175c2c2550d8d323132a85cbdb18b214f4582803504ce088c3a5932918661b2c361838505060c4c63086a10d2a24e45588a690b56177442454df87062804a8394deaa130fbc61a550787060e1ca795505941e27dc1a6890eaa0705149d68622869330cc6188c610d961b0c1c28c590d421a5453483491271540629886fca9ff212ca7ed419017953ee04a80bc987b0e0c1c3858f0b260ac40578c3ca9f30d5c9b1c59526c553de385874aa867013ca1954f58a8e4adaa79c0a3055153c60a292f1045153be01f814525e24a9aa76c48726fd53ae24394e98abe0ef2a73c5f9024210a2a72c54908ce0e8aa19c5492865538e98d862329c320343a654df86ae30a2a6ec46d29b7013c95b54d98a920e8aa6bc547074553562ff938aa9a74ad4a5a54d1870a0e1ca67c05f048d53361be866b100d182610f821d05b118163048604853700b49d5829aa99700fc11154c9a5b20b7414e823b0a59531e31f8658a98b16f417285e4a8230394a0854c38d7a1b342f654c180f23a3aa30c20d01c6518427d54bf81a252f610781ca8e031c0495354bb834e19fc25f40e781ce03a4016435b831e19ac1ad54b98c9a0d12a5bc6e1098e4ef20d6c2050fee1ff437f8717035a0412a16c20d285952d610684faa96713540df54b182c618fc241515ba2b60f0c8a854af85e2183c18d54ada3063b1c13390b2a95709ac822484d86e22132a54d4a9295641841339134a95709d41379034a953390c73882691c19529e10594a2a94b1a543499210a94713eca4c878910055286959802d05fa0d02a4fc45d09311cde4128736a627028c10f9312a93b133c2668acca9370d34a445499869a05843208328a73715d410384d30c324e6aa4bd255246e0f049465495836a06dc76e5493a3e647a41e0920a92c7258c51a84c912cd258e26384d512c552462ba89eaa65f474499791b4a91f05d424c4901898e2402a46c20b030d522e31f865aa9130584a40412f826604bc0ff54878092022aa42c1550389520e00a801d0115520637293f184164fc2a3fce5507864572a3ec4cf07b551ee13e8588a8f30e0c0cd81fea84b06741f084c08e5301e4a12458d82d61ca22c5c58b0a261632a3bd2b5020d51d6079824105b91cf639e8106a5f7083497d8108a8e7011406e5471885e12529a6c4e102c64d3427d546f80aa08d2a2ac5d328a951b616b946b83ea0d12a34c079030d519e39787868e731ce40de5465808e021aa31c16d067951861fd945f8f9a1ff29b6c0db26d951760ba8496a8b71e2435c4a5781c6038452b5459a7560b72a2bc399072e12f2a2ac0f705b9514e0cd81c8a8a3077408447298c8a0c9a0dcc72903714fd69fa87caa89f1c743e8478d8e7606fa39cc7390f1921360c7866b109a06faa26c04b01b90a6e14d92d8a89308dc16c82d70d9a5122a25c23705ba51260fa8342a88f10bc97c54458ad601ac1de53c181ee4f02a21c7110f49510614b80550ecf00443b3543f8ba61072a1ec06f045a15bc145543b8d961a92a1cc047269600b2a1bce8121a6095c83853df8ce64f7aa1ac72903755076103813d283a4e5aa19c46d256d50c6094836aa7d30ab415485a127d150be09e81baa85b038c083542b8fc21fdc27d5429832e0664957534381964d0a3bec15f02ba0bdc3be86fa86bb063c1ae5427832e0664016435d86e20d72a12c161030d508e0ce81ca8e7b1c5c39e538d8af201ec9c65421832e05340e4541f89f650769d98188a8371af436286a4a8331c4440e54178dd6505633a86a4a827191c36c54118b820fea302c6050db1503e0308086a81b167c158540b8cfa0db2a04c6f10e8e4c6aa03c7fb280b1ed41e545bf840a4c341b885bea8071b849de54018d8e0db21aec66b06b94ffe2a492b6a75f15bc9d753fd89f60f349fdc7b70ff94fe611b834303ea4b929fbc80927eb1f8c24253cb80f204222f1d3cb0bc54fce106807927e313ec9d98186a7df01bc1168286a7db0b5c16e85cd055d4fae3a887a4a5f74ad427d481fa5660d0a34ec0e507f9190e33f84c28b7f19ac0c7837d09aa1b8410384e10fee1fe43c58735103e0d741ad81bd037e1a7434d92fb012a16542f9811d0b5a204c96987770e8a0a5417b86430b7e201a9f4c1a70981213634e873b8e7621329f3c05f04954f960b18186a7c7067426053e18b760fea9efc3dd09814f7629e93bb27b74c742d853d9a7aa0fea356d341059d179e0d3867f098117862f386ad0bc14f5e07592d8a7ab0f3c1f853d38c5e1a7a9e8c5450b114f3e33984c0a79b16ec1d383fc8e531cd439453cba78e13ea9e4c3a707954f1e3ff8828a67f4cfc08453c58f92) (q (ReplayFast.packedGroup 6 0x2c3c953874f0f460e7c2288b28aa9f164caa74d4386f22d8c2a08385059a0e1c9b98251006a4a9c5b1803519b60de42a0860f059a0e141c3937304fa31643a787a32aa60e7c2258d42aaa71d2c994874f0e1e00d42a08c912aa62d74080955b0171554e1f58d331a3234a49dbc69325bd336e1668385070e15841278013276e336c6adc385059a0e1c9b9827f1645336e5b18035070a0b341c383790ac2093c00993b707d236646d38d6319771a4c6214b63859a0e141c38561049e004c9b9827f18b22ff4aaf8bf7276e30321bcc37907de2d8a626c69918852d8e1c282cd070e4dcc13e8561049e004c1bc93b716c6336c15e8cba96c70e141c3937304fa0af46268b63185232eeaa9890e985333dc1888cba96c70e0c500835718e50de61bc82cd070a0e1c2b0824f003a4dcc128827f17ee2c4c6488d39006a0c4465f82230e9e1d343a5870f0f2a4ca467d8b632ac20af46ad8c28aac30e0c6268a0106ae31aa6adcd5b06ea34cc955c6991a51356e1c1838706ae0dc463582b10b1e34cc29e85b098530e0c1c3895b12e625a40698357115631ac17282b10b1e516c6994b63859a06ac5b1837316ba0d5c06d956896c70404aad80ba86f30e14166838726e609fc62c83791ab62cda1bcd5610a860e14166838726e609fc58782510ac23164955821d0a8a55bc953874f0e961e8c994883708860de459185830bae10542d68c290b1e14b21bcc385059a0e1c9b9827f161e55842a182512ade4a9c3a7874b26521dd43a687950e0e15142b0824f00a631641e18c9706f2160c5b185d707d616b4ab8c5931a7d55be1c282cd070e4dcc13f8c5916660f0c6aa5561870a5584166556d97c254bc6014b0f808600dc57f4379870a0e1c9b9827f2ada2cdc1c2838726e609fc2b0824f003e004c5878b2308d605640d5837916661a64594556d98b255b46adc3c31ab555b61c283870ac24dcc128854500f2160c2eb82eeaad714941585569989a31aaab3c11f2acb0e0c1c29515061618046c85563870a55861c3937304fe31645fe955f87862bfaaaec11d023e2fa4a8a8c08aab7025404b955998d654bc68c555797ca04045a04d43862e54541e18d4296c701fc1e18c9702022d8aaaac385070e4dcc13e827f161631641e18ce2aaa70e14aa8ca0f069a27da6e5cdcb08a236daaa7c5d70b5931361c18385070e0aac62682a8aa9b553429b853517ed5536697854318311f961338cac8f9b1f343f2554b87060e14aa4c1290615551e0899464aa8b4b9c0c1554385ca292aaa0cb370cae2c2aa9ad5350b2a54bc638553f8bb63242a9ec5db17c954ee15882b4aa73028c1585537812a02e2a9acc59078234fa58bcc59070a0e1c2a68553049e017c58b55338b26010c62c931b0e964ca42d683c10bb6325aa98c7a50ea208a2a97c383070e54b62d080af056154ae01a8228aa5353844285527905a2142a92c7470449548e3918146aa4300d40198b8eaa3317c421455098a824a9aa78c11d29e1537e3ed874e98c31b2c0f8845b097d31661c2838718a715ac035824e989b147400e824e988714f498d8c3da63a4b7a619c09728fa02f2618c0430a8630b61cf87a518571d4498d4c2983ee1b442ff849909392f6e04b950c972b121c5a3c06107792b9e04e859707b51e1e04b80bc8cab1e8c1cf42cd859a30ca1a4c06126010b36166813903d207c41a481c5168e06c430fc2bd12b50d2630f8c2d17b60d246298537059a00fc98d874b26520e0c1c3865506ae30a405182b118b230ac2c786fc8cab0b345ed834918a614dc01f931b0e9a1e54a8483728c3f545430f8c428ca70d344bf461f97b60d246298537059a00fc98d874f0e46546430f81470892313230fd509059b2f6c1a48c530a6e2e546188347061a30cc616952104a208943a687950c3e194c1ab82cd1851194e1c1838514b224a41b9949902c2080c1acc7870e5e060a166cb9518620c4c630834918a6187c32a865317b614dca908251044a1d2c994830d185a30cc57386cb0d860dec1c3828f18b21a84a6f8c3d0d2a29541ac85ab0bb60b32a86c74f0e1e02f230fcbdb0692314c29b952104a208943a6880d172a30c41898c612a1a30cc30f869518b1548661a8c30aa3b1d34406861e986b0e141a94c31870a30c461a8844aa37290c1a6891c986b0a141a4c34917b614f462c434997b60d2401f931b0e9a1e5461a951b06f230caa8dcc332a1306d46264c358d0654241a4951b18c2548461a84430a8a2f6c01f931b0e9e1c3c1c183870c6e4adc2928015009a0ac45a3951d29f630a2a90c4430a8a1134621951f8bfe18daa8ecb472a3a0d22a84cbdb069200fc98d874f0f461c8ca8c9509028d54760d88c32aa130d245ed803f189a06cc5a3839f2a11546e5ed8349007e4c6c3a6880d2a1a313422a86250d2e30caa86c5f32a1a30b2a8cc11f023a310ca8a8c2caa2f1b74424551587060e14a87c1350c160c2aa86c383070a17bc2f8830b026a310a1a4c3491729542ea858a68960b013c9db4349960a30b41c1838502520c2c2f78bdb062231842a0830d186230cc36586c318b21a8434a8a6906921d34406861f2a170d3449c434997b631842a08349044930f62ca8c3d1851537e62c8c330d960e0c3618c610d421a5453e4b05960a0e14a6f828106a553e699485aaa9bf30ac5ed8c590a7a) (ReplayFast.packedGroup 6 0x2bc6021800504b208a4a8a8af12aca364400b801f061e2c3c1e38b1e961f15bc002822d02260a140444af18e9e1e8c226839e8fcb19543a74789800a0964112874d0e92203437a8d332a7e34cc002855504b215bc11686d50d8615f43c48d39061e17b414289cc8f13545468f86570be233741868cfb175a113c42745f58b2a212a1bcc09709560f6a195c75104490b361128007a63a16b2002c32b07de0de400280070a6e0b3462c85f50fca4a9c3c4874b192e4ca4a8085950b2631c4a978d3e8fcb001c00282cd04a209a413787e48f13001c2fa8379000a14dc95387470e9e1d2c96a870f26521e24a8085db0b2a164c2d78b69078a1a0c19582cd070a0e1c1f48af11ac635a402f8693049e35e4289851f08ce18da3c4c5f506560de400280070a6e2d3c1f48c9d0f12329a578c74b26521d3c387874725aa0cac1f48379000a001c29b8b2916361e2696f8593186517d65c182cd06560de400280070a6e32bc13492a70e9e1c3c1f48d731b6e025c05c80bd01f604040d98b332a422f42195c007059a3164195806f161e350a195c379000a001c29b931b06560de400280070a6e0b3462c874b265217d41e08c971aaa5404a9995348beb1d3c38782cd16ba2c4caad805f017202f407d8d29036651945d6432b86f200140038537059a17d43c48b1329a2094464892a70e964ca41954789800e0b3462c8d128beb2c3c1bc8005000e14dc16685f50f124a9c12882690fcb53445844789800a001c29b82cd18b21d2c99483c1192e0facab886fc8beb001c1668c59078235522ecc3c1192d0de61668007000a00ec02185370bb25344128822506f22d3c1f78c908bb3001401a803b0086001ca9e8af286f3001401d8043000e1d2c994832b07de55545c1432b800a001c29b8d330dfa16542c99558800f00141bc8007165e010c01d8d2f07de2df2003c2cd070a0e1c3f2805f049e153400283791b8614f410a800718b235441c694d104a208943a387450e964ca42d88665195a16b42ec85dd0a3e147457881f707060dec3688cd32a2a0c2c24c8d89004a17d415886b90f120ad450389f702d60caa597c3791b3e0de41668385070e1f9402f824f0a9a00146e1853d042a001c62c8d51071a534412882250e8e1d142fc8d890be6371c3a593290b621d3c3d1870f0a2611741d18d2f073e2cbc5be8cdb2a5e31f46d984d729f5336e1bc82cd070a0e1c3f2805f049e144c2a680051b8614f410a800718b235441c694d104a208943a387450be6371c2fc8d8908ba2cbc1d183f0965f1f94166805f164701149804b17836e36ca3f2c379165e2c8c1f783791b860de45be8005165e00d429e80070fca35bc04b8b170e8e1d3c3a592d50e1e4ca41ed80bd0b62133c6d94b23961e34ba58bd3bb00091f961bc8007000a2df429e8b2f006a54bc63e8b170fca4a9a58bc0950e8e1d3c3a592d30e1e4ca414a80b90b5a16c42de81010dbe4b5c42340078b2a164c63e952f1add00161bc8c19183a00142ca85932ad900161669557070a0e1c02f824f0a3e336c5918b4100722e3caa58be9007a2fdc2898c1d17ca01bc58b8531000e0014a8088130e8a17cc1d1846d1845555e5918cdb15fe00c45a05555aa0216542c98b688ef70d5c3bd553d859a31641f78d4299b754f4591ccdb16452da65a6952f16d154f61bc86d50d8630645a08c1d2a7a0adc2f68be52aa7176c5065373a6e6206aa9ec379183254f41bc8c19059a31645fe952f1806164c60980970a6216b440d870f017202f407d81b3078a2e3c57f952180be51929b9c70f2a6d350e5898d13878a344a66dc379059a316460c83c117f92d8e172891c961f0de41668c59078e0f0c6a84379859a31641c2838726e6158413f827d04a2093c009805306f22c3c5fe8aff17da2e3ca90817d2aba2d8c3828721028a336cab18bf699b7110ca7a4b6380fe0f0caab8b2387de2fda587c379059a0e141c3937304a209fc5918223059a0de41c2838726e62c3c2a08b630a7a150c13f8b230ac2093c009874f1666336c6994b0f870a0b341c3937304fe0de45918251161e4a9a591c03f2a422be2587cb0f06f20b341c283870ac2093c00f801326e609f413f874f0f46350c57c803f1645356e2ff93789a97151423392b696472cdc2a28d4b16264adc2338b229a972be41cf844d2aca0c526a1c74f0f460de41668c592a42350c1cf83c31766114c6a54d43859a0de4587874f0e0e2d8c1c2838726e654843a593290ac2093c029801304a2336c69c8c91175a15140be8d3300fe04042c18b5d0bae0fac2d685931a31336e3918547256e350c2218dad178611840be8cdb1afd350e221846708b62f5c6c8817d19b7047c0a24b63870a0e1c9b98561049e004c13e8cf70a8a555466e92b708ce33aa587c379070a0b341c3937304a22c3ca9092a706f22c3c3a787a316c60b3462c92ff07862eca5b1cb632aa62c3a5b1c5470c1e0e14166838726e609f41bc8561049e004c5b183192a2a11cc95b4b638a8e0e14166838703ee1584127801318b21b4495b845b0932129420a8582961f0de41668385070e1584127801326e6094413f8af9007e4a9c3a3874f0e9a1f4c39187a3101a4bfc58985471ab64adc221845b163e2ca42f8811f25fa1894267842a86f30e14166838726e6094413f837916c6150466d8d431626)))) (q (q (ReplayFast.packedGroup 6 0xa4a165c5430593010c98d42938bf210aa0f0c65503c233ec021854305261d3c3d18d0d106e2e9c2298d06852700149538253191d078632a809903c22d745aa8b3b0086150c98d874f0e460474149814708a62dda149c1b516ed0a4604882b083c3195404c8291175a00fc65f8aed06361ee4699853d26361d1c3a692d30eee07845c48c6a83c31e5408e800506f60d5c2ca837505f20bcc14982970d221a2c2fb832505960b2404d880b1766078410183728f732eb43418d33007e14f498d874d0e961e54994837514b631aa1bac35706e90a4618d829117461ee44b58453199925ae5d1800503d207c41c38ccd039206d44b582c1190d1ee6021854326361d3c3d18b29073d0a46021854326361d2c99487470eee4b4c6188ba505222e6c59b8bd10b1e14542928b8e85230d5c3dc8293052214345ebc00d05f11ee63dc800486e70d5c3ca8372974b010c2a1931b0e9a1e545948357176604f41b94b2988a6010c2a1931b0e964ca45948b370b1e14542928db7171f16c434186369653114c63b47b985822e7a3c4c0431859195604c8bf716821ee45f98bed17d21e245c78313184614fc2f98ba50caa2f8459b8c1d0b1e2ca25dec80d103119565f6831318462e942f9853f17e62f5c0018bbd0ca92f5e1ab85f305f21ddc4168625177b1a5460e47898f122fa21a4c04506911e0617c87810e851e263c4845318252ece1c189288f1304745f98c1d0a761e223f2c1470e421e841cf46558c4a195441947b98fca1ee2482c12b02b11f963f28be9000a0c844828c23174b11446094905920a30242228c1297132cdc5b6c5150a4a18da599c383070a2962585c5950b61296e59b858f0b61241660e84430d961b0c0f8812b0bfe10fc60984c12a5e2f843528383070a2fcc34c835714b51f961a383148f731ee45f4800506420e1452f8be90fca2e3c5858c23166624146044b338be60014190838502420bdc3bf87770fb620b4215862502aa25b42678c12961711ac606490588be30323f2cbe9168224143f24ae58abe2e523f2cb41000a0c843f2804516162ccc5724b0b8fca00145f2825b0082014c0308bfd0ab208d432a875a95cb0e1449247e5800a2f9412d8347045a0e1457f82830fc924165f4800506420d1c116838502262f9457f828304b61f960be89048133545404c87e517ee30245858c2306222e3c572844d171e1e245f94b3382fa021c57f478980820e7c3d287250f112c2e04c8bf70fca2d04599954b171e54546048b0b183a30a45f94b33966630725acc6f10e3d2cce2928b3717c21654a8a8c09089617c45f98b298d2a18944179329101d2c2e5858832963f4ae411947e9800a0e1c59747e581322fdc3dcc53b18391e260a381b518250266a8a80050132150c2a08d1f1a720c3c1888cdd19f62eb412a803f15ca532c3a787230e0e11246944707828e06d469440998f721f9404c87072a2a1e2422684531b051e263c487e915e3010c59447e98fd20012575c39f265616b23c4c38506a6010c3c44ae984ae4a9a3c4c25116511c1ea8a8bbd0e0e2e941878bd708962e7c021800504a62ca2383d515177a010c0028255254e1d3c3d1870717ae112c1cf470787060e14300830b002e007c1a38005045a0e144228087050502663f280990e0e2cec1a38005045a0e140898b128e0f001404c825501f61ee40219515254e1d3c3838c590f122ba42268113163d2ba6002804316652b9608d95668f1300140218255254e1d3c391951516da047c2268145070a0af4aa840998f72010c3f287892a2a2ba45758ae516da2cec5ac8099061e2e22575c0432a2a2ecc0898aeb15e24a9c3a78b0b8f464bfa578c30f008654546c8844d16512bae0218005045a33c45758ce71616026467b83c30a8a338c2af8af0813302649534bb397662e9261ac28118692ecea8a8bbd061e2f5c2f8844b00862f44953874d101a213c5d34ae9800a094c5cf800504a62ba465a830f19152ba600282530086545498d8c9f15d202623dcc7e516ba2ecc5d644b184a6324204cc5f1089e047c1c88005042e0dec3a3874f0e9a1f4c391880d085210ac97e81450c46189431f81630cd2133c0c882030dba197c975884100aa1ee40f086f1013212c262cc05502fa01fa5d9c03f000a324412992a70e964ca45d98c6b166e33ec699858f18674aac2d84c29889e17c49914bb399222ecc14782b4976700141c39507165e31aa3f2c7892a9614943f28b5d166e31ac5d98b3705692ece002838719222cbe16089ec8fd3094c12a8c8a8fcb010c18683112a2a00143f28b6d17122d642258b328fcb0c34aa585170a4a147c188951505e22cbc59b8bb300861f943f44bb3808600146e38c2919020954953874b0eea160c2eb8cb505820baa59bc383070e54e2599c25516512cbe597844b08a2360a597cd91088a36f2594c7e5254d2c4e141884495e30a0c2c44789aa2a001412c878900862bc4188954b0bde0c34114874d101a2c4c59483c7163e2cdcaa0844b0c452c4e5b68b8916262d62594c56f000a08b41428af896370184aa34b1388962c3e32b862295f3044c0464af18f122bc459d8b0f078e2be2587c04507820d245d94af18f12010c002825904521d3c3d192ff15e12bce2f7862295e300142b7822d07060e145788b890c020f1c1858af3002e007c18782850115) (q (ReplayFast.packedGroup 6 0x10ee6bb934f0ade10ec0b383ef169510ee6bb843b269d12862558bd106f110ee21d8c471b2a312c6d984a108ce319462885330be20fbc5a583e9188231742c9800e89431284625443b989635dc21d934f878230e2962c2150fea4d3c4134d959aee0f042218d9525894d1e1e08d769b2b4d1c2218517270a15246ca534788860e8c6bb8443078a12845934d959b2a37042278d869b2b11542248d94a68b1ebc3a74c9788ba325a99bd2f113654c8e227862299030124640531188ce12826d9c5530aaa35de6c493109aab538495349b3807e05124a7c4e909d626cc4da84c9129d326e137952a9763028c1564ba188d6128257bcaf716c12cfe02f9486958f368c0b38b3f158e0fbc5d84afd8aa6471a56dc3c11a4d29fe6bb84ab1b1d28ce51989a48f8b12ac53f46fd836e02f20b3cda30dfa059c56383e917611bf63e286fd02ce2ca46d18be3182e2b6c1f48bfa95b7165404a8531071600f456d8c27182236cc605844526c21e6c3d2879f0fa61c449948311017a16c45f584cf05252b6e1c584510bea4cac9b047c59b46059c5ea8cf71ab20f046d587c51a6d2b1e56383c1176d1bf60b386fd1b462b6c67b8c9a95b70fa41e08c9494672b6c2648ade8dfb059c59480b3056e1b4c36085ed1b461e643a593290a6e28cc37e8afc94671e643a593290e9e1e8c01d853708862ca41cf83e917411bf627484eb0bb61bf42d78a37146616542638c7a974334dc63785950df92bf62508daa8f3300ec3cc42f982420be2577c657141d228e2f887448aa3155402a82630465108e37884230e890b262eb841c82cf368c164816717962eec2a88bb111462edc563cd39078e2bf2451c3c1176115465ec8da3178e14cc21d8bc10be2111c4518bb70aa61542451c4ed09de0edc2a68551801e164c5ea443b89da13ac22d843a89bf005c95b416785922e842a88ac71aaa1f1468f8da309be13ac5778db11b0212ac451932302cd35565d082c90aa22b1c68f8da30f8a35546d885331b0217c42218da30ae6003c991c5931b5535566d886c90d8213ac6c0844709561a7c6aa8daa95e736c432b8cec958f359c3e2c46909411d06a2783fa8aa33624563400f89560e3c1bc87c30f8a1f643a0800f0855153e1348c9482cf111c25585f10a660e3c1bc87c30f8a20343ec87410c3a1094215854f0aa2154c343868d02ce4fda37dc38f1b8e048437d4ac79a4e0b245d08da30a6a00f4579839f0f4a1d446d88ac70cae33b49918c1104b208a2991cda32622312c98083c5164d4c4627684ef18960efc6a45301808e320613d8ccc95e711446d84ac7958e36c2565c4ed09d63202563c03d0a6a13a42758451073e1e844068af308de2b1c56584c70c4d2bce228853509da13ac0958af308812e865d08d871b66367296bc06126ed2e8616492d71742107c5d5cd8908dd2e862348d9c972731441df8d4e8593368c1648b9317422eaa96bc4a11b394b162508d26975702cc1f84ba18a92536a5c9cc9717962eec5e08bd50a62164c1bc92d510262e82164cda305922f2c5dd8097172600ec955874f0e1e02f40db8baaa55714dc9884dc789560a4a5d0c6fd17410b26232846d0886368c1648bfb182e302c6038535007a0e7c255879b0fa60a4c1888bea8593368c221846d08d6349c01d8537073e14dc3d287510591370ea7d9443106d368e6c48da29b7b1964404c83b1011264e2f88cf125f9261e2558987074e264a475c69311d51bee3ec86fa9b6f4e6432f4db388be2e026cfc5f30c4936461a792ea9b1313a427684a49b074c5441b4d558d262b226a8c59309560f5221dc43b270a005c28b92b69a87118464b4d3f8a92119ca6d4d3989da13bc6384d2f8f7a1e82694c11d0289347e2318b809a27116c1d14acd8a4a11024c8c4e909d6264456484c915992ca627584ef08ff02bc2d083e688fb010459492fe87ef11fc23e83f707ea4d12686c01d01b9341e27684eb0f3933de27684eb09de0edc1dc851d003a0f9a678d3ad0c49252e1a0834305fe251611f852c91f723ec4a5894109aa25124a5c4c9099e252a594cb290f49339e66e93bc99c7047c2f8934699bb4f1c2f246f78e161bda66dc1d109f5334e07d841c999b017c0454cbf858208ca640c12b08812e0627684eb19012bde57b8b80992f17fc9c24c81825610ea3cec3990f3931c603083b895ef13b427783c116ce0f1c1dc806115ed316637593b8985b2644614c4c71319308e33f81a706d9304e1b889289813164c575c53b15d5240610e828491fb1384268861909ee4e6432d48fb91f6240447e4bfd88c20e8a5f9c6e9266d2fb6097845d26f12fa602c823297a314342154bb3a5e64eea3edc3e91c291dfe3ed877e975b1d449dd4ba78ce612ea192c32505f12e9634185ae9747025c05c4b8f8aaa2e2602a823287b3025c2c983d896ef0cb41264b5d8aaa51ba5aac41307750dee1bd92a696771f74594c72502892bb636286bd14b718c4350496b8c9e523a3dcc0970b264b141ec4793a6360ddc3c9874a8e0f00ec01a8dde853f0a7c0d183668d17048417c8325263517de9b8839e8963094c953437ba57e1d221bac0430a860e7a0f0c65506ea07842218c3086eb078432a8099197e2eb400284b1007e33ec111811d08861d3c391870686e715042f992a705ee0c963bb874685e74f6c95342938242) (ReplayFast.packedGroup 6 0x280c373930d0ffa20942ef84d51b660dc434a8a010a2a3b142a2830f192e43a2762c1131d8936ce98687f90e6a1fdc3e480b30d8e16d4a598db303b2062c50483fb079e13020e8c49b2771062633088410e5e06160c481d1030957b61e08f46abd7115c618558fab1e2832af4c3bb01e60b5aaf3c19f255d5796139825b2045578e6ed8f2d078e3c82af0c34f1269577e033824cabaf575c738825f1c49575e13a825d2199477685995d71c3d2bbe57791dcabbb0e842a555db80ba1262aecc6e51b6d092e035824a9c13382412f8e1cabaf0f1c84255d59c32097480f52e98c824ba439455ad81de56b274dcebb1d363a3a750cea11d920f0474b55d39fba534480840ed841e034407655d1a14e097c80f55cf8dca573610584fa9a1b004c68655bfa0aa56fc706556da16655b484855cb82c24fc2ae4d32b106d4af695e82328807100c03583baab8f126c1db48b3916601f44525405a80a1f2aae2ce1920fe0f0c84555c3874e4f2424287e10f6557063498a10ab7f0f0c82b55bd88d256ee20b84a6ab73280c1d38a06936326c44d753fba7f613eaac2c6e32b0956de0198e10ab6b1ed41e655b38f6e20fa4d8c3a7136156c61a789acab5f081c6db55ad81460b5aad5d3b509f556a61d38484ab4f26b417189ecab4b26ac4dc834d1205568e2bd89b681db03b40fa8118ab430f141e3921eab3f39cc0808f2eab3b0b944f95591804a0372ac0c9ed05ca22ea344c6892b2256026dbcdb709f5566e3208dbcab331c3c5d15591ab2256643188a1081db145428986d526ba046407680eb0ba956662a290730d3242b2acbc443094d564636386bf0d425644acb8695142102fe320865e817702fc00080baab2f284434c90b0ab2b047c37855918d8e1afc350959120ed564e0309374ab2328443499070ab1f22ec17389acab1b4e6427d558b906e4cacab15587812202e2ac0c6890d8e1afc83a95870d4242dcac08a10ab130d3c48755878a8a42ca404c8090cbd561632085df0cbe560e41d8822ab031a5c857557f81d60b5aabec7fd104a177a344d5530d112bbe8d783c71ce51a26344856f20c609cc4d6828d2af2424457785492adb0f048424aefa0c62bbc85b54c9a93219043c194c896b32d640a3535d83c607bc08c4817841e071237ac06107751a26ab895530dea1a2477a856f0d8e1afc35290af102e0a1c9ae8549216e1a5c51f857514814d7684283f1080246241e09090902f06dc28a851304f6387c0808031017e1c2496983c7210a15241f490b721321a5c40b88c917eb103c2ea487f880654ca37ad55307de1a242b7852f0a9642bc84283131f020104229839f26ba1bd240bc2bf05aa209c81846f586260c3c7c0905108a606d440b46898ade1b1c35f868920ea176c77586f5050e21fc83385490d4241dc8388bf18d2628fa43fc87f080621ea43fd18910f70f0483446f58a2a144c13d8e0f0202231420785d504720f141dd90688d1f00f4604468984a20d1c29786c70d7e16d41f783eb0d4a41d42ed887f10f628fc5f88bf520e2419c83586930d121a3c2c995011026205437a83c71c1e09ec80c85552ada1d12abdc59323c955e62019188aaef051cabac00d017955ce107811895b7047456d5571941a15e44d6556f9d0e1a4c740556d8afa18ec40394c99072196a64bc6c706d20dac16a80ab0559296e36386bf14b52dde28b8513065a2ddc00f830a8df7086c37d42cd8a7a0b32345c5f90d152ece01d8bb297db325c5f6429b8c120a6aa0fd36529914d36105941e8a53082c9a643078a520c1a587c533161d1bf604a86fc91fb1b7447e54f1807e53c2a59c20729651ca61048728a70b08349c24db3899236caab4c03b254d559e01f92a697e70e0c5f95565807a0e7aab1c53b25bd5276264949c89ef138427b555b84fe556aa95c1712a55513e327944e96bb098c5ae4bfd8a922ff2383c0430e0d0d6e1b8835aa9ab117ca7654238422508a986c20726194d861c59360904f086441347f5842a1fd262bc46529a910ee21d8c568f13150c22987889327113c4c95561a95209941398e1caabf02542ca8294aabb4fb4154545d8c9e5172aadc545274155662ad855d0db10c9e3208326aaaf028c04f92d8aaab4ef4a2f83fcaa9710bc928c19d097d492e92a92510956492aaa0c049010d54fe29085190b0554f603483b8aa6b07b40f281c6aa67158c1dd552f80ca07faa95c23d068552ae1388277295503a610780e903fd534622884572011523e2aa8232a8ef487c910869324391c06380807ea8df001412b8253161103b627780ed03fd513ea47817508ba125aa15c7ed0fad4fde2e5852ca70b0b94070947709f14d3e07185bb07f94d1e300863685930f642c983f3059216b2988c0a3055d4bce35f86c70d3d36ce0c88d7c9b2b081c0de4d7d840e06fa4c9c03f132532166be8b2919092b6e2f982f6930f1b94105942b2961153e6bb81eb03e615bc2a78adb1a8636545ba8d8102ce04e40e3856f02ce36740d984ed09d613bc1f489871acd36561f78adb8a9e2b6c6bb4cff89da13ac2ff8440991b017c0434c4198ea2ca46b34ba1807e4bcc953454fa68e4c445fd85370a9e2e846ca803f254e1d3c391803f192e348c08f8cff028e06d46964ba18ade2e845634c2d985a263a2a7d3472622153c5fd4bd184d232325a5c7e11071))) (q (ReplayFast.packedGroup 6 0xa0c201828d0a8e15140b28251191a0afc2e9823905aa105c1f58115021a146c28c852f0daa1b4c36680c3019a00b496e812f08ee129c248885714263a2c71b8e97258a37da509c043254e1d3c3d1839f26b61114757485788ee00d4953874f0e961e8c99495f11c66440442b8a13074e2872719c3c31eca20da646c5150a262fd40b2496788f612922eec559075d03b63448c9702ca323413e82511e7e177479d84170a2a55fc9888115021a151c2a2856f0d8e1afc076869f1c663a5c74886931476259c10393fc9c67174c15f85470a8a145c29786d50da6010c95387470e9e1d2c95c87a3265220dc2218e3317d243b49ba8053003e01a411981ff0a16069c2d8843f2ade1a649ad4e339c6611447164f3b992e059415f80fb04a23cec34451098e621eea880d47725be4862876c443094e3d927b3c1a7033e10fa7b2d25b08a2495279fcc8d057e151c07d82510a5e3cfc74a80431df53cfe15f80fb1e7714bc01a8efba54e1d2c3ba82e89d530d444fb4ddf86f62fa2646c5150a26323415f8bf4991b0a1c12885150a2632345fa4dbd9d964b147024c8d87d6144c201852f05aa32342ed8dbd006a4a9c3a392d31bbe44341e183ef2211377e413924d07860fbc9134dbd9c7a3aa441392d30e8e4a9c02183ef1d2532361f5852f191a3a7c76383c107de3a52646c035254e1d1c9698c8d104e57ba646d279078a493a62fc18725ce196a3a1c17506851696a928be882cb1a2464b960302c90fe63ba82ea8757164c166416582ca2832118c6e3109105a602192a682cb56042e98a0309ce0afc1188251042a14bc28985b50dea05942ee85db02d215142a3827f141e0eacab487470ea24ae41fc83a91bbe3c041c685a50e861844332863b18be36f21fcc5db2b02174c50185b500de0f2c3d987c907f20fc21d5d5810ba6280c15f8c8d07560ea4afb8f031df630c42288efe991b3cec7a492f32c1230c20b4c1650a2608c4ac085d30dea094429781690a9232341428f3f2ad21d1c3a592b9265215242ed95810ba6280c15f825121da49941f4924d24ba164c4254f3f8bb63d9c97995c11ec132360248c8c82d305942ed82312b02174c50182510a5e3cfc3a392b902d20a14ac082bf00de09447b290ed9bbe58027b2c3470a96183c2ed85dd141e0f2cad9866082d314bc12885db1e7e1d1c13d81689e7f4a9cab480431e7d05a62ed8f652b020afc969955f02d13d96ac082d52c1a44020b4c5db2c1a3cb20b2c513046256042e986f500de094429785b502ca15bc2a2854704fe283c37185df10461ed41e595252b02174c50182bf02d200ec953874f0f46377cb0e8f01a5e628420b4cf011bbe3d1a0b2c23100de05941cd8168963f2c7c3a34797803e021a0b4c5b5141e1b8c2ba85df079a1e5c41441658a2608c4ac085d30dea280c15f82510a5e05a401d92a70e8e059495c874124c643b46efc3ab075208ca3a0c575141d143e91d83c124b105a6abc8dde82cb56042e98a03057e09442da805f046e0b54a9989f71bbe00ec953816902ca1d1a0b4d11922160f048874165a5a600ec953874f0e1e0dfc2738215104e02549b494fb2bea0a540c7820501c6143c3a0816502d21bc26efcf652bda3d02118c2310a5e0944aff85470e0e4a9c3a787a3117615149798a11141e1b8c2a3856f2b02174c50185b501c657f414183472c0e377cb0c94b310821f3c9ec5619a6c23a5c3498e90a96718643304ddf9bda52cc6ef560780f2243aafec6e30ade560411682372bf952ce30c8836846357fcac085d30b6a283c29782510a8e1c1c953874f0f461d1c95c92d30a8a144c9798a112c3252cc141961d04623a54b0d8eca8463560415f805504620c7cb03561da1ba43bcb0dc619073d58662b786e30bbe20a43e788230f0a280cac082bf051e209cb0c83fb01be0b5aaffd5ff05195866ac0822d046e27dca4c890e87f30f3c1fc56158ba60afc1288287045a0b5411c95332c32586caf79614ac3700ec953874725a657d40808ec71d3e0f044138e9507d23aaab0ccf651bd60f147a356178dca5842b0ace3f05aa38c2b09cec7248a0f0c931560dab0208dca8254f9a9f21d2ab04c619142152ce16a94b2ac072834b018c972b025824b065611841a13ecb07d2b502092fa62ac8be8ac1b011436a86d3010e4c1c02d823900ba0a1497b960b8a8a0c72b04d5810ba61b4c13d841d008a021c983805b00ba51cc9f6821128f1580eb018a0cabff57fc1435603ab02325cb04828d050615bc1169602ac13325c1a89607941e243c2ba86e3068e58164fb86410cbe21043978729117557fe507822d2bfd580e11b8a0f0dc657f2b00ca0f2bff15d437183512bfb243c42489f6abf71ffc3e784fb03a64f6264bc689135a325cac78a0d04ce09a413295a70ba6280c20b8a0b0dce243c2da820b27e213ec0ee87fb0fee1ed43e483cd07f60e6c9ea55f98c2a1d12afbc2332a4b4ae4a9255f5807653dca9b40bb807602eca7bd4f7254d57ce75e95f1a4760f0c92c55efa21e0f1488c50e1a1ba0f0c87054b3880638fc88583c3221d0c962f98324992f563c20b8c970d1226b4ac78a0b04ce09947628a1101a2256c26a81131cdd325eac78417192e3b1636386bf0d49325e34489ad2b1e2834133825304d2282c50880d1192e256a6d9d30507b5325e2da95a70ba6) (q (ReplayFast.packedGroup 6 0x28ac31f887c9103120c4408a2b882e282a50cd3830b3614b2462c5750cbd2206502895b141e1164503863f27363c0243ec575273916162ad858488b311643efc7df14151ce626b835b06e2063c39c47df882e120a2a8c55b0b0511660b580c30daa1b1c36986bf0b6a1b34373820b08b2256c27d87f70f9215443a18227043a4e0c17e89ed10ea14b42e58a030d3a0e944b59425087d1dc62ba865c88b305ac35f8a050dce030c36a86c70da616d436684d3027a4e5c3fd87f70fbe1e2c3e485510e86089c10e938305e20bec4f68875140214b41ad85cb1422280c34e83a512d61a8420f860f08b115460b583512b4d120e0b595808653173c9fb416b81860afc2418251171e0ca407d82ed0ee24ae42e493690b92245c2e48a3d0dca21f4440936504161544515943f13fa0d340b545518416172451e86e50ba617342e882bf0d9a23144fe8161069a19049f88551294d23162c196328aa315446db416b89f605ac3fd43298b922e3c19488c487f30c0c1b543298b922e3c48b85c9171e28f42e985c9171e286407180c30906094415f85b5287e27f41a6864102c21ca439387830f920ca41fe8be907f21d5aa1fc5c910fa22049b286cd287d4ece9d981809fc73f647f183c31bfd400e80285db20052e3e5c78417121e283c3718575018617442e695b109061b34a1f9605aaa25812b13c19b26f9588eb13910ea87f0d44a1f416b907605ac307948a971f2e3c505543f846e588a5c7c90f018650fc50785d3140617242e8858301f60afc24182510b9a1b3410595ed0ff61f8c41d910f140e58ccaa88b8eac6708dcb1781750dea0d14a1e896aac631c2405e562f846e0d44145562d80960562b11c2ff067d56e62618a08ab6321c443a852c9d370e641ca8490971f1b9c17489f71d361dc4a4d80bf25722e3aa1ec2210732182c29653eda94e526ca1e80be8c8b0bfc1a044838906172450644838b92563c20b890f0ba626b42bc807d1416082c88487fb0f6a20ec1e583cd074a56e450785c92b1e574406195b10cba526c9f689f708ae588c502416b8c8a05ac36386cd0fc61e14241562b874a5172b14d1d104d24172847d08f0786420ab13c63f0fc220e432f56258a7a4a9ab11c96b073210c49b256218862129aa1fc5c9287d568e2ba95a2ac3f099c85355d1843e0874abf46618cc25742355c16f092d198613486608907120c2c6841f05e21832330c25321cd197633086ab0cb95586ab0827129515856b0a8a54ab5f1b94ad7561d814e0ab2b0dc1ed0931586607293d982d64f6239dc69b0e7606f2b0aca530c32292ab06c22d05094f661d3864527b157f625295fd094d58260b096089c5f09a41298e2eac131b849f856038cce08bc3c05601823e2e82ad9c45b0931030ead98419018557fe2bd83ccabfb10bc4b5502384ea09741339022ab67030c20a95b2abbb058c0c055b39176283c06195b30b021724505820d121e171c2da86cd2bda1fec3fb87e30f9227b40708a0307fa01e488783a52936281c4fb835128ba54ac14684a70c6a5772acac3512b2957de37b80bcaa8b551432d55f1a9360f1405f55ef868e0a32af6c6e509f55776aa0854aab83009400f80f8a76b4ed427a55b381861724ad6c8bb135a0b844f6559585f6089aac2c17506894fb6372934c947356b49f649fb94720d344fd53efa7de526aabec237050955e62ba9584aadf177cac18660aa4b1cbc42080bea9671b8426893bca8ef0bec18d53fd8e2e04129fac1e3097d4f669fa83fca6d3105c51b532786a20c72209c20b082549e60b0834d019a02fa931cfd91fc60f048015257846e0d4414252558e82104a887c163221d493e17d937ca49b058419351198dca529a887c3a7221b18fc24251098dce13ea880c161030513ce37384f28373080c0dc8182a1db4c9c3124f658aea104a79fc1391e770bc418d4e9b9416243c1058e9a9df707741fe4e9b921e282c4fb8a0f0dce528a71ed2571d3508c62ba82309c6756045064de9ab4e283264bc3c7078a41e2646c043073d1d2696e81768d1319041a6865e88271b9cabe84fa82cb18d42a540ed8c6a5772061c0c31419033697381868187030c0668c97068e059403780fb04a21a24297890f141e15d40768a0b08260afc17487730e924a9c021803f079a44240c240eda9363aa2066cc97019a059406180ed082e55e4142822d00de1b344878a0f14161b8c2ba8849290200a44fb815b094e129424c944f08b6152a076cc97019a0a140b280c300de1454289890f141e32341a689f7046e03b2646c90f1416283c105834d0dce15d44fb84fb0ff61ed441d83cd07960e6c1d2854b0c1e18d4a6384a728ba281a066cc97018605943448083019a105c0b24a138d321a548ed441382ca145428980ed88261752066c27f0ade01bc12886cd042a146c28c852f10e6243c5058a0f04161b9ca4d84fb13ee1fec1a1872b0f6a056c0ba92b303020f2c5038091007e559c1d689872b2a1d1a061ca0d0186059407d8c970d1214bc0668c8d01da284c12882872c2a0b542ed8e3d2bea37a2509c2bf01f6094429785470e0e3bea066cc970d120594646852f04a200d4953874b0eea03ec0664857a00e11448004403894e10bc25240c38d1214bc64b8251051a151c0618707254e1d2c3ba816501f63234066c2bf05d1030e2898689192e) (ReplayFast.packedGroup 6 0x1ff40ee93fc895f12bc92e53ef92021b34b1a925c91a74fbcb20832701861b34469925d851a0a1402f925ca7df5904193889916c6529c1a893ef1071529e1a88b6311a24fbe37293ef294d226649b964101864e042e283270d9a226cad3963b06a20d1cb2093811136226474d9608ac1f583c9de560980f22ac4b048a66ac77590447155a7851a0a1402f84af049d3a6e3638e9b14b6170a6dbc6e50c7e36daaa8c135087d4fb673a83c32361299647188cb11b2237c46e80e50f971b943e54839907229929e9cefb09313c0640386850cb1217617289688ccb0bec9f6836a86df2abc1728a54864f17a406183270ab615bcb2086cd254a4e045b1858314b60dbc25793d30acb2174332436f8186156c2c195ed2c824a941b783270ade1b34257938116c6030c52d8f010052159424d80db0f0515969c08b631e022374470856505e20c5a9e9c34d10721dba2eec0590bb90dbe2f49641064e1b341b780c311a74a94257485b808a021a257c88101920364b1a436f864e590446984a7095e4e045b1885b2c8259445b19381016654941b744af894a156c2c085c727a60a0c98380450dea021c0118021095d4f4e2e3821d2b4e58ecaa8436f8ab6590406193812ca2160c36386bf01b64f4c1b748d3864e156cb2085e911a5584647188a71e030d3446848d3a7022d8c2c1802910b71dbc1a688d110730b9452143278bd20c9a3c1c8d111ca236c78088aa8b1b1b8c470436f96c6238445588d106de23922b2c6e311a620e43c1858d11a10c9e06180db0ade0a04af683272c824e041a380c306a215945b1885b10bb0b94557885d14c95496372807927e60774b084327ac820c9c5b152c58786496a79fc2c12589217639486dd2a49216eb2093810ccb294437192e914850c9eb209381068e0d4447086e3115623441018161017e210441c872f0f06060c79f924c858f232c46e84e50c7e23841c086e31156234442d885d11ca234c1188839058e201c3328326aca7594c46e5651aca2237ab29ca4d05ca2a62b28d651154d4e06471938115592d8e49a8b63114d59461728a4e91a7197c05f863f11a5593e095846e85f317cc17c44598d8e1afc22c564d8dba2aaab25c03b2c4912be0b784ae853f0bec14f564985fe0c5aaf3c1a32bcd590606196410579591e2538028a7f74fec1e55645808600fc7ec45d58a46149c2ea4a7792f629dc1b88aaaac8718cc351556f8aea1b8cab7564181a6030a50cc6d50d8e1b4c35f8287056a087450c563f8dca2a9ab1ed1d30bb64742b1dc06724b958e608e86f0ac6f081c10588f8ac6b54aca5056338ab2003ab01c1b3017557c690591e9078e39fa350c59b0561159636386bf0aca0ad452d86a1043e154431595b100460ca2af6c5450aa156e62a38550819f083c0678118a84b144ca1255b1850e0a341a8925c8acb15942cd82b4ab572abc4be837114f1569e0359532954b26042648aa49d3718ac9994307aa560c1a355ce9b0d55554625284af8d9a126425783990b8555160218c08a94724cc101897aa76b129c25286cd095e4ed424c845b0a96170aa4fc21f056d15962ea946d0aca0a1aa36c6d50d8e1b4c35f95590aa2509628a85d48c5f18bc979525d8daa1b1c36986bf2849336e92e83c3247d1f2e31f83a707fa1f2c3e487e30fee336cad454618142027c0ff545f809a037277dc0650775121631f83a71df61212a1fc59b055950969c1824ea7ef0bec9be93ed83da0d029dad49f09494e760128158a73700741dd539789a64ed29b4d5830cb93c0636e8203027a18643c044af895e12620b5c34d02d5120610f821d044251b21e4c3a702c61a743e5872b0f6a1f8c0c083c9089a12025fac3a709f6517c34e48fd80420eea306c4370c1908be1338e2a8187030c20a822f1419231628f85250ba90c9e320816107021b7410187830dfe201ca4c8327031a580a3efd53309311e060b086412a891cee20c8a0c818708bc50684190185199e0d182ac895f588424b40c3818622ea0b5c20b2bda4e6433340c382d6283c487873b1416082cad695ed0ff620ec06195510cce27da061c16b121e282c105822f141a171c50195ed0fee1b942da9461079e038c27080c30d8e1b3444089ed10ea0e042e1864502b607b40ba86ff140e261c20f84af2b711cee45d8a0b0dca082c1a3822f0b6a28342e38a0301c657b43fd87f710761f241fe873b2be227da39dc16b06a256b2333c6e527d918a626b873a845f08bc4874483877625aa22cc6290d3d08be241816b045e147c2eb852517e90d6e10588fc845f283c1ad955113ee1f7c32086e30d8e1afc105822f142257b43fd883b0cb6183c351422f84161384320816106fe1b8c0b585b52bda56aca5187fb0fee085c3c2883b299a201c19389ed0cb61994333811d045e185c439878086df082c32086e309aa4ef43fd883b11890d6e1ad836f08b12e3e17d836a86df055424180d103990d6e241841712b6080c5078459141621d41ad8a110c664bca1adc6cd02d6175c6f483511102138437180c30daa1b1c36986bf0b6a13549de87f70f160d6c113833f0682281c9c181ed0c7e14b4a66859b06de2802440c21d04420cfa1adc2f105f60d6c500487da732197222cc45910fa120c5158a07140a283c3638987083e10849288a0890fb11645038a0f140a120c4ad88810c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x158412656e58bfa17ec36c56e384f60232b70c27d27414efe0a58151275533b607293be99d733b467581feadbf18fc32f56dd97464bbc1ec510d82c64432a34c20928d152d637394b4adb71b8ca5a87fb0ffa20ec41286592db31ad42f256cf82a2035c0e651779c9e45dc1e3914cad375b3c4e645658aca236a860d69b218209b41309014adaf159c36c56d5aab2160a9f6d6c30b154b1691e92c51d7d46f69f691bcada70f0c8aa56d1a26644dc3499138ad9f26f417288b4ad9b40ec1e28e0aad97182401693ab00be0b72866c25304ca4332b64c21d05bd4da62ba9369285d5b1e1cb839307e1560e2ba85bd2b06531a3b5c5bd05a21daca17c6e3285d12162dd86e30aea179441188290fc6121209fc03f254e4bc409f47cfa47e112491844858f9e1212b62c5ff08715b0e14185610b055b0628f8582ad7f157c2c15661acc2453247ec52311f95af628f8efaa6bf4d7c8a7918108ae3e9ab5dc45322955ae618e83150c020c2ab4dd1352d3640d2ac1d5830bc95ade8a783c71ca15ad664885d98bb232b2b59d14f22da11347d356b18d8e1aec2f656af8c661a9aa53c6e3294d5ab606d81ccad5754e415a56a98afe160499c56a78a9e368a0a4c543089a047ca7741438292000c0a156a584fa162a673c2672c952b7e2c9950095571b9c1038ce6953f06cc0db8f9a94e725d453983711519270e4a889d106e2270a4f3c6e70dc22aba4bdc97b1556133c54f499f95aa2b7c267899e92ab279c26789548bc315e42f049938a82264ab35c5432cd55936372964c895f0824257563f8dc658fa926c34d24991a762e0869cad4719cc9f147438c9e1d0a125c56b0495108e1c8842287ef139c1fb477d82c21df2b4fd1352d3e44a2aedc0612bb555e6abc9108ad43010460450c1a1820954822569f878244aab4ec49909495a6e12c90b8a767082c9d95699802e007c045569782260af286bd0d720ea096490a569581560d8409881a8ad270184a435239986248e2b48c0612a655a3e820917704b242f2b46d4e10c4d101e2b184070de95a2e36386cd09325a260f684bead0f0e7c26c96858fda1e7ab39c1b3028e003405b535fa6be3eb42288f9ca6bf11542299154a1d345f48ac83c1229d38beb398e2f04de095c8744769a262474413a8e6c8b2f165c3b488269c1338249af530fa61e4742b41c2fb27455a06721913504c642e2715c30f068926d675d8e2b04b238624d5c9ab136a240ca4d89b8a72f081c09e9396acff39541379046acfb081c4a8567ba26a44a41e38e42acf311441cf5265878e0f0c93256778c66129ab3ac451088a3adab39ce2d1c36096476050cf9dce3db40d99042a04709ac12b90ce9c5f42b413190209c13408c7178e08a03b015402b901c86970d2c4fb4e2384d6388a54bc31d152e0c5ab38c31d065a0c6ab37c541230d59b629b929eacd714ec29a90b2acd314dc29e85432489599e8c384571f554c6622f8904a39b4c642a0854322a9469e8d38457089a47328d3d1b1089e469ab32c343108959868bd84571f494d7e9af8e532cc2382a9afd66526be4052b32c26f04ae4302b31ce5304da382ab30c26f04b2388ab2fc80d2cbb17c4312565b9c9e42f412b9040acb3455c72783c522ed595e4b584a4a2b7454461890449c93456c7298e490782391a8add15b078a0f1c8a356559c9e4104137917694b7296c31585c2ac83393c8a683c322ad58ee29e8531214d55463059550aa270254a895637807e37dab04c53b2691570e7429215078e47baad9d12922560f0c721547fa8fe454aad8c6310a95569e243849eaaf31b9c66e4a5d869a2972aa1c4a72b6612923c0c34d0f01528eb1b94a2a94f44242ba8cdca85f15d42f24ff9894e4ff27edcff908963f6aa12c2d505054ff68bb9157078245329f7cf1522ee410487b85372be94f1e78c86571e3913ce27993b5a78e178292ed13122ee195c8bd4a97825205622f1c6e70bc5252e101942e928b0d44440894a8c8b0d4444081750e8619144a24667a746199c9be4a65894e10cc2524a1985320ad23c7d30d0f1e0d7248fc0d305791e0e3c188e491a70f0c79e48c58932223a44cc059046903360b180cd2915224e0aa81cc907301e42ba863f02c6570a3c1c8ab06e2235a2eac1e5039d0b1e06182c705790c9e41c88d0858f0b1c2e38899064e02cc06185b50d9a175406480d9082a2aa444a893311262a1c527820901c601e408287150e261f8c3e4910f0d3a2a5c1d2816f276a1aaa2eac2c7082a2264b2088de858f030c06d8ec5058d1596aa18a90895f080c45542c7818659049c08327058e02cc9528b63019203649f7834706a220e4104856500f21ca42ba872d0e2e04140708a50858f030cb20889927020c9cb2892a50d9a12bc06c80c916c60d44468834711ca4a942da86cd08162314a1285d5056a28642cd953910b60d5403088e12af215d42d382c70f06126c3554899864e234c2e38a65123e083444c86e5016613ec3fe871724ba01bc146525d841a041407180e1149125e62638978923f02cc44c88d30b8e29941a3820d0dca13ec3fe8717123e01bc9fe491f841a041492e80e301c2247a532d3fd09e2590446985c70b8a0c9c2da86cd10b61bd4011802100ba4ed424b8a64a7fb234c27883272b620a1c011802100d6019c1f793b51c79497637284fb2902) (ReplayFast.packedGroup 6 0x1bcebb080610de60af2bb0c24b2ebf1064bac5405a80a1a729fdc6e70aea4feaba4c57b27f5579605683e6a19b4334af29748aebb171cb485759aeb237a2badc161069a5232bacd58f018636b2babc90705ce229aa6ed4dd1ef55d5614e82b4acd717fc21f5669acd259ac842853121055d4e4e78aad05ce238aba8c2e7138d5d3e8028457252d5c4610f8061072a0114b88574da65216ba171ca4b05c62a42ba5ca4b05c2236a41ec83d14a20b844705347a68e0c52ba4d0cd202e097c83050cd84d24332ac2c5c9058d545615e80a305692f5e1ab8bd7052d501e97894ca84e709cc13290a69b5b03ac16e4903a80e4422459c8b300f601e44814da78c9e56126ccc6eb039d1d863b0877305d935fe1ff968e9ac7147c681c5170b0533261ff83ba99471c8c0a1442b8fa610aa639c23705b9303696196fc837f063c1b881be96672ccc4e84bc3a51a176c9474b3385ce239253ec2c12abd25ce00281f703f607a40f88973199254546bf8d991a0629f45e1830d062230346758dad04aa5cac2a0832b865620d253ecc0d12e63324a8a8d7f1b32112468181b5023e00140fb81fb03d207c401f81470e421c8c3a688332e5636b41878ceb04aa532a4b9cc0d14fa36640f48d03194631cc1ab838303e22f0c0e481b512e529f66818ca318e60d5c00281f703f607a40f88a7d06262ccc6754a7d9b321b0c6818ca318e60d5c36583831b5a1a8c34b8a7c9947340c0028383070e54b46b18da7194614f412982250e964ca46cc869925bd5d1e228956496670c84599541389da504aba2c51f0a2e1622ba1c0db05795d0621794baadb3181418556c981660af2a81c5f1023e540a893c4452d91446e878911b06ae449ab64c5432ac9064e0238192ac335b6432f554f86fe058438e4aff800a2bfc12e8be4a9bb429422a90aaa76b07b41b542ff8c920bfc1a243f98cf20fe2356d68f28b913e69da84f883a7074c3568820a57b095412b8e429c47388c85c4f0d85ca16f466ec6e719ba52d217bc12105ed370629b82249b7716ec9ec4d9d8d8a0daa3a4c74903fd361e291851b0b0535b62a185372359353e28e8d338a2a160a696c21f2d913466a2e824b0e8533ee1c386ed0b921b6260bd42703892fde60b8bf70569334608080b8995714f4003964a9923592c01d8c33ab321d3a5fbcc91000a2fdc1298cfb1a6614f4112874b26520e1c1c1952d1a32164c6194c17982e31eea83838318d74dac1f84c179922305c1c389ec98a30ffcac94c17800a0b046354bcba00a48ec226927e965b1704b0c4a9f953e3b3c0da8f0c877f305c1df8b2d07de34b25c9c4ed09de29825bdc75105950efe1df8d2d165b2e4c61843bf877e2cb45bd825100922f2c20c8cab0112094c02f8c5097972dec6c3854704a2161c2b08cab04a631425bdcbcb1a5a2dec1f48d6c96f74af45bd803b254e1d3c3a5870f2652025c27484ef017203ec20e954f1b752cfe13f8b3e97972dec01d8543254e1d3c3d1839f172713a422184a71b390efe1df8d6d07d25d121dfc3bf1b8215045bd8b9304ce32aa5c9c09700764a9c3a7870f0172040465543bf96f600ec10a8cab04ce04041df8d4f071a0f146d1854518f635b404b97411a5a02e45c987090de23344a6e8bca98f72ca463d95f5257b14f46dd43bf84ce2e4c01d84ed09de0efc62897431ada2ca463d82c125795d16ba08d2cae87025c080803b01721c3c3a78ce71b752e4e27684ef00aa015c5c9574189da13bc1e383c31b4629846a74d558a823554b2e4cd1823e04746684d879b4609a46554cd199a2341c6c346d38da61b042f6573f823e113cb9ec5f108554af604a973d0a0a140c14ad2bd05295cf69538b1f0e8e142c9698294963f2c7c953573b849603dcb475739833a5cde10881c894c3157c1db41a58bfe118431b41a1834a06823c6cd0919fa114c5d4469b8f1a1a6a498c931069a2982928c5fd0bfe4942b9ac1a70cfe0daab99c55f168d5cc62a2863683430684016572f87c212ea974c34d25d1130e0f784c28c87069c32152e18d124b84926572d8cee19ec296572b8a82111c34b965cae531d44b254ab389ce138c2708abb09362aca9cec01527395c9e2ae86470a595c960278463256d5c8e2288d9aae43011ca075717809a4ada5cacb6f2e2e2d9457a851f17295c7e3e387512e3b1e646584b95972a2dca2d4c5932e1a4b0c2d45703ae1a5c0cb8a571b8ea2326ab8cc01f02b15c2627384e32e115c5e5b78b3d16ca53545b9571589c61384b87571389c613942f88424a857138c27285f1088e5c4ca158424ae27138c2708693088e1362b88c0a300595c3e34984d8ae1b139c271859307a95c2e1369566ae035c045c55709812e0f5ab83c1b309b55c1627184e5023e109ab81d2d50fd55c063cc8cb6832704ac016409ba5a6026c14b81930de10bde2fc82f6adff111461856fd8b260f6a258c5430961165e10c85969b23082403b8d90ad1f01acb7e52a3a546093a847cf3d1e860f047ad4c97ad1e325c84756fd8ad60eeab47ce1d1c220f0470946618cc25a3ab7dc64b092d5be62e492e52dd75bac16c56f78a3a14542c454e38a82538ab7ac3a71579262e1d3898a8c07181c30186d8ade7191c36c860709315bc6223907caddf112c84f56ed88a2115c7be56eb81de0abab74d3750abe3bec03592e4adcf)) (q (ReplayFast.packedGroup 6 0x16ec20948658bfe2fb2394c34d0e51196eae7834d0cb61fea3efc6eb26691dee438821f05691a2e01e94fa890317e43bd868a804f220c10e821f2afe220c2408027083a087410f930a8a4f369c251448181ee174c69640279106087410f95d10c12515498582d70d9a1204013852700421b1c9f181f501be1afc2da852b00564ee4432843f0fbe21ac06d92a88a4f087c10e82d707d64aa2013c8830c121b34240821f043a0b5c0f381ef01be1b1c35f930b28aa5744295802b0042146c0138527003221a443683e7097e073c9bc848707d60fa4a4f85510186219a436c8832ba2182410e9455043e4c2c16b80df03ce1b3424088690a36006495b83f11106087cae8802700320ad406e47df8d9a1f7a435c86d10ee4f6443c48698d7e073c432c5b50042146c10e8019093615440438e09050e21ac43493d910c92fd6110821f27452d2e2e682de8f0b08440e343fd874e1f243f083fd0d6a56a232dc64102c21cac3c2883b0306493432d8139295d2a7e2b0827f270d231624394449143098c137901e91375b7c5a5910c9133551c089930300ba016c97b489780920222266c4cd09ae134c56c4895953e4ea2448c83d2d35223e548975111b522360be8e4e91175d5c49a4889911239dc1e291ec91130f0c1e08e82910f0f148d148859cce0f04738487587860f1c8dc458784fe161a433c0871c91218e02194e290b316f442c4861a57a388a42fc2370505216611682d0909b1e6c97f435b8c820d341ad466d8dc619b240cc6cd093120567488e9d07823b02403d5850bd91f4637195828f1f0f047ce4779841a4d9a3b9c0eb18e51c7617d83148d7317045fa469b85ce4e32336c57525d119a61b893a48cc73a446188e1a8c870e9c34e461583e61b622d3c0430a8617dc6e345978b2e099412d901e8b2f410412a90bc82d3150c0b445218642148417b44ad895a41fa290c779257e0e4a28cd65f103112b684583c1214d10b627284e308590fee10a803b012e50221e8c54315e10e6601a853d000e4a9a1cbd06f04ce39fa1cac2fb067e0cf436293b4845f5754129822e8727156444c43899fee48f4803844d2501041686690c08037006c28c8389072614841ca839910b222141c0810511420e5c2d3889509c2165c431820710ea185434d840f2efa190c20c80d31116224444b84c90dce4424aaa8bf525da57ec3fb83a9111e056c3e4849907f618e41e8880b0b06226c33684ad1eca15d4918853b238d190e08288a12efa22441cb818b032252fc43145a7882e0e5e08288a1003622141c0885f01c2169c44b92a52d8e02ccbbe889109c60e5c44a859710c608140c8840b020e1cf444587130f1e1f243e84397820a2284bbe88912d8e02cc00d85a7112e221442f938509920e5c43145a78b4e223408288a10d36006c442885f01c20e041ca83992efa5b1c20a8891112a1034271820d098a222c1cb886309ea06443fb87c90dfe506c1fe815b074e23122d3c1052d5e2282082c10510c6165eb63839781b621d2082c773112a041410285a6820b0e5c44d86dd0cd21a6c00d8885070204143b988950b2e1ae40c786628b2f139c205888a872f165c3348399072e222432188910322226c36e8105003622141c0869b09c61ae4331c6150e3a1e3c331888e8f1f0e541cc896b110e05844304669872e0e6433586688ee71a6c44d86dd020a006c4428381072e0e64270820709aa4ef43fb87ff10165334334469b803622142de85c1112e1034445466382c6218230ac01b110a0384072885f081e222a2d3c41710bd165e1018860803721d448f801a8aaf0b9c07185bb27190d7619a824c85d71e3c3fc828f0e6a0ae405981be820b0e541cc86410c7e221c4b5888e8037006c2eb885f2ef6222c15f8393072e105444a820d07e202cc43a80db10c60414450835d09aa1fe439a977e820b0e5c1cc8683020a1324bc14105841a038c27a87fd0e2e50b4082807b0aae0bac2d787731029155e1c9839524be0f0c920435da61a52dca2b408585f60c5a00dc393072e0fc4bc2808510ce006c450941711120df4375977b1116225c2dd84e7113654fc371857524ae1a9c35288870c1e198cacd4023a40e484422291ec8037217c43a80db2f0a02ccbc0977b11160afc9e68863112e217c1c4835d111a155c011839300360e54a9f80871c79155e24d889b10c220e4447435d86e2063c335837d0dbe16ec07184e709ae06fc426869b0e66169c3c587c9100e18541ae93e1269e155c2cb5785aef61072bc1cba711215dfe0df93cd943222223e8d3cd111d0216bbd888b112e16ec42f80e305ce021445086df2f024e32042c0852efa2242042c08510be01ec44b82e72ef6222c071977f27c21f4438d81092f030824430577f84a2225c28c85210732161c2bc8ec109563aca042c25101095df61cb8399174d5dee2e9977a8cd3222433486431121515e448945710c55dee1ca839701ee1022bbcc1ed03ca0722941d283089a4022bbbd27d246e112c9485775889211146fb5457833a515abb9d23f1d2248761e2921c8d5303dc3545771881a5a3aa99d4552a660b72bb7c6d909665d9291cd239214d5db6207968eaed74184bb4cc3123591bce379968f081e0232379c6f300c25154a9982dd01d60232379c6f301195d9e2069592aecb180c21f5763aa5a0fc2bb0c2fb0689) (q (ReplayFast.packedGroup 6 0x96427484ed094a14dc210844315e2349a2f7c4c712a511ce2108acb0bde110c6d88d2710c6304221dc43b09da13bc3a2847314c2357a239c74508e610ec2108b5716c22e4c5db84691a912d9eb7e800d2e792d8627684ef14c2345a5abc745087613b42778b570d2629846ac4b57929e15042108443191a1e84406839b0e8a10ec5a98bab09da13bc6838a61198d2d4e2a08d9e8e8b253c2398ad116a62d5c6c4838d08422b2c2f787450ab2317461c804327b11d162a082150842110c5b08c8d1a6e189441687450b26165468e8b2918dd2d862a08d2e96af11cc4a78ad1071a0854210844318ca373c69e85592c1232343cd8d89159617bc5ab4b5389d213b42528473129e2b441c682150842110c56585ef16a658243498c651a7a1564646879b16af1d142c9859519092d4e6e786971a212b462108ad117aa11a46d54ad188420e3410a86c10d921a7c27684eb09de14f45a9846908b62f645cc8bc10d2615642f88b572dea2b425abcbc109562eec5948b5717392d4e36086c90d3e36c41c684eb09de1a4c6258bc70ab2347c6c085f116a65bd4a168b2918ea2d5e2ca91c696a713b42758ad107d250b24a7c4e909da1294608447388e6309c5ef8c210a72085c349894f15ee2d4c6038cf718020e342ac91c696a7309c57b821718422d5c5a94af78be217cc57b8c0a96af13b4277854d0ab20edc6004b53871e253c61385390e8a549a4a7c5930b2a301c5948be288e711cc29e85411b9d11ce239894f1a0e336408e803f0842110c618931b1a7a1d3c3918147036626961f78b8c929f04e436944738272108427484ed129e107c239494f807e253c6238c5d1a0e30bc2f989a510a12b4e2f993d8929f04e421084e909da253c2528478929f253c1298cb30d262b4c428850d0be64f741f78b711a0e2d5a569c03f134b30ac41a494f884200fc953874d0e962034994894f0d26363c22d8daa929f108422186250a1a17cc2d888b189da13ac66b879d1b1d20c6112874d0e96203499486250a1a203a369c42109d213b4239c4a508e510ee6d194270876108445889a50da6253c12f8ad317f62d140b38139106211dc57bcd0717d52b4e5698c2916c12b4e6d18421088632343d287510f322bda4a7cda30842110c56946d3887622c44d28da3284e108422186d3129e2b4e5f38c9515830964578494f8876368c12f84e909de107406980d102260a1c4a749a587de368ca138421088613b427589a517ce2d4c12c816703662e8408e811f194232224d2c6d31b46509c0f581f304be2b040b381b30272071c61486c90d821a7c61085db0d262692560c6c903fa1b0427484ed03d613bc20e869f170e04642ed86931a722b4c56083a716cd30a66d184210886059c01d81b30f321d3c5d0870f2ae922c66d1942709d213bc65c8c2704d222c469e86d307de2e340b381b319a602ea458c2690842110c57848af8ea205a2456c8b1115a131c4574b818a6a01041cf4a7f99d62c9c0be8bc69323004cb8c44218d92515c210498f878e368a210c42114fe263c4c84a7f89d213ac2668a7f098a132c4d14a7f89d613a4266899d09a2265a4c7c42109d213ac53f8c29131d29fe27484eb09aa133c5624a358f3a33a2210c1eb03e613ac0e580db28b210845148a27098e287a514c4d1098a28d2210c1f303d6072c06d8a7f09d213b42758a29146210845104a7fa8b207ac0f981c91702072c06d84e91a0251bc1f58a7f0d3228eaa37c4e909d628c2a2cc6c928af1b0435254398d921b04b214ca18f3a3282a16cd6709563602a14c1b51a012b2e23c8acb08dd509e2998537184d330e6838cc28d4710fc2ff866f0d454fce37093f29827304c47c4bd7850a02323bbc5f30a721a542ca8625105a4b4c3bb8bd6a83f05f4a815409823e113421453d98a7e11443498d2f106d4f3638494faa77f083408353ab96164b0c5734b8f885e124a034c0692a5d069e0d3867f171d4ea605785a105594e9623584a2a74708b49c185612d4d4e3607a802c95db0a84576852c9ecf3d9c9be538780c2225a619c101006a30cc673432b8a8209b41958b0e8ec31d84aaf53858a4615842af806d00594d0e83f93431c314d9699c836503514d0e01b90a91812425299fc49b039e0794a3846f1841201e499f942e8b0f15842c345638ac65b5a148d2b9291e1bc415f82908037006ca2c41938036064a99cc01b2e594cd600d97268343006c0d04c178036305a989c01b2d954c0e00d9342a5db006ca1352e380365aa295fc01b277d207e00d881e94b7006c52d4e9b80363a6a4a2c01b1289191600d8644a57b006caf352b3803650a2957c01b2c690ca600d83288537006c14d40e78036039a952c01b283d48c600d94a0a40f006c98951b980364d92866c01b2871170e00d85c2a183006c9714ff780364ce274ec01b256505be00d816e9ce3006c957402d803600b2296c01b0a59399e2ba94c69c471a4c2d74dc785aa0adc0614d2d8c4a14344254cfba5a216bc915869324492fb62f994e295ff3efc12c8f6e8c2b07c430a45a7888a169a258c2532579120e02184b0860f14ac18344318862120a441d46f15fd21e629f974690ef14dcb85487189d233ea436c01b057e009c9d5486b807259ca1e4c5c1079121a6106960e8efb086c3be48678076544a183c649060d120e28f84828827) (ReplayFast.packedGroup 6 0x3c548b19175208245ec5c3c03b19752dd68968511225d2dc620c858a96cf047c0d98b618072128438f81468f3b45e48b59163217a45d43ce917a96b73c5c0f5c09703d5201610a86930a22164c9ee8f128f3b085c28845c78bce1e72288c5390b260e3c25585f1100a14443e087d916cd0f8e0d083e301611616774905f03663dba0d1c1a3033e00b2044c5470b0a01241f4840f081203d404445858b8e16125abc03119a12d1673f83c323e52ca60b68136964f18e435e93af2bb12c4e372820d00f65d22261d3350d550f961f2867b09861022587c42f2e5d2c0e15281a328024b624edc9db04ce09a476442df90da0b7a57bc06700c607fa579c5f128112b4601c81b325f92b361f49202959707040ff4ac7958e2b2c7ff84511fad2b2e22284471fc12b1e7ed900c95831b9434492e72eb529fe05581fe946b15dc1a7865c93b741248c2826f1cad26ce1a892ae934b0b5435045fb8c6e263c2fd85fd0bd217ac275498fad8218da0b3c53d044901a60b380688ac7059c2b1489982ce22624c5c1672edd25be0b397648e93059c3a4495382ce5b624a4c1672de5250e0b396d49217059ca30460382ce180a47fc1672dc922c60b392a281d3059c074483382ce55623b3c16717e518160b386048db3059ca3c46d782ce481a097c167025d1b4e0b390cc8d9f059c9a546c182ce4bda280c167270513be0b3850089db059c96e44eb82ce1b620ffc16703fd13a61a394ab2ac2598a239c16700d20eea21dc00d000602e2210c7ef09b10efea2192fe83fb175c9c941f9a63a4b420f9d511255507ae9dd803b2a21059e0b383be838f025410c80550ece29f20b3c1670842071c23686c12d4e368c21d844303d62fbc6708537158107ae36081c72d4e059c210846b1b4609844c541c789d213b425281fd08761b046d18af308e6059c3608da31a3e242c608416782ce1b4c683843b0631059e6c481fd0d82368cb538261158e059c21d8421088613b427786d7038e349c4c78b8106421e6c95c839318e235220e3c6c108761b3c0fc96a7045a0d0c6a186c1158e059c0fe81eb03e613ac1f783e9038e2dd4a1681b313360d344b741fd89d213b425281fc82cf1b040b38ac71066108427484eb0c66055447d41678d8220ccb538da302ce096429b84210886559ca77874f02361c8c67f89b290671b046d181670a6e10842218833116209b447f813929e211dc5788cc291ff1b0456386c11b46059c458826d106614dc210844309d213ac5788d3d0cae055447f894309922522458c8330d82368c0b38537087610842218ce119f2010c64687a50ea22f44a84483382ce1b0421d8953158e22c467c83ef16b620cc390874d0fe922c63608953158e10846d181670a6e110c136887729e253bc3a7874d023e1c8c40681430366269432b86270d2622c24a9c4210d82059c6d184691a3e07f4485c26d12a507f621d81fd03f207ac0f98cea906710ec210844309da13ac0d980390282276c08f8a351979059e53f890b0d82368c21d842108862c0c5f78bfb1596309c1f78af7168a059c0d98b0f194620ca565d4e5182129fe3608da312162c0c69c83c11801276e21084431a51263e21084711a0e332a485c4e909da1294360890b1b462b1c4c794270876108422184e909d62bcc4a18949182236c4263968d1935263e3608da308425a9c23582631315242e09c890b131e341c0f581f9087600cc3608da30842110c0fe84e909da07cc2528ccb19d604740a283c70e46349c4198d431b6217cc587498f8d821084369898f1a46119c6c0490b80de04e43608da3083e1b4cb538263121612ac4ed86c11b4613a427684a519ee0f146a449db8d8210844c78d1d08ce50b2485c43b0d825a9c11684eb0516242a250d2d50fa612824d9c421088626cc0a1811f28511b066c4843b03fa07e40f581f30d8233aa4a7c41901191b0653f89db0d8210ec36781f9068630444228251131610842218c311a4e2ff41f7894e94ff07ac21d81f90d822e4c210844303fa07cc6a48c4b194a33ac6d8825b182215045788d2715a236ac1f4803f0d26310c6b349db8d8207f40f5843b0d9e07e41a181f3162633aa4c5c98b182127561f7811893171084236898a932b034406d8e329317108422183d11a4d253e210844316ea36045e3803b023e06cca0381468d831b042b0894f04fe160c12885d71b562c9c60883990b261654620494f8d824e823a2c26707311b5e0fe81f903d607cc53f46c18a8a1b5a21dc6c1087608b46bb46d78842145c2a38aca8d931514b7046c19b1210ec21087450d8236c43498daa8d8308b436b86c90d824e8cb53863528f51d1621081eb03e650e44c5894f027206d40e48744929f36245e38995129e362421084431862349a4cac42102aa262ca1c8d890e8a06dc1f78b7493173624682474589da13bc4c5899489030d5c240454f959a0f9a21dc4e909da1294608843b1b12312c69385430842110c3a28af0887710ec2a78da3042a1084233846d1a862e4c6258bc71b02352402c803f0722047c4ea8d6716520fb463a8b75012a06ccafb49d597263524255874513aa0a045938ca507de2dd46198daa93ab13b427584ef13aa0e9c4ed474584a632922a7c43b0842153c12c874508ce350c4a9cd8107de0fa46d58b751ace164c431d64b260a0de23a2c43b0a9e)))) (q (q (ReplayFast.packedGroup 6 0x124a074c3d9c1e0f1c8394af188a62bc261cd30728e530be030885a825304a40164c2b8d261a648a24c299fee1a7a5e0d33917552cfe1c18301121600b2081d5b50e2902c659f80b1083201245e08b3f02062f545b880b108321dec2bf83470a8e01241f485e9260e021ca82805d2a560cf418386c50a5a168c17d82a8984f4cdca6540b18a8e160c2918049184e56e459f8dad07de157428e8bd502060d1c1f4810f2a0a0cfc1a1881f03da02c417d82aa984f0fbc2a38103068e2cfc024879d17a1308681e9043207e2d9c7734c11a2fe459c78d8b6722e1302e05681fe980f068425f4c018542168a5fdd3390975171e2e3950e97ab0fbc15e4bcf80721c8c387957691471d3c111479d8f3a01740434863aa1a088a3b7c76f12691e761a1855d0b05040e081873f85022dc2343c58906a6157471544c18d96130220dc58b08361292081c1030a2309445b84123a39206cc793410387d2048c59f81030272564c288905920be0fbc774858520c600e404b859329fd1446a6b84430a2200fc3439133197644da343c4230e964ca43a7870f007e1a1c8ec83ef1e5e1a3604b93088d0f15042c985b10d0e1a4c1f78f2a8a23108c3a593290e9e1c3c3918747257246cc86391c1225a2fa41f78f25238621ac1728e2288471504ab34123967e0fa409143f788fe4e3ca5d93172a5a160c0f792e48247040ca6b84432b2601240918d4b08c20fbc8df905d1e52025c01f83f72396476408f81b3094258c21fbc097007e085429e85932c961d1c3a792d50e1e5bf405e81b3236e432c8e480590ab2108a091d065238a476c01f83ef1e62478404b964b03665432081c04929ae564c5b88251050209fc3ce810307ee0fbc1f485111f6e3dbc0918ed08a2311a423691d487ef040c3ce8b7104fe0a0412894d72b260fa41fb844307de1a3480b90571ede417c83182170ab2118c288905a8d1b1a3476886871f811a36221846908c6474c10a86871df23c8c793873f1e551a1e2c9803b2c9632ac3a3874f0e964ae438793291746212c17291b717d2432a1fbcfb708d246fa0d7d2d50ea25bf400092a682072f3c34694d7020611b4234879d16e209fc1289593035e4a5c231846d0b260fdc929926107de218c7a443f788da11a4343803b07ed1a1e1f78f5e87ef14f42c981670e964ca42d8874f0e1e1d1c96a92b9059a025c0f596fd017a0b942678be921d506be5e7868d29ae040c23184690f3a2dc413f82510886564c2a08bd5114600ec04b92a70e8e1d3c3a592b90e1e4ca405c81af0b2632ac407884b05ca2fa486941af812e00ec2a092a70e9e1c3c05c80bd040a4a3c0d7927f0a824a9c3a6880d0e8e1f4c96a85f11aaa12ac31186dd0d0e10941eb8da507ed228e2a0822511460fbc7ae48a38e964ca43a38541071e08542c985b10d260fbc77f8f530ab2228a5eacbfb07de15047a38bd51e892fee2a083cf0076025c953874725aa492cb7e9258979f1a345e794d70206118c2348b7104a20fa4a6b844324da49c4934869307de355401d85411e9a3d3c7a58bf38d26059ca70965c979f535c081846d08d20fa4939468da9ae040c234868d07d24252346c3ef0d191cfe2ac85108d1b535c081846316e209fc22195930d1a1cfc7798ee51dde3bb410b85590a223bd239fc1030d1a535c231846916e209fc2219593214a422c84e85f12152407c2c985392c651a36a6b846d08d242aa081c79d16e209fc12894d72b2601241f783e902063df47ba8f6b1eee3e042ac868d1f06352c7bd468d842e110c2888f7908b63dea081c44302063fbc7f98ed90a7a592c3a6874b101a4ca43468ff50d2634b2346cd4b1fd9040e221810302463b8c6a58edc82471a3429e812317cd1a3604b803b254e1d1c3a7874b25724b54387932916ea02f4346859325a25bf42d882e5099e2fea346d0130247352c8024103871e150411287470e9e1d343a592b925aa1f4c387880d26522fcc01d80972e122dd405e80fd020630048058fe91f1e2f3c0d7805907260fec19183210e7e048c25585f12cba10941eb868d0d0e0fda600c59325a2212c1728bfb9fca2fa47c64bf39dbe4edc7704befac962fae98e8e2297cf14f42a090128a0b12ac282850706f24b2c2124be3a5aa1f4cb7e800d084d2f7ea5d952c97b300eca7b8b7497ab1a4c61e8224977705bc2494b87857a4ea25bac03b17451e765b8879d01f609fc128959329ae0fbc1f48b7508da3db47678fab19223e825bacb751eda3b3c7d581eb1f412dd6221846908c62eea3cecb75082a1e725bad4d716e209441f483ef083a175c5ba846908da2e325bacf6d1d9e3eac7d088058b2632aa3cecb7104fe535c22195930f3a119c582845b1f0a3e7c7b68fa71f5a0fbc1f485591f5620147d0479d8092021c02e94d704fe0a042a3879d039e07a45ba83430d8a250a5bac3e907de110c2a385830a9a2f447cc90b9226e11b4231821716e91e7602480870502535c13f85470d7a54ac2c1854d08860fbc1f48bd5170e118c3ce4b75a2722dd48994b879eda3e9c7678fab1f422e1c7d64bd588da3e645e8c2bd2a092f1e2c98db297834b9402d80869777455c85e85590f392ede898905d04a6432225cc4b9175716741f344b7896e18525cec6990b5d2dc65b8808c97334ce426045198a721a4c28c8e2297270d941584b8da2f2) (q (ReplayFast.packedGroup 6 0x40e4879886726e24542139c2732c511106220846ea82746e416e5407807a3b9a878cf0b206a43c42c5810510cd5006a3a829aa76715e42ba89cea75f491c22a923ea7471b14bb0539b882e432a9c1c89526e707344ad41f39e1e3e7481c803903e54dc685d825920714d4689886f3265d4d2e8978f0b225a44cc5b38f98a66f334c40f5335a2f645d48a6845123754b1eb3897590efd2b9e41392c715cd4a9682090f71e2a4d448bc499989e22662574c03515d13e162278f84a4631dec60b4ca391fa328a733c53d161518263718e668037182400d4dc3807a370a322c64f0c8943063bd92a4961f1dec86045cb8cf62c3a1f2c5cb07c9022604480b0960703bc5814501845a14021fdc38f07f5086637297488137086404d4881910248c298bc45d2a3d4c2608e9032a60b0d3c471530381f207fa861d0c313590c260cf8308a5ef48dc91e84551fb14b76a8782a128794b6eba589c68eff59848dd42f789aa4b22149c2930efe0bda965d64d0dc22ac295dc34111023a72943d28713954abeb0f8eba9b6736cc2c452358892347491a52aba25230c481a52a384ca393a943c933069e2aa293fc4a5094e432ca27854a8863129421884a694cb1294532896a903f220440f432b8be20caa184c77b06120db2934c13103fd49865d1941925a14966aeb968086030c041b3476185821d82184c2a106120daa6a4cd490635494e1b1831aa45f14942cf865109d542fe0b784949b9f373c72890bf04ae410a903d2871a2e48bc563520382de121c03651f7825e25ba80bc2672159389608b810f03fd341e68384ea896312c481a8e0d04ba405a430c6e90d4912c643084b104ce09947125197a32e44c2716c5ff0635032e06080cb0059373e6e78e2d04a6386a117c22f2cb547268378c3123d146f681b8c31227546ee8a68c31208146de13a82691c3132e625284a708be25aa5dbccb90d2a46f22cbc597176d46ce0b98d5ea32f39b4133905ca1d70dc450050e785f6199a869c675266526d63a18a0682a3052c0a8802c914326d445090e704ae429a82bd3730ebd414e829905720e609ac741505784da09dc7075053a33a414c1378e6284c3415c829901904c241ca82bd05704da095486a4d8f8d8a363a1a5c34b141d43368d78c3120c5432e252864f2a85431e01d81f2a1875624507462fa9f24c6a22cc62f08b1170e11682490a030014280445988b2170a830c4cb1461415e861825923393ffe3bd81cb039a011c9764ff3834212f2260c1f109812d9e2248b669fd359f44e54fdb9fb645f27f3c4ed02b113a627494a89fcb23fc31b4fdb9ca20f148ac4ecd80823b32325c64b0ad92ca642a8e46933b0bf45944701806a1c02262c4c513393f5e74e83529f1f144c28f86369f1b02b40d083e69f0b00cca0f4f799d96112c75a4f778b3e13aa623c069188e07fa7a9c36509d53d3eb4783b72a7a52e2356c6ad1b4d3d2e1e38e549e9340dc8a0826f1c893d1e0ba864f2ec119462ae86509e8b00749ba4b0997ee2c241e38cac85530aac154851d27353d0e705903b078640e2791d04520760f0481c4c2198423db277fc11702261dec95994848f1f3ea43c78f9e81cf039cab94ef980823db2776c53d2cdd0be67208e5705f23932772d12323020be48b64edd88860f421acc16106b252622d9c1f50b660b7274dd46b25c939e620a84a49c57515420e447d88ae11f267cc8ff19f137e62d1852c946728cc1414dcf84ce09748104db3a74252e26d8c6e30cbd36ae29f85432c1242da6d2c0a5081128ce2b088b088eb23fc301847491a737944698f42829305f40a449999466135426389989b473fa41e18e049a23193c4d944ef870613ac2778d109b3f1b440fb84969b1f168c99a4d89829e00b217cc2f90efe539a6c0d2db10a135663628d589aef46bc73983c32375143e287929292f313544bc4d67a5fe4dc45794d5f81824c0a6acc5a319a53526a8784769a8705942514d3d894a34142534d398dd217b269bc60326f134be0f481fb023134b606186ef09d504fe29b813e9a53334c275424d80c60932644c01d1911349e75e923b078e4a4a691c04f25752bc62a18af09a3f084c1a9833303fd34762298ac69a2f2b1c22b92869a2319e42964c8980263222683d4130c9614b2682c48908ed3406a858ab09977129c71e4a6394c632ec5544cff8416229a0bbc4ff093605da67cc60308ed183699c860c99ef403c7ef83c71c0933c63018ceb825e4de2674cce908a611548d84ce9a356115c8ed4ce188a23ef266cc45708aa48da2b1c5630775335e66b8fdd1c060f0c7f34cd799ae0f1c1e08df899af37dc1e28fd499a71934324852c8b3b16742754cd1a7665732665d74f2475331e82a90610782415a661ce19214e0f1c83f4749a0fe3dec22990a482ef07fc251874902ee04bc23b4cbda5c61a9265dc34d126532e673191950786465a381cddb1e420f0c791448f87721bd4247870303fd32ce8cc920b0cae483a652ccf1028d328e0b7953c98bb584cad08e9507823a7a444c88918ba478a650c0a101b932563bd81ef03ce4afc0e2435d8ad20d72648c77b0dd23a6c2f64c8d88a2485a644c01f26253216b7b82ae98eb07bc0f381c898df0184b47953298cb02c4a2a827f01621bcc0444c5da3ee0f1c73c4309861214b2625c3c520d1311e24783b89883) (ReplayFast.packedGroup 6 0x221632b85331f0921d64438875110901d620a8074a2874c1445a4fc38ef632f27a9c34d14bd37563a184a29b4b4b8c999498b8912262a509ca1323c21a5c8ec49fb93f62452674d14522861a4c89f4ce180fa304a59bc5930e890d0e03c890680eb0a0c03a88450e8612941a14aef9ca245641e1914e935701e447d486181b22202347cf19078e376232dc09f1b4912c66ea82c11bad11ce74781011e790a2e105865a80eb01d4239828b24b20d0c2528743083259ec4d584a708861034b5885d710c20ae445a95e30962040423f8e632e82552c4e1407588e60a2c92c834307d6129c22185d715de33844838e651cd201d46044473a85a11cc15e44b1ab3e0404347447385065bdca168173094e110c25285e90bd610642eb80db081a0fac0648213096211cc7328e731cd2551470644738bae0ad459b8ce11aee157cb74848d08e63d4c1584ce199c2415495191a499c314ec01b839f18121e944579058917333a47d98ce11f8505ae45288c7118605ac45c468f9cca376c3478e68a873581c45d542d850650b27bbd5071eee4c42a16c419068612942588743135501d602180751c191d86080876082e70a0c0b9465392da194c47c4887a35a221c7325429807a2baaa0fc59515d526ae45989aaa80f117c22e831ca61f133c56b45ef89aa17ba1a1c17306865dc471e434382e6530c98788450e860d0c71e840d2a794c3e0b9930e800f14f4003931aa76b271c496834f15254ebe47f9730a60b4c14453539b8a8e4e8239cc2f10e714dde2e4940086db0a841b65365862e552418e51f7a36a39b41e191a8867f0fbc15b41738ed22f543b491f7067e4e842b0852f0a8a0af43b48247108a175c0b99364968b2d148f44173a88a193c0b9804b06390cfe3b491f72dee0cfc2978545057a091c42285d725ae4d96ae295f3044a1d2c99483eb25a216bc936869324e54b5e2069196867f21143bd8cd306860cfc0fa82fb25ca5aac15e51f7883244c40148e6d0b124e842af90c9236a09741e191a907de3ca408088b482e705cc8fb92b10b9251d496b535181b201428fbd45d23ed4b5e440802505354b1e2e4801aa54b151ca6d4beb8a7a2fac95352a38b260e6228cc4470a3149fea7c92a6a25703e42764c13982624e23b4d12b0ed149a600f9268a25744ac2c55197ad1e49fa4dcc55f08111da68618e6d0ed226e2895c419218622cc736488da26222347d24247a32e091c8cb8271225531be2558ae68a4b31bc0ff44418a4a0f84220529b99a60d0a93fc743076e54f42b38342a4d300740d48af6a4a7334c19f523581ae00b2903c12d061547deaef84968c4f13b4b1646218c4e141c3104d8982ae3622895ce4f04d64102811d02320c9346626788ee848f4a8c70c41739a32091c125824902e65bea4dcc8b313721064ad1858b23a1178e2de85e294f739bc3498e7294eb03acb0e44c5899a1344262497f92fe29ec1b88ab092ef25dc54a837114e943c60d98bcea19b42d434990ac95f30bec9da976081172be404550cb870a04b4a314d598d9a3562096c12d24d142e68f791f10d2647aa2e2c5c50ad94006319831c9a53563c97295ac958f481c5638455246933366948ccc9dab19cc5d583f09b3f3e742228fa298df12dc8fb459daba631bc9d745998b321672696c0c327ae37a21aec04306b934a62bd93b3155933369d989cc98df574ca688453253526de6cf8d0693630e14694494f9eb206c480045cd86c255ac185434b86965692082c043280d022e4d88105011631bca72808d082e129c0f9c46906390416046808b18de04144a781f30b16105c2538443219a176cbb541f3929e022c08286f318de023420b84a708860af42c58a3d136e331c2bd9768820b31bc045894f011a03ec0f996930092521c666805300ba04149cd8844820b162c89b8f0b226a44ac85c85310aa640d4a0f810500762c7c87882bf170d07ce04680fb129e162c6968845081e105c25284a70e86110c02f968f26ee57f4a2785cd03e534b64a7858b22525a7c96b8f99206a1e248994c6f98de521c02f8d2d129e0af4bac4ecd939a57845564d2d98de023407d8f1522f241040f583e922c531be4a7808b0b164d444d8c2bd218511be2cf9253055d10c617388de85c70b8c4e343bf807a3b321aec03b007e3b52076c06110fd022e15e808b011a105c1ae804901d90d764a78ccd2eb103b604580c32d32520c046894f0b161dec1a98de92eb20e14a3a93d706ba4c0419982432ce2389407683bf08621aec7fb8fe4886334b4315938f07e10efe28a8631055e0d9469640ed8ef603b4319889326ca34b2045c2bd011a253c1df96930092022c666805d082e0d4c2c590cb28ba455c330840f13610efe046894f0b161dec1a9841708620efc9d483f0877f253c046841706a603ec2c583bf27fa1294253896b0886513c22f81f2877f02344a78417081e1dec2c58353086203ec030824b0772022c6d3846f008e0c3c1df9597258d10c6087840f18de10c49fe95fd0b9b11fc1f8443198de0afc16b92d9254a017c19982430b9a10c493f852ca6431a549905427a27a3c540d88fa4a50307bc96c515b888a4a0221ac43517f507ce8ad83bf1e1e43cc04a81f2877f30c47739049204e3db401e83bf2a6d507e7859135206a219c8965371a2f64534228917490cf025c863446f9e1e))) (q (ReplayFast.packedGroup 6 0x1b149fa54b38c3221f4a59559b810e576c2518972a9371a642d85467921e27dc507949b14154936ae589f68e531ca4a33924cab2f121c32555919d42335c22b84552ee546de8db89ac84930cd4124428b8dca0a2aab8c8b32ae2394aac6c66d13fd2b4e01b8ad2ab13599c8a94b5ba08645fc5ad916495c715e45715583a2aa395c1e39184947b1b9451e55778d2e2d4a7a5cf4b22a555d623483f0aad71d0450653698b7a4da2a4ac59f05592896511857514494a4e48f84172525253eab59495129d55ae7e68f350366482251ec6e71479556635a95d8a5270d44aac50a7a526429c7ad5559883227dc4878a0f2c7e0a2c5054e3f960600b26dece1f1d5636f471f5555a23227da518ca31099e28eaaa5c5db05d9552650789f70462243a675c48b19d530ae34b8c2b230d55168bf869523010d9e23f8366aa7f43ac50842958582016414a553d8d2612ac9d542358aaa08d29edd3a717561a7a84ed09d20fd49be29e93db2c95429e85381eb24dd523e8a7923f0bb649025c9c3f12a5a0ae230ac0ab0c2a167c5c95349812e5bf2696c4191a5928ce519828ca5eb5a3c7244ba7974e06a26d5cdab26912cee59d92f4a8770874035802ca55f341c24c4e419c8239525dbc6c3287529c6b2094e922ed1be65db8d768a9f00dc1cf86f900fd02b609980ad096a153a4b8ca7112e2133c5365017a91e405a8dbd655236e4abaa89ceed208e14c482244818b2a120233dd4bb26d60abc33d84baa60707fc09685cc92cb258c4b24aa5954a082446f4777a27e46048bf91230eee43e274ec2a1056938a63bd8e9d26060d12552ccff126525e64bc8aa496534c94084951313dd215659488551c22094c7144e419c6a391472b87771c81522688580951e810a8e15182b893fb28dc51e8917291227f2219c025086642fa44ac89512b531ce0618c731c6554de11b94549a3b347446351e7a3ce12ac8f25533818638cc1c384ea9a3b567451e4cff841a33fa4fcc77b005a347406e491193f22442a97d169230212ac8b9552788a211148b9424da786093416c551381c2039445e5413813e03e290cc38b071a48624dbc56506de18649c046079a0e181c4db4ab989c213942738ab8a68f0b845295017a02e3b02184c02506120ac2122c245110111ce239914ca67345d475c81011eb115b6275856d267148be8b6844b2301480e6fa8fd104de3dc2895d34706393c0608f84491741363e9ce912b02b13476976813694bb297454548318d2a20c22e6c0ab0b99269e3bd94129347268c4d345cf8a822ba21d8c5cf07610db633e836c9a2f0d4404544b9815a12e2094c22102510fde2a283f6891f01842474291842e0a42616c6dd1e012fd600992028d0f15143434b3f8d9a363a2cdc59b245d2bb61108b3e8bf715142fd41c78062071a418c53910612b865fa8aec934f0e6c68b49a387363472262cc2d098a268a4b2ca3b1462133c4b249a180d60a0a431c09710c5266e4068620898f2b844d089a7098e266aa88c0db2c59543678f81b7036a3b42431c03b10c5542e70d8e2108a23842a84d2ed039505360a9814d00592b8657084d509922b7278fcfb1233606cc78f4a2181860b6471949f9944227e488c8a24a6b708dc3a1481fa8ea0904366881e91af0b9446b4d078d7a341a916d22d26b5334e6698944aa071af42ea54ff86162c0c127489780be225aa7ccdf11f520f147cf511f8be217cc88f54f7a2da3e9c227918085ab08e416a429b8536093aa78c12b1775538e22f9656a9c313f437754d1a3ea48441e091ea8f2f005c3cb45258916122429254cd9dce0f4478754b9a3d60f4483850dba4362fa486d46078c0e124262fc64102c2317aa5bd04307a2453a9d1d51d044942c68af96d31cad23b6b4782868d1f1a3c78748e9a8f2314a1b4c2fb27460da246ac4a5080642c2466c8cd11aa23a459688eca95f11441e854ab9eda30c47ce4e5d87823972a54d46f050d0dbe1b788e4a8f34f04a3c54a1ad6e45f2a3cd4792d1e144caf44d998dd6366433981e91065527e0f381ce872f0e5c89e5499ac9e11e2757cebf08963abaa48c1ef08114c3e43682d685ab0b5414d4ae1a61e2b82a47c27504d2386a9b6c21126d9521e18697349c6f452c8aa8447229d209e74588271c6d5216b5984492d75520e01b80411bdd039e9ae80e7102d51ee06280d5005951bea37824a9def040477b530395ee0ccc9815479a7825a3c58796bd05ad51be1a88c52a8d708b400240e7829a054c073546190da4b62a2cd04322fa09bc72853eba7d655929c6c5752db503c6078938c92a704b44a95389a7124292a2bd3692b55510e205968e87630ec4325509da13a112c85553058a82547498d45278a4e0d4a58fc555163d499693292089ec306c47b050b1ac3612f2851d0b121464c12a16c60326fd27a6a4889e8a2b7456cbbb5305ade2421a646cc8d23d942c685896ef210148b6b3a8e8d088e3a5a8add15b08a248b28add15b24794996907845123d1491e0ce84bc9347268c2658996a147114422290a29a0f1b1436686d11a0d48b6223922ca44341c47b881b31dd538b6aa88e2d087d3a86750926524420f1492352598b26001a34ec9ed0d3a280a749c07b1d2545669958e22a28b1b94ac686e50cb13f0e3748fc294ff57242d740a7814e29fa7c2c5af263a059a443c0172b21) (q (ReplayFast.packedGroup 6 0xe0c1c383bf1af20e141a98005045a17641438d4f2a7201b42e183ef17ee05a43a6880d016602641a58995191e32d46438caf1ad21ddc34c8b5280db35e41c28353000a08b42ec828712e61dec1df81f70d9607ec025812b2632117c2518d63090e4e2c03693e3014a00b22ecc9731af20fbc1df804b186a322c98c81132e422fdc1c389950bb1322e368804b1916110c089959a9af302cc1f7809906960c5a6b4ccb50896327a645c3ef0b860f445fb43c987de170c05983c90886129c4b945c384a2022c44143bf8b86022c44183be9653022c03a45c384a20efe2eb834b01660fbc5fb86551b5605a43a5932907d60f446e592d10b5e35e43498d6886970efc59483130b860d2c36a86c3070e322c2f68890877f2ca41df434b96520e146ea80d306953756594831301a6001411683872b92322a2e1c97316521b2c361838716e22c142e1858a965300141168b2906263754594897308d60c4c2a28005045a1b4402582830216566c25384b92a3d375619d82829653001411683130509042e02581590f2e0cec0854a13942646848cd8693233d044619d8b291c49042e088810b0c4e2ca6a3593a494534beca5f42b9ab7a0ae2396ca2920c228ea260c69327e50ae602384690f2e056415c84c104125d0c45d42b98572130623480470f2e0564ba1890e85731e5c023808700b6017c02e846902b24c1ca0783a30a2e1454a6c96070db2129c6ea8347030a128c396871709824e2c24c86cd0da24c4ca5e840b057a0ac415c8b29117513060ce94230d9e0fb42604dd59baa4d92b03c04708d21e5c0ac8211094d047608e95fb836a114c3f2c0410fc957de42d94fd80be4e92a4dc53b293552f63cb885b094e58b402e805b04222b2a9b7d35d29794c8e7d2845322e9302e04b94fc95e74a4c14641a1834210fa10ec21d025a0cdc605802c92f7068c9b7450192f225ea124c6c50d7a140412446238be24c8a16fc62315e50a960128015054a0b7aaf4c57f0519579e2a484672e2d266e97f899b0f41578e13d808a829309ac0a4489b8abe1c862a285828c4717c408f8721101a59740a286230dba05f444d55df88be4dfaaebc58b274201d29f9c03b04da4fcc28693dcabab2dd4387874f2995340e2af8d0329a9574e29e81f9090557460239318a8fb592c29e8593012e2f6c3a3926f25aa51f29c3c27f011502269c38088a5e34bc40a1476383662f6a385c0950ec61c2c9949363017a0dc458551138b2a164c88955c9aebe56b2adac6e92b1d56a6253905d1f7646a457891ce9bf33fdc6fc5527a5e634e2a8ec2d3056921f643e95cea70b00b411e830a8b870e1418985c300e9065e0f78197270949fe20c93a118b3023403a4bb78a7a49fa25ccc590d4e549c25c8c5909fe0724a0d8ec5039a1bac06b877b25da1a940f78bb70d4e5de40e885252a3a1262a93c63309455476319863109460ed47fb435d86ba0e7aa46cceb03fd5066205847e85734aa415c92d90d83105471944b98d820fac3608c5909fe1bac0e586a5081612e2917d685073d38de71b9527245d4e96142808a8d831b0462c80db283146ce3bd91b325593bee8cb896a8d833164b519419082e102c0638bb70d4e506c62b93a500961dec0b784990d823bec1da92bf01f14e9662c93a50d4d2f6e01d8bdb2ad151b601d80351bb15076128808b09d150663538d3f07e14fce2a0951d254d4f26a7d941916154e8ea32831ca6af0f4491b534f88864de48ad49ef8b7a27ba992c1cb26ba4bee959808aa5c707344a7895a9fcb151427592e31fc9493613f9454a3331b849f990ff83ba4bea865c60f0d4d32962f9811d19491f3607085bd05ca1bc2321c7cd0c85377e1a8944a93fb038c99283fd0e2525861e2934e92bf1b943708a4092bb01bc1a38351294610644878a0b13ce4ef43fd872b291a25660b089f69287020404543bf870a21121aec35d077d1bbe2a093a28d23025414a46818a82150c8d843e3940a243c09e895a87932fdc1e886548677247c20b808b04fe0a0419d84a50e8601bc20c950513fa282c48786e724990cee2079593082e25cc0588117021e044c20c8d871ac6353c045827f0102020c140825100de03ec1e486ef12b20cec4a183e323a64174ad191a923323ca487f8a0b121e1a4429d941d01750f8ea829337072a0aac1f1868086771064207808b04fe358c089810f0162564c20b895928da0a0403780830102045c1e486ef12e6361c6a7856f0a8a00a4a828a0b0e86432c1ca83171ce20aac1f1935709d60cec71292ed2946258c27a87fb0f6a281c9e48a0292b3094415f8dad134e030c297914d217a41048ab81051bbd0f261288419079236b447bd5ed25e50f26341840f0832361c07d90ff2a0a1d0c86595092d5e528c0ac894f12ba257c47b89590792258287fd1d320ba46a4794853b24de57d42c990ff275246faad2c6652a09568e8d483d120b9568682f83d12355567e8949035226652bc89c4b2d940627b44fb8b2d140d0a562ac8294931f15144c7559da2aa0f44824558788864fbe20a84a69993106445a46c98abe3322330d041229a010c4b986c922ee011c980808b0cc205a43a793fd0e1e018404380fb022e043c08993ef09da3c5410f95871ce11b2639f914d20821b241e8933586264dc2364c22f0d924cd29fac44506e94cfe217933f039e) (ReplayFast.packedGroup 6 0x1d2c99485af0d3231da0f0c10517ee0e0c1c38c8f18ce54b464e81c52a0e0aac6578b4f0b1e14ec0f046fd973e256a0f0c3830b862f945ed90eb24dd07160e2806d05790716b6481e0820b0414147800503d207c41c381e101660714159895b165e2e7a082c28f17ee01b42e182b30fd2323c5f28105169e05a43a7870f0dfa329a5cfcfeb173d19a62a1803d254e1d3c3d193610e964ca4387874725a657d4334868aa3430cec6974f639ec6256a3afc79702b11cde03681e08cd308143af955f26c61a2c58584d70dbe19a439b94c4a33f17fca6a4d5b890e356a57fcaff1f0d466e19d80869f973f3c7e5844507a1440e68390be9ec73d8c7e98ee1036e402a5acc1b31d850e461c8811f16b1418629d95faa0af015c2ac825d197d3d8e82b81b503623d8a82bcf390366484a814c3c5243d404e2ed810124c13d867b081b503663cda7b0cf6124213d7e5e7881a9677047c59d4ebf9ebe3cd273fce7f1d7e1a5475e4bbd8d2a16bc5de86208c1b18342965011a4761a5491e4f5f9ebe1a547ae500da93e269a803ca5513a20b844724ff5911e4b1c96d4cd9a5ee336422992909fd706c46474fe1878e3f427d6c3ef1f893e5e1f48fc88c87190c88742d18b7a0b427c8cf6d19d253940488d131f460e8c7d3844307de3b3c01d8d550d2e3e6a7c1cff70d49213e406884e890314f42404f4584d653ba380d4ef00161c0224ec4890939008600e80209dff3bfc045497b8ef625ea78fc53b25a110ce00b8432886b147c21a460d8a561832694d75f1a51226603688988daf01b436b4ee3a92a4fa2552c6eb274d0c0624d933e833f067c18045cd99fe2a92098c1310b99022619d80889c830e3c90c40dd80960374565c1c300da2b2a6afc01d29fd11061f484408f3b0cec3ce498b931634da5fac20f1abd00860108bf49c0f1deca8444358a2e10d21acc34d06b1183628f860c9bab0d446e5d19728b90bae175930c8e3b0d4438e47778a8e321c05883e90eed35a615582af0b66029a68cc203040a229a61ac33b27492576949858a90bb256c42e895c98575b0c1464bc7aa1a3c7c79581b11f79268e10f94bb2a5a3fca2b3c0eb134d125607590c085db12542498567077502ee01780dd254102e6a6993be8123401c7c180bb1fea0bb47f080b91c0e00dc8098091078e0f0c8088feb0abe40344d189bb84a2162a4d1c5930a764a9c1e887470e964b549949563158e132c24383d507e60eda05dc0b91c0e0bb47f089bb20220f0c7f5855f1afe0ffc7c883b704ae121c4d140b981723b8c08980bb185e3faa05dcc9f20220bb41e08fe081733e0c1768fe1202614ec80680b918562f1c05d8ff49857094404640bb9f06327c80882ed1fc20f441e08ac71fd6121c1ff8c708173404c7c182ed1fc2010c64f90110a7603ec04582511f5a4a9c1e880bb0bb602e24d1c9a307a12f9e1ff86f4937730ac176cf8307d23fd4806901307de3b8c1768be7178d0bb61768c9f1c0e151c048825104ae4e4c7c842ed9ad230d47c1901305da592c3a392d5202214dc4dd42ed85da381c674c25101152f1e04b964b178e164c5ed84cf24dd2d5629b87c725aa1d4440982290af24b42176cfad1ad2404480985db0a62040401883e924c23fd2156c53b20ad02e63a584d72e9902465aa8e071f5a33a477181010062404c2eb8f8304ce2f9c673874f0e961c3c3ba82ed057e1d14afa80b90b1e3e5c04882bd055933a67c18b551c0e3eb41338be7006a4a9c3a593292026175c96883eb1fe92d565aa806119d12d565aa8ce99fd63464809808b04a23e0c2eb8ce9195635a61f78ee299d3404c2c98c3587d23fd25aacce9193e40447c185371f5a30d46b48ee31fc21e643a392d516aa404a61acd69186935e6409881d25aa1d4496682289ad3401c674839b1f060f44bb884432eba327c25384a308220eecacb8ac699d3327c8088ce91f0534667f08c9f07824042674c2691f59327e5b88c8b85020c72643c40d016130d61f78fe098570f1c7f04b5587d23fd44ddc593012e2f6c93783db099e4032403c1fb0daa1022323c6ed100d1836323860c93732e7c2268c9e933f3d145e0499982de4aba413c999133d0cbe2ec89ba82ef01b44dc80a1013e007444c846b08d2209c5aa84ff02ee028c036890b065e110c1a884152b1e22cc7204b5580da209c1a389b908d604e40aa94a304261a9c485890f02b6060c39587fb1416257cae642dba7860b6caf4824e9463490476183c324bd209e03689b90096117c44c846b08d228c435383eb0ef600747f980a1013e028c2218b55062e209c5098a10904f36ac86195051176094417d8827185652e483a906d20ee40a4a9e906a9857256c6098079141228442678e1a904f36ac11283d10e8e1d2c96993291856283c60995ab00f21f344134c2b87a252e48f791f122061a4c7334b55882a103403a84a50426311c77d8b55278628ca5aac8452dce21d2518c0c713730554a26496389aa346242ec96314611dde2a889b90b0519569ce944c8bb333a46159544879305c419e43bfa27e448c1ab90f8869725f442e88aa80db02cc1f7806d0ca9026601b93d880db25cc2e183ef17ee01b476e84a280db02641c18387077e35e41c28353000a08b42ec82871a9e54e40368973079207dc368804b0936126415a81591322157c5aa88868133)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1445840e9800a03a2419c005106518160028604825f001409746d3800a1b4a367c0050d9d13b600284ec89d7001427541ff800a07fa433c00519e12196002948c902f11744c74807800a13f43398aa510661c823f4d471085e5a223cac005038205440e180688bf700142fd44cd83f644fc89d8af1206d0c260028308898b1314a4e84cd159213545624207ad6652da0dfc4d5040e4c3499e81be867f114c19f4793923215d448b479188ce4ffa39bd31118d51bf60fa93d28dab08249e546d1add6269a365c95b2a7e44f2361c3dd0d5115a6a9f895a848b15a412246798c82182c9738db08c17080c8804407a94e15d4aac43ad8a6e2c7a1c8c35127f10e1631586310a59024e3728163130e443429483ad0302024c01c839086ef1bac31984a71c9d0d5e002848710c90c261b086cf15d90a5e0718a72852309440458e0884bf0d5c29e86990b2a0ddc3c8879525a61d3414b80012635096e01f879283f7096c7e283ef03f63f447b8825b1f8a3f4c769825f1bea02c404483f31f360af4128827f18ca592c7c4874725a64b5453e83d90521097e7b8825f04ce3e6a12fcfcf04b63f147e98f7128fa3e5a0fdcfd3061215bc0fd92031ee23f4c1c28fc90b26097c6558ed2870b096c1f48fc483f73dc412d8fc503f63f4c1f783e91da63f247e7947d04a2096444b8f888613176c7cd425f9f5a096e7b88f9b04be3f4412d83851bea3f4c2ed8269078205a47e3874b0ad62f9c9948f1f1f91097e1c28df504b6017c0fd873f2ab64e8a12dcf89070a37d47e98f9b04b63f4412f85db07823f1c7b895d31f92101c7e683ff17ce31c4acb8fca84b70e146fa873f1f363e241c28df51f62096c7b884830e8e4ae436183091f8e19e4b05860a8cf300147cd8f7109061d1c7e380590ab23f347d8825b257232fc7ca8393063e0c847d7813103f6147433c82bd2a720d8c41985eb09fa538420e96af27be55447e5460b9f363dc4241874700b215647e68fb104b64ae465f8f950c160af433c460b9f363ec412d80591ee2120c3a392b90ab232fc7ca80a307260c847d7831f1f96182c09a92dd280e3b8c21f467983f61b2c7e94309870a37d47c48f9b1f62096c7b884830e8e4ae436181fb1fa6157cac983f30cf20b047ca960b06121b2eac093a92ba63f2233cd60b070a37d4ac983f30abe27b4184cf9b1ee2120c3a593290e9e1e8c3a392d500860e146fa8fd3056a0af4a8a97110612163c2d08fc92ac620dc1ea84cb1f9d0c263bd852d056219e418446c39f120afca2a8be92b263f1a1c2c3851ee11a7e03a8890870b0e147f044afa1a632121c2cfcf070a3e6c13383d108a202441e185452d7e3f1a1c2c0051fa63e6c13381690e964ca42eb8fcf07a211442d7844301221a0c2fd433f88a202420fdc91f083207ec7e28f9b01863dc419f8fd1067637d413383c31f8e157cbb68f891b5a0e147ca82c113520e1e9498282870b3f4c9d48fc918663b4c6998bb0867f3dc47cd81fb1f8a09a41e884170886129c7e642919f2a4ea47e441fb88320a441f78417146e3f3c0e681fb12b63f34269846714450a467cd8fd30bb63f4419d83ef1bea3b4c1f48fc918663dc20fdc0911fa63f3c3538bf083ef08e498741f195263d4c49641e98a7a14dc8c141cb90ee1d34406865708aa1a4c31041c58cae0242082d4db0a2e5352036ca5d125500162578105000a08b419f8283068e01b414383ef0ade07dc1c381c503f61b2c36181e903e20e1436895330522283c320897303960e0caec8a0b0822126c59644af97aa01b21c1cd19095e23e219fc06d07de01b40fb8c41070e071436a86c3067e201c05885ed0a690cfe1f4806c83ef04140fd806d03ee1b2c36181f1067e0444089897308ce11a4630869f102e105c15e885c820b25cc1c381c50706224408284150df90e0e045833f867e01b20fdc1c500da0e1c39b81fb1122022c19fc3ef1a5d07ee4b995bb00da001411681fb050e0e8c28a8387038a1cdc1c18e33260e0ac419f4737820a07ee4b993ef00da535c2a381c503f607a41c389d52e2e14d237ec06d03ee1b449ca954283c306cc9e441c5800a2f940f08259038a32b22e1c281011107865f2806d07d20fbc64e8caf169e51f465341c580da0944044888280db01b400281c50ade08b49d281e100da15bc58441c583c201b42b78b0903c22fdc0368737169e00145f28259008608a43a787a30ade071465793612d6a25cc22197210946121c4dc41c58116020c04085c30e6e07845a781c503d20c4c91886fc8b8707845fb806d0e6e2d3c0028be504b2010c114874f0f4632d443c8ca683c31cdc0f04291870a27da0f0c38703c20a4429ac2bd1c650a461c383830b8654b4147806d17ee001407d87e90bb60a445a095d316d10a4603685db070e0e0ca96800504be2fdc29a838b007a49846018483218e0b343a38009001a163c14847e9970630744338d728b8701b4002825f0d961b0c36885c3169a2f843cc81e10e960adc3ba953301f61d0417745c3800a0b04036838703c20adc4f883870aea27ca0f0c06d0ade041636a86c30bd901b608281e100da31f439b8b7d070e0e0ca968d6f1a16170c60c954d162e2f6a036c1c500d91cde059873680db0e1c63d8c690fd210648d0806d132a2e6c4ad81b518ed1fa61c3800517ee56045f0848318fe) (ReplayFast.packedGroup 6 0x257469849d989ca13842ed827513ca276424d89dc883700cc12b81390a2214fc271839f0f361f4c1e1973f180a36a46ab8d8d19ea121c949841b078e3712602c2570a7e0e7c3d087ef07ae5c546c28d6b1a9a01a46cd4bad8272095c2a9851100822ce40898b3507ae0fac58e4b3984ae14fc0888b8516f22ad691797148aa704445af811316290f5e6c1970c8223154c088825707ae00f429c839f0f421fbcb8a87a50fdb1d449dd8c148223154c1eb8257175a318c1f4811102722ad2088cbad18c60fa46b587ed1772118c0888d64956b30146b58bb92e2a2ce43fa47ed975a154c1eb8257156a3584b8987d70fda5c546b54ab587d2318a217c4e709c22ae42178ab498c7154c1eb825717f234ac6319714975b154c12b83d709ce0f643e187ef2e2a305427383d9175a1f1a2eec4e709ca17725c5c6cf010d154e63e8c690aa602cc3538d2b04ae138465482bd018628ec5c583f098fb154c12b83d70d2a3422634c55307ae139c60a93bb0e8e4b541ec8c7c8aa7110c12b83d70a72139c3498451088e11542a981111a420fa43dc8d608aa71144349853909ce34941f487b91ac904461eb82570d2614e405984e7022231a463f83e90aa531fe27383e929b6145ca6a87b91a8131a668a806907e10446349853902222ebc5fc86930076324c6348b1519ce4d1461f4c6989c61384ae881ab09ba318e59c93ba987f139c272805704ce0ebc28582f282230fa427381110aa71ee45dc411189ce013c95294db0a2e146caef848b02221ee4602411189ce00ec3dc8d710aa630fc08883c516390446ae8805f26025484976811087af095c27384e318c634d46348443183e36e422a8bd307d24a946ba8dc5012e5c7c1eb4c6998c634d41f48d7518d2151c6e28c1f2e3a31fc3a34c69812e318c69a825709ce138c1eb87c30fb21fbcb898d8d2e4a2f4c6348db898ff4b54b844c639b52095c29f8c7f1aae320c6c680691aea318c2288db880d3121c1ff83b9157202b427f80689907095c22597130fb21e8443c8db898ff00f412b853f18fe363422585f78bee5c4a63fc3c3166a36e412b84e309c221e422887a10fde136c0d581b32ba22f4a63ec3e91ad531de6988c6b878a2c52634c4e309c25c1a631d709262a5592612c26907a12e2e221844b0a2236146cd812b09fa262a59cc7510fe509de59c8b0104ee306a59cc26d04d62cc2288c45108ae2f22156c9cb05c2293a12bc2571b990966b8692c31e3d095e6128259055a34ec12b83c31ab9095e2888b8b04b200d427382571af60f64b6e87c700f65ca212bc259055a34ec1e38dc90abe36bc1ff8d7f076e318c6df848704ae0f442228d928a2314443a392d52e1a31da288c259006a14f465b848f84ce4a9a156c2ad07de2e2a156c25907d235ec6198cb684b3139c59c8c6b171600ec12c80fb2dba35ec15683e91a750ab659c82590676372465b85db0116094407d8c6b171600ec29e92a70e961dd4aa582bf021e045c0418c69055a35746418daf081e123a12ccb3904b2372463e8d3b18d60fc46288d5d0a2231a263ecc6b17160fa40448d7b1b7e31ee128947c84b331ac5c58c7b1a760fa46df8d7b28fa094412c889718c531ee6df8c6b171631ec3a787a326c20cfc1e097211ab931ee63597008aa7154c27384e504b201649539345075d31ae63583ef1a7531ae6358c7787d635ea635c4e709c6164c1ea87c70ea233a40b44c6989ce13941e08dc9270e318c02c8559075e22bc3d84c6780ce08f45644c6596e2575a60cc60506312e0e37685ec911f3ea48a8878920890b8e171888f057e297a0c3c07904121fec3fe872b0e2e061c0ee86d493e327c4ab94a8f8c6218ac860495d8832257252fca93125a10645258a910dc615d45c180eb14be1a2442087ff2b9e105c54740eb81d608dc1a892571b5a0b5c19d9424970724b420c93b5138e162c03e8417094e474475d8d1706a503e63538b830c665c5c15e80f885e714f417940f9882a1a9c5c184170dd603e40e783ef03ce3062630d04122f23c548ba947d22c53066a1986a50ce219d460c8c6081f3105c35386eb08ce50ccaf387910946004c00a801708161f7ca0d86a52cd619c433a82af18c207d407c9479093131866019382988f02c460ec05f0509306615780150c664ada606c40b01612da6a7b8b691f46111c0484c0381864b647194bf79bde37ec7028dd128fa38025fac23b0da12fc69378d550b2602440d9927697cb0234ab84be18a7a2f825acce0516b237aa5f0c53920c92e7e507890f141a19b44fb4b9b92b6081445d4b838a921a9a5becc89010d2da6a7b844908aa45ca5a7c28728de0a325a6cc0d0b5d2d067bf8041210500160028d68965f00149034b2d800a3f9a16dc00505b50876002821c963f0014a5e40a7800a029a58bc0051fc92c2600291b28c4f00143134af7800a33aa519c00514652bb60028e28959300149814ac5800a363a2b6c0050ad914960028524954b0014a164953800a254a4c5c0051315297600293ae946f001469b4a23800a49a2096c005025927c60028bf48b3300142cc459b800a166a4eac0051c4926e60028c4688eb001423a4973800a33e24b7c0051a3d158e00285629293001457b448f800a123a034c00500d1242e002896e91ff00144a448f9800a242a301c0050c0522c600288fe9107)) (q (ReplayFast.packedGroup 6 0x7b425f861e860304e4067860f09c6075435784e108ca11ac2fc92f9060217f41ff849109261b140f684bf14da187e56b8781128117f6067846508d617e418084e709c22a1a180c4e709c617f41ff8a8504c70c0435e82628bfb1244a8184928bf315f427384e508162a0a2bec4e309ca138455c83dd159d136618880ce88fb0f0403fc07f07d2033c03f9433039a043423e8bb91ad606cc30f447d819e01fca19810d08fa2f2468480390362136223ec0cf00fe50cc08697090f861fbc2be8bd308fa2ea22bec10d2e121f1c388854f80721a321fbc4430d0617ea03fc07f1a6204342a783f1186e324c69a857d162a2fe461b8c9304ba040469a8ce70a7a1d1c3a795f50f4e1c3c1fb8c6c8afb314468a85dd0f621d445fc82532c95153e086807f1a6215f43ec8c931a560fc42b080cf0a8a16240678d351afe345413f8b1517f200c42fc8d250e8e153c3d385fb0d0630fa2becc93019e1514386874d0f5a1f0cb848d1b0afa31b41fb8561271e17f469a80cf0a8a17e458a827f0a22161a2fccce717f10fde2d080af1926033c2a28d2b186e177468a86c918a2157c1ff8013003e2c549c783e7020217fc928885307ee05645d7457d8eca324c2be8c3714fa34d22bec0950e1a324c9c38b571629153e067846b08ba2ebc2a98d2084c71aec3f4407fa7aa346c69a8d2b021a153c3a6807f162a2fe4674964a80ff1d641e28d151afe30dc02a855504c62d74649803110221c343828531019e183c0ea86af0bb604042be88530f0201fa2a7c7ef0a9d17de24684ea8aa71124b82454f9a56043469a847d19f914462a285eb10661622276c19d0f091366b8492ef0f0d11f627184e1036e1a6426e410d819e043459e847d28662d7a216c5f9024210b223ecb73019e043459e846b08fa17ec5bf83c116e6136457a8b51170a033c0868b3d08d611f42fd8b7f0bb609645b58b7909ce2d945ca806107fe1114a328419156d13665b980cf021a2cf4235847d0bf60f1c5bf447d8d0611f45a184e309c20dd43d0842116f111f6067839b09b211f42a295b089b3033c2ff84d888fb1a0c5c2839b021a2cf4067847d16fe0c4c6328b430ef60944021816905e61d1c2c787a70a5a15842af8b490bba2d9223ec47d09b32dbc2228b7888fb043459e94d507822d92086cb8508fa2d7c020810d0886033c41b879b0fa65c145b7845d16e511f60868443019e11845b797050fae1f041f48b6b2e1a2e12086c0cf16f22dcc0868b7f0bf61a0c5c2825716be0f5e07c84a684af138c2708453008214ecb43410d821a2d9412b83c116bd095e06794d9078a2bd2088c7ab0f825c32086c10d15ea00cc1e38b5f07d22dac5a18b8516aa5c32086cb7316f2033c27284e129b22d7c2298b810f361f4cb828b6f090e31c42058ac2819f04440868b79022204341eb8b3d170a033c12b84552e060fa45b543d7821a04441eb8b6f170a095ca158b7887af033c088810d170a095c27184e116860f5c57a83e916f22dac349970d16e61f0cae887ef035613721ebc111021a033c23192a516fe2e141f48b6b2e1a5c6c3e3410d87de033e0888257019e04345af8d3517f20f5c3a3935287af4b541f58115ae1a346a086c10d019e095c228844b2e4636e46c28c1526a61d1c96a83c32e1a35340348d6a821b0434067803716720fac08a8db907ae35aa08ac2570a7e0e7c3d087ef09c613842a784d90d2e343a086c11104ae2d7c69a81151a55033e0888257021a2d7c69a8d2b019e0456b8183eb1a35033e0868b151a5604445af80cf04ae11542238d25175e11f4690410d819e095c086811508a2112c28897231656361423ed4652ba209c602e805b1595045608681151b72305402183d70bed04560868257022a01042a782711669106e12883d084e3095c020854f019e09c46e2938718b6011420d8d570bba1e9c426441b819e503a138c04504ae01042a783c1281e355a08ac10d019e045420d847d008609c223ec2570a9e0f045e98b351636355a20dc2571b8a306c021854e822b033c086811504e3095c60f8b9116025c54a3295210fd601845ee87a70bba2ffa08ac2570086153c5e98b352a8e4e1c0308c5b1aae0b2c9a285dc821b095c0888b7908a22ce40218b42819f09c40678553021a04540888b8515ea0cec5bf825728560f045ca411589ce138420b840f01a6285a086c11116f2044c59540cf84e2044412b806f08362d7c69a8d2b175e0434349804b022a11f469080cf1a4911f6a158256819f4c6422f80cf0d4e289a08ac271083604445af8baf021a04542768d3504ae34ac349806f09ca110c223877b0c4e349469081c1019e032c3538949004228ba20dc06f0222095c272841b08fa1c04228844b0a222de46c2804b022a04343bd9319025e070406780cb0d4e34244a480210d2a28ba380c03704ae2ce41eb854f0bef0fac6b5454f8a7e2ad223ec03704ae5c8c59c83d7086f0fac6b2441b97a636a40888b8504ae36e4228804b021a045403784e309ca106c6c6931908be07040678865143e10dc50e441b84ae36e422880370a7e17da138c0fb04ae138c09c8bad0066106c0be87010a7e14441e18b3b180a32c4138847d0016153a380cbad083605f407d82571a6a14e46958455192609c43808bf888372eb420c8257083634d46958cdf1a4a11549498c9313b2) (q (ReplayFast.packedGroup 6 0x2ed464c855329be120a088c07f00160444586834919c904460ed807f019e04445928b19160209dc59581690e9e1e8c1ba93f50886114c5908afb0bfe53b2088c1db04ae09c4607826d0576002c1f5811084e301fc00580cf0842109c5da846b2a8e09c44c8442784ae01fc0ed842117fe21dc3a787a3084e114c6a6442783b62e0412b44218692002a12bc07f0016354c1a48b3083b701fc00580cf022a076ca7283491a29076e08a800b019e579c58a41b7878e36820a1c1ab0285051e2328904821b0fbc68a407f828e01fc08683c11b41051e086811588fa349203fc10d08fa349400583eb021a01fc3d587c1022336a4b868d6480ff15bc08683c30bba01fa086c115019e043422e81110bf61a0c27184e1028e124c6dc955b03b6316c5e985dd08a610843d64147822a0f0c067810d08ba04442fd868303aa14ec0a381b70bba1eac3e0970d163a35ac0ed8257177106de5838c4f03b6095c5cb4147819e1514aad8561163a160c2eb85a8822b033c088854508fa34d408a87c70f7e1d443d485dd186e556c9d08b1504a22fe401a96248223044423e84268223002c25f811303aa11f40a38d1b022212420a3c4bf03aa0f0429d8d712e1a1f1c3df87510f5206dc0458147183512fe25f83c107862cc225fc47d18ed124e23e8d3507862cd2213c4bf1a69043623e810d0016033c69083c10786362c590955b1b1a31142ee87ab0f825c341f58d60822b002c1f581151a6907561f5800a821b002c1f7810c809b01343c880ce821b04340678d25084e2ebc23581d4884f109c086800b023e5c143ea87a90bba30dc24984d91a62044c63544d98bba30dc2488493819e1514aad96e1162a34d466f817d17f214f47a244918bba30dc0058d31078a2c54b7195f6884f043422181d5084e112469541d5821a34940058491085a1f543d485dd186e124c0ea8b148927033c27384e500ae0f141d78d310a9a15149f785828923033c1888cc088fb0fbc005442f8016033c213831107de3302213c00b07de2eba086c10d088a366c0868445089a109c21687dd0faa1d443d481b6884f2f240678311199d0c061888cd483b7002c19d8b1e821b04343cd87a50f4e1f4c3a883c30bba0f04b8281da821b138c272810d084e10940018507073d04363ee87d50ea21ea41e185dd021a0f040edc07f036f0f042ee800b019e06dc0ed955b06762e5c131c46b163d076e0058bcd18aa07560899520836f17741e18b07036e0f0459841b7819e15149d08b35160209440219624821b1f543d485dd07861f743a880cf078204345988b070a8a4e8459a82510a76559c580410d80820f043ea87a90fba1d440868c1b0116150c0a3c2512acd04362ee9387106e316a03fcb2518924e1c6d0400b83b6002c5e281d5001606dc0ed810d09ce102c03f84ed028e098c2178982828f076c0ea807f09da102c005810d09ce1394217898480ff07540a3800b06020434a0c807f085f06cc6cd407f836e01fc08693610f421fbc27184e109b6370c63c41479b52002e0db810d00fe138c270842f0016051c0d984db0fd61fbc3e987a10aa64d841808d5700d236320a3c1d509fa0c040ed807f019e2ed41ff88fd09222bec1e38bcd0a8a157c53085830b12126c24685e9162d002e086807f03b6033c23e800b179a2f4c9b084d90f35002e086807f007a139c27184e509c206cc26d87eb0fe61fbc3d387250f42559428183af0016051a217c1b700fe043421784911a9a0f046da857d0f4e1e6c9b08db88923075427e8301019e0ffc030887f18e246242b188b109362acc3398636885f2cac60a81db179201fc2a18491085e33bc1359566892306dc08693eb00fd10be067807f193636d42a296e11952120c62741b780fe06dc229844d1b3636142178d4d092601fc0db84531b3611346c2842f1a9a0434248857d0fda1ec22bec0cf07861774595955b189d06de0ed807f019e2f245e28445177e10bc5da847d179a06dc3f584d98f4e0f0c2ee8afb2ab62e5a217c069060106de06781db00fe2f24221839b09c613842fd8683036e13721abc48718e210141ab41df889a5c120eac1d5085e138c270807f03b60e6c26c8997036f06dc3c641d580fe10bc27184e109ce2aec20788ef03aa077c35b86af081a2b5434d83d103b62e4427184e109b210bc4cb810d036206cc684442f8bf2175c26c81db00fe043427384e309ca138420689890afa10bc2fe936128521e6c28687d3084a2efc0d98d848bfb139c27084d90bf210344c481b703b601fc1cd878c885f01fc1cd85f909ce103427084d9131206dc0ed842e8bf317e427384e1081e2a1a217c78d085d17e603f839b083a0f741f841b783b604340d881b7179115f60ed810d17a606cc6dc44d983b6073225fc3c11b89124e23e8db48923076c03f8bd308a636e20edc1db060301fc1cd83f0857722bc3e341db8922102c24882bb2846076a15dc4e709c6506415d8a1483b70c042738a8109b2033cb9a84910fbe04e430786b309ce076c0ea86af12ea2a3453986288923124427084e7092629ac27384e1127604e427084e7157e033c30781d50d5e1e02249c57d09b2033c1898226892315f406784e309c20ffc24883dd18ae25ac5364491819e12441ee8c5689230ffc2be813909220c042534491819e183c27181d50d5e138424884930d8a) (ReplayFast.packedGroup 6 0x1a9c3198ec5014a3f0c69c40a58ef6506c12c825b06a254ac099974306a2506c9fb8ec5289653cc35386310ef65de44a286710b46029406b89b284b712e4353974304da096412881110356541413b8289061e0c4c63a825b147238cca79825f0682281212fc25f22a50d06b3b932285833eac229917e84b71a9c14483132e8612e4136822d04fa09ec160891104b633dcb3b8453251d0c0685784531f01096e12c97430d4e541413b81ab0d0604441288ec504da0a24187831318ea09f413d82c1097208b4488825b2622163cb3485b1103a1d4411296770e91096eb3492d9180651bc26694f908a6410c1df825a85830a2413d827d0d4e0c4c63a830f2e86541413b826d04b20944088877b03560b04180825f014653cc11c923484bf300c87984cd223a40e412f914e860331d4ba1811122a649047ef8a05180611249b592332d4638b2160c6a706265de418784b92e86044400b8025003e27e416084a724750b06353831318ea18c4315974302221dec160852d0e6e15ac6018e48858359a425c86830b1e16c440e8751044a3844841907f078a569c83c4289ae8612e413682592a0a1dec14481c30382052c06381510da62524141428984a256a213bc26d0d4e094425c962706220c3cad4426d84b21a9c318971684b3506c3539743022212e40e692ad25520c4c188962706825414a1983f126d6300cb3b913083c3078477c903883c3010c01f8f9c83bf3f0ca9341db894e033a0d7d2f3035e4b620eac05d28c9071eac793c32b5906de60592de835f4f0407793da8267031c0a8411181a2044208ad4851b3e5aca088c20f0ef64c92086c4b9094d033e97b8cd910ad01fe45d890f027a080c03f834706a2282c26984f50ff61cac0c280cf141e26b413a94b31421033e48784190d4e04f41a3860f0626283c5068a0b10fa134c2ed900a80ff243c1a38a0b12b24e5a026ce8f1d72114c6ff4021804201342c9807f019e42048a785d70e8a5d9c74840cf8042013403f855f0bae033c20686f514c25a3c23d848700ea2154086907d095604445f188130b5e1a648334111a6f60c4c851410d8b2614f43a285ad1d1a204c40e84ab035d033e2c980cf1026207496a8751207214f42af810d229612ac6a896fd07e6000437a968f10aa4a9a086c8c515ca42ec5748e46819f175ca2d903880ff157c2f485eb0ef6175c2a38b0507de321c9ca8251081a4dd4530968f2dd2004c00e847b090e12343c892b709d613bc6148443281a01fc0868111019e025c2c981150e121c4496992d5103a0f6c09985f52abe54bc16090e48267212c88a4115822a2d5c87a4115806253ec5ab81b31f45044620c85d702223d5c77e8f131e0a1a4c16088cf00f2248a088c4ab17c6204c7118f1d1e063c1c1608ae6821b04346ec8dd7096231bc6f1410d819e3adc6fe8e390a721a4c01c81e0819f164c255850517c64c7a03fc4870b260e3c03f8e1b205e427c82190211efa3bcc08f81c680ff32ac1cc8de680d31514458852c809b00842af85d7081a1bd4b47804d07de489474590d920f614f4574874b26522e748f2404d8bd217ac2068a61091a13ac9ba801d00265ba42af80210ef60fc42a38b050f224adc9ca84ef08860944026940d056d01363bd855f14c212342758ff7090e4dd400e96e92d1e1bd4a4a84190bae0134034807f0d26232403c891a80ff3d348b290e30ec24442034d1131ea232ac84d406593fe28ec4648a411236257c974404da54237847568e151d4637ec753869317e2264a010c55f074a17a42f5856f08321dec1f486c918a20ffc6bf801d00ca2984b748021091a13ac2cc885517822eac2c094bb07d60ac415b88b3135e50144d4400b819e01342a2807f0abe002c0348114801704346d4807f009a04342af80cf0a8a002c2c185d704b210da086c04d00fe033c2a2855f00d3160c034804d0ef601fc2af80cf0a8a002c27384e309c20fac20a840d17f62aea03fc07f17fe01fc6a6807f001601341f78d150086351c6ab80cf021a35142ff81d508ba5cc46a086831885043603f800b07de345406793f50f361f4c0ef842d176a0c44662404d80fe002c026810d00fe01340ed8d52809b044402681b704da0134099811100de033c27383ad077a36d46798d8b04ee05242228bcd08d60c046b883ff1afe0a244e94301822233cc0a48bcd019e169c18043bd83b601321d6c04d02220f1c60d42bb88ba356a136c04d02220f1c0348da0809b04cc088806f019e139408a804d1a622fe466f8d2b04de09b4690845d090e356c462843d051230dca318cc106422702136c115009a34c40888bf904de14dc0998cdf04ae04540268d3102222fe464d87470fa610b4217425782fa047c22494ee826704440678257022a01346988bf9062634ac5d780691a42154cb8d87dc80d3033c2ff845d090e356c0348439003e04cc9e78f8f07790136026800a84af04440db80cf0626076c6da8bcd04ae0aec6c542579836077c3ec87a127e9076e1e38111819e138c27081db04ae04441368b0106262cac57d845306ea1e843f784db036a2c42136c42104d90aee22e8271890e128a136c26d0016011403f80cf1a8e2ffc6a2811319d2010c22e808d2dc6021c25384a31876014c02d84ff09fa326429282c7057e0eb2136c07f0016033c2108bff02265b8c1898c3b1a9a)))) (q (q (ReplayFast.packedGroup 6 0x119c221842b0a7e2c1416d82510bae0fbc273850325463d42215c3ef085507e60fc9566896300fc258442b88562c1416d8251099e2d647028ecb1bd600e41f48eab0f0e1c3c3a784231c3d133e2eb82db0856133c58282510a0a388c2b1881d2e5237ba282ce2128fa14122b1c5d705b610ac26781b308aa3d7c711455389421c243c3450587d23ab2267cb0504a237446f685391c4620743a895671ba510ae58282db04a2175caf38d4b0a0a00bc2a985631ba2378c6e98449023e14f49538f85000e2e843a3850d099e10aa2b1c56b0366158c70b947d07d23a8a2b5c3e917ed158e224811f16ce2ecc3ed455396b23ad47028deb1c3e11245e788a289eb13d4456453f87de10643bd93ef08ce369429f8b050b0215fc1f4841517f613d40e688ac8a7f16042bf877b096f116c95b80170bd617a4244c98b146e242c5cc8489096d14162c0845b0afe1deca8f86e91f05140e77a8ee11ed24a842588f5489eb258c47884c911e513be22384490121139e08081b31dda58048b944e59dee4122271d03f02023bba270c4230e964ca425884e10202388c8b844e188461d344068f5509b31a4c428850d176d12c6211874f0e461d1c3e98d552e7e133c97e44819de60404821447d826a0c62202c499080a1bf216dc28104fe0b6c20c93070bd217ac15082810b0215fc3bd82bd185e216c02e8e7911fe14b418e8b1f0936055474e848085b71054037847c85ab163c575404d85aa5a3c2f59585014209fc2bf82510ef6175c1f595f32b8a0b6c067804d092701a42c7874485ab0b54b4785eb2b0a02842c096e104fe15fc128877b0bae124c2c7852d00d2306216ad68f0bd656142c096e104fe15fc3bd83f1096201a42cc82d5097f193c73c42d587e2168415b858f04a2175ca8282d489630fc42f5958501421604b70857f0ef60c64302852d0b32105469e4473a1220f8684283c31c3d0b563818d77195656fa0b5cfc30bf502860338419014205ac0bb93ee82d7019c9f780a100ce2c142c096e104fe1dec2b7846b1b4a39e4235845f0832126c1f8816b081a35fc77d86f900c905ae22f840d1df65412050c41500ce1604b7084190ef6129c23582bd01b6084c050831681470f845fd40a1829e012ca8a82b51b120b540318c66813f05dc32a406780ce027c13f82510886028c0b58473096235fc05044b1883222ea239c2510bae5dc416d416b8146160413f96e1013e15fc12884190ef650ccb9284151b4a0fa45fd814d081a5a3c0b5815508e505ae460816b117a492c97c83a7117d11ce4d59338829b37947528e191d7a51f475c40a3813e0af2050d5c507a211ca04fc5812dc209fc0a680a1013e019c20a844308323434a2282510bae084c1f580a305b757ccae282cd07a2164c91140a380c608e4a1982b518ce0c5a04fc77b013e3624033409f8b025b8413f809f01460b6c03380a1288a16043bd827f0afe0944258852d0b1e0fbc2eb95f3059a5712258c5812dc218b4b2440a18b025b8413f80a103ca079c25884bf01460b6c96b945c897f012c3bd802d0256103417644b18142078c0a6804b0b025b842bf84190ef6007411e806b1a1a1aac5dd83eb17322cfc62b92dd062d02860a6804b0b025b8413f857f08321dec25881ed03de049c0508ca1165a50ec0168b8f09863a7451144b180961dec4a484b1013e028c47c817505b512c64a4816f025200b40ff82270256220c07b82ec829b070c0e089490ef6031c0a68067a54a09fc2bf82510ef6175c25f95850bd61034b4795f32b8a14f42588aa500ce1c1c24988d3254e163c3a7874b00d21e8c994915b258a4d84711923680cf12c413f92a5097e56142f58aa5081a5a3cae295f3082a16042bf825108321dec1f58bfb00ce136c27080c709b113863bd81512899136e2bf85810ef60fac5fd841504a2036c26ccfc30bf613148ad935680cf10642eb801d00ce018c06e80db1f0a0b343418593098a49b2258c40d2d1e09fc95284bf2b0a15fc20c877b0962136400e801f00ce018ca8880dc89b3012ca2e824f2aae53c401644b1a54a12c225fd7712c8112c613f85810afe09443bd85d70bd617a4206968f2be6571429e8707254e1d2c99485ad0b1e181c296449391a657cc65595c489230a8403a83470c1e15bc20a8a0f141621f448742a180de1cfcaad82a1082a11f6252874328cd0a869f7846b2d5a11f4a8a82b5057a15fc20c877b0bd617a420a80690542216c240c01f0426129436785cb035111f639f94e50a8a49fa232c645094510f652e86ed094d10e629f9678886f0b9c3728077069e43fca40442fa68e273a216c0c327050cc619883390505109e74897751d190efe27f8212877b41748e791d31e5251f48df43ad9c8e0f447054377806a0bca1a2d2b52969009e15f8027237109de052808b0d4e5d0c25c83bd014a022cba186a709720eb463a977928363b14052808b077e1a9c318974302221dec1878353068a0ddc35282771f06071c2b096b12ae10dde35380a501165d0c08895b511660dda210d5fb20710f6e821916d22fe43e489f848122450efe052808b0d4e5d0c25c81cd077b0c4c1d6d6770ed10d0608a81f12266446c89687c5225d0a2606389b284ef50547bb400b80162022136c00b1859097e005954e835b002c0d6425b80161cf212cc00b0dfd035e005880a814b) (q (ReplayFast.packedGroup 6 0x164c2ca8d0722c643dc05780a105061984b92804f217d028602384c3220601840c9409d87160e3490d404d80060132010c2bd039a3d8a001c12b04fa008400180ff057a1242010c0a100060084128809d02860f4422182c12b0a12da0a1c09d0006008412885d707a20fdc7c2409d8142000c01082db0afe1dec2eb9483013a17ac2f484b700d2110c16a409d81fe000c09590472b0a12dc22e90a101420c3c82882db1c3e09f4812805500420c0485794830afe1dec2f583eb00d2426425586fb0526027418f90310b36167c2fb8472825703fc16d8075028604ac206968f08e504ae0a180a10256561400180ff082a0514221937b093a10aa0a2c0a10256008416d81432906561400185810afe1dec2eb8aeb0b1e14b403486e90c5a10f20a1c12b2b0a000c010857f04a2150c0b4874b2652050c0a280a105b603fc03a8021029207847fe88c51b450786b7f8020829305143c48020828b028401082db01fe01d40a2900b1d8647640a49285118a28c20a2c251004205a43a593290a8604acac280030afe050e0a18edd0879050e3bd85d7028904ae16d80ff0142000c01085810afe175c0f081430255051634186e900d2163c2d541438142000c01082510bae0f4422182c10bf61a0c7c2412ba086382c8238f6d206a14ec229817d073e3024a0f87a5207a409c392938f028a180498440a1800603fc16d80a1062601d2001c12b0bae0b6c07f8021028610a424495851b56000c85b8e1f2122114401b839f0f361f4c01084510afe103420883b7213211ec24390a10be212ac21240038bae0b6c07f8021028610a4244812b082a56146d58003006e0f843cf93291e3e388c84d841121250f861cf84390886428cad39092800710542eb82db01fe00840a18429091256146d585810afe000a095c4150bae0b6c07f8021028610a424495851b5616042bf83e10786000e710950b1c46204c40d87d30f460e7c97f80031bde04ac2528e1708f654621f0c2db01fe050c1f044899c16411c82480371c464cac21c442980420b6c0a18e1b08520f0c8464429804203fc16d81431c3600dc8219585215e15fc2eb840d08220edc84b848721463022208c5810afe1dec2f5840d076e267c2fb42ef867e0f420a1c02104a2561c1e8412b8ef6117c0958489094d008601080ff08223f7c20a908504a2129c252844308f6050c22e9233023e0bbc28384290fba1d44a6542ef81fe008420a84a70286117491984a508f6110c2088fdf210a0b6c74a80352482094495382570e8e46bc3e9830f29ce46420a1c0ff0042454c20a84a7088610447ef908505b63a5401a924104a21dec6d28dab08ee4a9c20187470e9e4ae439185eb05de050c47d441181fe008484282db1d2a00d420a924104a2028403a84a70626117c6d5924924664a9c3a6880d2e5647ba010c0ff05b609442eb8415099e36ac01080a1094e110c22f841109c23a5c86f8ae90e964ca426f44e18bae20c48f586931f0910462eb9081210e146483e402181fe133c3bd8411082a56142c0857f004217ac270852d0b3e34f427544e192e6129a26fc5af0902490c3a991ea8043137c07f84cf1b561dec6d28411082a0b6c2c082510bae00841f58cfb1026207495c875109c242047088f73210e40ac83c907b0d26415c9d5901b09525b8482a817d12365d0c47d44df8ef6133c20884152b0a03fc2c0857f07e217ac25389730a5a34f42cc44cf8822561407f82db0b0215fc128877b0bae3f0c98b843d088611ac26f853d09c21d2c99485ad0b1e133a270d2a72ace00d46fb44dfa10238447b9906720fa00cc34c81b5023e16bca91881a899f18b4296441181fe40e416d8e47006a14f48a7857f04a21dec2eb8399254e17ac2f4858f0e9601a420842ef81fe0b6c74a817d235e09f486e9249210a561409c85810afe1dec4b9852d05de34f427585990b3e48a479f910a85df03fc16d8e950afe094424d82ef243e415c1c9910b063e166a244c6ed091112de7e1843c89271d3428687bc89031a4c34c91f088234ca4711915487eb00d4b1b42df80860b7a1d4d14b07a240fa028c0d500a10bbe20895c681ff03fc582839b05b616042bf82510ef6175c1fa85eb0bd20fbc1f4802107524a841778e1b1bce201475342ef85de3e9c76f8fef18663df2177c57f04a2175c1778493071e164c25b83990a121204779909f211a2e8c04b811f00ae1bda249c77b0bae49dc84b849322c90bbe29c84b71e9a425c8b281012ad21d2c3ba82ee896f164c968839910361204acc8ef2885716043bd8b170dd2547a1fac0ff160a10ac80583f508b64fba215c0ff27de119c94e43f581fe094420a84a7094a110c23d92850be2047c21487dd0ea2108c85740ff87de133c07f8455085600cc3bd853f0b0215fc12885d70bd617a41d484e109c610544b380ff023e133c2f8853f085600cc22a84290fba1c9403c81448753116c26f848881ff16042bf877b096e0fbc9f784430ef6133c3078da5085614fc582839b0b0215fc1f48415081a2fec07f8fa31f563b3c7d085f100421a4c29c85930956003c7cf83a9157903fe2bf85810ef62fec3078da5160a0e6c2eb810101fe3b8476d8ed900421a4c71184ab1dae204c56e8abd15b22f8c1fa87ca899f2c14267809108ce05aa267d3ef085614fc23383e9099e0fbc27244cf88b6) (ReplayFast.packedGroup 6 0x5b9c694930b01de12ba09dc0b52b1e01dcad680c30026007400f84af28c102eeac78077016a04ec9cd80c30ef656d4ad694752dee090c0348195082a022c9d0852f04ee1a0c2eb82bf27221d9c206873726ea071c0d780ef094e22cca718443017636f42d7881b103a1e8c3a8839f263638420cac08b016a04ec061958f00ee56b4a3a939b0d06175c20693752b8a57cc4d685af04ce20745bd8e8e827702d4b7b8d2903de563cad68077249e5be205ac0772b1e56d406185ec80ef243c5078077142218644d6834f016a282c2bd887c816b1054ac740778116430c0ca895b1422243c4d688bb00ee283c36e886f10e6563c2eb857b25d227dc20a8a0b2b5e4fc49a695250b7e135431d813b016a28043be82fb1cbd06564d688b30356430c502958f141e15ec50886dd1176243c16d8d91140e065450584fb27e24d3443e87fb02ba185c3da87e52bfd065637681d0832700041f780d7857a1da206ac2bd2a2a03544d9409383be0d1c0c995ef183a1064049885b0579024e13b84190326077ca828289055a495c16a8a0f1176243c5088a010cd61b7443789ed01c20e0416d81ab0c8e282cae787fb0ffe1cac3f182f5140e18fc0b186430a52261c88680d71406065420f83a5058a28241f284a5055601e4b0b8cd1222e113c04942f58326077ca82925705aa283c48786471416573c3fb87c905ea51741d2840d0d390bd60c981df05120b5432384a7068e055418e42d5868e106445d819303be541413b82ad24ae283c4f6838101c2243c5088a0105aa1b74335876d081a280c2e08ced01ae08b431f89b485b7082448742d5883222ec38c86d4855b5414144834701090a26a82819303be10641a3828906220a340a994648513064c0ef8347050a0a343bd8315067207340228288852f54841424293850a5484146426d881a4bd20efc00103275d0c8614153847a0f22065c20f28421dec06581cd02a6381a0b5d51b14a5059e0b1820900f227f20a6c2ad11bd05262c9838f254e0bccafc8746807b00f429d874f0e961c3c3d193290d1620dc26b8b0a82870994a65412b80020a1a085c40f2d1e4e92073cdc7058d02e606880e6814b122c24f40a1ab8a00fc7f1406780022dc2031c0632825019637280b8809b4c8c8a6400380b61022000c0a50142000c000804d0ade106403382810cc20d44189841503be019473f8ebf020222ea033c0a50142000c000804d00ce16042bf856f08321dec141806f260e1e5c023840d07e217ac2f48415178213ac2e68639141e282ca3391450e8626c4183860f269e110450240a580020af2050c001057a013400192a5082a1dec2368da50886118c000856f0bae09440aa895b141e282c50884d5261a4a3c7ac90a51b2e4a4493e87fb0fee32acb2586850c2220ec3f385930b221d1c13688010fa618fc2124001809a02847e18419082a029406d82130192013402580b30006019c09c85810ef6175c128812b00de1e5c0ea873f28ca042c369844303160fbcad181e1081a0fac000952b266e0cf46ac858f06220d8416691c921561e0c5de8a77052e585a000c65314c600042d786e105ed000640d881d0f461d440b3907f214a425441b84c909aa00045a6412b814a000c12881490006013403382830bae094495283130286013402580db120a4a9400184db2139029602684190b0215fc001877b0bae094407f812b082a052495283eb028a195405281c117321cb40b59237251e429475c839d052505262eb844307de050e1f5814481ff4c1c0ea946500b60372026c14d088603fcac285810afe000c3bd85d704a217ac20682d508ea0134296858f028601d437a814907d6064a0a4c3f102924e3c816908b203e1a44778414987a205220a1c2810b0215fc3bd80ff2b0a17ac001814d05aa11d4296858f0886175c12882db07d64a840f0814315d641fa16dc2d50006053414080ff0886175c128814485ab0fbc00181f9857a4b8a0a6c0ff2b0a16042bf80030ef609442f58cbd0299078685483d1247505362f5877b0bae17ec0f081f9029a36ac1c486030a5a163c66585ad103a1d4416a81691ef6115c85542d59e7a592c83f414d8bae078464383e92542537416a814c83f3175c0f0841903f2321c1f492a1029a0b5477890a9214a42ac08088ea85ab0a4c7ae900524e20404aea42938732164c9398beb24d907e62f58dab0bae050c83f90a9214a42ac8ac835c83c35c5c1f580cf03c248ec7ec907f246e48f401f8bea81ff000c7d291790bae0944820803f01fe175c001917904a20a4c0fc90411e2a592c3a593290b5e1a0c3a78fa50bf6110c878917483f345e4820853d1f4a175c1f681f922c50a4e0018fa522f2453482085430006175c128956707a21d2c221966126522e942fd4193832607861e8909521525a847bd4193a0fe0526166923a828b4d0c1e8922324762cdc74741438ef6175c1e88f3d247648dc01d8cab17d6163c034923c81430284095c00300ce0a0c12885d722f241047278661006a50cc07fd17b17d645d2050c0a10006019c2c0857f04a210643bd8281008e2d1c8bc90bd2262455c07f850d0b1e164c2ca852d22c643dc983812b003e4b1ca9683550606448419083930eaa0bd2095c0470252064c890852122d503fe2eb9179059a4102050c00300ce1604128877b0bae45e482082cd0b1e))) (q (ReplayFast.packedGroup 6 0x1d1c96a95a323a60a140a491b518a2564c8df83f30b26558c1ea84cb239d05261c38285219241741be91a9005203b4736913106fe05a43a593292b46110c02191d30a7a08542ac8389237e558c0a486830bf647521c4c3eb05790e1e076808b1cd90dfe12882730b2e019c9c9437d81da39b40b98251112e165a174c173265d091e86480ed1cda0afca2a8be92b2646d2076d05d06fa46a48e980ed00de091c0b4874b26521d1c96a95a307d60ba41e191bf239e0a0c8da85932ac65a3c26583f307a90df61f780ed80de03b4174837384a205ca076d1d3226246a482e8f2901da47440378c33078646fc17491b513421b221aecd7f237d03b68e9853122620f1c1ae91a9237e0fbc0768f2886bb0f1c99842e985d2474c1f491bf1cda0d74794913118664172174ce6d00520ba21aece6d00520fbc174d1a9078e575c8e842df8a7a46ba101c3770ac20d7400f8a9f00b2080c832905d2b7e4154a2294eb08f6359c82d42038ac2007c54f96e704a20df416f80590d02080c1e891b08407007cb7382512ace1d3440687470fa62a7c18f8561049e0afc08d822d0ade309c1b982e902362e841018e651cb204d473585f11aaa502431186dd25d50dce5f683732a2e2d4a174c11b184e559c3a5877500f20ba216fc059003e046c2b790352272390c21185410e8e1d34a7787d3111a0d7489495b307860b7ca75912e86fb0ddc221801729ea016423e91a686ef15142b081de86c315841aec54703bd0d3e361841c865f010ca41431f808200fcadb43198a3a14540ef430784161b9427d87fb0fc64434395863f27ca0f14aec4301a6b220ca17bc917114a2434786891485ab0fbc15e8001160a0fbc16a42f59066077a177ce3327050b6e15e82d580ee4e0a162c08b0b863c647738f1b00de094478a94e51e3a3c5c1628f090be60b5415c8ece85ab54a421142c59e361a4c773830d1d9e108c3a6880d08aa0b142ba8620858b3b9c211874d101a00fc26c8f1a855b17644e8428996ee0c6a13cc4ef251611547fe426f803e4de2129c251049638ba107c03f189907f61078c1683bf1624000858281130fbc15e81df07de07f42eb8001011201dc4598e571caa382c7228dd926424eea0fec1fd0b15090e02480b1233603d43bb41fd87de0af40008d4f0d4e0fa42a385830ac2358cadc81df0ef60fbc0fe8a211c662fd416e8b0301e6090c9718d892549090e58294e108de20ca0fed383160a2e320efc54708320cec2c585830ac20e1a0e8c59306ed06de3538077065d0656a2282828327011415e413ba09230c48aa41238bd6000404580010276048c2a294332bad05ce1f783e90779048e09183168277048c18c800116e204ec2a280012bad04ee00080890325048e00085c90246019c3b4813b003e5b9c0b9413b8c0a2864185412380022dc400085c90ef65bdc09182dd00ea07d42a3929a824700043b485c92742151417e9401057a012cb38410986fe0df452c4053921e2864609403381c204249e29410801b14f45ed4007800e00cc1f494d908860fbc5fe8059001a00fc091853d01160944ab387470e964b5499480531e563c947858f271aa22b7c1f980b11e59014e02c800700662ff41f794d908860fa4006803f00a6048e79791c32396476408f819480a7016401c853d00924d2c98d874f0e962f3c99481230366047c8e083fb15be014c8cd91d6801b04ec82d40078c1e0fa41f7803300b2001c79791c3007247640d987870e1e1d3c3fa9062800f00cc29c83ef00b2001c7859133225a00e40d981b6800f14e40068f2b238200e42c9905f2636001c3a385db25aa475c1ec83f3016100360e88f25001a1c3c3a787f520b100360d9803908aa02f40068bb320b10746349853925be206c40e870f0ea21fd42a78ee8836f1a4c0db41958366154a09dc059023e417c774858516c24162019c0331cea478402c91db17c2419489c813b04a209a404491de8067419402c803323b606548ef83ef0a8e3cc40d983e9238a1e1c388881d23c22f84a3e92d104a207f48114195a3b6016429b826f02770fa48e283ef0ec63cc2076c031202501660ca80591f7e04ec7d983c7078237cc7dd8fb501da0fc209dcf6f1f3201647df8269032a3b447de8fc128fa074202ccfc100b237cc7cc8f6f032a3b44619813b03a30fa47db40599f32065402c81c7857a01da02cc1c71f6a3e640ca8ed11f7a3f047b7853d04a209fcab4947d1f0e1d1c7db80590ab24ae41198cbf057e2e1c7c941c79f823e647b781951da23ef43798c5104a251f47db40ed9ede03b46bf8aff07a103b66bf80ec832b0fbc7de8fc11f323dbc7d98043038e3efc0ca8269263a08a20e3cfb300860fac7db8593027637cc9c38f8704a60f4417783f705e506562ed8194835f157c05d41959e3e0fac7db40ed81da01841ff8be71f7a0ee4acb84451f7104ee7d9826707a20f0c7da855f117202ee390800127a102d6000851080ef01dc39d89ad018601dc20c8de9121e02eca3a975f1a5a0b4c045877b218602d45058a0f041615dc6db8a0713e2256c88487fb0eba1ed407d858b027601fca0e413b921e01dcbaf822d00fa57fc6188278817701dc05a8a0b2ebe08b4aaa8a0e816b105c03bc0c30ef656b4ac780772b6a02d4b7b80bb00d301a428885610cea5be205dc0b50176563c03b95ad0276) (q (ReplayFast.packedGroup 6 0x46423184750b1609446b196a52bda0c4c231938306625cc440b83ef05ba110c2668c75040e52ac0da895a86630c4c18c83db17624e0a08cc3db2d4a162c18c873f0ade0d1c06183310c1e0d444878a0f10fa0d9c6d68a7514162ec427f811886cf283c1ae96048663030c1ed858b06321cfc2b7895d06e613fc27e8005141e0d741b382f106c654cc19889f725c2243a1b3c0c307b60c644ae8e3306e613fc00296a505ba07bc2d980a728aa1dec1b5973506ce11bc23392bf013d119e04483f088c71a9c23183db1ac65a9418c854508ce0aac187866688cf030c1b994170da1118e1ed8d632d4a0c64353854506264e0c5d8931128aa159ca0b841c87b75a941ed846308da23dc16c4463ad4a118c2c543dbad4a162c1ed8463a52628821edd6a507b60b64af6847487b7162c128873f068e118c9c183ef08ea183c44d8817061e119c1ed84cd0d3251fa23ac5d9142111b61a3856f141a283c865865d0dc620fc41285e50b7a27b2233c9f514824da451f44638626257435385d9123627d44648a410f9a28fa1b3d5e506cd01fe059807e88c319f46004457888e12c2227c013103d07de00981f6832f07b40cb442583ca1092082c45b020905262338148888300d424743f580860fd2219c049233500ae0158432886b14ac21a443d90ba01da216caed257510ae4c88ac4844308849c24429804a357a0ccc4571335065e0cc8196884b07d4584424d8b92093220fc52510cd10469c08b6306de0c9c36e927888030bec19e43fb87f640247ee84451ff50fee3e7845325050fde22e898a87cb4f1c78543e1a47a30c485541d7a7ee5a0c326864915c106ee3fd87f90e561cd40c181d703750f5e18e839f152d0f561048934879340e470583c720890ece000828c803300641cfc04b0579055e2a5860c8033055c1cf834700ee006400a801302720d440a8895b076615bc0008a0f121e27dc1ae80bf25ce182a1d9c077008e0a1c1168077073e0d441d98a0f13ee006400a8013027205444878b9b06b10ece1cf929300ed0e7e03b804700260a34141856107660e7c1e48231049e282c03b8001147a283c48795cd0ff61f8c03b840f1baa280c8878a06879301dc0238283051a0004719823707660ef6a8280288767129c1cfc41700ee011c1468001050638cc11b89f7045a15bc507835d1092243a1cec8c9123628fcac68a408727411c618915287170f7c2044389a9fa55021bfc12f15ee06840ff4373941e282c03b8351121e0a2c4fb4231921e030c1b98dad045a10645068231141d0dce06180770ee627da1aec6e314190bbe44982bd06ba0bbc502435d857a283c1a8834704220d749b780811ffd0d7644980c304ee28145088e330c321b7464a82dd045a243ca6489f686b7000432342ef857a243c1a88277057a284450589f706b6283a065c827098e23ec27a866d2a4a25c2058c16f005a03c41d98819081101fe09c81b326e5008603f80cb08da0fbc0e681fb06ba02c416d82bd270609444ad80211ec2488429e95670e964ca40fd8adf07d23ccc0d991fe84c311b4a7281f881970fbc065807f08d20d74058808b04a241bc905920d241e44f479a92090bb62fba0f9c3ef0335032e06583ef03f1032e0f9835d0162012464080cb2a821e5c620805d04c21074a61954284c310541f78295057a006c17740cb882e01fc0f9808b0102032c353845b00921dec1f496971fe621720f9c07f04c253940f9426180fe0dfc23686a706ba02c4659846300921dec1b9801d00c2017c1c48bbb04c2275c4f589df074e47ec8fc869323e90dce1ae80b100fe0dfc236946502260dcc905438986ba311a1c3ca2d1232231c0b38a1a86ff0d74058838706fe57da1c3c08b00fe110c1ae80b1063a118412881fb241a41bc902894f2c7658021bfc91f06fb0fbc9714373a412483479a906f241e32cc260802886bb0d7402483e9081e000c043435d8802103c1f7829500fe11a4904808d241a3cd48fe8c7b20dd0a5615e842c83370af49c14159838e4502093ca21112901fe0ac80fb024e53643bd81131452105cb4b895b27060c7403f8a0482b3049c02494d900de021c04683ef057a4e0c061932719121b04a3341278092066c092c75f02b2049c09289d48337066c06d80d101fd066e045877b14520124a6b808703360d7479c419b83aa0124043805b29b2535c037819b03fe084425382951a2e5d0ca334295a56e32ccb23920b2412483c79a84c120dd066e02492a906e6021c02f9307188204e403782b903360944ba1955d21a244148f98f35227a02542ca829486e71dec95994be86bb012495b852f0166017c83a90d70042264456681ab83562f6a174c2bf17d109ce150858a800701840014247808620da0bcc00102e715149f6414981760f5c7c7410b8abe077a076c1d702f23652014c0ed1cda00a41b9808a805300a40768e6d021641748d481490b0e47448e9913104e658f41e08169236a1d2c6bf93291e3e46fa0a4d1a901da39b4085938723a20f04bb891b4821703b47368c3520ba432408591310b2e01dc1428173000246a424187472572091c719410b81da39b48988149067609cc08582e8829341741be91a923a644c40768e6d00520dfc0b4874b26520e1c0a4827f23a20ba456f835c82930e1c82e837d235200a40768e6d22620dfc0b4874b2652) (ReplayFast.packedGroup 6 0x119cb6295512cd6315c23d8f67002e046c01283151a961cfc25382bd056a13c42319539057e0a841e98233065e0c7e18f8f7287a740847b590252032418480d42338542085c119875b0eae4ca4237847307a638446f78e0f20c2386a1e9c7f10f5e390480e8011075e0f0c84090671ee641ec0da83d309b911be84490912ac641e2119cbe90466015470942a187ea088c3a3874b25724ca423782a117d23a6474f95631d110a861fa82a11c6111be111874725722e2487082a185e6164c8718c431f162bc486c41278bfe11742a2931704e6000444d842501760c642a885610542119caa8966b18ae3d9c01281cd055e049a233c807083a0f74a4893de854309cc000842508ba151498b82a12cd6201c20142a184ee221a139c14904e61dec2a281af0632162caeb93a106260a8498b841500d20b6ca8a80d913321292231c7df0867102c1f3442588321514212833b27d9109648f8068821b11ac0868f8e88231b8c2f2417982f20fbc1f48e731cde376c734802905aa10442c5417982f21514aeb441184a251f470642df8a860b7a069c0d308390ee627f812c84cb4c7498d40d78832000406b82d504ca08bc62c42a185aa1a9c150822f00e909962b080bb0d4d035e11780d707de000459480d707de048c00085d70d06022c12595c523ee5904af982651f09035e00083ff02460ee42b093e701ad0ee61dc83ff00022ca21ffc2bd03550ee600086a728660b6a099c20d2b9a04cc66843b788b6070624381c08747405ca2c410b8a8e042a1cbc39700fa01ec4544397916e01e4484437fad1e4ff217fd26d08a63fb2177c3c121250b5e16b8e5d1cc10b5e1e183c723250b2e1c1841123750656b998194855b55fca2a82d905ae107435f949e853f0fac204428981b6224a13cc0f9282e2e4a137cdc10596532c7ee41db827a25b20a7c48704de53aa0a2c2b5035504d622181da818f110c482915a80cf06ac0008067018e0e7c1a984a7029e4dda063c73f04aa06ac15e83ef056a0a641178001018e0fac06c814525ca4b1c0f78279026a0c6a13ccac7097a11dc4e38977098a50da0a2c1ab056a0a6400082892dc1031eba181aa80cf06ac15e80db035608bc12a82bd056a0fbc063847900ce0a6420696e9019e09e2063c06703560ad414c82bd07de0004ba282550b9216cc11780c707d60e7c20696e9028a52649bb8352828b0d1c20c85d7028a125c13c92650f0625fc53b820d164d09e64bb8b44828b4dfc330915b028a25dc1cb4255861e15142e485b3000236cc1a9422f8356000418c86e9057a0ad4353854501760bd4b70855d0cea54e41a9830f1d3506ae034873f000201dc20c88b31c9d000e0438003083903769d4943f000502466d68b7c809342dc06e822f086608bc1f781c3045e0fa41179297253a3da406e808b24f60244a328469021e0122048c25104a9012693d822f00924a7414f928b09563da406e82ad011609441d1851b1fe606ac596809104f206cc4c6429fa52e037411782ad0092344c22d85170a360a7c1bf42ad822e550214fcf69253a03740458251021e519412ac763012106860ff812f034108be674924901ba08bca32809115e24a72117c2551ed2492406e929701f60cec94f808b021e045c04191870f321d3c38783c124ce08bc5f383ff0a3a148c7c689b8845f08bc7b442559646037606e8c9f04aa0184933929f07de0f04924425599d2095492483e901ba02447b4929d0366218c93d425581ba0c7403092670e7e0f0494f40dda52e017c877829f23c20954156924901ba4a741e88443062e111494595511322508c25340dd80b6017400f801d1286037476e9510855b0a7c94b805f160a4e9214fd29700c2499c39f808b253e02048c383c1249211a42538b1f13221054177422f96ea49ea0e1c53d2cd907061db83b90a3e09ba0d1c6332721054e252802882a35144a40414b869a317a099c1dd26cd04661a6860a81ff211ca2082ce81d30bec38e829f02a6012c0d18d9d11010346b3f827504d2387a002c005038607044a480c18ef604ca002c0db01a207040e1804b1716031c060812b050e0fbc33080c301a203040e081c300960dcc0e7899514420c6435d801b28620012063c1c1297e0fbc06381c30382022c060877b00960c4c1a98fd702aa052c0a886a701d2252417f934f1fea08bc15640e98ef6070ca2e817511f21e52060c0e90182128a074c0d101b605da068c1c1297d030606d80c101a205da060c77b038203fc21280c101d2054207fc04b0ef6119c0a584a708de036c07f84630ef607040e1804b03fe03c420a806302320a1a237c30d0ef607040e183530a4e05d44a488f902a111b603b8e4888cf031c0b7446380961dec0e081c3018e05bc95f81fe87b7522c9cc84f6871b0e342998afc86d70ffc1f8436789524d22198c02d0472006a103cb6300f21042081c07902061b5205ac0370086382a034c73f02320b540008069016a36ac03b85d7040e382c72a8e471cae391416586950e964ca42d58f1f0b2a392c9d48e34816b0464000807705aa106439f83131166382c7238e510f1237c2034c11900025d142f585e90ef60c6439f83310a8a0c4c05a80692dc21b444d38c750cfe105403b8965040e3942198c11900020b5439f840d2dd201dc1038e0b1c8e395c618845115dd081e20c88b28233))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc11f821d1bf105b63198b2d0629052620b816d094e05220b8cb2d112905260458113057a103c20b816d0292020419d8f8f077628445058a0509a2525a0b6c08b0106044c15e8eff032e05b40a38170832f3bfc08982bd08d605c620b833b083228344ad8a0f1422282c26a85751ec240220b6ceff02260af40a4816d082e1dec0458113067601bc20c81710ad2283c505890f257a58fc84789d512b6056c0d88cd082e30ceca49416d8116044c15e8081082e103c63892f905da056c0378a0f1416243ca8294808293022c04181130a92098495b4137948e235c53c410da4d6470419592748173162c128854503be15842ae889b1b0e0434012806d00524fb415e83ef008a0fac064879d0d560c542e380b922561a0c0f8938917965914179859305fe488a086c2bd286601b42a2810d00023192086c39f286601b401285450ade077c2a88561021a01bc19d87970f3a0244a8880db088618cc165410d80da05ca07ac5932935034e48e8937125e1f4449a40cb8dce16f42f281d32af102e61f7847081433db41e88f9c811f14f4317406d8172023c189854503be157c39f806d004a06ac2c5825101961a0c4ad92e32be657140508fe305e6164c1f5926d036a2d12065c08f01720c4c2a281df00da00947c784430abe1cfc4ad91c92b8a3f8c61881b5246d02e60478313004a0df2047c0b9082a02e4189830f0a8a077c2ad855f0a3e1cfcb70806d004a0af448f80d9011e28644d385b3003640340f781370dd60694a8f8443168a5714029878318625302047c3190ef615140ef855f004a545415e80d90986162c48f8351056a02e4047873f00da0d1c2b782b1282e0fbc1c1964127022d8cb2982070b1a588c46c40b98172023c06982bc817300041a985452dc21a1c0f6806d0832084c047830f03be157412a82bd2a2a0364216408f817254542a296e1011e000415e83ef06261cfc3bd868726a23f5a05cc1ab011f103c05c85452dc251540ef855b0abe1cfc04740b980da162c20594a306a21514b709455061e077c2ad855f0e7e0c643bd8347004a183c15e9515056a02cc1589735081e03641f7829f098607bc07a937d14e2032cb28965327024b2c1ed408f80da0094719808f0cb6517cb20408f8626066a036c54506261decb70806d00020d4c343817102da54d4a3d81aa80db15140ef855b0abe1cfc3bd831304ee263c05c8c75039a5b3c14f81972e6e1072012c27300020a84036840b0176158421285450aa200940a484fd09fe0bd4086808f03ca0a94a5d86751756263c1f8846b28a651cc9f641e5811e01b405d8273000215142a88d6306322fd2047c54504e600042128d6300da430405d8561161e0a64079810d011e0a0ca3283150f2e0c2a086c06d017615842a282730002154401281490e7e0c4c2d9806905ba4d440f7886d061e04da047c54504e6000403680bb0aba15446ef406d854202ec1398001084a1dec18c80250a8a023c9c081e5131e11ac036841119a607b427e8301097a0fac0cd406d8542102c1508273000207944c7849b084a023c2b7810d07064e044668a5700da253449e893f1b76249a036ca5700f21b5438a872b0f6a0f2c54d93e5074e01b20f2c2730002358c2a284250542102c04783190c6611940f28233141e09e431984b9062a13fc025842a8467505c18595c1077107961398001084a023c9c0802502920c4c08a8a92811f09cc0008425011e0d0471980d904660794b2982a1017615743bd856f13660c9c231840b07a5118e2128273000238cc11982a10632505ca9d43d386de2d8c36e834d2c46118a1a0c42504e6000429a4233884a0324983823283cb109413980011c665454233408f854209cc000877b0a8a154418c80bb004a052444d83d309364abc4b58f8f03da07940fa84b90dd6023ca0b895308ce4e741a0827911290d061f59539019201a41a0446784e6000444d85450ef60a8405d849b1f1e1bac20582f50632009495781e503da25ac0a489991daa011406c806914650f4e150840b07a5043615080bb004a043425c821128a613f4180924707d613b21e9c273000210941e9846391b2292454487cd1255104605d856104e60c643bd854505f60d4492943d384e60004212860f0ade104437183d3104620ec32c863f11ba29343e6892e88232a64528864312690f4e2dd8410854309cc000842505420f4c231938087a702ec01282730002226c2b0877b0a8a154418c83d288c7118c15082730002226c25384250c1e15bc2339653289e33fc19386412289119e23186e50ade10941398001094e11ac150860f298e21043ff8e330c665ab41b7930d0695118e233854504e600042a88319004a226c212877b08c6239c46184a5255e07d414f82bc88c702ec2b0827300021dec2a285510632009444d846307a70f4c16e44638ade09cc000889b094e11bc252894708c6513c9748a6e88df09cc00082a10ade226c25386e305ca1294490944f25d22912233c273000210941f9841c8543129c23582a10166066a119c2730002151411993ec88c709cc000963e85430a8401282730002226c212877b0a8a154418c841d08120f4e0fa92af09490a8613984a70886052412883eb299908ce15e8068824f16ec99d93e0804b151498b85ff08ba049c13986830002226c128842501760c642a8854d0ac2) (q (ReplayFast.packedGroup 6 0xa4a0bdc08b000e0a5a0a1c7a50ea241cc0a1914082bf0e6c6469301242a41cc86a82470f4a1d44241914082bb001cb904093a42a14ec908839b02be485c646815d2656024a0afd21102be07ec3c4907282bf45040039073242a14ec1cd815f1112098ca49415f8736057c3a787a306ea008c8cf920a82bf11040b48ce91d0505761f5921124024edc90a409386ea41ca017c419011a000414297710832023400095f707120a1402f9465082a00bc9fe908f01ce17b469c86db057a024a05fd2630366525a049c00127fa4cbc04984190b9a530cb58950512b6282c45d815d24c60e440d9890f13da0e0405f402f8832023400095f707121054252828500be021c0179465057a0944000817b2a0a057a0bdc4a7289e0c720afd66900b24cbc66384a7254e110c3a795a107a243c4790415dab4a15a2040c22b01021d34286884e82b72054099ccdb078e4872088c1b308aa4bc421140fd839a2f1c4ad40fb881a31c2076c541038502fe9de87f90e6a1fec395807901da02fc0c080fd035900460ae815f002103aea8e8a8e81970a640cf81f71c7d02fe43481d91af9023e00382c881031a54047402daa725d8a003c91f017e032c0368081005a105c0039677236d032e04080bf082e59dc0168132817f1a9c040402d923e00b41478111082e528c0408007083228340968a2b22121fec4878a0f107615d434489f706a203ac4f680cb017e19d4aca8665249e439c25281a303c607bc9ae83190c4e065a05fc02d083228340888417294628ac4878a0f22121fec41d812d0aea1a244fb80eb01f6001c15580bf063238f420782a8805b020476293d70222105ca518419141a282c4f685bd0356044420b94a3005a282c20c8a0d22121fdc3e480811d8a4f5c4f683812a0a5a0c096895b121e283c500818f017e056c16182590a5205ec503962b27f5056e07d80071c76441c1e1815a817f105c04096770d4d00b608884172946020476293d703621064506812d12b61a0c016890f1416554cae687fb0fee20ec3c5886f141e21cc3b883070cbe02fc29c8a070d6218ec31e89f725265a0c113802914020bc4253818f06be110c2ca90ec836310645068417141627b42de92548103247c0408077036102060d884171416284404080b301f60fc4118840f140604444ad930d0fee1f241e7941113d9020620b81b114162844088895b261a1fec41d87e30832279c4878a0d037e103c50180810bb628045078689221e27dcaca8a06810306c41188419141a103c20b8a0b121e020450741b1881e044420c8a0d082e528c5058a030b7606aea538a0e82b7103c34e40fb87de105c07d83e90236056a0d2c54727d905b603e890e82b703ec1f782db02b60094044415b800e2bca0a4c4a912aa17bc264895681f70fbc1f4841901f605242c58ccd214d05269498133000e0a3400381330832151c6154133800e247c3b4412fa3ae44cc2ed91d881a30344a56412d86ba283a094c4610351046eaba84a6822f01e40994113851a273a087c53d2635043608d82ba81cb0e7c09440afa49a564a055c6f304961a7a053c343116902961a4836b000e01849ba968f17ad020e85a82ef210d001eb4b8419141a103c50187410832001c118841714162834373890f041613ec3fd87b500de0f341cd87f70f92044c4f693d52821020610585751eca104c4f740078832283420c833b0226001c20b80a5014e103c096808b0102020c08b89012a0a282ca2491970dce27b42de80ab1232286cae6820b01ca1ae43fb8a2d268221643a140aba4ba529c65c8c172945029eab59134814b044c003808b056e105c1a38419141a01bc4878a0b0dce572c754402d941e101c5054007843e022c08781170676106420b802d07d2001c057812f1ce202ac05380a52d2e28340a48277279e04320a4c00708325a5c5068417005a02bc08b808b043e043c0978e71014e02940ad80810106044c19d806f1416243c50886e719a22f0c09c84d503fa256a057c12d0d4e02ba086ca0b12b62f0c2648a08815f02bc19d802d07d2022c041821f01023fcc00384170226045c20c8e072d2e28344b28bc2815f087c016808b010656ec05783e901023fcc089957503fa0af40038417025a1a9c21e40af805a0fa408995bb2aea04b418e4007882e02bc2538113005a001c04580af058a043419d812d2a260fa412880fb08860e84aba8f9116b6580c610410d811600b41f48417043e0944089810f022e0432003c02d07d2105c10f808b04a2044c0878117000e04360978e71014e3184052c45b0149001e19d93a5005a103c20b812d011602040418251022601bc07d80af000e4adc24f85131df6093c15f8a5f16d204e415c4007aa260fa422183a12aea001c7c88c211822559c3a787230e1e05240f5886b021a45a20a4cf171e3a072c78c40af805a0fa4045825102263182016c12d011602040418113021e045c19d840f043e0fc401680af08fe19dc259867b1346152c24a402d881e0fc4057847f005a04bc603412d811602040418113022e0cec20c812d06260af49188a0d12b6052431995bb032e509a096c1490c5618c4762808b02260af408b82770106043c3198b2d025a05b20cbc3e3200505b613b816c825b09dc045833b120202040418113021e045c09682851ce2256c0cb80a7066e54145e3419792f6) (ReplayFast.packedGroup 6 0x4e020d6c77b065106ae00395808347001c983416f8ef605ba0cfc0070839065e0038212810f001c0434167800e22d20afc007117505663bd852c82a3001c465414b800e23620a4c00711b5050e00388e0823f001c47a410b800e234207ec0071155034e00388a6819b001c46f40bf800e238a050c00711c902361328e6680a717cc6c08ada807b05244f185ef13c100ce824826b1cad00b60168007011a00f414080a1010e0184019805301a602fa019c03d0066001c04680fd06b6033207ec03d000e02840438061011a0a0401680d387de4ff2066c0070142021c030808d007a0a0401680071c660c4c01080db06960fbca4b81b524c5014e003808d007a0d6c050808700b6018413d8281068e00b4983860f0ef601bc16e82ad0d9a16d435f80c305321aac0e793b904020084762897f00a656acab78bc30dc6033434c8a9c817f00cc01e40a1807a0114019403d800e00f49d2805f28ca57dc1c480d3014200b404680fd2afa073432980a5017d03f600393a500be5194afb802f039a253c1a540bf817e423a01ec0d3014200bc003808d01fa00f405c8e3281fb02ec2ae95ed17a2512c29a40d381fa303406940fd805a001c1c493a508160dfa069c02d0142034c0178007260e02ec18c83f108160f9c6cc898f01cf110c8dd40d3805e00b40039307011a183c3bd80452bee0d2401e827f0a8a0c643ce84c3081605acb08876f01a61f3408540a1805a00a201ec02f000e1e5c983808d0ef60114afb95ed066100ce18981f9005b00cc016805d06260a52019c02d00ba0094003808d274a0a4c073819a805b0174a7283f109fa00942f6805d005a001c983808d006600f4050827b05b219eca0c40a1800e3224a32957d01f900f602e82bc80670174016840b00660adc5ef941880670f3c01294e5000e023412893a9006638cc8be9151208a460c87d8f19007a05a2019ca0d000e01bc2ba87931a3a231c4f98a1b041200ca02ec3eb1646009402f8349005a13f4a72877b00ba12ec36286c72bb6350c2b6405d800e0094afb8313068e13fc59186cf00b6017c02e8045012600b4a72966909fa023430784150816050c36c8ca104a2001c03782b507060a641b280a106de4e045b182c70dba052c06684eb064e193cb2940a1822a0284a5b84cd075206d408f96010841050e00380252bee0c4ca72808d04a21e5c98381a901b628e47198115296e28340a1849b070e15d4447414386260094512888e812700b427f80070f2e4c1c13b809316460faca0b8ba70d9d024e00384fd29ca4c1c3ef941b028500b6003879708ba59ac01687df16d900b6003879708ba59ac3ef8025000e02340a8828506260d1c3cb845d2cd613fc1ab84fd29ca0944307830f2e6a5ce468b81590b6a0a5461c83eb056a1054016815f02ce024ca6881fb032e1e2443d4197a3ca419c8f785930bb60b320b3c00700de25dc4bf878300a656ac2ba86e30cda076c0c4415f899a515c4bf415988ba5394003879707ee107c02d885b07e10546003879709fa0094a7295e32a4257dc14a83f707e103f6a8280fc82870fc42cc8432816302c41ef92ae821724dc5458167153500860109492816f001ca32407f9d0a01fc0118531016e39dc0a88ddd1c8a176c70787990e964ca496883e91cf502de707807f02160e6c0a8807f004602dc3a787a307a22224af88e8102a2377443c912708a6050a0a8c15107de39da0a8ce0f00fe008c72282691d0a05a43a5932907d62b7c73d41439d0e07ec8cf8e7c80ff383c03f85d700023a147228077057a0fbc73b804307d6496473d407f9c1e162c128807f1cee05447318e4504fa389c241874f0f4601b4743804302850546707858b04a201fc73b8043068e05cc74381690e9e1e8c0a1c4391d01042e0118e0f04d2391205bc537193655a46ee407f87de0fa46ee8e8500fe3a02018c0312666035cb5840318dd21dec52d80b70c6618c4b8b877b14b600c4085414180ea5a3c65d410b805e575c69c40b7845e17b2018c001006234e204bc2d7231e46341e28e5a80630004206877b2b0a116420a83ef1ff25a3cb48812a802f173450788bb121e50e450595cf0ffa1c5c0a8400fa0de003c1f78eea801f042c01180211c1e0fa483a906b20e214c42c980171a4634fc28b90770d260f1483494d520da0de422385f10f86003c40685730c39005e83a83e920d6025c83880211c1e00c405981fb2442005c0a1906d0e121c7c08f8449016e01e40a0410b87d2009483b90750a722c140fd85470042383c01880b320d6005c1c780970b2641b40ef83610216153480c901d042e338a00bd07520d63bac04b845b02be5bf40ac84a9004653d400b843f05aa358a0afceeb20d6025c3e3871116ae40da0acc3d907e60edc62541438b26025c1c7803125aa0de41ec96fd20da0fcc254845b076e5544834904b00ae086cb1c407fa8fa39ea011d21100fe07ec0cb91ed20e6050c741802304ce45020a1c07f03f6065c8f68143233a0c4c0af407f82b202cc15e807e832f45041f4920102b200847419215186641ca0acc0931e6d050e90a815903f6065c8f680412422114c0a18836832f48541f7921100420d1c79b83e9240241cc829947c82b3065c0ac4023873641cc90883d1191a008c0cf95f082b30564049c3ef012647b20cfd19f1111065e1a38181800e))) (q (ReplayFast.packedGroup 6 0x6140c6800101f6110c04f82510bae0fbc0f084ad292e309409591e8831b030400094c3008a068c1a481c2830b03041f7840d0766030420a83eb000200c4a6182d701b623b40bfce3d02fe056a07fd6210949030607f80c1076503fe15e841505ae00ba04fc09f01fe0fbc060412b8d323e1207fc12b01fd051e1f592268257030400082510bae0fac0959245244e0eac841412b8182036c06c800104a204ac859929907a2114c2288445201e4a7c0a3928882570004b3480c107d6175c09592d10b5e49d40a9c699004504ae0008251103a1d440b4812b2ee209ec64b412b80020304128881d0ea205a4856881b0f46105406d83eb298600c4095815302ba12b40bfc8d50a01054e0a98b41106d054e22184a7273d03fe20a82d68183105415e82d6817b31746bf8286815f0c942e7409f805e0eca01dc0c1013d002603980ff001202bc01d82bd270e00bc0cf9455225201141f582c7000502be00480ff00e6054c01691b1082a2dc489480af0179054e07f905500e600240168681236210542059593234615bc8d58b71270e44a412890c50052126c1e687b30f761f843988153057e16920a9c1d3036207640c28457296102f635382ca815f4154340827f218a094415f80af0b4a468a01dd055017a44a403b827f218a0944790803b232a46bc16f964b27aa1d1c3a591a525721c2c62890fd23460ba49d440bd913201641f591a5235e46ac1079194801303fc0399129235a46bc2ed905504d235b40bd8059007e559c3a3874f0e961e9c38793292a022b7c28591a507d63c848d581b3013602f48d88009005e27341428d7f234600b40cf83f3075e11ec0a941798b2609a46bc950081ff0254039409b8d26026a04ac24305a901ce7398e0d01fe01cc73a81791bb600ec04a8e6507d229ec6218e6882f302541f78e6481ff025473280ff07de376a07fc0ff1cd251f473740ff812a0fa4732409b88aa084a04ace0d18620254737839b08a2111473a80291cd605e48cf8874812b0e6c7068e6500b21e24737407382f213a2038d43502fd00462de80e10702083488480e50bc63c340fe87f7100601c4039934126aa211c2ca80950022026c07f93cc8023097c12c8b5d00221d6a07fc0e1031e063407f41dd8aea1b8c0ee882b108658620eec71b0e621b540ee9468842f30f4007412d842e272a074c5d7025903761a880e8803b007406e4301800a58b20bcc06d02f1028e28a80a285ff0074227404980923b2a163c2c700c50bde5fa815885eb2e7c0af42678b16099a170c34d0cf10ae60228308852b01bc15c427586a2217a131c2751e91095e0fa8404849709ac12b412580f24662023c0470249028e28e80a28493098c03b42138a7a4eec24993dc81970e7c06541fd868a4efa0f5c2a903fd05362ba84f281cb1de4a5a40d7832e5a540ff400f801e419a055d51501c9018e03180ab03d6530cb58834700ee0ad4a8a82bd01660bfc0fe82131992241c06b8af90d422e0ca92814c81af018c0f582130156324406b89d103fa345c12582f6842702ac0fe8d1700c607ac648827501a20a5434c83a283fb0d4c05541bb87f20db40ac40638b1607f405582f500ee0ad415e8031011610540dd82e10bd617a4b7b840d2a720c1c12480630c2a084a0ddc1fd00ee02ac15e803106020ad418c9539290e00f409c80b3068e27444a8814d1fd2500c0dd8906860f0fac2f382ad1b9d0c0618c8077015601b415a82bd2a7251dc1a942ff885e02fa0fed74300ed035e5ea8076815701dc15e83ef015601dc17a81fd05c20b944e682bd0166273c070806f082a585c0a640ab85ea07f417082e5139a035c64889d101560bde62e88890d32056a06bc2f503fa0b844e782e5139a0bdc17f89bf01ae274436e856f25d2241a17fc08506ee0e5217bc077056a5454122c319056107f60b3824503fa0bdc06b80a085ef091410f8029004a284a122c167052201dca8a956103264f9c12294ce85eb05440f582f5137a01dc217840d1492038c03d96c92c2d0bd617a814c84bb15dc560825d22310bd620a81ea85e70fa4354819e85df0c5c072831c84eb01fc13a8022838b071402c41ad82b206b41c542ed8b6e471a16dc2d321810b6619783f5063d0b5e1a8815f121e01e4a3340b18d2629fa00bc77b0161001e003801685ab001c1c440cb8ef6032a166c0071c55029e00380a68157001c0554137800e04da04fc007013d0b2e00389b683431dec0d042c98ef60e12001c007000503a63bd80e882af1dec0ab42c5800e0e1a161c00707390aee00382f6856f001c1a742ad800e13d2031c00700c5028e3bd80a285571deca3d40d58ef60352154c007077d0536003814c83ab001c0ea42a5800e300a150c007072d0a5e0038382852b001c8034293800e0d2a0bbc00702ed09e60038b1e84e7001cafb4267800e2f92132c0070b99098e0038c7284c31dec68842558ef6334a123c77b1fe508fe00387968467001c1b740f18ef603c2118c77b1b1108be00388868457001c686421f800e450a10ec0070f05085e00384308427001c4b7420b8ef62fea103c0072ea508060038e3283fb001c41e41f7800e222a0f8c007166507b63bd92be83d7001c44841e5800e0c9a0f1c0070ac9077e003858c83b7001cb0841d9800e594a0e9c00716c5070e3bd86aa837f1dec4d941b1800e) (q (ReplayFast.packedGroup 6 0xd640f24055969e018a027c0010b1500ae027802b00ae0032015c001005609dc03a83130bb20152015c04f0056011a03ac04f00560014023404f8626013c0ae873f22be461403383c122a9019e000831308d208fc2ec86a70602015668b82bd0585013e1898eed0042003472b804b000a00d498c931b0e964ca402783ed22d2176496f404f9c6e04ea006c00d0042013c02a80672b0600044dd800100ce56748588d031c6d019e58289db07d245a4a3e918080ab0c4ca19802509d2015472383ad1c92467c72684451ca10156000802509d20a344e6805507a20f1c724919f22de11148be40558042592c3a3802500aa4524a3e948e80ab00948a8912925720f148a38d7f21760c4402a823506424472027cf1d004a34fc347400d804251b401f8b05009e00ac09c8d2307d2145c006869318863c44109844722c2046c9c594232631003629c946d26361d2c994874725aa39441d1917d22ca3c5c0068bd9100a164c9a483d9101e08140c881bd0e661f244b0405787de00fe010803f1c8e00d48a7869300ae310c8a44057879e008401f914f0d26391c01a802b0a72183c04690f307d63c3c9dd93dd04261d1c3a5850b0a1a38dc3d39329260a388c37192cf08fe12d420184a3038213fc23d848b228e0f140ff8057075e037c093403f9862000430784511c6e52846818aee8057110c234845f005630c401085391c8e453c8a580350d2617c431288350ea2043a015c45f08d2110c0108539011609441e8914f17e6452a010c03f230e00ac72a802122f200940458313030100fe0158e5501160944823803f2306090c8a983d108a245fa01fc02b1caa00848bc815d22ba00fc1e09152807f04e414a402b8056454c1f78f1b004200ac8a99433230e01bc8239179160a460c06883c522ba0fa4082917f22ce45c401f9125061a060415e81b6807f111c64d812109421d1a015c00100de00841cd83c728fe45e48c180251a06461c8b8844b208e000401f4021800200ac0f991530042460c0369589208e00fe20d858a804307cc0108f4a805745e40158fab0042395489b817d208e09ac01f918303d20f148ae83ef1e3645fc1258111036645c48c3810d027d00fe0008021034a00ae89b80211caa454c7a59183004a5624823826b07a100868bc8021048600aa010c08b04a23eac8c19047007e54c40f98020805700843d287511f56454c823802b004a461c67484228057411c7d58041230633a41144021a2a63eac97f9187004a460c1608b808003000401082bc8003019c000808b0055019e00083530042105403a834700020ffc64882bd052201dc033407580420ffc19a83331a2e10540108001081a5a3c0e38e492a865962033c9d11396241c092816680cb0d1cb32403d933a0d4a018c16700fa034a015d0c300e605b44d640218002022c20a8065006200ac1f7802100da01d43bf4031805601941f78021082a01d4330402ba7de01942f585e907de008403680012e8a0c640608067028a54e4015831b28ee0d8c2758d050ca100ae0338065004201b418c81452a720d5400080630182110c018804b000a4c641869487082a129423d8ee505f200ac01e406780ca019c01040c1804201940608067882a019a060c00100c6110c1f791ba801719ac36e800a80eb0004033806280cb0fbc06b802100021054206806506a638f403a830d061e11e409a82a080eb1ab47a740658042000420a834700fe019403b800680cb10341f780d7000200841a98e3d2d1e105401880db0192036403a80651946069c1b482990a02030206bc415094e035c0bb8001004212941f78353081a03ecb4784871b4e0c3c23b40fb800211b206bc3ef082a129c010800102ca0d4c22184a500620fac20680db01b2019413180d70cc6140420195fd048e0ed410540d799c201ec0d38f47055a5a3c0ad406587d600041f785d7139e019403f80232b86085c1cc83c72af50306129815a80eb22844e14065881a00c4059800102ce270c4d68075138a038c03289ca80eb000450c8062805f5a3c148402b80f60ab2010c02f00560fbc03a85610176008422185d70182391c8aa903922a600d4040913a818300bc06080210886035c6188e0a81af000410f807b014d030601783ef0042110c955402f87de01d401585610002018c03b802f0182093414c974526c9030600080630056048c25f83ef0002018c2e4955700ea090443080768057103401583ef00ea5a3ca6196b10002030403188710b9201dc43a80d9108a2994a0040c187de09b403a402b87de00848bb80010ed2530cb58807500c638f443892b1288a01aca3c973b288e089c01581750556035a010c3ef004201d420a840d094e027eb479640805f009409140218002018c01093ef0245008620a840d07de0502000c0c1030a0fbc0008415005e09442eb8349094e12b4a4b850f02560082017c0c100620004a61802f013e0ecc143800507d610541f7977102fd027e060802f07de012c22180012986094444c841501b609cc0ae8313013e12b4287802110620f8204fc15d03aa4c64b4e402f888603040008185005e0d241f78f230f1e43a406083eb04a20f441c9913b041e4522017c185013e03040d183ef2b0a000420a94c3164600bc11f84a50692017caed82d70b8a03fc22e84030a96056406d819707d604a4367409f8182) (ReplayFast.packedGroup 6 0x22c0be804f012e026c55480bf126e44243738f0d00f6240c08b818714a63aec76383a50272211425384a5289e00043538052813700bc04d80cd250e0774499409b805e044c132808b02fa013c04b84fb2af21fec35a883b1b62211410f90c300622c4c04d8ebb074a32e4b56409b805e013c04b8b13074a01ec04694a302fa0b9c07294a72db6037c2da860f081207cc353897901163b02017c02f0063025c03d8030805f00bc04d80bf002a2ac436f8097126e08242058557151500be045802f014e027c0be804f0136387405080a908be3b04b7f8eb2815324b49da8149028a0772050c04f02fa028405480db1d8211442228ec91d66508c62b40a9814202a4759839f263102a670e80430a864c6c3a787a327ea3b02017c04f013e025c1cd8e3d081600ba053c17d009e387404f8c31009e380c2298ec0814301dc729409f8116026c04b8579014e026c04f86df012e15e41e6840b0f6e1ed441f88230142052c06985bb2582177c09a86931469028604d80970af2027c1e687b510461edc41f840b05ce4b042f085bb0d2624ac51a8a8a813f025c04d8579002a02840f889390206038c2058a8c8137026c0be810d0116027c06b809700f6005404781df01520414108819d01fa05b4027861900e63b2418981c88153135c053c04f1d81027e04f81df0137030408681bd0116025c03d8015011e03f40b6804f02fa1b749758ebb0936026a04fc10d012e01ec00a808f0996022c027817d1d81025e0ec817d013e274400a89cb02ce08340468097074a029c481409f813e05f402780a70116054c760409f82fa013c053808b1d8d025e4e780a702ce13c40c8804f1e1a26f407b85d3034e272414f8907011619b475d8ec1137e132465c81cd12a1024e529891d086e0a2c4de807586a2290a032cdfb078e3fc202ac36b0119014e4e7804f02b6335c750869302ea047c0cc8e92809b056c7508c5d012e014c66b403d800a0c5a01dc2e50b7a1db4414884703d2179200dc4d30076186c00d403b8ae216e4555401b89a6184c32b84f905da2aaa00ac04d00765abc25180150d4e009427f86eb0d4a19bc338941b1d8a1f7ca0b840b01f212e404982b528320fc4a9c80c901b205bc02a82dd00360a1c0f7806500ea0704b3d8313007901d632582c880ab288cb4782d303421262026c03b2d5e128c00a86a7004a13fc37586a50ce2506c76287df282e102c07c84b901260ad4a0c83f101b254e4064804d05a605bcb47841f0931013614882870252078c09a814500ea076409e82e1137e006c17e8da680771bac00a8ec50d4e102c07c81cf03ce00ec016804d035e5a3c16e8054809b02e471e403b8dd6073c0f386a50ce23b143ef94170d4e102c07c803b28320fc4a9c82dd005a027a01dc2b5002b5abc37586a70d4a505c318867101f2076c39b8015039e079c0cf83bd009a281200ad4170dd61a9433880f90e6e102cb5784b909fe00ec76a83f1002a02a40cf403b8d4e18c437586a50ce203e431594171d8a1f7c0c296af097208ac117803b0d460bdc09781151409005676a83f1002a02a40b841db830a5abc375825508ca17520c2c077030906462bd81e282870b740974107aa0a4db40a1816b0b7a076c07082e5052e194c10082cf051e308c0ff80b3020e06444988aa2840316f407082e50eda4d0438c88210daa50bc49b41ff85665412083c5bd01c20b941c0825b020e1c4c38c934110520b44a17832314cd07f634c8697009100360068f42838f08dc15e812e82eb05d42bd81c683ef0a745a541f387ba0232026d335009907a62b7960c83cb09dcba18a10832b126c0ca804e83c74ecc0ec400180020bca0b9c00102e5078600082cc8173000405c4137800204da0efc0011521076600089cc83a7000461541cb8002554a0e3c00115c5071600082ca8007000400141c3800228320dec00107a906de00082c28363000415d41a780020ada0d2c00105e9067e00082a4832f0004149418d8002340a0c2c00104cd06060008d6282ff0004124417d800233320bbc001046505d600089e882db0004766414580020b8a0a1c0010edd0506000879c827f0004af041358002081a097c001040104a600081f6824f00040f241258002078a091c00103bd048600081d282370004ad54113800258fa088c0010361043e0008a50821b00040a14105800225f207ec001155903ee0008aa681af000455040c1800224d204dc0011531023e0008aae80730b5401c80fb011e00848c283ef1e3200348be809b1f51023e000803901f613a414689cd07de0304010800d011e195c1f281c5013604ba047c03901f603041f7800d011e3c2c78b81cb1d9d023e01c853709d203ec1f7946d001a4a9c3a593290e8e4b5406080fd22663f6c06b83e9076e4594205808e81fb1a4c425850d0ddd03ee92e80fa818300e427483ef1e3a46041f480c1004103ee27481128073410482290352092195c29983ef1dce410c07d903f08b6008434983e9207a03f47b690cf007211546528621206620b4aa892d506cd03f6082817b2d9903ee822904307de3b9c81a90490cae14cc22380fb030211a40bd82a11c1503ee8248f6d0c464eb456840d7a30239447d3888522d9034672b86931ca10306a3e9168811b00040cf407d8a764cb441b407592a200044be82e701f9015e00081d30362)))) (q (q (ReplayFast.packedGroup 6 0x1d3c3d192632cd2014c97f925b07824a52022c12527f9000e000827b011a515402a82bd008a0fac0018063858e4ff202cc1a3047e013c000827b00225d0c1548055002e00b42a580590946064c043805b0d9e018c50c8c8903ee06a42e8968b287a055a031c16f009e345c15a8ac9063501660008011009e015400b840b005a5d0c1548d17093611dc0c980870d9e02b42e3831a802f09ec25384a5011a05941d88193011a068c11f816f002e03c407f81ac80ab0d2415e4053ac8a0dec86d404f80a600440278001274a495c0054053802209cc027812f0335013e008803f84e60af2008c00105020c74000827f050200cc2b78215004a00b401f80a5011a5154006804f0172070c4fd81b1025e057c04e8010809f00942a28141008a07e201fc001050200a200dd4b50ffe00ea006c03f1496003400d8a4d14a6126c48e810f02a219b40298a430816372a00dc151001a006c48e8163009e015201fc4430036003400a810f02a2294cb0a803f149a1824420872f123a015610480792bb900fe0878a530aea003400a84432c2a006c52a86df13da0544000805501b6247403c866d0312290c1a38743047a00fa02ac15112d208140878a530aea003400a84432c2a006c52a86df0002247403c866d0312290c1a39595044e1ce4523404f8e4e013c07183fc8037247400d8a4b027227b409e96ad12d1006e48e8a530036014e0a8810f000219b403a401b94a6054448e810f001a006c24d8a4d1072013e2058a488037006c529844313da043c14489690aea4a3491c81b307de3d6a00dc0330272000423c863503a600b4006ca4f001a293c00d8a54807f0844b678e068037006c0a8810f13da24740499743005225a4b578a4b027a00fa00dc151068e09dc0878a5313da25a448e816b0dc652d415e81d70ff202cc5238735031e013c269801a809f252c9648a4b0272400200dd6af149500360a88a53021e27b400d800d0d060a24b0a938c8037043ca5a87fb107615d400686e10d06006c30781c502aa024c18e401b800204bc32c86390c820354093400d92d2043c02784d5041a1a0c0238a530aea101c0a6800d2db6006c01986952971013e1068001025e044426a82eb026e0af406e812705160482023c251000100fe0028058807300cc2ec9371152900ce121808900da05ca015c10726c9003627c94a52db50016015800d000a04bc06180770032495c018822d01220a1a015c005001a243c0978019160a009401581ed01e603bc98c80b704622814916807902bd00ae061817f0286002e1168030800b002c0028001051a00cc13a80cb004a00aa019c00b000a000414682830ac20034019824f2e8600e411880c9038d00e600c939d04c2128a019c0332e862642019c001000a002c141823d045a003409c8155052e015a005c00503aa02dc0bd802503460ad4005824505fe00ae0c093648017009418b82b5057a5d0c15482b8800b0004006801902720d1c1898351056a0af4a8a80b307de001498c8297001601bc39f81d5016e08fc13c854b00b61a9c1f581eb031600ac50c8121024e065c0bb816100e207f40dc402b835210d405190c12a71002e15e800500020ad4019800b05a608e415486d6801700041a880331432042415e8005052e0c4c1a38139050e51542b786a7005624dc4928641125624e406089290b76002a015c02b12da042c52c8a6900f20dc403f402b868e05840c1872f108200ac4bf807f00f202fa015c6410d1236c40154033857a001414b800106a20c4c00681390222048402b8127032e08b408c82870e5e15bc42082e10d4e1a24015c6dd011d0036006802b02f6003401584e9051a078c019402b801a00e4189802100564ec4824951300660f241f7830d07d23b9c819903d043617cc1c785930f72471c1c683f30aaa40ecb479014807300ac006815d00ce3c8a019c00d006605ec0159044806700348be9045005613a40198d3f22a20f447248445233e45ba019c039230a52bc8a8400d960a013c023803f00660154006403f960a008401293b10056014c71b818d00c500ce02383eb160a00840128069005600fc89c8e57006607448b4403f960a0094010804707d600fc034d0432072412481e8451016a562a023c02503aa02dc02d80471596176415e82771421011e0278b7104fe078412880b7011a0fcc5828021004a473402395d108860ea4a5b813b0be21a4c312882d106a20bc96a8751265235441128b0b207a409c1f582bd0039013e01285d903ca013a029c0212da203449d8826b2b3a1a4ca5b404f80a613fc582804f00e600ac03481811e860af415a94d529d2157c36b848d04ad01ce0298015004a17645828063031a065471b83d7144d018e0128b05216200fc7a1404f802600942ec805300422c144c89319009e00ac1868e0b208640e4824911f0131013e0278015032a56cc141823d1a01014e0108025160a005439f8b7104fe075405b82510346567c18c804d1322110c09d94b70d26340419e82fb05fe0ac48de82b50ad101362ec81e4806355240e1402f83860a6408d401b8c32227c44e801b1301000601780970002043407d81c301fa04fc06096c92a4900060178265011605f4027809700a604d4031812d05ce04a414881130062086410f887d04ba4d3403983a50c1e042c09c832d00020132029c02f04ca) (q (ReplayFast.packedGroup 6 0x1d600184ac80e7000c10b4071a4ae0032037c2bf025d01b600196ec80d3000c64b406794320032032c0032ad9018e00195c480bf0afc0d5405b8006477202cd4490019015e077800c80a7000c8414051800640e2027c00320810136001907e8097000c8214049800640d2023c0032091010e0018e18807b000c82640398006429201ac003211900c600190aa805b000c7ba402b846e0032013c00320d9008e0019080803f000c83b4019800641d200ac00320e1003e001800e8023000c856400b800642a2003c003000e420a004c0032199001e0018f7f0046413c08e90ac800700040038003051a0a0c2b0800901760c5a003c251002a002c1a8800307a2110c00f8021034a5d0c008806d1ef2001c00c89048023002c0018011002a09441e88443050e349c62e9443094d007e00a825102d21d3c3d183d10886010c0058011078e007c0368027252e10e494740278302110c0018005067e2b1c94e814f2bd6368a00fc0031a4e317413892892dfe4a6200ac0150022000c0058e95006a0944111874d101a00248c8801f00da4924013804b007a00148f79241018e55da013c01f00da00aa00fc00b0022000c00f8fdf000a349a00fc00b0022000c74a825124820a1c92296692b8606d478092332476231481440158016008400880031d2a3d04080803504a2088c3a7870f001246445ab8b7508765224914801500da09f492490dd015e0d5415e936a802b004400180bd00170944004800300160c4c00a8027003e012c01e800507a2110c4828eae804f002c00a801100060014747401580160c4c004801f007a012c00a825100220f4400280c6803f0af400ec3510349005612880352c4a1d34406800b062600440048005002a012c01e83eb018e0074418924324561204621401d8012462c8f890b916a50056008800b057a001418991e90d4e4044508400b802a000c128801105b25894005801d005601fc036874b26520f4422183eb003e2bc4226815b1d6209c475c401f80ca03d4700401d802a002c00180111bee01fc00183eb1d22083c7454015805601b40138023003a002c128800300220b6400f8af1002900ae004831a804f0f1c00e4015802209441e8928d002a04ca00fc00307d640246268064803b002400e806d0635007600e8011003e48fc00880230016083c0a3401f8022094400182d92c4a002c143874b003e4ca401385db02562b7c1f59224804f00740058011229e083c1f59148803f44ec1e291e32d1e0fac1f9817923c9007600881fb00120c6c0368fdd078a3f5400182871f3a2d3c0e585db01d60ad4ba1802e802b110c251848707f5002e004831b00da002a008c3ef0066002e0018287045a0d4415e80308013000400483ef001200cc001828d057a0a1c196800a8013011c000801d0ade0bc400f83510012070c07489f7121e4b845074009803e0d440048a192a1e0af400e827d061e0c34ba18dab044a1d3c3f8800303c213c400a8ac707a20fac23b80110059007e00e800900060a0c11d8237004e0c44300854502b2007cbaa96b92a0a080a013c01d063a00ac013800900060a0c11b83bc805700240018283047202aa013c005004a0c7200ec0010012000c1468287061e08ec2a5801d003f0c0c0ac8027054e4a04a05401d8012000c143822d2c5e00c4001828d061a0c3c004962f0a960a1c11c823b2a2a0ad44d282db060a4d4414d4009800200241a8830d061e0bc400e801f0ade004c9af401f80062d3cac8401d80120d441288003061a0b6418782f1003a15bc009802a803b000c5a78e491d42317444480130bb60202009c1210222049c970872902450026000800900260c44ba1812f0099004e001828d063a00940278003051a0c742a282830ac200240288013003a04c415a401386720cdc0df8255018a0a8a004c001000600e4146802505061584300854502b20024629824f0852004c00f82211d3a0122004c00300720c4414680250012013e097888d121d00260018039062200241414039863a04e4001828d050615841168039049e2644221829704a2015c0154049825e590201cc31d000a000c141800d010a08f405581c3025e00e400a86ca807303a40af801b141500b61e894b923e247bc8f3970e803b093c0dd801f2d71004610e8977182601e4213400985f6000c9a8800901922e4a004c339037d001e0018e052bd60122001c01d0066001c00a8009000602dc16a943300be016c68b80110bb206da00ec003000a002405b805f00b600443308009000602dc02f8001000e016c008802d002a00141428039000a039a003c009003a00cc16a834706e6001a00ec0090006001409c80b71132017c02d801100c2017c6748021011a07849fe914d1e2a00742b7866921ed004606181428013000c0028ce9000202dc02f806100220054016974313220024221828107a203b415e822507de1d1c95c802b2926013c15f90da809f40440bb402b87a200848aa88312379002600180b700be4e946748011005a060418c81d5034601bc4c8844307a20024022802b14324d92022c2ff080254ea008c003016e018402d805f000a0004ba18991011a51540088281057a0fbc031829e802351542218095057a0a7c16391ba8007013c68b81a517aa01640278ce9000209ec0088003005a11e402a8053057e033c022405384de) (ReplayFast.packedGroup 4 0x16ec5014007800e01c400181a4800f0a1411680030386017c074815f0076038438c876b0daa2462001c001001202e400480330006001400380632a2a003418680430062002c01e804d15a600e2006c28300d60bba003c009063206042b780070e7e4e1c001831705e20754a8a80ab008a4d94009806680130024001800500190026001800502ba2f5403a4007800600140274003800e02e418e8351000e00cc00482d9057a15bc353800306360bc400980671a92543c5638011001d000e028804700424d7c0258003003d002664580078012001c006cbd500ed001e5ea8009051a0d44143801500d259a402d808b11d2005c187808900e6001c2ed97430019005e004828700d20a340458067118a2b1c15e84770d4e01cc008c0db12ed002600482bd047e0ad4b8883ef00e9002600494e5007e0af411f82b52e22017400b400997aa005415e8b2300c2020c03280190102014c2ce80110012007e9ec850d00f9006635385db0032008c349808e803301b41e0802d006a01040584015802a2f54042401597aa0154043400f80fe003c00a801f004e00dc2f893d90031004e15f8012801b00bc006400380064ec2045c2bf29510226075800c8107000c041408780063c8a042c003079102060018b4080f754dc0064079a6b6003203bc0031985))) (q (ReplayFast.packedGroup 2 0x5fc015805903ea015c20082ae8013000c0e1815f2a0a0024507890f00de01ec03c8a071072280a004c003000e15bc0048a0b2a0a057c01280050066070c9af8a050936002c03d8a03058a12142dd80e30de2244a005c0030386057c074803b01c21c6436a890e8013000ca82815f038603a400d8cdd00f6) (q (ReplayFast.packedGroup 1 0xc00e8007000a002401480032a0a0c640054009809e00160018007001201244878a0f038603a400280250ade0c6400589f71e764b82005c00300de) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37422 : (runProg 6 (evenMask 217) (s37422,get4 s37422 0) p37422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [18, 57] [30] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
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
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h44 h76 h82 h88 h90 h94 h96 h100 h102 h104 h110 h118 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37422 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R (R Z7163 u44 44) u110 110),(R u1 Z4 1)⟩,⟨Z758,(R (R (R Z5352 u22 22) u32 32) u96 96),(R Z7709 u94 94),Z758⟩,⟨(R u104 Z2006 104),(R Z6200 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2947 113),(R Z6744 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z173,(R Z4304 u22 22),(R (R Z7253 u82 82) u110 110),Z173⟩,⟨Z1016,(R (R Z5725 u32 32) u96 96),(R Z7836 u44 44),Z1016⟩,⟨(R Z2211 u44 44),Z6346,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3175,(R (R Z6835 u94 94) u110 110),Z3175,Z3175⟩⟩,⟨⟨Z365,(R Z4920 u76 76),Z7431,Z365⟩,⟨(R u90 Z1267 90),(R Z5963 u82 82),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2503 u110 110),(R Z6512 u94 94),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3326,(R Z6930 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5147 u32 32) u96 96),(R (R Z7563 u88 88) u110 110),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6092,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2686,(R Z6656 u44 44),Z2686,Z2686⟩,⟨Z3561,(R (R Z7051 u82 82) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3826,(R (R Z7184 u82 82) u110 110),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5399 u22 22),Z7740,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2084,(R (R Z6228 u82 82) u118 118),Z2084,Z2084⟩,⟨(R Z2988 u26 26),(R Z6763 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4552 u32 32) u96 96),(R (R Z7281 u82 82) u118 118),(R u65 Z225 65)⟩,⟨Z1058,(R (R Z5744 u32 32) u96 96),Z1058,Z1058⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6380 u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R (R Z3225 u94 94) u118 118),Z6855,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4962 u76 76),(R (R Z7496 u44 44) u88 88),(R u1 Z426 1)⟩,⟨Z1343,Z6007,Z1343,Z1343⟩,⟨(R u113 Z2532 113),Z6547,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,Z6972,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z657 79),(R Z5188 u124 124),(R Z7642 u94 94),(R u79 Z657 79)⟩,⟨(R u102 Z1755 102),(R Z6116 u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2745 113),(R Z6679 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3637,(R Z7087 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R (R (R Z7210 u44 44) u82 82) u88 88),(R u1 Z44 1)⟩,⟨Z960,(R (R Z5417 u22 22) u124 124),(R (R Z7764 u110 110) u118 118),Z960⟩,⟨Z2135,Z6264,Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z6793 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z275,(R Z4794 u22 22),(R Z7317 u88 88),Z275⟩,⟨Z1130,Z5836,Z1130,Z1130⟩,⟨(R Z2345 u110 110),Z6411,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3251 127),(R Z6878 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z481,(R Z5047 u76 76),(R (R Z7519 u88 88) u94 94),Z481⟩,⟨Z1390,(R Z6034 u82 82),Z1390,Z1390⟩,⟨(R u49 Z2550 49),Z6571,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,(R Z6999 u118 118),Z3464,Z3464⟩⟩,⟨⟨Z702,Z5241,(R Z7663 u110 110),Z702⟩,⟨(R u36 Z1821 36),Z6148,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2826 63),(R Z6700 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,(R Z7116 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4080 u32 32) u76 76) u96 96),(R Z7235 u82 82),(R u65 Z118 65)⟩,⟨Z979,(R (R Z5603 u32 32) u96 96),(R Z7793 u110 110),Z979⟩,⟨Z2170,Z6290,Z2170,Z2170⟩,⟨(R Z3097 u44 44),Z6815,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4856 u32 32) u96 96),(R Z7368 u118 118),(R u15 Z308 15)⟩,⟨Z1188,(R Z5871 u124 124),Z1188,Z1188⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6456,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6899 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5082 u22 22),(R Z7540 u88 88),(R u15 Z518 15)⟩,⟨Z1490,Z6064,Z1490,Z1490⟩,⟨(R u113 Z2624 113),Z6607,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3519,(R Z7031 u110 110),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z741 15),Z5303,(R Z7687 u118 118),(R u15 Z741 15)⟩,⟨(R u102 Z1905 102),(R Z6174 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2882 u40 40),Z6723,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3716,Z7136,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3771,(R Z7167 u110 110),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R (R (R Z5368 u22 22) u32 32) u96 96),(R (R (R Z7723 u44 44) u94 94) u110 110),(R u15 Z763 15)⟩,⟨Z2029,(R Z6210 u82 82),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z6748 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4472 u32 32) u96 96),(R Z7257 u82 82),(R Z190 u100 100)⟩,⟨(R Z1020 u82 82),(R (R Z5729 u32 32) u96 96),(R Z7840 u118 118),(R Z1020 u82 82)⟩,⟨Z2218,(R Z6352 u88 88),Z2218,Z2218⟩,⟨Z3185,Z6839,Z3185,Z3185⟩⟩,⟨⟨(R Z378 u40 40),(R Z4930 u76 76),Z7450,(R Z378 u40 40)⟩,⟨Z1280,(R Z5974 u88 88),Z1280,Z1280⟩,⟨(R u49 Z2513 49),(R (R Z6519 u94 94) u110 110),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3372,(R Z6946 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z591 u44 44),Z5168,(R Z7573 u44 44),(R Z591 u44 44)⟩,⟨Z1659,Z6098,Z1659,Z1659⟩,⟨(R (R Z2697 u100 100) u124 124),Z6662,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3579,(R Z7057 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R (R Z7191 u82 82) u94 94),(R u65 Z30 65)⟩,⟨(R Z888 u26 26),(R Z5404 u22 22),(R Z7746 u118 118),(R Z888 u26 26)⟩,⟨Z2107,Z6234,Z2107,Z2107⟩,⟨Z2997,Z6769,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z233 65),(R Z4744 u76 76),(R (R (R Z7285 u44 44) u82 82) u118 118),(R u65 Z233 65)⟩,⟨Z1070,(R (R (R Z5748 u32 32) u96 96) u124 124),Z1070,Z1070⟩,⟨Z2295,(R (R Z6387 u88 88) u110 110),Z2295,Z2295⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),Z6860,(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4991 u32 32) u76 76) u96 96),(R Z7502 u88 88),(R u65 Z440 65)⟩,⟨Z1366,(R Z6014 u110 110),Z1366,Z1366⟩,⟨(R u113 Z2537 113),(R Z6554 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3433,(R Z6977 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z669,(R Z5193 u22 22),(R Z7647 u44 44),Z669⟩,⟨(R u36 Z1771 36),(R Z6127 u94 94),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2774 u38 38),(R (R Z6683 u44 44) u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3644,(R Z7092 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R (R Z7214 u82 82) u88 88),(R u65 Z65 65)⟩,⟨Z965,(R (R Z5456 u32 32) u96 96),(R Z7768 u118 118),Z965⟩,⟨Z2143,(R Z6275 u44 44),Z2143,Z2143⟩,⟨(R u127 Z3057 127),(R Z6797 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4798 u22 22),(R Z7338 u44 44),(R u102 Z283 102)⟩,⟨Z1141,Z5846,Z1141,Z1141⟩,⟨Z2352,(R Z6430 u44 44),Z2352,Z2352⟩,⟨(R u127 Z3255 127),Z6882,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z5052 u76 76) u124 124),(R Z7523 u88 88),(R Z485 u26 26)⟩,⟨Z1402,Z6039,Z1402,Z1402⟩,⟨(R u113 Z2575 113),(R Z6584 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,Z7008,Z3489,Z3489⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z5263 u32 32) u96 96),(R Z7674 u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z6155 u110 110),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u127 Z2841 127),Z6707,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3680,(R Z7120 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4222,(R (R Z7239 u82 82) u94 94),(R u65 Z129 65)⟩,⟨Z983,(R (R Z5607 u32 32) u96 96),(R Z7803 u44 44),Z983⟩,⟨Z2177,(R Z6306 u94 94),Z2177,Z2177⟩,⟨(R u63 Z3127 63),Z6821,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4881 u124 124),(R Z7392 u110 110),(R u79 Z331 79)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5899 u88 88),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6472,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6905 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z5091 u32 32) u96 96),(R Z7545 u88 88),(R u15 Z529 15)⟩,⟨(R Z1495 u94 94),Z6070,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2635 113),(R Z6614 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,(R Z7036 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z745 79),Z5311,(R (R Z7692 u44 44) u94 94),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6182 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u104 Z2891 104),Z6728,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3739,(R Z7143 u118 118),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3797,Z7171,(R u1 Z18 1)⟩,⟨(R u79 Z788 79),(R (R (R Z5372 u22 22) u32 32) u96 96),(R (R Z7727 u94 94) u110 110),(R u79 Z788 79)⟩,⟨(R u104 Z2064 104),(R (R Z6216 u44 44) u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2966,(R Z6754 u82 82),Z2966,Z2966⟩⟩,⟨⟨Z194,(R (R Z4536 u32 32) u96 96),(R (R Z7263 u82 82) u118 118),Z194⟩,⟨(R Z1044 u22 22),(R (R Z5735 u32 32) u96 96),(R (R Z7845 u44 44) u110 110),(R Z1044 u22 22)⟩,⟨Z2236,(R Z6362 u88 88),Z2236,Z2236⟩,⟨Z3192,(R Z6844 u110 110),Z3192,Z3192⟩⟩,⟨⟨Z390,(R (R Z4945 u22 22) u76 76),(R Z7464 u110 110),Z390⟩,⟨(R u90 Z1324 90),(R Z5987 u94 94),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2524 49),(R (R Z6528 u94 94) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,(R Z6951 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z622 15),Z5177,(R Z7595 u118 118),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6103 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2701 49),Z6670,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3598,Z7067,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R (R Z7200 u82 82) u118 118),(R u1 Z36 1)⟩,⟨Z938,(R Z5408 u22 22),Z7756,Z938⟩,⟨Z2112,Z6246,Z2112,Z2112⟩,⟨(R u90 Z3009 90),(R Z6777 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z244,Z4767,(R (R Z7289 u82 82) u110 110),Z244⟩,⟨Z1075,(R (R (R Z5752 u32 32) u96 96) u124 124),Z1075,Z1075⟩,⟨Z2319,(R (R Z6395 u88 88) u118 118),Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R Z6870 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5007 u32 32) u76 76) u96 96),(R (R Z7507 u44 44) u88 88),(R u65 Z449 65)⟩,⟨Z1371,Z6019,Z1371,Z1371⟩,⟨(R u49 Z2542 49),Z6559,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3439,Z6981,Z3439,Z3439⟩⟩,⟨⟨Z688,(R Z5202 u22 22),Z7651,Z688⟩,⟨Z1808,Z6132,Z1808,Z1808⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6688 u44 44),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3651,(R Z7107 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3881,(R (R Z7225 u82 82) u118 118),(R Z87 u82 82)⟩,⟨Z970,(R (R Z5461 u32 32) u96 96),(R Z7782 u44 44),Z970⟩,⟨Z2153,(R Z6280 u110 110),Z2153,Z2153⟩,⟨(R Z3068 u124 124),(R (R Z6802 u88 88) u110 110),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4827 u32 32) u96 96),(R (R Z7348 u44 44) u94 94),(R u102 Z288 102)⟩,⟨Z1154,Z5856,Z1154,Z1154⟩,⟨Z2360,(R Z6436 u110 110),Z2360,Z2360⟩,⟨(R u127 Z3259 127),Z6889,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z5062 u32 32) u96 96),(R Z7528 u88 88),(R u90 Z502 90)⟩,⟨(R u90 Z1422 90),(R Z6047 u88 88),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2596 49),Z6590,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,Z7015,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5267 u32 32) u96 96),(R Z7679 u44 44),(R u15 Z727 15)⟩,⟨Z1885,(R Z6162 u118 118),Z1885,Z1885⟩,⟨(R u127 Z2850 127),Z6713,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3688,(R Z7125 u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z146,(R (R (R Z4270 u22 22) u32 32) u96 96),(R (R (R Z7244 u82 82) u94 94) u110 110),Z146⟩,⟨Z987,Z5649,(R (R Z7810 u44 44) u118 118),Z987⟩,⟨(R Z2184 u110 110),Z6314,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u127 Z3152 127),Z6826,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4897,(R Z7399 u88 88),(R u79 Z341 79)⟩,⟨Z1235,Z5943,Z1235,Z1235⟩,⟨Z2454,Z6482,Z2454,Z2454⟩,⟨Z3317,(R (R Z6912 u44 44) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z555 79),Z5123,(R (R Z7555 u88 88) u118 118),(R u79 Z555 79)⟩,⟨Z1510,Z6080,Z1510,Z1510⟩,⟨Z2652,Z6619,Z2652,Z2652⟩,⟨Z3545,(R (R Z7042 u82 82) u94 94),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z749 79),(R Z5324 u22 22),(R Z7696 u94 94),(R u79 Z749 79)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z6189 u82 82) u94 94),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u49 Z2920 49),(R Z6734 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3747,Z7149,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3814,(R (R Z7177 u82 82) u94 94),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5394 u22 22),Z7733,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6222 u82 82),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2977,(R (R Z6759 u44 44) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4546 u32 32) u96 96) u124 124),(R (R Z7270 u82 82) u118 118),(R u1 Z207 1)⟩,⟨Z1051,(R (R Z5740 u32 32) u96 96),(R (R Z7849 u110 110) u118 118),Z1051⟩,⟨Z2241,(R Z6367 u88 88),Z2241,Z2241⟩,⟨Z3197,Z6848,Z3197,Z3197⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4950 u22 22) u76 76) u124 124),(R Z7486 u118 118),(R Z400 u88 88)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5995,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2528 113),Z6538,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z6956 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z646 79),Z5184,(R (R Z7638 u44 44) u94 94),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6108,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z6674 u44 44) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R Z7083 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R (R Z7205 u82 82) u88 88),(R u1 Z40 1)⟩,⟨Z949,(R (R Z5413 u22 22) u124 124),(R Z7760 u44 44),Z949⟩,⟨Z2130,Z6256,Z2130,Z2130⟩,⟨Z3018,Z6787,Z3018,Z3018⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4786 u22 22),(R Z7308 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5824,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2341,(R Z6400 u88 88),Z2341,Z2341⟩,⟨(R u63 Z3247 63),(R (R Z6874 u44 44) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z459,(R (R (R Z5011 u32 32) u76 76) u96 96),(R Z7511 u88 88),Z459⟩,⟨Z1382,Z6027,Z1382,Z1382⟩,⟨(R u49 Z2546 49),Z6566,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R (R Z6990 u94 94) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z692,(R (R Z5206 u22 22) u124 124),Z7657,Z692⟩,⟨(R Z1813 u100 100),Z6139,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2811 63),(R (R Z6695 u110 110) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3658,Z7112,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3930 u32 32) u96 96),(R Z7230 u82 82),(R u1 Z104 1)⟩,⟨Z974,(R (R Z5587 u32 32) u96 96),(R (R Z7789 u44 44) u118 118),Z974⟩,⟨(R Z2159 u44 44),(R Z6286 u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3092 u44 44),Z6806,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4851 u32 32) u96 96),Z7354,(R u102 Z292 102)⟩,⟨(R Z1177 u88 88),Z5865,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2369 u38 38),Z6448,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3263 127),Z6893,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z5073 u22 22),(R (R Z7535 u88 88) u110 110),(R Z507 u76 76)⟩,⟨Z1454,Z6054,Z1454,Z1454⟩,⟨(R u49 Z2610 49),(R Z6596 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3503,(R (R Z7027 u44 44) u110 110),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z732 15),Z5295,(R (R Z7683 u110 110) u118 118),(R u15 Z732 15)⟩,⟨(R Z1894 u38 38),Z6168,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2863,(R Z6717 u88 88),Z2863,Z2863⟩,⟨Z3703,(R Z7132 u44 44),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4290 u22 22),(R Z7248 u82 82),(R u36 Z159 36)⟩,⟨Z994,(R (R Z5660 u32 32) u96 96),(R Z7815 u118 118),Z994⟩,⟨(R Z2188 u110 110),(R Z6335 u110 110),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 Z3163 127),(R Z6830 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z349,(R (R (R Z4910 u32 32) u76 76) u96 96),(R (R Z7407 u88 88) u110 110),Z349⟩,⟨(R Z1260 u26 26),Z5958,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2478 u40 40),Z6492,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3322,Z6920,Z3322,Z3322⟩⟩,⟨⟨Z568,(R (R Z5143 u32 32) u96 96),(R (R (R Z7559 u44 44) u88 88) u118 118),Z568⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R Z6087 u110 110),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u36 Z2666 36),Z6626,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3555,(R Z7047 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z753 79),(R Z5345 u22 22),(R (R Z7703 u94 94) u118 118),(R u79 Z753 79)⟩,⟨(R Z1998 u40 40),(R Z6195 u82 82),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2932 49),Z6739,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3759,(R Z7159 u110 110),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R Z7164 u44 44),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R (R (R Z5365 u22 22) u32 32) u96 96),(R (R Z7710 u94 94) u118 118),(R u15 Z759 15)⟩,⟨(R u104 Z2009 104),(R Z6202 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2952 113),Z6745,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z179,(R (R Z4326 u32 32) u96 96),(R Z7254 u82 82),Z179⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5726 u32 32) u96 96),(R Z7837 u110 110),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2212 u44 44),Z6347,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,(R Z6836 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z367,(R (R Z4921 u22 22) u76 76),(R Z7434 u94 94),Z367⟩,⟨(R u90 Z1268 90),(R Z5964 u82 82),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2509 49),(R (R Z6514 u44 44) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,Z6931,Z3352,Z3352⟩⟩,⟨⟨(R Z588 u44 44),Z5165,(R (R Z7564 u88 88) u118 118),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6094 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6658 u110 110),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3572,(R Z7052 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,(R Z7185 u82 82),(R u65 Z27 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5400 u22 22),(R Z7743 u44 44),(R (R Z885 u22 22) u26 26)⟩,⟨Z2102,(R Z6230 u82 82),Z2102,Z2102⟩,⟨(R Z2989 u26 26),(R Z6765 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4701 u124 124),(R Z7282 u82 82),(R u65 Z226 65)⟩,⟨Z1059,(R (R (R Z5745 u32 32) u96 96) u124 124),Z1059,Z1059⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z6382 u44 44) u88 88),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R (R Z3226 u94 94) u110 110),Z6857,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z429,(R Z4965 u76 76),(R (R Z7497 u88 88) u110 110),Z429⟩,⟨Z1349,(R Z6010 u44 44),Z1349,Z1349⟩,⟨(R u113 Z2533 113),Z6548,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,Z6973,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z658 79),Z5189,Z7643,(R u79 Z658 79)⟩,⟨(R Z1762 u100 100),Z6118,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2750 u118 118),(R Z6680 u44 44),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3639,(R Z7089 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R (R (R Z7211 u82 82) u88 88) u110 110),(R u1 Z45 1)⟩,⟨Z961,(R (R Z5432 u32 32) u96 96),(R Z7765 u110 110),Z961⟩,⟨Z2136,Z6270,Z2136,Z2136⟩,⟨(R u63 Z3036 63),(R Z6794 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4795 u22 22),(R Z7332 u94 94),(R u102 Z277 102)⟩,⟨Z1132,Z5839,Z1132,Z1132⟩,⟨Z2347,Z6412,Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R (R Z6879 u110 110) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z5049 u76 76) u124 124),(R (R (R Z7520 u88 88) u94 94) u118 118),(R Z482 u26 26)⟩,⟨Z1392,(R Z6035 u82 82),Z1392,Z1392⟩,⟨(R u49 Z2551 49),Z6578,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,(R Z7004 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z708,(R (R Z5247 u32 32) u96 96),(R Z7665 u118 118),Z708⟩,⟨(R u36 Z1822 36),(R Z6150 u44 44),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2834 127),(R Z6702 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3666,Z7117,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4148 u32 32) u96 96),(R (R Z7236 u82 82) u118 118),(R u65 Z126 65)⟩,⟨Z980,(R (R Z5604 u32 32) u96 96),(R Z7794 u118 118),Z980⟩,⟨Z2171,Z6291,Z2171,Z2171⟩,⟨Z3124,(R Z6818 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4857 u32 32) u96 96) u124 124),(R Z7373 u110 110),(R u15 Z309 15)⟩,⟨Z1189,(R Z5872 u124 124),Z1189,Z1189⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6458,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),Z6900,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5083 u22 22),(R (R Z7541 u44 44) u88 88),(R u15 Z519 15)⟩,⟨Z1491,Z6066,Z1491,Z1491⟩,⟨(R u113 Z2632 113),(R Z6610 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R (R Z7032 u110 110) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z742 79),Z5306,(R Z7688 u94 94),(R u79 Z742 79)⟩,⟨(R u102 Z1906 102),(R Z6176 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2883 u40 40),Z6725,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3719,(R Z7140 u44 44),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R (R Z7168 u110 110) u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R (R (R Z5369 u22 22) u32 32) u96 96),(R (R Z7724 u44 44) u94 94),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6212 u82 82),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2958 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4524 u32 32) u96 96),(R (R Z7260 u44 44) u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1021 u88 88),(R (R (R Z5730 u32 32) u96 96) u124 124),(R Z7842 u118 118),(R Z1021 u88 88)⟩,⟨Z2219,(R Z6354 u88 88),Z2219,Z2219⟩,⟨Z3186,Z6840,Z3186,Z3186⟩⟩,⟨⟨Z380,(R Z4932 u76 76),(R Z7451 u118 118),Z380⟩,⟨Z1287,Z5982,Z1287,Z1287⟩,⟨(R u49 Z2514 49),(R Z6522 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,(R Z6947 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z618,Z5171,(R Z7578 u94 94),Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6099,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6663,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3589,Z7060,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R Z7192 u82 82),(R u65 Z31 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5405 u22 22),Z7747,(R (R Z889 u22 22) u26 26)⟩,⟨Z2108,(R Z6238 u88 88),Z2108,Z2108⟩,⟨(R u90 Z2998 90),(R Z6774 u44 44),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4757 u32 32) u96 96),(R (R Z7286 u44 44) u82 82),(R u65 Z237 65)⟩,⟨Z1071,(R (R Z5749 u32 32) u96 96),Z1071,Z1071⟩,⟨Z2300,(R (R Z6388 u88 88) u110 110),Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R Z6861 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5004 u32 32) u76 76) u96 96),(R Z7503 u88 88),(R u65 Z441 65)⟩,⟨Z1367,(R Z6015 u110 110),Z1367,Z1367⟩,⟨(R u113 Z2538 113),(R Z6555 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,(R Z6978 u110 110),Z3434,Z3434⟩⟩,⟨⟨Z671,(R Z5195 u22 22),(R Z7648 u110 110),Z671⟩,⟨(R u36 Z1772 36),(R Z6128 u94 94),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2775 u22 22),(R (R Z6684 u44 44) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3645,(R (R Z7093 u88 88) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R (R Z7216 u82 82) u94 94),(R u65 Z66 65)⟩,⟨Z966,(R (R Z5457 u32 32) u96 96),(R Z7771 u44 44),Z966⟩,⟨Z2144,(R Z6276 u44 44),Z2144,Z2144⟩,⟨(R u127 Z3061 127),(R Z6798 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z284,(R (R Z4802 u32 32) u96 96),(R Z7339 u110 110),Z284⟩,⟨Z1142,(R Z5848 u124 124),Z1142,Z1142⟩,⟨Z2354,(R Z6432 u44 44),Z2354,Z2354⟩,⟨(R u127 Z3256 127),(R Z6883 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z5053 u76 76),(R Z7525 u88 88),(R u90 Z491 90)⟩,⟨Z1403,Z6040,Z1403,Z1403⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6586 u110 110),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3491,Z7010,Z3491,Z3491⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R (R Z5264 u32 32) u96 96),(R Z7676 u118 118),(R (R Z721 u94 94) u110 110)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6156 u110 110),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u127 Z2846 127),(R Z6710 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3683,(R Z7122 u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4230,(R (R Z7240 u82 82) u94 94),(R u65 Z130 65)⟩,⟨Z984,Z5628,(R Z7804 u110 110),Z984⟩,⟨Z2178,Z6310,Z2178,Z2178⟩,⟨(R u63 Z3128 63),Z6823,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4888,(R Z7394 u110 110),(R u79 Z334 79)⟩,⟨(R (R Z1204 u22 22) u32 32),Z5907,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6474 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5095,(R (R Z7552 u44 44) u88 88),(R u15 Z531 15)⟩,⟨(R Z1496 u94 94),Z6071,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2636 113),(R Z6615 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z7037 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z746 79),(R Z5312 u124 124),(R (R Z7693 u94 94) u110 110),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6184 u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u104 Z2902 104),(R Z6729 u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3742,Z7144,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R Z7172 u118 118),(R u65 Z19 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5390 u22 22),(R (R (R Z7728 u94 94) u110 110) u118 118),(R (R Z810 u76 76) u96 96)⟩,⟨(R u104 Z2065 104),(R (R Z6218 u82 82) u110 110),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2968,(R Z6755 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4538 u32 32) u96 96),(R Z7264 u82 82),(R u1 Z199 1)⟩,⟨(R Z1045 u22 22),(R (R (R Z5736 u32 32) u96 96) u124 124),(R (R Z7846 u44 44) u118 118),(R Z1045 u22 22)⟩,⟨Z2237,(R Z6363 u88 88),Z2237,Z2237⟩,⟨Z3194,Z6845,Z3194,Z3194⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4946 u22 22) u76 76),Z7467,(R u104 Z392 104)⟩,⟨(R u90 Z1330 90),Z5990,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2525 113),Z6534,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,(R Z6953 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z630 15),Z5178,Z7602,(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6104 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z6671,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3601,Z7070,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,(R (R Z7202 u82 82) u88 88),(R u1 Z37 1)⟩,⟨Z940,(R Z5409 u22 22),(R Z7757 u118 118),Z940⟩,⟨Z2113,(R Z6250 u94 94),Z2113,Z2113⟩,⟨(R u90 Z3010 90),Z6778,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z247,(R Z4768 u22 22),(R (R Z7290 u82 82) u118 118),Z247⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z5818,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2338,(R (R Z6396 u88 88) u118 118),Z2338,Z2338⟩,⟨(R u63 Z3239 63),Z6871,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5008 u32 32) u76 76) u96 96),(R (R Z7508 u88 88) u110 110),(R u65 Z450 65)⟩,⟨Z1375,(R Z6022 u118 118),Z1375,Z1375⟩,⟨(R u49 Z2543 49),(R Z6562 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,(R Z6984 u94 94),Z3451,Z3451⟩⟩,⟨⟨Z689,(R Z5203 u22 22),Z7652,Z689⟩,⟨Z1809,Z6134,Z1809,Z1809⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6690 u110 110),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3652,Z7108,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R (R Z7227 u82 82) u94 94),Z88⟩,⟨Z971,(R (R (R Z5462 u32 32) u96 96) u124 124),Z7786,Z971⟩,⟨Z2154,Z6282,Z2154,Z2154⟩,⟨Z3073,(R Z6803 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u102 Z289 102),Z4832,(R (R Z7349 u94 94) u110 110),(R u102 Z289 102)⟩,⟨Z1167,Z5861,Z1167,Z1167⟩,⟨Z2361,Z6438,Z2361,Z2361⟩,⟨(R u127 Z3260 127),(R Z6890 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z503,Z5068,(R (R Z7529 u88 88) u118 118),Z503⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z6048 u88 88),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2597 49),Z6591,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R Z7023 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z728 15),Z5285,(R (R Z7680 u44 44) u118 118),(R u15 Z728 15)⟩,⟨Z1886,(R Z6163 u118 118),Z1886,Z1886⟩,⟨(R u127 Z2852 127),(R Z6714 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3697,(R (R Z7126 u94 94) u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z152,(R (R (R Z4271 u22 22) u32 32) u96 96),(R (R Z7245 u82 82) u94 94),Z152⟩,⟨Z988,(R (R Z5655 u32 32) u96 96),(R Z7811 u44 44),Z988⟩,⟨(R Z2185 u110 110),(R Z6330 u44 44),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 Z3153 127),(R Z6827 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4900,(R Z7401 u88 88),(R u79 Z343 79)⟩,⟨(R Z1256 u26 26),Z5954,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6483,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3318,(R (R Z6913 u82 82) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5127 u32 32) u96 96),(R Z7556 u88 88),(R u79 Z556 79)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R Z6083 u44 44),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R u36 Z2655 36),(R Z6622 u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3546,(R Z7043 u82 82),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5325 u22 22) u124 124),(R (R Z7700 u44 44) u94 94),(R u79 Z750 79)⟩,⟨Z1977,(R (R Z6190 u82 82) u94 94),Z1977,Z1977⟩,⟨(R u49 Z2921 49),Z6736,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3749,(R Z7150 u118 118),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R Z7178 u82 82),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5395 u22 22) u124 124),(R Z7736 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2076 104),(R Z6223 u82 82),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2979,(R (R Z6760 u82 82) u110 110),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4548 u32 32) u96 96) u124 124),(R Z7271 u82 82),(R u1 Z211 1)⟩,⟨Z1052,(R (R (R Z5741 u32 32) u96 96) u124 124),(R Z7850 u110 110),Z1052⟩,⟨Z2269,(R Z6368 u88 88),Z2269,Z2269⟩,⟨Z3200,(R Z6851 u44 44),Z3200,Z3200⟩⟩,⟨⟨Z406,(R (R Z4951 u22 22) u76 76),(R Z7489 u88 88),Z406⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5998,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u113 Z2529 113),Z6539,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R (R Z6957 u88 88) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z647 79),(R Z5185 u124 124),(R (R Z7639 u94 94) u110 110),(R u79 Z647 79)⟩,⟨Z1712,Z6110,Z1712,Z1712⟩,⟨(R u113 Z2739 113),(R (R Z6675 u44 44) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,(R (R Z7084 u88 88) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R (R Z7206 u82 82) u88 88),(R u1 Z41 1)⟩,⟨Z950,(R Z5414 u22 22),(R (R Z7761 u44 44) u118 118),Z950⟩,⟨Z2131,Z6259,Z2131,Z2131⟩,⟨(R u63 Z3019 63),(R Z6788 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4788 u22 22) u32 32) u96 96),(R Z7310 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5828,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R Z2342 u110 110),Z6402,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3248 127),(R Z6875 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z470,(R Z5032 u76 76),(R (R Z7512 u88 88) u94 94),Z470⟩,⟨Z1383,Z6030,Z1383,Z1383⟩,⟨(R u49 Z2547 49),Z6567,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,Z6992,Z3458,Z3458⟩⟩,⟨⟨Z693,(R Z5207 u22 22),(R Z7658 u118 118),Z693⟩,⟨(R Z1814 u100 100),Z6140,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2814 63),(R (R Z6696 u110 110) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3660,(R Z7113 u44 44),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4005 u32 32) u96 96),(R Z7232 u82 82),(R u65 Z115 65)⟩,⟨Z975,Z5597,(R Z7790 u44 44),Z975⟩,⟨Z2164,(R Z6287 u118 118),Z2164,Z2164⟩,⟨(R Z3094 u44 44),Z6808,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4852 u32 32) u96 96),(R Z7357 u44 44),(R u102 Z293 102)⟩,⟨(R Z1179 u88 88),Z5867,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2370 u38 38),(R Z6450 u94 94),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3264,Z6895,Z3264,Z3264⟩⟩,⟨⟨Z512,(R (R (R Z5077 u22 22) u32 32) u96 96),(R Z7536 u88 88),Z512⟩,⟨Z1470,Z6056,Z1470,Z1470⟩,⟨(R u113 Z2621 113),Z6598,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,(R Z7028 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z734 15),Z5298,(R Z7684 u110 110),(R u15 Z734 15)⟩,⟨(R Z1896 u38 38),(R Z6170 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2872,Z6719,Z2872,Z2872⟩,⟨Z3704,(R Z7133 u110 110),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4301 u22 22),(R Z7249 u82 82),(R u36 Z160 36)⟩,⟨Z1004,(R (R (R Z5661 u32 32) u96 96) u124 124),(R Z7817 u118 118),Z1004⟩,⟨Z2189,(R Z6336 u110 110),Z2189,Z2189⟩,⟨(R u127 Z3164 127),(R Z6831 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z353,(R Z4916 u76 76),(R Z7408 u88 88),Z353⟩,⟨(R u90 Z1262 90),Z5959,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6494 u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3323,Z6922,Z3323,Z3323⟩⟩,⟨⟨Z573,(R (R Z5144 u32 32) u96 96),(R (R Z7560 u44 44) u88 88),Z573⟩,⟨Z1553,(R Z6088 u110 110),Z1553,Z1553⟩,⟨(R u36 Z2667 36),Z6627,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3557,(R (R Z7048 u44 44) u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z754 79),(R Z5348 u22 22),(R Z7704 u94 94),(R u79 Z754 79)⟩,⟨(R Z2001 u40 40),(R Z6196 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2940 113),Z6740,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3760,Z7160,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3765,(R (R Z7165 u44 44) u118 118),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R (R (R Z5366 u22 22) u32 32) u96 96),(R (R Z7718 u44 44) u94 94),(R u15 Z760 15)⟩,⟨(R u104 Z2010 104),(R Z6203 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2953 113),(R Z6746 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4328 u32 32) u96 96),(R (R Z7255 u82 82) u118 118),(R Z188 u76 76)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5727 u32 32) u96 96),(R (R Z7838 u110 110) u118 118),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2214 u44 44),Z6348,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3182,(R (R Z6837 u94 94) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R Z375 u40 40),(R Z4924 u76 76),(R (R Z7439 u44 44) u94 94),(R Z375 u40 40)⟩,⟨(R u90 Z1271 90),Z5966,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2510 49),(R (R Z6516 u44 44) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3355,Z6940,Z3355,Z3355⟩⟩,⟨⟨(R Z589 u44 44),Z5166,(R Z7565 u88 88),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6095 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2695 u124 124),(R Z6659 u110 110),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3575,(R Z7054 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R (R Z7186 u82 82) u118 118),(R u65 Z28 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z5401 u22 22) u124 124),(R Z7744 u110 110),(R (R Z886 u22 22) u26 26)⟩,⟨Z2104,(R Z6231 u82 82),Z2104,Z2104⟩,⟨(R Z2990 u26 26),Z6767,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4735 u22 22) u76 76),(R (R (R Z7283 u44 44) u82 82) u110 110),(R u65 Z227 65)⟩,⟨Z1063,(R (R Z5746 u32 32) u96 96),Z1063,Z1063⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z6384 u44 44) u88 88),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),(R Z6858 u44 44),(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4980 u32 32) u76 76) u96 96),(R (R Z7499 u88 88) u118 118),(R u65 Z434 65)⟩,⟨Z1355,(R Z6011 u44 44),Z1355,Z1355⟩,⟨(R u113 Z2534 113),(R Z6551 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,Z6974,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z659 79),Z5191,Z7644,(R u79 Z659 79)⟩,⟨Z1765,Z6122,Z1765,Z1765⟩,⟨Z2755,(R (R Z6681 u44 44) u118 118),Z2755,Z2755⟩,⟨Z3641,(R (R Z7090 u44 44) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R (R Z7212 u82 82) u88 88),(R u65 Z62 65)⟩,⟨Z963,Z5439,(R Z7766 u118 118),Z963⟩,⟨Z2141,Z6271,Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R (R Z6795 u88 88) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z281,(R Z4796 u22 22),Z7333,Z281⟩,⟨Z1133,Z5843,Z1133,Z1133⟩,⟨Z2349,Z6415,Z2349,Z2349⟩,⟨(R u127 Z3253 127),(R Z6880 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z5050 u76 76),(R (R Z7521 u88 88) u94 94),(R Z483 u26 26)⟩,⟨Z1393,(R Z6036 u82 82),Z1393,Z1393⟩,⟨(R u113 Z2569 113),Z6579,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,(R Z7005 u110 110),Z3467,Z3467⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5260 u32 32) u96 96),Z7666,(R Z718 u94 94)⟩,⟨(R u36 Z1828 36),(R Z6151 u44 44),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2837 127),(R Z6703 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3668,(R Z7118 u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4202,(R Z7237 u82 82),(R u65 Z127 65)⟩,⟨Z981,(R (R Z5605 u32 32) u96 96),Z7795,Z981⟩,⟨Z2172,Z6292,Z2172,Z2172⟩,⟨(R u63 Z3125 63),Z6819,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4858 u32 32) u96 96),Z7387,(R u15 Z320 15)⟩,⟨Z1192,Z5879,Z1192,Z1192⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6459,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6901 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z5084 u22 22),(R (R Z7542 u88 88) u110 110),(R u15 Z524 15)⟩,⟨Z1493,Z6067,Z1493,Z1493⟩,⟨(R u113 Z2633 113),(R Z6611 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3522,(R Z7034 u118 118),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z743 79),Z5307,(R Z7689 u94 94),(R u79 Z743 79)⟩,⟨Z1911,(R (R Z6178 u82 82) u88 88),Z1911,Z1911⟩,⟨(R Z2884 u40 40),(R Z6726 u44 44),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3721,(R Z7141 u110 110),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R Z7169 u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R (R (R Z5370 u22 22) u32 32) u96 96),(R (R (R Z7725 u44 44) u94 94) u118 118),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z6214 u44 44) u82 82),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2961,(R Z6752 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4528 u32 32) u96 96),(R (R Z7261 u82 82) u110 110),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5731 u32 32) u96 96),(R (R Z7843 u44 44) u110 110),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2223,(R Z6356 u88 88),Z2223,Z2223⟩,⟨Z3189,Z6842,Z3189,Z3189⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4937 u22 22) u76 76),Z7458,(R u104 Z383 104)⟩,⟨(R u90 Z1317 90),Z5983,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u49 Z2518 49),(R (R Z6526 u94 94) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3376,(R (R Z6948 u88 88) u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z619 15),Z5173,Z7588,(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6100,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6667 u118 118),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3595,(R Z7064 u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R (R Z7197 u44 44) u82 82),(R u65 Z34 65)⟩,⟨Z917,(R (R Z5406 u22 22) u124 124),(R Z7754 u44 44),Z917⟩,⟨Z2109,Z6242,Z2109,Z2109⟩,⟨(R u90 Z3001 90),(R Z6775 u110 110),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z238 65),Z4763,(R (R Z7287 u82 82) u110 110),(R u65 Z238 65)⟩,⟨Z1072,(R (R (R Z5750 u32 32) u96 96) u124 124),Z1072,Z1072⟩,⟨Z2312,(R Z6390 u88 88),Z2312,Z2312⟩,⟨(R u63 Z3234 63),Z6862,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5005 u32 32) u76 76) u96 96),(R Z7504 u88 88),(R u65 Z446 65)⟩,⟨Z1369,(R Z6016 u110 110),Z1369,Z1369⟩,⟨(R u113 Z2540 113),(R Z6556 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3436,Z6979,Z3436,Z3436⟩⟩,⟨⟨Z676,(R (R (R Z5197 u22 22) u32 32) u96 96),Z7649,Z676⟩,⟨(R u36 Z1774 36),Z6130,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6686 u44 44),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3647,(R Z7094 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R (R Z7222 u44 44) u82 82),(R u65 Z68 65)⟩,⟨Z967,(R (R Z5458 u32 32) u96 96),Z7773,Z967⟩,⟨Z2145,(R Z6278 u110 110),Z2145,Z2145⟩,⟨(R u127 Z3062 127),(R Z6800 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4811 u124 124),Z7340,(R u102 Z286 102)⟩,⟨Z1151,Z5849,Z1151,Z1151⟩,⟨Z2355,(R Z6434 u110 110),Z2355,Z2355⟩,⟨(R u127 Z3257 127),(R Z6884 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z492,(R (R Z5054 u76 76) u124 124),(R (R Z7526 u44 44) u88 88),Z492⟩,⟨Z1404,Z6042,Z1404,Z1404⟩,⟨Z2594,(R Z6587 u110 110),Z2594,Z2594⟩,⟨Z3493,(R Z7012 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R (R Z5265 u32 32) u96 96),Z7677,(R (R Z722 u94 94) u110 110)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z6159,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u127 Z2847 127),(R Z6711 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3684,(R (R Z7123 u44 44) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,(R Z4262 u22 22),(R (R Z7242 u82 82) u94 94),Z139⟩,⟨Z985,Z5643,(R (R Z7808 u44 44) u110 110),Z985⟩,⟨Z2182,Z6311,Z2182,Z2182⟩,⟨(R u63 Z3136 63),(R Z6824 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4892 u124 124),(R Z7395 u118 118),(R u79 Z335 79)⟩,⟨(R Z1205 u22 22),Z5915,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6476 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),(R Z6908 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5116 u32 32) u96 96),(R (R Z7553 u88 88) u110 110),(R u79 Z550 79)⟩,⟨(R Z1497 u94 94),Z6078,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2645,(R Z6616 u110 110),Z2645,Z2645⟩,⟨Z3542,(R (R Z7039 u82 82) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5316 u22 22) u32 32) u96 96),(R Z7694 u94 94),(R u79 Z747 79)⟩,⟨(R u102 Z1957 102),(R Z6186 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6730,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3745,(R Z7147 u44 44),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R (R Z7174 u82 82) u88 88),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5392 u22 22),(R (R Z7730 u94 94) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z6219 u82 82) u110 110),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2971,(R Z6756 u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4540 u32 32) u96 96),(R (R Z7267 u44 44) u82 82),(R u1 Z200 1)⟩,⟨(R Z1046 u22 22),(R (R Z5737 u32 32) u96 96),(R Z7847 u44 44),(R Z1046 u22 22)⟩,⟨Z2238,(R Z6364 u88 88),Z2238,Z2238⟩,⟨Z3195,(R Z6846 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4948 u22 22) u76 76),Z7478,(R u104 Z394 104)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5991,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u113 Z2526 113),Z6535,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,(R (R Z6954 u44 44) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z634 15),Z5182,(R Z7633 u94 94),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6106,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6672,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3602,(R Z7071 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3849,(R (R Z7203 u82 82) u88 88),(R u1 Z38 1)⟩,⟨Z941,(R Z5411 u22 22),Z7758,Z941⟩,⟨Z2115,Z6254,Z2115,Z2115⟩,⟨(R u90 Z3011 90),(R Z6779 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z249,(R (R Z4773 u32 32) u96 96),(R Z7291 u82 82),Z249⟩,⟨(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),Z5819,(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118)⟩,⟨Z2339,(R Z6398 u88 88),Z2339,Z2339⟩,⟨(R u63 Z3241 63),(R Z6872 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5009 u32 32) u76 76) u96 96),(R Z7509 u88 88),(R u65 Z452 65)⟩,⟨Z1376,(R Z6023 u118 118),Z1376,Z1376⟩,⟨(R u49 Z2544 49),(R Z6563 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R (R Z6987 u44 44) u94 94),Z3452,Z3452⟩⟩,⟨⟨Z690,(R Z5204 u22 22),(R Z7655 u44 44),Z690⟩,⟨Z1811,Z6135,Z1811,Z1811⟩,⟨Z2806,(R Z6691 u110 110),Z2806,Z2806⟩,⟨Z3654,Z7109,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R Z7228 u82 82),(R u1 Z91 1)⟩,⟨Z972,(R (R Z5463 u32 32) u96 96),(R (R Z7787 u44 44) u110 110),Z972⟩,⟨Z2155,Z6283,Z2155,Z2155⟩,⟨Z3082,(R (R Z6804 u88 88) u118 118),Z3082,Z3082⟩⟩,⟨⟨Z290,(R Z4836 u124 124),(R Z7350 u94 94),Z290⟩,⟨Z1168,Z5863,Z1168,Z1168⟩,⟨Z2364,Z6439,Z2364,Z2364⟩,⟨(R u127 Z3261 127),Z6891,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u90 Z504 90),Z5069,(R Z7530 u88 88),(R u90 Z504 90)⟩,⟨Z1447,Z6050,Z1447,Z1447⟩,⟨(R u49 Z2598 49),(R Z6594 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R Z7025 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z730 15),Z5287,(R Z7681 u44 44),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),(R Z6164 u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2855,Z6715,Z2855,Z2855⟩,⟨Z3699,Z7128,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R (R Z4272 u22 22) u32 32) u96 96),(R (R (R Z7246 u82 82) u94 94) u118 118),(R u36 Z156 36)⟩,⟨Z989,(R (R Z5656 u32 32) u96 96),(R Z7812 u110 110),Z989⟩,⟨Z2186,(R Z6332 u44 44),Z2186,Z2186⟩,⟨(R u127 Z3154 127),Z6828,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4903 u124 124),(R Z7405 u88 88),(R u79 Z344 79)⟩,⟨(R Z1257 u26 26),Z5955,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6487 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3320,(R (R Z6915 u82 82) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5140 u32 32) u96 96),(R (R (R Z7557 u44 44) u88 88) u110 110),(R u79 Z557 79)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R Z6084 u44 44),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u36 Z2664 36),(R Z6623 u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3547,(R Z7044 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z751 79),(R Z5326 u22 22),(R (R Z7701 u94 94) u110 110),(R u79 Z751 79)⟩,⟨Z1989,(R (R Z6191 u82 82) u94 94),Z1989,Z1989⟩,⟨(R u49 Z2926 49),(R Z6737 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3756,Z7151,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R Z7179 u82 82),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5397 u22 22),(R Z7737 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z6226 u82 82) u118 118),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2986,(R Z6761 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4549 u32 32) u96 96),(R (R Z7278 u44 44) u82 82),(R u1 Z213 1)⟩,⟨Z1053,(R (R Z5742 u32 32) u96 96),(R (R Z7851 u110 110) u118 118),Z1053⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6370 u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3201,(R Z6852 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4955 u32 32) u76 76) u96 96),(R Z7491 u88 88),(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5999,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u113 Z2530 113),Z6540,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3403,(R Z6958 u88 88),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z648 79),Z5186,(R Z7640 u94 94),(R u79 Z648 79)⟩,⟨(R u36 Z1727 36),Z6112,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2743 113),(R (R Z6676 u44 44) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,(R Z7085 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R (R Z7207 u82 82) u88 88),(R u1 Z42 1)⟩,⟨Z951,(R (R Z5415 u22 22) u124 124),(R Z7762 u44 44),Z951⟩,⟨Z2133,Z6262,Z2133,Z2133⟩,⟨(R u63 Z3023 63),Z6790,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4791 u22 22),(R (R Z7315 u44 44) u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),Z5831,(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118)⟩,⟨(R Z2343 u110 110),Z6404,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3249 127),(R (R Z6876 u44 44) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z472,(R (R Z5034 u76 76) u124 124),(R (R (R Z7517 u44 44) u88 88) u94 94),Z472⟩,⟨Z1388,Z6031,Z1388,Z1388⟩,⟨(R u49 Z2548 49),Z6568,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,(R Z6996 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z694,(R (R Z5211 u32 32) u96 96),Z7659,Z694⟩,⟨(R Z1815 u100 100),Z6146,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2815 63),(R Z6698 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,(R Z7114 u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4007 u32 32) u96 96),(R (R Z7233 u44 44) u82 82),(R u65 Z116 65)⟩,⟨Z976,(R (R Z5600 u32 32) u96 96),(R Z7791 u110 110),Z976⟩,⟨Z2165,(R Z6288 u118 118),Z2165,Z2165⟩,⟨(R Z3095 u44 44),Z6809,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z294,(R (R Z4853 u32 32) u96 96),(R Z7360 u118 118),Z294⟩,⟨(R Z1180 u88 88),(R Z5868 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2372 u38 38),Z6454,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3265 63),(R Z6896 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z5080 u22 22),(R (R Z7537 u88 88) u118 118),(R u15 Z513 15)⟩,⟨Z1471,Z6062,Z1471,Z1471⟩,⟨(R u113 Z2622 113),Z6599,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3510,(R (R Z7029 u44 44) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z735 15),Z5300,(R Z7685 u118 118),(R u15 Z735 15)⟩,⟨(R u102 Z1899 102),(R Z6171 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2874,(R Z6720 u94 94),Z2874,Z2874⟩,⟨Z3706,Z7134,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4302 u22 22),(R Z7251 u82 82),(R u36 Z161 36)⟩,⟨Z1005,(R (R Z5662 u32 32) u96 96),(R (R Z7833 u44 44) u110 110),Z1005⟩,⟨Z2203,Z6338,Z2203,Z2203⟩,⟨(R u127 Z3165 127),(R Z6833 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z356,(R Z4917 u76 76),Z7424,Z356⟩,⟨(R u90 Z1264 90),Z5960,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u104 Z2497 104),(R Z6495 u94 94),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3324,Z6926,Z3324,Z3324⟩⟩,⟨⟨Z579,(R (R Z5145 u32 32) u96 96),(R (R Z7561 u88 88) u110 110),Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6090,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2669,Z6628,Z2669,Z2669⟩,⟨Z3559,(R (R Z7049 u82 82) u110 110),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z755 79),(R Z5349 u22 22),(R (R Z7707 u44 44) u94 94),(R u79 Z755 79)⟩,⟨(R Z2002 u40 40),(R Z6198 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2943 113),Z6742,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3761,(R Z7161 u118 118),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3769,(R Z7166 u44 44),(R u1 Z7 1)⟩,⟨(R u15 Z762 15),(R (R (R Z5367 u22 22) u32 32) u96 96),(R Z7720 u94 94),(R u15 Z762 15)⟩,⟨Z2015,(R Z6204 u82 82),Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z6747,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4428 u32 32) u96 96),(R Z7256 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5728 u32 32) u96 96),(R Z7839 u110 110),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2217,(R Z6350 u88 88),Z2217,Z2217⟩,⟨Z3183,(R Z6838 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R Z377 u40 40),(R (R (R Z4926 u32 32) u76 76) u96 96),(R Z7448 u44 44),(R Z377 u40 40)⟩,⟨Z1277,Z5967,Z1277,Z1277⟩,⟨(R u49 Z2511 49),(R (R Z6518 u94 94) u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,Z6945,Z3357,Z3357⟩⟩,⟨⟨(R Z590 u44 44),Z5167,(R (R Z7566 u88 88) u118 118),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6096 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2696 u100 100),(R Z6660 u110 110),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3578,Z7056,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R (R Z7188 u82 82) u88 88),(R u65 Z29 65)⟩,⟨(R Z887 u22 22),(R Z5402 u22 22),Z7745,(R Z887 u22 22)⟩,⟨Z2105,(R Z6232 u82 82),Z2105,Z2105⟩,⟨(R Z2991 u26 26),(R Z6768 u94 94),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4740 u32 32) u76 76) u96 96),(R (R Z7284 u44 44) u82 82),(R u65 Z232 65)⟩,⟨Z1064,(R (R Z5747 u32 32) u96 96),Z1064,Z1064⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z6386 u88 88) u110 110),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z6859 u110 110),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4989 u76 76) u124 124),(R (R Z7501 u88 88) u94 94),(R u65 Z437 65)⟩,⟨Z1364,(R Z6012 u44 44),Z1364,Z1364⟩,⟨(R u113 Z2536 113),(R Z6552 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3432,Z6976,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z660 79),(R Z5192 u124 124),Z7646,(R u79 Z660 79)⟩,⟨(R u36 Z1770 36),(R Z6126 u94 94),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2764,(R (R Z6682 u44 44) u118 118),Z2764,Z2764⟩,⟨Z3642,(R (R Z7091 u88 88) u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u65 Z63 65)⟩,⟨Z964,(R (R Z5443 u32 32) u96 96),Z7767,Z964⟩,⟨Z2142,Z6272,Z2142,Z2142⟩,⟨(R u127 Z3056 127),(R Z6796 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4797 u22 22) u124 124),Z7335,(R u102 Z282 102)⟩,⟨Z1135,(R Z5845 u124 124),Z1135,Z1135⟩,⟨Z2351,Z6416,Z2351,Z2351⟩,⟨(R u127 Z3254 127),(R Z6881 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z5051 u76 76),(R Z7522 u88 88),(R Z484 u26 26)⟩,⟨Z1394,Z6038,Z1394,Z1394⟩,⟨(R u113 Z2570 113),(R Z6583 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,(R Z7007 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z5261 u32 32) u96 96),(R Z7673 u44 44),(R Z719 u110 110)⟩,⟨(R u36 Z1834 36),(R Z6152 u44 44),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2840 127),Z6706,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3670,(R Z7119 u94 94),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4212 u32 32) u96 96),(R (R Z7238 u82 82) u94 94),(R u65 Z128 65)⟩,⟨Z982,(R (R (R Z5606 u32 32) u96 96) u124 124),(R Z7796 u118 118),Z982⟩,⟨Z2176,(R Z6294 u88 88),Z2176,Z2176⟩,⟨(R u63 Z3126 63),Z6820,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4879,(R Z7389 u44 44),(R u79 Z328 79)⟩,⟨Z1201,Z5891,Z1201,Z1201⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6470,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z5087 u22 22),(R (R Z7544 u88 88) u118 118),(R u15 Z525 15)⟩,⟨(R Z1494 u94 94),Z6068,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2634 113),(R Z6612 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,Z7035,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z744 79),Z5309,(R Z7691 u94 94),(R u79 Z744 79)⟩,⟨Z1923,(R (R Z6180 u82 82) u88 88),Z1923,Z1923⟩,⟨(R Z2885 u40 40),(R Z6727 u110 110),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3733,Z7142,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3794,(R Z7170 u118 118),(R u1 Z15 1)⟩,⟨(R u79 Z786 79),(R (R (R (R Z5371 u22 22) u32 32) u96 96) u124 124),(R (R Z7726 u44 44) u94 94),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z6215 u44 44) u82 82),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2965,(R (R Z6753 u82 82) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4532 u32 32) u96 96),(R Z7262 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨Z1023,(R (R Z5734 u32 32) u96 96),(R (R (R Z7844 u44 44) u110 110) u118 118),Z1023⟩,⟨Z2224,(R (R Z6358 u88 88) u94 94),Z2224,Z2224⟩,⟨Z3191,(R Z6843 u44 44),Z3191,Z3191⟩⟩,⟨⟨(R u104 Z386 104),(R (R (R (R Z4941 u22 22) u32 32) u76 76) u96 96),(R Z7459 u118 118),(R u104 Z386 104)⟩,⟨(R u90 Z1318 90),(R Z5986 u94 94),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2519 49),(R (R Z6527 u94 94) u118 118),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3378,(R Z6949 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z621 15),Z5174,Z7594,(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6102 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R Z6668 u118 118),Z2700,Z2700⟩,⟨Z3596,(R Z7066 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3845,(R (R Z7198 u82 82) u110 110),Z35⟩,⟨Z935,(R Z5407 u22 22),(R Z7755 u110 110),Z935⟩,⟨Z2110,Z6244,Z2110,Z2110⟩,⟨Z3008,Z6776,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z239 65),Z4764,(R (R (R Z7288 u82 82) u110 110) u118 118),(R u65 Z239 65)⟩,⟨Z1074,(R (R Z5751 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2313,(R (R Z6394 u88 88) u118 118),Z2313,Z2313⟩,⟨(R u63 Z3235 63),(R Z6869 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5006 u32 32) u76 76) u96 96),(R Z7506 u88 88),(R u65 Z447 65)⟩,⟨Z1370,Z6018,Z1370,Z1370⟩,⟨Z2541,Z6558,Z2541,Z2541⟩,⟨Z3437,(R Z6980 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z680,(R Z5200 u22 22),(R Z7650 u118 118),Z680⟩,⟨Z1791,Z6131,Z1791,Z1791⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6687 u44 44),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3649,(R Z7096 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R Z7224 u82 82),(R u65 Z70 65)⟩,⟨Z969,(R (R Z5460 u32 32) u96 96),(R Z7774 u118 118),Z969⟩,⟨Z2146,(R Z6279 u110 110),Z2146,Z2146⟩,⟨(R u127 Z3063 127),(R (R Z6801 u44 44) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z287,Z4812,Z7342,Z287⟩,⟨Z1153,Z5853,Z1153,Z1153⟩,⟨Z2358,(R Z6435 u110 110),Z2358,Z2358⟩,⟨(R u127 Z3258 127),(R Z6887 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z5057 u22 22),(R (R Z7527 u88 88) u110 110),(R u90 Z495 90)⟩,⟨Z1414,(R Z6046 u88 88),Z1414,Z1414⟩,⟨(R u49 Z2595 49),(R Z6588 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,(R Z7014 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R (R (R Z5266 u32 32) u96 96) u124 124),(R (R Z7678 u44 44) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1871,(R Z6161 u118 118),Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R Z6712 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3686,(R (R Z7124 u94 94) u110 110),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4269 u22 22) u32 32) u96 96),(R (R (R Z7243 u44 44) u82 82) u94 94),Z141⟩,⟨Z986,Z5647,(R Z7809 u44 44),Z986⟩,⟨(R Z2183 u110 110),Z6312,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 Z3151 127),(R Z6825 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4894,(R Z7397 u118 118),(R u79 Z340 79)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5934 u44 44),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6479 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z6911 u82 82),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z551 79),Z5122,(R Z7554 u88 88),(R u79 Z551 79)⟩,⟨Z1499,Z6079,Z1499,Z1499⟩,⟨Z2647,Z6618,Z2647,Z2647⟩,⟨Z3543,(R Z7041 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z748 79),(R Z5319 u22 22),(R (R Z7695 u94 94) u118 118),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6188 u82 82),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2912,(R Z6731 u82 82),Z2912,Z2912⟩,⟨Z3746,(R Z7148 u110 110),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7176 u82 82),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5393 u22 22),(R Z7731 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z6220 u82 82) u110 110),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2976,(R Z6758 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4544 u32 32) u96 96),(R (R Z7268 u82 82) u110 110),(R u1 Z201 1)⟩,⟨(R Z1048 u22 22),(R (R Z5739 u32 32) u96 96),(R (R Z7848 u44 44) u118 118),(R Z1048 u22 22)⟩,⟨Z2240,(R Z6366 u88 88),Z2240,Z2240⟩,⟨Z3196,Z6847,Z3196,Z3196⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4949 u22 22) u76 76),(R Z7482 u44 44),(R u104 Z397 104)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5994,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u113 Z2527 113),Z6536,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R Z6955 u88 88) u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z645 79),Z5183,(R Z7634 u94 94),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6107,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z6673 u44 44) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,Z7081,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R (R (R Z7204 u82 82) u88 88) u94 94),(R u1 Z39 1)⟩,⟨Z948,(R Z5412 u22 22),(R (R Z7759 u44 44) u110 110),Z948⟩,⟨Z2121,Z6255,Z2121,Z2121⟩,⟨(R Z3012 u124 124),Z6783,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R Z269 u38 38),Z4777,(R (R Z7292 u82 82) u118 118),(R Z269 u38 38)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5820,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2340,(R Z6399 u88 88),Z2340,Z2340⟩,⟨(R u63 Z3244 63),Z6873,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z455,(R (R (R (R Z5010 u32 32) u76 76) u96 96) u124 124),(R (R Z7510 u88 88) u118 118),Z455⟩,⟨Z1381,Z6026,Z1381,Z1381⟩,⟨(R u49 Z2545 49),(R Z6564 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3455,(R Z6989 u94 94),Z3455,Z3455⟩⟩,⟨⟨Z691,(R Z5205 u22 22),(R Z7656 u110 110),Z691⟩,⟨(R Z1812 u100 100),Z6136,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2808 63),(R (R Z6694 u110 110) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3656,Z7110,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R Z7229 u82 82),(R u1 Z92 1)⟩,⟨Z973,(R Z5486 u124 124),(R Z7788 u44 44),Z973⟩,⟨Z2156,Z6284,Z2156,Z2156⟩,⟨Z3086,(R Z6805 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4838 u32 32) u96 96),(R (R Z7351 u94 94) u118 118),(R u102 Z291 102)⟩,⟨(R Z1176 u88 88),(R Z5864 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2367,(R Z6444 u118 118),Z2367,Z2367⟩,⟨(R u127 Z3262 127),Z6892,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u90 Z505 90),Z5072,(R (R Z7534 u44 44) u88 88),(R u90 Z505 90)⟩,⟨Z1452,Z6052,Z1452,Z1452⟩,⟨(R u49 Z2608 49),(R Z6595 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3501,Z7026,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z731 15),(R Z5290 u124 124),(R Z7682 u110 110),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),Z6166,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2859,Z6716,Z2859,Z2859⟩,⟨Z3701,Z7131,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z158,(R Z4282 u22 22),(R (R Z7247 u82 82) u94 94),Z158⟩,⟨Z990,(R (R Z5659 u32 32) u96 96),(R Z7814 u110 110),Z990⟩,⟨(R Z2187 u110 110),(R Z6334 u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3162 127),(R Z6829 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4905 u22 22) u76 76),(R (R Z7406 u44 44) u88 88),(R u79 Z346 79)⟩,⟨(R Z1259 u26 26),Z5956,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2477 u44 44),Z6490,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3321,(R Z6916 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5141 u32 32) u96 96),(R (R Z7558 u44 44) u88 88),(R Z562 u76 76)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6086 u110 110),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2665,(R Z6624 u118 118),Z2665,Z2665⟩,⟨Z3553,(R Z7045 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5341 u22 22) u32 32) u96 96),(R Z7702 u94 94),(R u79 Z752 79)⟩,⟨Z1990,(R Z6194 u82 82),Z1990,Z1990⟩,⟨(R u49 Z2927 49),Z6738,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3758,(R Z7158 u44 44),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R (R Z7183 u44 44) u82 82),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5398 u22 22),(R Z7739 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,(R (R Z6227 u82 82) u118 118),Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R (R Z6762 u82 82) u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4551 u32 32) u96 96),(R (R Z7279 u82 82) u110 110),(R u65 Z221 65)⟩,⟨Z1057,(R (R Z5743 u32 32) u96 96),(R Z7852 u118 118),Z1057⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6378 u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6854 u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4958 u76 76),(R Z7495 u88 88),(R u1 Z415 1)⟩,⟨Z1341,Z6006,Z1341,Z1341⟩,⟨(R u113 Z2531 113),Z6546,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R Z6971 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z656 79),Z5187,(R (R Z7641 u94 94) u118 118),(R u79 Z656 79)⟩,⟨(R Z1737 u38 38),(R Z6114 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6678 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3635,(R Z7086 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R (R Z7209 u82 82) u88 88),(R u1 Z43 1)⟩,⟨Z952,(R Z5416 u22 22),(R Z7763 u110 110),Z952⟩,⟨Z2134,Z6263,Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R Z6791 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4793 u22 22),(R (R Z7316 u88 88) u110 110),(R (R Z273 u22 22) u38 38)⟩,⟨Z1129,(R Z5833 u124 124),Z1129,Z1129⟩,⟨(R Z2344 u110 110),Z6410,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3250 127),(R Z6877 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z5045 u76 76) u124 124),(R (R (R Z7518 u88 88) u94 94) u110 110),(R Z480 u26 26)⟩,⟨Z1389,Z6032,Z1389,Z1389⟩,⟨(R u49 Z2549 49),Z6570,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3462,Z6998,Z3462,Z3462⟩⟩,⟨⟨Z695,(R (R Z5236 u32 32) u96 96),(R Z7662 u44 44),Z695⟩,⟨Z1817,Z6147,Z1817,Z1817⟩,⟨(R u63 Z2824 63),(R Z6699 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3663,Z7115,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4008 u32 32) u96 96),(R (R Z7234 u82 82) u110 110),(R u65 Z117 65)⟩,⟨Z977,(R (R Z5601 u32 32) u96 96),(R (R Z7792 u110 110) u118 118),Z977⟩,⟨Z2166,Z6289,Z2166,Z2166⟩,⟨(R Z3096 u44 44),(R Z6814 u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z300,(R (R Z4855 u32 32) u96 96),Z7361,Z300⟩,⟨Z1181,Z5870,Z1181,Z1181⟩,⟨Z2401,Z6455,Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R Z6897 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z5081 u22 22),(R Z7538 u88 88),(R u15 Z517 15)⟩,⟨Z1473,Z6063,Z1473,Z1473⟩,⟨(R u113 Z2623 113),Z6600,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R Z7030 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z739 15),(R Z5301 u124 124),Z7686,(R u15 Z739 15)⟩,⟨(R u102 Z1900 102),(R Z6172 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2880 u40 40),Z6721,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3710,(R Z7135 u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z162,(R Z4303 u22 22),(R (R Z7252 u44 44) u82 82),Z162⟩,⟨Z1006,Z5688,(R (R Z7835 u44 44) u118 118),Z1006⟩,⟨Z2204,(R Z6342 u118 118),Z2204,Z2204⟩,⟨(R u127 Z3166 127),(R (R Z6834 u44 44) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z359,(R (R Z4919 u76 76) u124 124),(R Z7429 u44 44),Z359⟩,⟨(R u90 Z1265 90),(R Z5962 u82 82),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u104 Z2498 104),(R Z6496 u94 94),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3325,(R Z6928 u110 110),Z3325,Z3325⟩⟩,⟨⟨Z586,(R (R (R Z5146 u32 32) u96 96) u124 124),(R (R (R Z7562 u88 88) u110 110) u118 118),Z586⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6091,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2680,(R Z6654 u44 44),Z2680,Z2680⟩,⟨Z3560,(R Z7050 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z757 79),(R Z5351 u22 22),(R (R Z7708 u94 94) u110 110),(R u79 Z757 79)⟩,⟨(R u104 Z2004 104),(R Z6199 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2946 113),(R Z6743 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3762,Z7162,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37422 ok37422)
