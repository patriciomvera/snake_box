import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s35355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195219) (lf 7969876238833885413418) (lf 57349)) (node (lf 56628540137479) (lf 819740897712504856) (lf 56628540137479) (lf 56628540137479)) (node (lf 14832722117) (lf 119860592590926) (lf 14832722117) (lf 14832722117)) (node (lf 8855513644349823500462) (lf 111057654505546) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 3416479) (lf 1062958370958917688) (lf 11476787339)) (node (lf 6863008549520194945170) (lf 95667980976156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734814781461) (lf 1062926485121916940) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477912) (lf 882782497342275596) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 29139004497941) (lf 98966985670700) (lf 972885279436898372) (lf 29139004497941)) (node (lf 7010609527555859234970) (lf 1080973869248479276) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675210) (lf 129755190755366) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 882786895388786708) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730843) (lf 113262784577614) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663171) (lf 105565330604086) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 14966227000) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 990873288862040084) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3391835) (lf 1062942978333311018) (lf 1335431)) (node (lf 1053944579064422562) (lf 136347495268376) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5302214727) (lf 138552827412566) (lf 5302214727) (lf 5302214727)) (node (lf 8255332403) (lf 1062972121699680338) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246859) (lf 89619861536784) (lf 1062970465587003448) (lf 10537246859)) (node (lf 4094074901) (lf 9150449837458353291292) (lf 4094074901) (lf 4094074901)) (node (lf 103367511432038939215151174) (lf 882810540257738772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315707) (lf 801717706465624076) (lf 16846315707) (lf 16846315707))) (node (node (lf 810733704834072708) (lf 136350381572140) (lf 945866980207509578) (lf 810733704834072708)) (node (lf 35738221977629) (lf 810743596075876398) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980353181) (lf 1004418177033715754) (lf 16980353181) (lf 16980353181)) (node (lf 17249050865) (lf 7969795161945964691476) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414157133615890572) (lf 14631329882) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98530627489893313900199942) (lf 9150449853951027707962) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605860044872) (lf 122608163913788) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3162419) (lf 108856349229094) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1613957) (lf 3342691) (lf 882803390479368242) (lf 1613957)) (node (lf 11142328850567594819598) (lf 864793387331960856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583948817) (lf 1004384090159480844) (lf 7583948817) (lf 7583948817)) (node (lf 68727329169461) (lf 120953259155548) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 8707773033276978577468) (lf 13892706443)) (node (lf 65424633159703) (lf 819750793317302316) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 105013293416468) (lf 1777753) (lf 1777753)) (node (lf 114852675792886373586534460) (lf 7969840193544191967244) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330573028833030774806) (lf 1080962877555081268) (lf 990910673062690904) (lf 10330573028833030774806)) (node (lf 139101174472885) (lf 7084369478396991160372) (lf 139101174472885) (lf 139101174472885)) (node (lf 942147) (lf 882803389875388466) (lf 942147) (lf 942147)) (node (lf 3244301) (lf 7453331363877431509012) (lf 3244301) (lf 3244301))) (node (node (lf 1564833) (lf 1116971880478343184) (lf 1564833) (lf 1564833)) (node (lf 8486466154191170060422) (lf 12885590080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 107759119622212) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 1062957271447273510) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1646727) (lf 3539313) (lf 972880879511109688) (lf 1646727)) (node (lf 32439284441139) (lf 136347495596056) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953375891) (lf 1004411577950584844) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 129757338304620) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 136350381572120) (lf 8117459212916736180292) (lf 3422724115)) (node (lf 66524279119897) (lf 864793387331960876) (lf 66524279119897) (lf 66524279119897)) (node (lf 136354006221000) (lf 122608700391462) (lf 136354006221000) (lf 136354006221000)) (node (lf 1056879) (lf 7969939272735994298380) (lf 1056879) (lf 1056879))) (node (node (lf 8043618171440365453450) (lf 1116994973108994106) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 109963242962996) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 122608700391480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 8117459186528457113620) (lf 3375389) (lf 3375389))) (node (node (lf 4362346521) (lf 9150422809263519252496) (lf 4362346521) (lf 4362346521)) (node (lf 14564270277) (lf 1117002666804412488) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 108864469794886) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 891806189405798442) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 90119) (lf 3424597) (lf 891806191687614506) (lf 90119)) (node (lf 1400875) (lf 10469212184) (lf 1400875) (lf 1400875)) (node (lf 14832722061) (lf 138552290541646) (lf 14832722061) (lf 14832722061)) (node (lf 7584211049) (lf 111058459639871) (lf 7584211049) (lf 7584211049))) (node (node (lf 13624500363) (lf 3539325) (lf 111057654333496) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 810733700471226396) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076821) (lf 122604942688268) (lf 51133264076821) (lf 51133264076821)) (node (lf 140754200477912) (lf 1062926485121449996) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 46731190509573) (lf 102265520603180) (lf 107759925002308) (lf 46731190509573)) (node (lf 9224227823600260169882) (lf 688172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 7785406502) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 81371645394964) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638221) (lf 1135020368882270286) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953868501719538221060) (lf 109963377180726) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6912794663) (lf 1004413780195098684) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 81371645935636) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3539291) (lf 990889780730855474) (lf 1335443)) (node (lf 4094009387) (lf 819754091852234776) (lf 4094009387) (lf 4094009387)) (node (lf 61028197556295) (lf 136355548954736) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 990910678095855704) (lf 16846315731) (lf 16846315731))) (node (node (lf 702640716170477700) (lf 878300893047848976) (lf 129750157590584) (lf 702640716170477700)) (node (lf 93091568025198314593337364) (lf 8043681221830785957916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415315) (lf 1004411578487455764) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 891789696731381772) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838675991) (lf 878300895061114926) (lf 990902976481296458) (lf 5838675991)) (node (lf 68723839311901) (lf 837765193840148526) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 990885382885965866) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 846758097833099284) (lf 17248952513) (lf 17248952513))) (node (node (lf 778273) (lf 16107462768) (lf 778273) (lf 778273)) (node (lf 118211393167559) (lf 8043708259921224646714) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 909834889686761540) (lf 7315742763) (lf 7315742763)) (node (lf 3326259) (lf 129749620293670) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1105927) (lf 3260777) (lf 909824988243640370) (lf 1105927)) (node (lf 131403384971407) (lf 900825483422728216) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271052682723344) (lf 860280996711710732) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 112434676543674628493180980) (lf 120954064437311) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7600842263877932630150) (lf 1135014318145765392) (lf 945859282820808764) (lf 7600842263877932630150)) (node (lf 104465887019158) (lf 837768490630152236) (lf 104465887019158) (lf 104465887019158)) (node (lf 66526426882121) (lf 1062972117538930708) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304224653533) (lf 846753703544717324) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6107144219) (lf 864791194952532022) (lf 1062970465587101788) (lf 6107144219)) (node (lf 1135012671898730676) (lf 9150404814656219037748) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1990885) (lf 972875382422962226) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 8707709960891962720276) (lf 3408145) (lf 3408145))) (node (node (lf 1564827) (lf 9664036880) (lf 1564827) (lf 1564827)) (node (lf 48933166964805) (lf 136352327729216) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429734148749317144620) (lf 1062972120760156228) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3506497) (lf 108859436351526) (lf 3506497) (lf 3506497)))) (node (node (node (lf 109960827551876) (lf 3309941) (lf 103361878130744) (lf 109960827551876)) (node (lf 11289920815357227335731) (lf 16107044888) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 981902380672499858) (lf 945860934504169484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 666609714423037964) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 878300893853155356) (lf 7969903274725300846660) (lf 5570453523)) (node (lf 32439015923739) (lf 1135009369000722476) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 111063492804646) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 8117540246923703418892) (lf 1007711) (lf 1007711))) (node (node (lf 51129237020685) (lf 927848738507571264) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 981883680853753908) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 115455096930360) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 7969903248337021779988) (lf 3490077) (lf 3490077))) (node (node (lf 12953329809) (lf 900799095949033488) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 131954818023496) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584210991) (lf 1062972120894373958) (lf 7584210991) (lf 7584210991)) (node (lf 3195211) (lf 93465468141610) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 9518817189505810874372) (lf 3490135) (lf 8117540263416377835562) (lf 9518817189505810874372)) (node (lf 58827831877675) (lf 98959536521240) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906414733) (lf 1080983764853276756) (lf 15906414733) (lf 15906414733)) (node (lf 13577380161132323242088) (lf 972892974609006674) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740152582149) (lf 3441023) (lf 990907372917112888) (lf 24740152582149)) (node (lf 4094074931) (lf 819740899725983772) (lf 4094074931) (lf 4094074931)) (node (lf 64327672045637) (lf 765693306889125908) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 7305676342096147333132) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840614172431630340) (lf 10939433004) (lf 945864781184254022) (lf 83418980840614172431630340)) (node (lf 35738222026781) (lf 1117010363385823276) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605853) (lf 93464864161834) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 8117333085738890510356) (lf 2105473) (lf 2105473))) (node (node (lf 121506572181645) (lf 1597524) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369576645) (lf 12214501430) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243913) (lf 105015977771068) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375405) (lf 882798990016725030) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3342685) (lf 7305757427780161077298) (lf 1409392645)) (node (lf 59926403964941) (lf 1080962874132037656) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532684431) (lf 107764958093380) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867123) (lf 122610042863704) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154239499) (lf 878307490117713936) (lf 882808888037507132) (lf 3154239499)) (node (lf 12148162708) (lf 10469670940) (lf 12148162708) (lf 12148162708)) (node (lf 135804116164807) (lf 945837291984273428) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 990868890009927692) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 1135014320159031342) (lf 8117540285406610391122) (lf 12282159239)) (node (lf 68723570745373) (lf 900815588623450158) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827023) (lf 1062942977796333610) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 945837291111645204) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 16644595832) (lf 188431) (lf 188431)) (node (lf 118210990497927) (lf 131953878499386) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846266603) (lf 945863680263340100) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 103361072824358) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 990889781536456754) (lf 4765048839)) (node (lf 1974447) (lf 1116998268757737496) (lf 1974447) (lf 1974447)) (node (lf 63228026216531) (lf 105012756152332) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 129755190755432) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956877) (lf 105564055535640) (lf 8707836083671761879100) (lf 9731956877)) (node (lf 35737953558581) (lf 12080021548) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972287513) (lf 105014769303590) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153060609606910172) (lf 8117450174931155845132) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10537361547) (lf 1116992774085738550) (lf 10537361547) (lf 10537361547)) (node (lf 1564735) (lf 9297996781644673400884) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 122607492726834) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 7748515297854340235284) (lf 3277077) (lf 3277077))) (node (node (lf 1826967) (lf 810727103401459728) (lf 1826967) (lf 1826967)) (node (lf 57730333745223) (lf 7896134315027861192776) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104396091627) (lf 909835982755938374) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195205) (lf 129749620686886) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2885787659) (lf 3424633) (lf 972885277557686328) (lf 2885787659)) (node (lf 100617462112403) (lf 810733698323677212) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076883) (lf 972854491702034444) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528306077785) (lf 7969660049559096819724) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161191059) (lf 89620667334684) (lf 909834884653596740) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 981890277923356716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104575551798932480008470554) (lf 122609640030246) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 115457138689183988937637950) (lf 990868890815528972) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 13087801408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17248559293) (lf 117659824472116) (lf 17248559293) (lf 17248559293)) (node (lf 893029) (lf 120959097602104) (lf 893029) (lf 893029)) (node (lf 3440927) (lf 8117513229723985657876) (lf 3440927) (lf 3440927))) (node (node (lf 3557138437) (lf 9664364560) (lf 3557138437) (lf 3557138437)) (node (lf 14698537163) (lf 9298276015816687157320) (lf 14698537163) (lf 14698537163)) (node (lf 16175194347) (lf 945866978798223434) (lf 16175194347) (lf 16175194347)) (node (lf 3342667) (lf 7305757423382114566186) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 8707854088174666743850) (lf 1335429)) (node (lf 10994736881380318601226) (lf 109955994976280) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 129755929673868) (lf 16912449620) (lf 129755929673868) (lf 129755929673868)) (node (lf 1990771) (lf 1004423677276291154) (lf 1990771) (lf 1990771))) (node (node (lf 9887652997286160605194) (lf 89619861889040) (lf 118754235842616) (lf 9887652997286160605194)) (node (lf 4094107701) (lf 102265050841116) (lf 4094107701) (lf 4094107701)) (node (lf 102762974708232082422267924) (lf 105013293023252) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980599019) (lf 8707628891700623392780) (lf 16980599019) (lf 16980599019))) (node (node (lf 810733704834072708) (lf 119859854393388) (lf 1062958370959196230) (lf 810733704834072708)) (node (lf 33539064438813) (lf 16643981356) (lf 33539064438813) (lf 33539064438813)) (node (lf 1567320846287716380) (lf 882798991828877354) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658034801) (lf 801722101290909716) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 14362632278) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820872) (lf 1062952873400983612) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408175) (lf 846774590507466790) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 846774593460338738) (lf 4630683653)) (node (lf 11068532865973856059404) (lf 100061195714584) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978770998018190) (lf 129755190755423) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867093) (lf 118760074543192) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956871) (lf 981874338628845584) (lf 891816087292264508) (lf 9731956871)) (node (lf 31339772796967) (lf 136349911810076) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 1004421474092253204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419772) (lf 7231970430594467725324) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48932092846101) (lf 981883685752750132) (lf 1062964968028962898) (lf 48932092846101)) (node (lf 103916399665309) (lf 131953073193006) (lf 103916399665309) (lf 103916399665309)) (node (lf 876647) (lf 122606955954218) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 1062930883168108564) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 79167790186512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486173319) (lf 109964048269376) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943787) (lf 1004421477313478724) (lf 16040943787) (lf 16040943787)) (node (lf 3440955) (lf 945863679390810150) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355835527) (lf 3441009) (lf 882808885621522488) (lf 13355835527)) (node (lf 1974417) (lf 1080973869248479256) (lf 1974417) (lf 1974417)) (node (lf 102158438002440724053245970) (lf 882782499154460684) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 7785480287) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187981) (lf 117658683621400) (lf 1062952873401057340) (lf 1187981)) (node (lf 66524816023607) (lf 900819985864507436) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691900403601495359512) (lf 12818251814) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1139548160517701820) (lf 7969885229540465754124) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14698111123) (lf 927848738104918074) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 8855301945472603127860) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 105015977410616) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 8707745989688981749780) (lf 3408153) (lf 3408153))) (node (node (lf 2214830105) (lf 100065222246416) (lf 2214830105) (lf 2214830105)) (node (lf 7047159881) (lf 963880277192114248) (lf 7047159881) (lf 7047159881)) (node (lf 16175177957) (lf 972886377539240006) (lf 16175177957) (lf 16175177957)) (node (lf 3342661) (lf 8707664936990316838954) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597722763) (lf 3187075) (lf 107759924707384) (lf 9597722763)) (node (lf 102816619585683) (lf 85767544471580) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 105012756545548) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950943320) (lf 666609718449569804) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161240211) (lf 10940022812) (lf 945863681672626244) (lf 14161240211)) (node (lf 103916399583387) (lf 1135012667535654956) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139091) (lf 120959097602086) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105567) (lf 76973599424524) (lf 2105567) (lf 2105567))) (node (node (lf 86322065875085) (lf 109964249694280) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 138550545711156) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 129755190755384) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 8117540251321749930004) (lf 3178789) (lf 3178789))) (node (node (lf 160535408967684) (lf 131951059927056) (lf 160535408967684) (lf 160535408967684)) (node (lf 14698504331) (lf 1080977167783460942) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 1004421477716131914) (lf 16040943791) (lf 16040943791)) (node (lf 3260753) (lf 846770195413827626) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 90117) (lf 3227987) (lf 882798992432857130) (lf 90117)) (node (lf 1324114369164197927) (lf 864776894657298456) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 15906463941) (lf 8855419053356566134862) (lf 15906463941) (lf 15906463941)) (node (lf 1974385) (lf 122609103339594) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 3441021) (lf 108859436351544) (lf 13624270987)) (node (lf 8929061901273753084066) (lf 6715425576528734748700) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158293) (lf 1062972117002059788) (lf 64327135158293) (lf 64327135158293)) (node (lf 17181909238) (lf 891789696731234316) (lf 17181909238) (lf 17181909238))) (node (node (lf 46731190542357) (lf 98960543219756) (lf 990899677141106756) (lf 46731190542357)) (node (lf 9224227824150620029098) (lf 1117002666804314156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191345281055680184474) (lf 129749620613158) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 945837291111497748) (lf 2056383) (lf 2056383))) (node (node (lf 88521223348365) (lf 981897981551394894) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 8855301946572114755638) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 882810542942093372) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 8707854076080038838292) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204363) (lf 3440987) (lf 846774590507515954) (lf 1204363)) (node (lf 1053937981793255562) (lf 138546786959384) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449731147) (lf 131956025983066) (lf 7449731147) (lf 7449731147)) (node (lf 7718199347) (lf 115461539659858) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940485) (lf 734172510832263184) (lf 120954064437304) (lf 9731940485)) (node (lf 7852236853) (lf 9298023790048298139676) (lf 7852236853) (lf 7852236853)) (node (lf 103367511432038939215151126) (lf 882786897200971796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 801717707270930444) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966516703364) (lf 136352529055788) (lf 972888577166475338) (lf 98966516703364)) (node (lf 68723839311925) (lf 98967723868206) (lf 68723839311925) (lf 68723839311925)) (node (lf 138553297944732) (lf 972882534281707562) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 801722104512135188) (lf 17249050817) (lf 17249050817))) (node (node (lf 270363) (lf 1117012565295038554) (lf 270363) (lf 270363)) (node (lf 98531217785703672605851654) (lf 9298023806540972556346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860028488) (lf 891820491177246788) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195187) (lf 118753161838630) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 8707746006181656166450) (lf 10000375941)) (node (lf 11745452175) (lf 102260219002904) (lf 11745452175) (lf 11745452175)) (node (lf 7583899665) (lf 105012756004876) (lf 7583899665) (lf 7583899665)) (node (lf 112434676557187077582389300) (lf 122610311299164) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745222791) (lf 1116982327450206224) (lf 909830486607085628) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 864786790262095916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 81370840555540) (lf 48934106603593) (lf 48934106603593)) (node (lf 139105067180253) (lf 8117414146134136815628) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330573028833030774804) (lf 1080971125033140276) (lf 1062968266563846232) (lf 10330573028833030774804)) (node (lf 139101174472861) (lf 7379517383576880857140) (lf 139101174472861) (lf 139101174472861)) (node (lf 13060808272824844976194) (lf 1004410480989077554) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3293453) (lf 7969840197942238478356) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 85771570872336) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 1116998268757901376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 122608700686404) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408193) (lf 107759924707366) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1187973) (lf 3178869) (lf 990895278289027128) (lf 1187973)) (node (lf 32439284424723) (lf 138546787287064) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605092909203) (lf 909832137485139980) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 666609713215078412) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 138549404860440) (lf 891820485338775620) (lf 5570207763)) (node (lf 66524816023577) (lf 900822184887795756) (lf 66524816023577) (lf 66524816023577)) (node (lf 136354006221000) (lf 108864469516326) (lf 136354006221000) (lf 136354006221000)) (node (lf 1056863) (lf 8117513225325939146764) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 1135009371618508858) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8855337974269622157364) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 108858027065400) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 891794097059708948) (lf 3391773) (lf 3391773))) (node (node (lf 4362346513) (lf 7600923328666862616592) (lf 4362346513) (lf 4362346513)) (node (lf 118760746303684) (lf 1135017065582329928) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211051) (lf 108858631249990) (lf 7584211051) (lf 7584211051)) (node (lf 3293511) (lf 909820588183715882) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155655) (lf 3359063) (lf 8707755008982864412714) (lf 155655)) (node (lf 32438747504683) (lf 1116978477548142616) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906463885) (lf 981902372551442516) (lf 15906463885) (lf 15906463885)) (node (lf 7584194665) (lf 111058459811914) (lf 7584194665) (lf 7584194665))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 1062960569982206008) (lf 7453250302387237781643)) (node (lf 1482805) (lf 98966515908636) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 105013292875796) (lf 64327403610181) (lf 64327403610181)) (node (lf 17181909208) (lf 765688906225369100) (lf 17181909208) (lf 17181909208))) (node (node (lf 46732801187861) (lf 105564055535660) (lf 1062957271984472132) (lf 46732801187861)) (node (lf 1548349) (lf 136347495596076) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 14966226982) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 6567806583544469602324) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682637) (lf 117660831105108) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940559313576148996) (lf 9150485880549023481910) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 1004418178241675324) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 1062930883705405460) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3244381) (lf 97863514652722) (lf 1597587)) (node (lf 3020251149) (lf 864790088797028376) (lf 3020251149) (lf 3020251149)) (node (lf 131405532717255) (lf 138554572243056) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 990910671653404760) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 819744752043212816) (lf 7305793462074738245692) (lf 1171471)) (node (lf 103915996995733) (lf 109961632350236) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748119) (lf 909808494965243924) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 909804095509299212) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 107214061338670) (lf 1062960569982451786) (lf 5838921751)) (node (lf 33538661785629) (lf 102266258800686) (lf 33538661785629) (lf 33538661785629)) (node (lf 778319) (lf 1004423674591936554) (lf 778319) (lf 778319)) (node (lf 1157563659344281792) (lf 882786895388934164) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 221207) (lf 16107724912) (lf 221207) (lf 221207)) (node (lf 127007486189767) (lf 113262180548666) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449960523) (lf 909834883244310596) (lf 7449960523) (lf 7449960523)) (node (lf 3375413) (lf 891816085010481190) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 909824989048946738) (lf 2617368583)) (node (lf 1071961176664260750) (lf 105558753935384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 184725470298128) (lf 765688908842614796) (lf 184725470298128) (lf 184725470298128)) (node (lf 112434676557187076642734132) (lf 120959097798748) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1187857) (lf 10939105304) (lf 945859283626115132) (lf 1187857)) (node (lf 135252682399922) (lf 864790088797028396) (lf 135252682399922) (lf 135252682399922)) (node (lf 48934106505241) (lf 105013293514772) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224653501) (lf 7305793435686459179020) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3959644179) (lf 107214598209590) (lf 120954064535644) (lf 3959644179)) (node (lf 1135012671898730652) (lf 7084387492795500675124) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876163) (lf 1004423675128807474) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 846758101591228436) (lf 3457297) (lf 3457297))) (node (node (lf 1826971) (lf 1080943082922672144) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 138551351017536) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314407980) (lf 107764958265412) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522881) (lf 111057654333478) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 3342709) (lf 891820483057057848) (lf 1138699)) (node (lf 11289920813158069854226) (lf 16643981336) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1089988771729391762) (lf 945832893937762316) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393833) (lf 6936642381429482881036) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 8117477227315245695044) (lf 10134659219)) (node (lf 67623924949035) (lf 900825483422728236) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978123) (lf 122609103093798) (lf 67626206978123) (lf 67626206978123)) (node (lf 974959) (lf 972854492306014220) (lf 974959) (lf 974959))) (node (node (lf 51131384569877) (lf 105564055699520) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601568) (lf 12080283700) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 860261) (lf 118760074313784) (lf 860261) (lf 860261)) (node (lf 3522845) (lf 909808495569223700) (lf 3522845) (lf 3522845))) (node (node (lf 105563922071696) (lf 109960827043856) (lf 105563922071696) (lf 105563922071696)) (node (lf 12175256455500754599946) (lf 136352864600136) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960495) (lf 108859436351551) (lf 7449960495) (lf 7449960495)) (node (lf 3244363) (lf 1062942977796014122) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 972870984980430890) (lf 1106053)) (node (lf 58827831894059) (lf 100059182366744) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906611341) (lf 1117012562409111636) (lf 15906611341) (lf 15906611341)) (node (lf 16175194349) (lf 1004421478253002834) (lf 16175194349) (lf 16175194349))) (node (node (lf 24740957921293) (lf 3473791) (lf 1062964968028782648) (lf 24740957921293)) (node (lf 3557187605) (lf 100066027552796) (lf 3557187605) (lf 3557187605)) (node (lf 51132995510293) (lf 1004396185324437524) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255266875) (lf 7969759128750899150860) (lf 8255266875) (lf 8255266875))) (node (node (lf 83418980840616371454885892) (lf 13086916652) (lf 972886378143219782) (lf 83418980840616371454885892)) (node (lf 68723839311931) (lf 14630469676) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 122606955462698) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 765693307493105684) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730837) (lf 131954482479188) (lf 121508719730837) (lf 121508719730837)) (node (lf 13490495621) (lf 1116992771199762486) (lf 13490495621) (lf 13490495621)) (node (lf 66527500755017) (lf 103361073111100) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391789) (lf 93465468026918) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106501) (lf 3318163) (lf 7453331380370105925682) (lf 106501)) (node (lf 4094009357) (lf 1116991671687872536) (lf 4094009357) (lf 4094009357)) (node (lf 1071978770998051014) (lf 118760074371160) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528306159701) (lf 1062968272133914712) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3154239495) (lf 89619862028304) (lf 8707746011679214305340) (lf 3154239495)) (node (lf 103366241173652) (lf 117658213859356) (lf 103366241173652) (lf 103366241173652)) (node (lf 118211661586583) (lf 1004418175557320724) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329235005) (lf 76972793724940) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 878301994975412276) (lf 972892976018292818) (lf 14429642887)) (node (lf 106115557187765) (lf 109962840309806) (lf 106115557187765) (lf 106115557187765)) (node (lf 843877) (lf 1062972119015325738) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 972858889278521364) (lf 3252619) (lf 3252619))) (node (node (lf 778263) (lf 16912769148) (lf 778263) (lf 778263)) (node (lf 127007083520135) (lf 136351925076026) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726091) (lf 1004418178778546244) (lf 15906726091) (lf 15906726091)) (node (lf 3522871) (lf 1062952873400696870) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1171591) (lf 3244397) (lf 1062947375842918450) (lf 1171591)) (node (lf 16174669969) (lf 1135012667535654936) (lf 16174669969) (lf 16174669969)) (node (lf 50033618214931) (lf 122604942196748) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 129749620686943) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956877) (lf 109962102112280) (lf 972880881390387260) (lf 9731956877)) (node (lf 31339772813337) (lf 1135006070465789996) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426865689) (lf 93464864047142) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153060609606910140) (lf 882782499758440460) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12550643867) (lf 1135007172595253302) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 7379562419573154644020) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 1062947375842844722) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 7969876226739257507860) (lf 3293461) (lf 3293461))) (node (node (lf 1564815) (lf 98965710602256) (lf 1564815) (lf 1564815)) (node (lf 5973286981) (lf 8043708267617806041160) (lf 5973286981) (lf 5973286981)) (node (lf 16175177963) (lf 1004413780866187334) (lf 16175177963) (lf 16175177963)) (node (lf 3227973) (lf 7785480230) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033271307) (lf 3449251) (lf 990899676335603768) (lf 5033271307)) (node (lf 133602945179827) (lf 819740897712635932) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972369477) (lf 1004421473555382284) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306077753) (lf 8117234002149041668108) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 107212853379100) (lf 7969939303522319876164) (lf 12013723795)) (node (lf 103916399648939) (lf 12885426220) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961242) (lf 118760074313766) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 8707854071681992327180) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 1080971125838446656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151776) (lf 119858847760436) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564549) (lf 122610311200824) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 945837292588253204) (lf 3473695) (lf 3473695))) (node (node (lf 160532187676676) (lf 117657408552976) (lf 160532187676676) (lf 160532187676676)) (node (lf 15772278987) (lf 963883575726997582) (lf 15772278987) (lf 15772278987)) (node (lf 16175194343) (lf 1004418179181199434) (lf 16175194343) (lf 16175194343)) (node (lf 3178833) (lf 7453331375972059414570) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 990885384295252010) (lf 1597573)) (node (lf 102816082649227) (lf 5637505048) (lf 102816082649227) (lf 102816082649227)) (node (lf 129757137682572) (lf 119861129461846) (lf 129757137682572) (lf 129757137682572)) (node (lf 7852679251) (lf 115455701016658) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887652997285959254020) (lf 10939293740) (lf 1062968266563715128) (lf 9887652997285959254020)) (node (lf 3825639445) (lf 9150422815860589019164) (lf 3825639445) (lf 3825639445)) (node (lf 1761367) (lf 122605479067668) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 765688910251900940) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771907383428) (lf 1335340) (lf 108859436630086) (lf 85771907383428)) (node (lf 68723570860077) (lf 16912449580) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353243) (lf 1004410480452206634) (lf 16980353243) (lf 16980353243)) (node (lf 8658034753) (lf 7231925398996240449556) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615939732) (lf 14362894422) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834058006599) (lf 9150666024534118629430) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860044900) (lf 1062972120223285308) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 97864319909926) (lf 3457327) (lf 3457327)))) (node (node (node (lf 565253) (lf 3228003) (lf 846774594265645106) (lf 565253)) (node (lf 1433647) (lf 12214255640) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 12818743391) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 118755041206360) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745239183) (lf 981891930814890000) (lf 8707755018878469062716) (lf 11745239183)) (node (lf 31339772796951) (lf 138548935098396) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 990896931314827284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 7305757406889440149516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330573015638421454868) (lf 981891933230809140) (lf 115456506396754) (lf 10330573015638421454868)) (node (lf 139100906021045) (lf 136351119769646) (lf 139100906021045) (lf 139100906021045)) (node (lf 942183) (lf 105015306289202) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 81371645542420) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 819734300642705424) (lf 1319067) (lf 1319067)) (node (lf 8486466157489772093634) (lf 9150485886046581620800) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 990899676537126980) (lf 16846250155) (lf 16846250155)) (node (lf 3506491) (lf 972885277557686310) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 891816085010481208) (lf 13355901063)) (node (lf 16174817425) (lf 1117002666804314136) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020455122562727954) (lf 1004410478438940684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 14966227048) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 117660831105048) (lf 103361878491196) (lf 10805715085)) (node (lf 66524279136281) (lf 100061195714604) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903762043081) (lf 14965735462) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153060608667254972) (lf 891789699013197836) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 12550627467) (lf 981891933633462330) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 9150449850652492824628) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 122608163455032) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 882786898610257940) (lf 3424537) (lf 3424537))) (node (node (lf 2214830097) (lf 9150404794865009737744) (lf 2214830097) (lf 2214830097)) (node (lf 119310502125765) (lf 981894675970031688) (lf 119310502125765) (lf 119310502125765)) (node (lf 16980517101) (lf 990900782491205702) (lf 16980517101) (lf 16980517101)) (node (lf 3162439) (lf 801734199945347114) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10403029131) (lf 3219847) (lf 972886377069330488) (lf 10403029131)) (node (lf 133603213631667) (lf 10469343260) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 76972794044428) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950943288) (lf 765688905285812236) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161436819) (lf 13087506460) (lf 8117540277710028996676) (lf 14161436819)) (node (lf 138001394393259) (lf 109956800512044) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439131) (lf 122610311200806) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105535) (lf 1062926485658894348) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186389) (lf 963880284506996808) (lf 103914386186389) (lf 103914386186389)) (node (lf 680003) (lf 837769591886659638) (lf 680003) (lf 680003)) (node (lf 15839568068) (lf 129749620613176) (lf 15839568068) (lf 15839568068)) (node (lf 3195173) (lf 972858890352525332) (lf 3195173) (lf 3195173))) (node (node (lf 1315106070263595012) (lf 136349106503696) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 129207314800843) (lf 1117005965339295822) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 990902975072010314) (lf 16040911055) (lf 16040911055)) (node (lf 3293521) (lf 8707709972986590625834) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 8707746001783609655338) (lf 155653)) (node (lf 1324114368627269638) (lf 900805692213133336) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13624713357) (lf 131955220676686) (lf 13624713357) (lf 13624713357)) (node (lf 62129856946281) (lf 1062960569982378058) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 3473789) (lf 972888576092618808) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 7084360458003596869660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133264076869) (lf 105012756643852) (lf 51133264076869) (lf 51133264076869)) (node (lf 140754200477912) (lf 972854491231862796) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 46730922074117) (lf 107214463729708) (lf 990899677946413124) (lf 46730922074117)) (node (lf 9224227824150620029082) (lf 1135017065582231596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 129757338239014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 972858889278373908) (lf 2023663) (lf 2023663))) (node (node (lf 103914654638229) (lf 13825761358) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 882808887433527356) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 990873289667346452) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3473755) (lf 882803388063350834) (lf 1335435)) (node (lf 1053944578863022218) (lf 900815587817930776) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302214671) (lf 136354072559706) (lf 5302214671) (lf 5302214671)) (node (lf 16577880275) (lf 115456506323026) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537279629) (lf 89619861700624) (lf 129749620686904) (lf 10537279629)) (node (lf 64325524299797) (lf 7600959364060951412764) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215052822) (lf 1004410478975811604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 846753699786588172) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 138549404860460) (lf 972888577971781706) (lf 1237015)) (node (lf 35738221912093) (lf 819750795330633774) (lf 35738221912093) (lf 35738221912093)) (node (lf 1826911) (lf 972870984376451114) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 8707664924895688933396) (lf 17249018097) (lf 17249018097))) (node (node (lf 270359) (lf 1135026963804553306) (lf 270359) (lf 270359)) (node (lf 98531217821732469624815622) (lf 900822185693216826) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 891820484734795844) (lf 1925227) (lf 1925227)) (node (lf 3227955) (lf 120952453529638) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 882803391284674610) (lf 13221601413)) (node (lf 16040452267) (lf 12482723864) (lf 16040452267) (lf 16040452267)) (node (lf 184725470298184) (lf 76972189597708) (lf 184725470298184) (lf 184725470298184)) (node (lf 112434676557187077582258228) (lf 1062970465587028060) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13892706439) (lf 1116999919636250640) (lf 7969939299124273365052) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 11677319212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882133) (lf 122605479460884) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105067180221) (lf 846753702739410956) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269787) (lf 1135014320561684532) (lf 118755041280088) (lf 1269787)) (node (lf 139100905971869) (lf 819754093865517108) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892581) (lf 1004413779524010034) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 8117414150532183326740) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 810727101253910544) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 119859653066816) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314408036) (lf 1062957277017636932) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440961) (lf 990900775847247910) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1646725) (lf 3195253) (lf 103361072824376) (lf 1646725)) (node (lf 63225878470707) (lf 14362001432) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361344659) (lf 909804096918732812) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 6272559594774731063308) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422740499) (lf 89620667007004) (lf 8707755023276515573828) (lf 3422740499)) (node (lf 1531963) (lf 12482723884) (lf 1531963) (lf 1531963)) (node (lf 16644776136) (lf 108858027065382) (lf 16644776136) (lf 16644776136)) (node (lf 1007735) (lf 945832894541742092) (lf 1007735) (lf 1007735))) (node (node (lf 51129505521677) (lf 1135014320964337722) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806208975238779568160) (lf 9298059832039456702516) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315726437) (lf 111063492804664) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 891794097865015316) (lf 3440925) (lf 3440925))) (node (node (lf 10805813393) (lf 105562780467216) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 117661166649416) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 122608834904134) (lf 7584211047) (lf 7584211047)) (node (lf 3342663) (lf 972870983906426922) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548871) (lf 3408215) (lf 909820590197129258) (lf 548871)) (node (lf 25841543503883) (lf 1134992876326060056) (lf 25841543503883) (lf 25841543503883)) (node (lf 15906611397) (lf 14362001492) (lf 15906611397) (lf 15906611397)) (node (lf 8657969261) (lf 122609103437898) (lf 8657969261) (lf 8657969261))) (node (node (lf 1155085) (lf 3383707) (lf 111058459639864) (lf 1155085)) (node (lf 3825639475) (lf 9297969746852769595420) (lf 3825639475) (lf 3825639475)) (node (lf 48933972254741) (lf 122605478920212) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056315) (lf 6936741460621285212172) (lf 2056315) (lf 2056315))) (node (node (lf 83417800140907063963435012) (lf 109962102112300) (lf 909835984165224518) (lf 83417800140907063963435012)) (node (lf 35738222026805) (lf 138546787287084) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605909) (lf 801734198536060970) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 765693304271880212) (lf 1958079) (lf 1958079))) (node (node (lf 121508719763613) (lf 119857706909780) (lf 121508719763613) (lf 121508719763613)) (node (lf 97926681115941660810297348) (lf 113261912113206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 972882535489667132) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 801734195516096550) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 1062947375842525234) (lf 7158066364012550996100)) (node (lf 7315234859) (lf 900818886352863256) (lf 7315234859) (lf 7315234859)) (node (lf 113813078204559) (lf 138555109113976) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 1004423677678944344) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 837759150552727568) (lf 7969876248729490063420) (lf 3154255887)) (node (lf 103366241173652) (lf 9298059818845317169180) (lf 103366241173652) (lf 103366241173652)) (node (lf 135804250415303) (lf 1004413777510744084) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926889558125) (lf 945832893065134092) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159251) (lf 11678277678) (lf 111058459885642) (lf 12282159251)) (node (lf 68723570810925) (lf 105564793733166) (lf 68723570810925) (lf 68723570810925)) (node (lf 1827035) (lf 105014769811498) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 891794094777892884) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 16644333688) (lf 221199) (lf 221199)) (node (lf 113812943986823) (lf 12482936890) (lf 113812943986823) (lf 113812943986823)) (node (lf 7181262891) (lf 1004413780731969604) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 972880879511109670) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3342697) (lf 945853786067976242) (lf 2617434119)) (node (lf 1581231) (lf 12885426200) (lf 1581231) (lf 1581231)) (node (lf 1728595) (lf 1004396184787566604) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 120954064461916) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 100066497314840) (lf 8117540273311982485564) (lf 2214731789)) (node (lf 1107989974220161174) (lf 900818886352863276) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426882073) (lf 81371645861908) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224522429) (lf 7748515293456293724172) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107389979) (lf 12215148598) (lf 1062970466124005468) (lf 6107389979)) (node (lf 1135011022429913244) (lf 837768492375031860) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876131) (lf 105015306682418) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 7305793440084505690132) (lf 3490065) (lf 3490065))) (node (node (lf 1237135) (lf 95667175669776) (lf 1237135) (lf 1237135)) (node (lf 5973286983) (lf 9150666030031676768320) (lf 5973286983) (lf 5973286983)) (node (lf 13429788191944845590572) (lf 107759924928580) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3547567) (lf 115456506216486) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 3252619) (lf 909834881834975288) (lf 1006739467)) (node (lf 11289920815357093109778) (lf 16912449560) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1089990970752647314) (lf 1004418175020449804) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440295513) (lf 7231790286609372577804) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10403094675) (lf 864780749122306076) (lf 909834883848290372) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 105558753935404) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398212635) (lf 115461539381286) (lf 51133398212635) (lf 51133398212635)) (node (lf 974943) (lf 8707836057283482812428) (lf 974943) (lf 974943))) (node (node (lf 51131384569869) (lf 981890282822516800) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705568800) (lf 1080962874132299828) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 118753631862840) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 909808496374530068) (lf 3359007) (lf 3359007))) (node (node (lf 1400995) (lf 113259361976336) (lf 1400995) (lf 1400995)) (node (lf 12175328513094792527882) (lf 138551887888456) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927727) (lf 108859436556358) (lf 7449927727) (lf 7449927727)) (node (lf 3260747) (lf 93466273447978) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 8707836073776157229098) (lf 1138821)) (node (lf 10994736874783114616842) (lf 102258474057752) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 129757137682628) (lf 16107044948) (lf 129757137682628) (lf 129757137682628)) (node (lf 17248952557) (lf 990907379560972370) (lf 17248952557) (lf 17248952557))) (node (node (lf 24740957888517) (lf 3506559) (lf 115456506216504) (lf 24740957888517)) (node (lf 7852171315) (lf 9150404801462079504412) (lf 7852171315) (lf 7852171315)) (node (lf 64327672045589) (lf 860285395295158292) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255135803) (lf 8117333081340843999244) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516339626131) (lf 117658683621420) (lf 8707836089169320017990) (lf 99516339626131)) (node (lf 33539064504365) (lf 1117012562409111596) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567320846287716436) (lf 860290894329774122) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8658067569) (lf 8707628896098669903892) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730829) (lf 138549404860500) (lf 121508719730829) (lf 121508719730829)) (node (lf 15369543813) (lf 119858981978166) (lf 15369543813) (lf 15369543813)) (node (lf 62129454227529) (lf 122608163815484) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457325) (lf 1062942977795899430) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 7969840214434912895026) (lf 4630618117)) (node (lf 7315365933) (lf 864791188308672536) (lf 7315365933) (lf 7315365933)) (node (lf 999912930287337614) (lf 14966128703) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329415221) (lf 1062968266563772504) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5301985295) (lf 107212048072720) (lf 882808888842813500) (lf 5301985295)) (node (lf 12617949332) (lf 119857237147676) (lf 12617949332) (lf 12617949332)) (node (lf 135804116066455) (lf 972882532805312532) (lf 135804116066455) (lf 135804116066455)) (node (lf 68726792364093) (lf 1062926485121597452) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 900818892459933748) (lf 990907373722501202) (lf 14429905047)) (node (lf 106115557187741) (lf 11677630510) (lf 106115557187741) (lf 106115557187741)) (node (lf 876645) (lf 105014769909802) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 990873288056438804) (lf 3285391) (lf 3285391))) (node (node (lf 516111) (lf 16913031292) (lf 516111) (lf 516111)) (node (lf 127008023109831) (lf 138550948364346) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726059) (lf 972885284470063172) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 103361878130726) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3342701) (lf 97864320352306) (lf 1237127)) (node (lf 1581201) (lf 109956800512024) (lf 1581201) (lf 1581201)) (node (lf 102158438020456222141603906) (lf 860290892316508172) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 129757338239080) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187983) (lf 109964249595928) (lf 990895279094595644) (lf 1187983)) (node (lf 66524279136309) (lf 837769590141796396) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426767385) (lf 105015306240038) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153060609606779068) (lf 8707745985290935238668) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698127515) (lf 1135014320695902262) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 864790090139303988) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 105015306780722) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 8117450179329202356244) (lf 3326229) (lf 3326229))) (node (node (lf 1826959) (lf 9297969740255699828752) (lf 1826959) (lf 1826959)) (node (lf 7047028805) (lf 113263120072776) (lf 7047028805) (lf 7047028805)) (node (lf 16980484331) (lf 945864779774967878) (lf 16980484331) (lf 16980484331)) (node (lf 3260741) (lf 129750157590566) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885804043) (lf 3506553) (lf 107759119401016) (lf 2885804043)) (node (lf 102816485367955) (lf 864776894657429532) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327403610195) (lf 990868890211549196) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305946681) (lf 666609717644263436) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161207443) (lf 981874339434151964) (lf 8117513256112264724548) (lf 14161207443)) (node (lf 103916399648923) (lf 1080969471201902636) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 118753631862822) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 990868891620835340) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663780156267462668) (lf 1116998271643877440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 131953475846196) (lf 565315) (lf 565315)) (node (lf 958565) (lf 12818645048) (lf 958565) (lf 958565)) (node (lf 3490079) (lf 8707809040083765051412) (lf 3490079) (lf 3490079))) (node (node (lf 160535408967724) (lf 119856431841296) (lf 160535408967724) (lf 160535408967724)) (node (lf 13893197963) (lf 981897974504915022) (lf 13893197963) (lf 13893197963)) (node (lf 16175194319) (lf 972888583004946506) (lf 16175194319) (lf 16175194319)) (node (lf 3211601) (lf 7969840210036866383914) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 1062942977796407338) (lf 1138823)) (node (lf 129204361715851) (lf 360472) (lf 129204361715851) (lf 129204361715851)) (node (lf 129757137633420) (lf 131955757547606) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852679219) (lf 122609640210514) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887652997286160605188) (lf 1335363) (lf 118755041148984) (lf 9887652997286160605188)) (node (lf 7852204085) (lf 7379562406379015110684) (lf 7852204085) (lf 7852204085)) (node (lf 48934106587207) (lf 860290892853379092) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 801717703244398604) (lf 16980598971) (lf 16980598971))) (node (node (lf 98966516703378) (lf 1597484) (lf 1062958371496099910) (lf 98966516703378)) (node (lf 68723570860061) (lf 1117024657037197356) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853149) (lf 891806191083634730) (lf 14832853149) (lf 14832853149)) (node (lf 8657969217) (lf 7305712375291212873748) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615939724) (lf 1135024766928781398) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47834057990151) (lf 7379562422871689527354) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282160193960349040712) (lf 105015977869372) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506479) (lf 103358120001574) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1155205) (lf 3260771) (lf 7969876243231931924530) (lf 1155205)) (node (lf 25841409253391) (lf 1080963973643681816) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583948873) (lf 860268902083624972) (lf 7583948873) (lf 7583948873)) (node (lf 66528305913909) (lf 122610042962008) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892722831) (lf 10939924496) (lf 7969903270327254335548) (lf 13892722831)) (node (lf 31339772698647) (lf 9150666010240467468316) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 990873288258060308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672121417788) (lf 7453331359479384997900) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107210772) (lf 12080930868) (lf 1062964968565866578) (lf 84628054252200188107210772)) (node (lf 139100906021021) (lf 138550143057966) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 860290894866645042) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 7231970434992514236436) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 864770297587499024) (lf 1319063) (lf 1319063)) (node (lf 7896134315035445444742) (lf 9298059838636526469184) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 1004423676336767044) (lf 15772246187) (lf 15772246187)) (node (lf 3522875) (lf 990899676335603750) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1187975) (lf 3482023) (lf 909830483788398648) (lf 1187975)) (node (lf 131954281660560) (lf 13825064984) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020456222074355730) (lf 891817738975625228) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 129755190820972) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319057) (lf 1335320) (lf 1062952873937961020) (lf 1319057)) (node (lf 35737953542169) (lf 12214255660) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564376776) (lf 105015977410598) (lf 14564376776) (lf 14564376776)) (node (lf 1056891) (lf 8707754992490189996044) (lf 1056891) (lf 1056891))) (node (node (lf 14698111115) (lf 12483584058) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 9298023803242437673012) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 107764957872184) (lf 1990851) (lf 1990851)) (node (lf 3473689) (lf 7748524305053594992660) (lf 3473689) (lf 3473689))) (node (node (lf 4362346525) (lf 837748701165731856) (lf 4362346525) (lf 4362346525)) (node (lf 13490512069) (lf 13422461000) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 990900776048754758) (lf 16980484325) (lf 16980484325)) (node (lf 3211591) (lf 846770192461004842) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11476770955) (lf 3375485) (lf 990900775847247928) (lf 11476770955)) (node (lf 133602945163411) (lf 1116978477548273692) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995624981) (lf 122604942589964) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950812216) (lf 76969572352012) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7748434236364146507923) (lf 1134996726765027356) (lf 972885278631592004) (lf 7748434236364146507923)) (node (lf 138001394393243) (lf 963880277192015916) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407855819) (lf 12818645030) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 81367618863124) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 13423108168) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 7379562420672666271798) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 129757338239032) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 8707836061681529323540) (lf 3227941) (lf 3227941))) (node (node (lf 30239724199943) (lf 138548129792016) (lf 30239724199943) (lf 30239724199943)) (node (lf 129206509461643) (lf 117661569302606) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 1004423676739420234) (lf 16040911023) (lf 16040911023)) (node (lf 3342673) (lf 846770196219133994) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548869) (lf 3342675) (lf 7969885246033140170794) (lf 548869)) (node (lf 1324114369164140550) (lf 85767544340504) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15906611403) (lf 136353267253326) (lf 15906611403) (lf 15906611403)) (node (lf 7584211053) (lf 1062972121162809418) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624369291) (lf 3506557) (lf 990902974870536248) (lf 13624369291)) (node (lf 8929061900174174208146) (lf 7379508363183486566428) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672078421) (lf 76973599350796) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712122584) (lf 76972793577484) (lf 16712122584) (lf 16712122584))) (node (node (lf 46732801155093) (lf 100066497314860) (lf 1062957271447568452) (lf 46732801155093)) (node (lf 9224227824150619963546) (lf 13825065004) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 12818743334) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 81370840088596) (lf 2023647) (lf 2023647))) (node (node (lf 121506840682645) (lf 13826023502) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940565910847266882) (lf 9298023804341949300790) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7986798631) (lf 1004410481660166204) (lf 7986798631) (lf 7986798631)) (node (lf 3211559) (lf 1062930883168501780) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3490139) (lf 972875381952938034) (lf 1597579)) (node (lf 8633913991695749628042) (lf 11677319192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 138553095848026) (lf 7449731143) (lf 7449731143)) (node (lf 16577880243) (lf 122609640308818) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246853) (lf 810737552788455440) (lf 7785480248) (lf 10537246853)) (node (lf 7852171285) (lf 900805693018800156) (lf 7852171285) (lf 7852171285)) (node (lf 119311441748167) (lf 891794096455729172) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 882782497342423052) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 138551552344108) (lf 990902975675990090) (lf 3691192343)) (node (lf 68723839311917) (lf 100067235512366) (lf 68723839311917) (lf 68723839311917)) (node (lf 778331) (lf 990896932791222314) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 801722105317441556) (lf 17249018049) (lf 17249018049))) (node (node (lf 270351) (lf 1135026965952036954) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 109963645616186) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 1004411581708681284) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 6979780646) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221666949) (lf 3228009) (lf 891810590539431986) (lf 13221666949)) (node (lf 16040452239) (lf 1135009369000722456) (lf 16040452239) (lf 16040452239)) (node (lf 184723188547600) (lf 122604942049292) (lf 184723188547600) (lf 184723188547600)) (node (lf 112434528969722038816768052) (lf 1062972122370768988) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892968591) (lf 1134996725959720976) (lf 8117513251714218213436) (lf 13892968591)) (node (lf 135801968418967) (lf 819754091852234796) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106603545) (lf 1062930883168428052) (lf 48934106603545) (lf 48934106603545)) (node (lf 139105067049149) (lf 8707709956493916209164) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3959660571) (lf 837769597188259894) (lf 1062968267100749912) (lf 3959660571)) (node (lf 864795044787683484) (lf 100067638165556) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925349) (lf 972882534818578482) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 846758100785922068) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 79170474704912) (lf 1269903) (lf 1269903)) (node (lf 4899528773) (lf 131954281152576) (lf 4899528773) (lf 4899528773)) (node (lf 110016824881924623630630956) (lf 1062957271447494724) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473729) (lf 1062958370958917670) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1646737) (lf 3277173) (lf 1062952873400696888) (lf 1646737)) (node (lf 11289668611578937106450) (lf 14630469656) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1089990970954113218) (lf 1004413776973873164) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 6567707499954620760076) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422773267) (lf 810737553593761820) (lf 891820486144081988) (lf 3422773267)) (node (lf 33539064487979) (lf 1116994970222805036) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 122608834625574) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 945832895347048460) (lf 1007727) (lf 1007727))) (node (node (lf 33537050976269) (lf 900825489529700416) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601592) (lf 113261777895476) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852597349) (lf 122609103093816) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 7748542319452104507412) (lf 3473693) (lf 3473693))) (node (node (lf 12953329821) (lf 9150449830861283524624) (lf 12953329821) (lf 12953329821)) (node (lf 58829979639883) (lf 119860189937736) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 1062958370959122502) (lf 7584211023) (lf 7584211023)) (node (lf 3162443) (lf 990885382684344362) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 8117513241818613563434) (lf 155659)) (node (lf 58827026571307) (lf 95660598984728) (lf 58827026571307) (lf 58827026571307)) (node (lf 14832672909) (lf 14630469716) (lf 14832672909) (lf 14832672909)) (node (lf 8657969257) (lf 972892981051457618) (lf 8657969257) (lf 8657969257))) (node (node (lf 24740152582155) (lf 3408255) (lf 972892974139195448) (lf 24740152582155)) (node (lf 64325255864371) (lf 7084369465202851627036) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610133) (lf 860280997248581652) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615707) (lf 7231889365801174908940) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980732527781374738436) (lf 113260637044780) (lf 7969939304621831503942) (lf 83418980732527781374738436)) (node (lf 35738222026797) (lf 14362001452) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398294557) (lf 105014769418282) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445859000902036996286) (lf 7231889370199221420052) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386137229) (lf 1335380) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940565910645915652) (lf 963870381587464246) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135255904018630) (lf 1004423675799896124) (lf 135255904018630) (lf 135255904018630)) (node (lf 3244331) (lf 93462246801446) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3293533) (lf 97864319959090) (lf 1089541)) (node (lf 33538124898317) (lf 12080021528) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717199) (lf 122605479125012) (lf 131405532717199) (lf 131405532717199)) (node (lf 1126035163082014898) (lf 118754235899992) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5301739535) (lf 864780748316999696) (lf 8117450201319434911804) (lf 5301739535)) (node (lf 12617949362) (lf 113260167282716) (lf 12617949362) (lf 12617949362)) (node (lf 119311441649815) (lf 945860935041040404) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366109) (lf 972854491232010252) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 13087653934) (lf 1062960570519355466) (lf 14429642899)) (node (lf 68723570810909) (lf 9150449847353957941294) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827031) (lf 93465468461098) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 909808493555810324) (lf 3187075) (lf 3187075))) (node (node (lf 778267) (lf 16643981379) (lf 778267) (lf 778267)) (node (lf 127008023060679) (lf 119859250413626) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 945863686705791044) (lf 16040960235) (lf 16040960235)) (node (lf 3408183) (lf 990895278289027110) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3178861) (lf 972875383832248370) (lf 4764917767)) (node (lf 1433745) (lf 1080969471201902616) (lf 1433745) (lf 1433745)) (node (lf 50033618231379) (lf 860285394758287372) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 122610311397468) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784716) (lf 102265520603160) (lf 972880880585080892) (lf 1224996691971784716)) (node (lf 135252682399894) (lf 98961684070444) (lf 135252682399894) (lf 135252682399894)) (node (lf 66526426865737) (lf 122605479559188) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104127525053) (lf 7969876222341210996748) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537361555) (lf 13087719478) (lf 129750157590632) (lf 10537361555)) (node (lf 1135012671898681500) (lf 102266661453876) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1925351) (lf 97863514972210) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 7453367392674450538516) (lf 3178773) (lf 3178773))) (node (node (lf 1564823) (lf 7379508356586416799760) (lf 1564823) (lf 1564823)) (node (lf 7047028807) (lf 9298276011418640646208) (lf 7047028807) (lf 7047028807)) (node (lf 13429788193594314358828) (lf 122608700784708) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178821) (lf 118755041148966) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1812045835) (lf 3375481) (lf 945863679390810168) (lf 1812045835)) (node (lf 102816619602099) (lf 1117024657037197336) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056095482002) (lf 972882532268441612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122665) (lf 7748299120674179547148) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013707411) (lf 927831143905607708) (lf 8707773037675025088580) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 963875879145439276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694859) (lf 115455096930342) (lf 67626072694859) (lf 67626072694859)) (node (lf 909407) (lf 972854493111320588) (lf 909407) (lf 909407))) (node (node (lf 85835946946058649289785356) (lf 12886237248) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559201) (lf 1135006070466052148) (lf 12953559201) (lf 12953559201)) (node (lf 7315693637) (lf 122610042732600) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 7969939277134040809492) (lf 3408159) (lf 3408159))) (node (node (lf 1466531) (lf 981863889644453904) (lf 1466531) (lf 1466531)) (node (lf 12175328519691862294538) (lf 9150666034429723279432) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 122608835002438) (lf 7449731119) (lf 7449731119)) (node (lf 3293515) (lf 7231970447087142141994) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 990885383489945642) (lf 1204357)) (node (lf 10994736881380184383498) (lf 105557411594264) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 120959836651660) (lf 16643981396) (lf 120959836651660) (lf 120959836651660)) (node (lf 140753663541484) (lf 990907373118521426) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 990910671452045368) (lf 9887652990688889487364)) (node (lf 64324987412501) (lf 7379535384781250838556) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 1004400583371014164) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 765688909446594572) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516339626117) (lf 119857706909740) (lf 972886378948526150) (lf 99516339626117)) (node (lf 68723570860085) (lf 16107044908) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567303803656110108) (lf 882810541734133802) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 8658067521) (lf 765693308298412052) (lf 8658067521) (lf 8658067521))) (node (node (lf 6936696433977169445004) (lf 981902379597906006) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026930679425286276) (lf 131953610063926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 1062954528037240892) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 97860293378086) (lf 3359023) (lf 3359023)))) (node (node (node (lf 172037) (lf 3162467) (lf 8117414167024857743410) (lf 172037)) (node (lf 7315234829) (lf 900819985864507416) (lf 7315234829) (lf 7315234829)) (node (lf 1071978770998050958) (lf 12818645087) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867109) (lf 1062972122102333528) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956875) (lf 963859940119330832) (lf 7969885255928744820796) (lf 9731956875)) (node (lf 1499191) (lf 131951865233436) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 972858889748545556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419804) (lf 76973599031308) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 963870385950048390) (lf 963877534721294388) (lf 990907374527807570) (lf 963870385950048390)) (node (lf 139101174472891) (lf 117659421818926) (lf 139101174472891) (lf 139101174472891)) (node (lf 942181) (lf 93466273767466) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 81370840236052) (lf 3293443) (lf 3293443))) (node (node (lf 778255) (lf 1117024659922944112) (lf 778255) (lf 778255)) (node (lf 118211393151111) (lf 9298276008120105762874) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 972885278027612228) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 891820483057057830) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3285391) (lf 1062947376379822130) (lf 1630343)) (node (lf 1974465) (lf 13422362648) (lf 1974465) (lf 1974465)) (node (lf 102157552558725185994768402) (lf 882810539720867852) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 12818743400) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 13086916632) (lf 990895279899902012) (lf 10805715085)) (node (lf 35737953558553) (lf 864791188308672556) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691900403601495457864) (lf 122607492284454) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9445872513899808129212) (lf 882782500563746828) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550627475) (lf 864793393975787578) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 105565196386356) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 122607492825138) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 882786897804951572) (lf 3375385) (lf 3375385))) (node (node (lf 8191210140627507527822) (lf 7084369458605781860368) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333745221) (lf 8855365006862502707272) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091621) (lf 1004418178912763974) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293509) (lf 801734195918815274) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033517067) (lf 3539321) (lf 1062957271447273528) (lf 5033517067)) (node (lf 133603213615283) (lf 900805692213264412) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972369429) (lf 1004423672578670604) (lf 48933972369429) (lf 48933972369429)) (node (lf 66527500640313) (lf 8707529812508821061644) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013756563) (lf 981891931620196380) (lf 945863680867319876) (lf 12013756563)) (node (lf 138001394393267) (lf 1116998268757737516) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439179) (lf 122610042732582) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 1062926485121990668) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736230924) (lf 1135012670153392192) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 136351522422836) (lf 581699) (lf 581699)) (node (lf 827461) (lf 14966128696) (lf 827461) (lf 827461)) (node (lf 3522847) (lf 945837293393559572) (lf 3522847) (lf 3522847))) (node (node (lf 160535408902148) (lf 9150566924451595370512) (lf 160535408902148) (lf 160535408902148)) (node (lf 15772377291) (lf 13825114190) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 972888576562495562) (lf 16040943823) (lf 16040943823)) (node (lf 3244369) (lf 8117414162626811232298) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 93466273841194) (lf 1204359)) (node (lf 837765199679471754) (lf 131948911886360) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 136353804124246) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 1062964968028889170) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940491) (lf 138549404860483) (lf 120953259130936) (lf 9731940491)) (node (lf 64325255864341) (lf 105563585773596) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 1004406080929234964) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315739) (lf 7231925394598193938444) (lf 16846315739) (lf 16846315739))) (node (node (lf 98966046916740) (lf 131952334995500) (lf 8117513259410799607882) (lf 98966046916740)) (node (lf 35738221977645) (lf 1135043453861691436) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053766813) (lf 945849386612178986) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 7748434233061047418900) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414155484147122316) (lf 14631067738) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768226848834) (lf 105565599039546) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196222757368004680) (lf 103361878417468) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522863) (lf 107756703383590) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1220741) (lf 3309923) (lf 8117450195821876772914) (lf 1220741)) (node (lf 11142328850567594852366) (lf 1116992771199516696) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302198289) (lf 666609717040283660) (lf 5302198289) (lf 5302198289)) (node (lf 68727329300533) (lf 120959097700444) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11745222795) (lf 13087408144) (lf 909830485801779260) (lf 11745222795)) (node (lf 30239992635415) (lf 810743593928343596) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1004423673115541524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 7748479264659274694668) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10330573028832560988180) (lf 13087703092) (lf 990910672257384536) (lf 10330573028832560988180)) (node (lf 106115557138589) (lf 6863008549512073887796) (lf 106115557138589) (lf 106115557138589)) (node (lf 876611) (lf 882810542271004722) (lf 876611) (lf 876611)) (node (lf 3178765) (lf 7305757411287486660628) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 9663873040) (lf 1319055) (lf 1319055)) (node (lf 8486430125394151096454) (lf 113262583201856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 107764958167108) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 107759119400998) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490069639) (lf 3506545) (lf 945859281344233528) (lf 13490069639)) (node (lf 1466419) (lf 688152) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 891789698409218060) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 129750157590623) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 1597464) (lf 7969885260326791331908) (lf 1204243)) (node (lf 66524816023605) (lf 1116992771199516716) (lf 66524816023605) (lf 66524816023605)) (node (lf 16644776150) (lf 107764957872166) (lf 16644776150) (lf 16644776150)) (node (lf 1056887) (lf 909804097522712588) (lf 1056887) (lf 1056887))) (node (node (lf 14698373275) (lf 13087752250) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 900818887158333492) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 107758515421240) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 7969885233938512265236) (lf 3490073) (lf 3490073))) (node (node (lf 2214797329) (lf 102264245534736) (lf 2214797329) (lf 2214797329)) (node (lf 14564270279) (lf 1080973869248577608) (lf 14564270279) (lf 14564270279)) (node (lf 1135039063399416036) (lf 1004423676470984774) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227975) (lf 882798990016839722) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13624254603) (lf 3391869) (lf 108858631045176) (lf 13624254603)) (node (lf 133603213598867) (lf 1134992876326191132) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158341) (lf 1062954524816015372) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445145505848) (lf 846753699786440716) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 8707836088069808390212) (lf 1220629)) (node (lf 138001260109995) (lf 13422362668) (lf 138001260109995) (lf 138001260109995)) (node (lf 120410684874907) (lf 6980100134) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 846758097832951828) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186381) (lf 13423370312) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 864791189650931766) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 7785406520) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 972858891157831700) (lf 3260709) (lf 3260709))) (node (node (lf 56628540203047) (lf 85764859985944) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 8855401038958056620110) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 111063493050442) (lf 16040714415) (lf 16040714415)) (node (lf 3162451) (lf 7305793452179133595690) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p35355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172c397d18d0ef9150635785cc81a342742a6854b0a9215146b580d1003a008c03587310a7614f430d861d211e409c39a90710af2426c8d98541210a022403f8fe51d5e00cc8e287790e5e1e143c6821705ca3e8c14482b7040e014483d83dd078212cc25882ce8a83034439a90710af2426c8d9909d0e62186c84785410a7a01ac01185630a96152423684e70c160fbc8b785c88e6b4274398861b211e150429e80d100d6008c2b1854b0a9246b484b8491236a0e1c3e7872f0fce1cd4757807f2382421239ac3850e6a15ea8d6d09d0e62150429e80d10046158c8d69085011201fc8de8fe51d5e08ac1ea8735070e46e484d51cda3121f3a8d6c0d1213a1cc430d908f0a8214f403580230ac6152c2a491b5235a1f3c39787e723830fbc273846ca37b152c2a4847f23791cc6398909b0af241c41ba80d1213a158c8da91ad0f9e1cbc41b87351d5e01fc03e90851fca16b48f447398d9e0d2a39ac563213a03442bc9071236a46b43eb87390f024764011854d0a921cd47f281f703f208cc145829520c2470481347358fae1ce43c08579235e41c2398c5c101a2158c8d9857b0e620de42d3873507ba41ec30585810b9246c62a1884f10f220da39ac5a723611cc68428fa301a201fc757803301123f942d485c10af646cc00e85630a9615142c181f70ef21cbc41b854306ee41ec1ee83f5077d034684e85630a9a152c39891e1239e41c42bc8041213600b40688f33006e47b47d18583239a1de43bf872f0e6a20dc4338733212e47ac1bc85a70a8547b630d861d211e03ec81347338d5e125432440d19f46427439891e10a9a152c8e79071008200b407790270c3a158c2bc909b01a21de439780f1211e1ccc23d9097106e0dec2c185430b4e47ae2009084a3d3150c2c18fa281a335ac6b788531d5e07d411a80d120c1214e019823703f51cce3be877f0e661cd442988670c921abc84b840f08023abc84291e7846e479630591e38b4e17228f0c54d0a960a9c14a8f33204e00fc8efc0ef0059473e01d8375213a158c8e7803f1e660a9c8d491db8fae1ce43c081f8a39f00ec398909d0ac615342a5802d239e1f5c39c878103f20a9c14a91db1e654776151822903f5476e0779026a39f0dd48d4838f1e6611fc078908e8fb716a411885c881a3461c0c7918101a202a2398c7db00663abc39891cf20c147662bc803b20e11cc63ed909d0ac600ec15190710af2426c398823503e9475e05481790306075a8eac38b0b9a474e3e9918d90da214a3edc7db239a463483851cf80aa014c0098d6b1ade473a8c3c189230d473e06c80a9031205fc0eb518d80aa014c00f8013213a158c2a685491ad635bc0fc828b054e0a8c14a8f3320c2409c14382f305ea3f940eb91af030a463475751cda13a158c2a685470af2426c0fb81f9045a08d414a91cd1fc91f6e00f804900ae41ec3ed90710af2426c3bc872f106e1e343c28fa30b020ddc84e85630a9a152410382b7239e3f942d4822d0a861874813828905ca085c038807723a33abc20290848fb71e0439c87d70ef21cbc3ed858106ee42742b1854b0a920f2c1d2838d093611fc235908ea39f015c83d85811f461de439787850092081411d854d0a8e088a398c05720f6158c1e78730908b058c08d47318ef61cc4422805720f61604305859ca39b089483082f3204d472e3eb873923931e040fb51c78e6a219c32451c58ac607da8e1c665026a0b328e0c2f3050d46fe3bc81f6a37b423c27b846ca3771f9c43c87cea3731f4c3998853236f182c2e451b587aa42628d8c579213646cc84c85630a8a01ac1bc860b236217248b783eca36708b411b8fe500fa3aba8d8c027003a107c21083bf20f546be01a822b0aee07da8d6c37523523ccc0118015070e0e2c2488035212e3abc8d5c191023546a62b98039092e0e3a8d3c48301c6044a8d2c575054e07ea8d1c665026a12ea8d0c77f0ea3215c3a8519f8fce21e439f519d8282466e33f91998ebe20d443a51978f5a223443741238d36141208ec123002e04722e7c07d0151172e2e785350b9546568c08118a327169c2e651918c8e14ec2cf518f8a7216728c6c119004646048c3c0db0151460607680eb03ad45ce2c191870b3e46043c244378bfe10da36dc5310bfe10ea36cc6d90de61b6a003c007000645ca3c5c531086d1cf639e878a8f131e243f1c8330fc5462e43c87e6a3131cbc3ed5187800246162c18204a3071f6c8c0c879108545fe43c878ca2fb008c090517b8fba1fa2402c735100945e600380010b020e8a8bbc59f22eb1cc442247dd8e621f728b9c5a707d945c61be8396a2df1f9c43c884e8f0f21ec3c3516d81de04823f7c7390fdd1e9643c87848f1f1e94436878ea2d7160c2cf516981e204823a5c85d0e95459e097813300594596098812d00592e1629683f1086d06d60da81ad0d220bc435e87b5111a21f21b5c35306d5294602e8063005928fe04980ce946b28fc52882e105aa28d2528ca3f170a0b4c5284a3f85be0b4416e8a3ea2c706f40e2819ca2c306fc0e3819ca2bf124423c9094a2b30f64858503ba2b6456414e828d2075456e14c915aa2b3456c8ac515d81de00b42ae8286a2b70a8c148902ea2b3408c14a9068a2af41943059066a2ab30942628c1aa2a7010c090438986ea12341c451518abe157403080650059) (ReplayFast.packedGroup 6 0x46ce0dc8840a34b17d421c51878bea185a8aec3a90979455607d862d050d28fe009801f0241225e02191d684fb0d7c13e489586ea4752449d22d22a922467dc922a911b149c91147338ada1cca2a0c56d0a8122060ed8a3e90ff07bc8ae487b8a4e48ba34cc699237921e61ac921090e70d4c8fb486d86ea480a42ec5ad23d920d601b91a4906715d48ee4827807a461a3e6c03923650db61a9836c847f0d6411f439f86ee0e7a1d2c37707490b161ab82c484830d6412043ed86f20fb2176c35505d90da61a9836886cf0d4c1b3436586a60d921c5c37507150e2601c8388870f0dd41c3438f86ea0e3a22cc37b08b10e861bb83a087470ddc1d143a786ee0e9a22ac37b08a911761bd845c88af0dec22b44f18a4e13c227ac52709e91dc63e687708f971f343e547bd8f9a1ef23d9c7cd0f651e7e3e6879e837320d40dc4769906a1da23dfc835104d1d3641a874c8ebf20d43af40118f7e00423c1c7bf0f051d163df87448f531efc3d4473790661cda417c833105d1fee41987fa8e8720cc3a1485b90ba216a3cdc85d0f351e5642e8794901321cc404480f90e6203a433c88110fd208644088208f6f22043db479391021e4a41ec88d10791cee446873a903f223440f480b911a202a3dac88d0f691eb644687ac90af215c433482d90ae20b240dc857103520ae436882a8fef21b43fb47eb90da1faa3a0c86d0e81205e43d88168feb21ec3fa483790f220da396c8790e591ffe43c87fe8de3224c378488f912e1bc2445c88f0de1210644a86f0907f2244378483d91161bc22a1c83d0a8520ee41d8542907320e42a14837906e150a3bbc8410a851dd641f854283731dd40dc47738ee606e23b8c77703711db63b881b88e771db40dc40118e76004239bc73700211cb639680108f1b15b43c642ef86aa0bba178c35505e113ce29384f2894314a425044a38a52128a252c52909490fae1bc83ea87df0de41f743e986f20fa222dc37b08b548ee0f6923a86070d74181439786fa0e5a091c52d024548561ad9214962b07b458a521786ba485a907c0a5241d487e1c1921ea40b16b490251eb8c5a47aa8d4c3752351214e2b88852a38b0d548e247e786ee1f9a125c361049510ee298843a843f07b410f422383da088a110c1ed04411406296850087ff0e041ff44358a6210d2219c531086510e6298843885970d7c16542cf86be0b3a233c38308cd0c261ae830886030d74180422583da0892140c1ef05010a160f7828488df0e0c2374469870611a21e0c37f078112fe29784be897b14bc25e44bb8a5e12ea164c35f05910b361af82cc851307bc144428383de0a0a143c1ef050d089e0f6822687870dfc1e143bf86fe0efa1ddc37f07750ef61bf83bc88db0e0c23644b78a5e12da25cc52f09710dce1ad8372a47b17d45c245098a5a1422282c52d0a09140e29685028a0f14b4283521b8706486a5adc1ed16b5468e29791a2834307bc0d051c386be470a7e1c19302391d6e439875a8edf1dbc0dc4f059e0a3c247e7848d1f853f3601c838c902320d440847b190e61ec2434c7d710d13c0e7818fcca477090c0408222a47317442eb8560a46f030c05f802c871b0dd41c64fb99f7211d4247848b1ea13ee67dc848308fe3d4a7dccf6f092e43ca235c38308d53c167dc8fbb092e3c127dcc48f09163c02781d2371e06125c7dc5237890611fc780523583ba0c440a38170a467120c87a5231892e120c87b476b8f9a1daa917c14d0d2a113c27943038d3a0c0a1cbc041072d48b626984c514c917c62f985f10ac121c64398870a4573d6c880847721f12b9e7c29105090244da54dc6f50dfa1b42235c62d08d529f65738aa115360c3c53e52298a5e19841d784bc9f9b3c247e684811f85489e6678e270902373a912cf4b2196120485a446b81f611aa911c149089e13c258ac3810b7a1582573cb1515ee0c4457352218086173a182c35d060945568aa844f183d487e078846ca43b14bc26f521b8a5a14bc2334b1586320c945d04b119622113c58a5219870603c423552178d3a0c128dec721237948563918372a4270e0c23550e7a1ce10848785211815a0902907c1e5067a1484905430786ba0c1a906c35d0d3a0c1a905c15303392d6e2de808904492d262b4859e8bf317f42fc8560842f01c410b4a3389aa2f92515c4cd09962faa514ca35145228ac5a082e3169128ae16b82db16b528a651a8a3314520b6451552098dfa1bcc3445207806a480a902c077042d480e2b7838e8faf20cc3eb520181c600dc1538483234a4684088475390661d4a3aac7bf0ea947fe2a785510d5147f637f8701075210ca8fdc7230dad47e62f48359015a08fa8fbc71706d147d61ba856f071547ce2b686b10b9947c634b871f0e1d47be1bf85310a5e0f0a8f6c07704291e8643c87a0a3d703ec23742c386ae0b0a13ec02d22ca09f416651e98a5e459c016814f03ad47863e08797911a1e5a3b1c8810ec51a5e34c86970ac147662db8600a39f1a6c28f86d6886f14c40638436a38b1a540a682eea3830d7435291bd8be21c3a8dcc52d06ba1a9c38741a18c5a03ec142419f833e06ec0d051b3852e125c0708112a35b15ac0fc47e78b1201441d2478d854608d40fd478581de1a2a068c0d12131171e30585c68d17010c0c781188d0f1a2c37a86868e6b1c84368473183ee)) (q (ReplayFast.packedGroup 6 0x33529c5c0e301c233b466a938986ba0d7c9c3c0fb0c5a0a229c2c35d06be186430d828901f633b29c1c35f06b62b5c16d8a16a7030b6c52953738b524dcc668537f83e61d063a08096a6f708d4114937a97072f3416d8b82a6fb0d741b0936e95bf2bdc16b8adea6f73404668937986ba0d849415377831e0d1a9bac07101354dce1ae83610b4a169c113808919d11d063a0877ca6e306448a9536f80fa087a9b6c037022246868d081f8a6d70f2c2c08b48a6d30d841ad825ca6cf129c90c5365807e4d8e078811ea6c30f841cb4b43968628b416b8b52a6bf0d7c1ad8cd914524d7637d87090d054d6e32388570efd4d66680823718854cfe266933ea6af0d54348883ca6ab2fa45ea844113d54d4e01d91cb070d3c3e01d80371e1d4d4623184be8c4f18ac313534f8d221af29a6c03703e54d2e37a84bca69307142845347814a07940ce534587ae2d2205cc15f0d4e141205bc0b7017200b2920d24106d94d0e0a3869105dd4d06198820b25094cfe094864f09454cf63db888aa67746b499cc7830eed4cde2bb838ca4cf0c749335335a2ca00b413882cca66714442878c18858b0b6c0938651058928ce51990a50cea453a519c6710cee42a2515c4cd09a63032264ca2b14d6295c2648a64945728ac5198c1ea6632c6457f84d514394cbe0b5816d1ce12ea6348868f17514cb62e186c0a65704d425f532981f203d40eb5323a3024c3601f811aa617054c19c8196a60b0784191871705ba0da2980c35d02a6075a956c0c50bea4ab297ac153060d49e60aa83f70a0d2316290930b118a27de19e86d8918b4c04986932913f64c9c93c8c25118a2ecc0a689f706164c1497a49f7a6024c34462932713ee4c162ff931f086d477e16b8a6a93ef4c04986932724f22c6499489fb264627860f39214918b4ca4980930d264e49e458c81bf018203140638b3b0bd223144d689b113c24c1499149e1838e14848ef48c5837e071c0558521118623144fb932b13c2477e19e91df242d4cae1058695029a08fc3cc87b726320bc44f3830b24294c369808c29049e4cac052930ca577088c2fb92baa6174c04985932726524cae603843d00ce2faa994d30118514c9e61489fb0882301a992c5ff018e10e2991cbc917663094187814d25e949460a880c124a1477e0df91610336029c8ef52db82564b6a98cc30f04164992985d30b263217fc063843708720e0420383f526420cf40cf8153242e03bc0f78057005a0cf401f819ea64310dc06385ff263f2d6c125531d830a460298dc28b25c640ea98cd30b26024c349845317808e047a986d30d2602095493c8c2917922c6459d8bb3184a29ac38e820b061e1a540a681e1262b0bc4988836aa6270bc4988c7b70f854c36980920f067a09742909290a6174c34985530f80fa1e52986c40b086d4c2e98080a526130974983c1e7260b0d0c90a52c3a5860e2a3cac5b504451e462f4830f041608e43c887950f2e1f1c11f81a724854c0612c9300a3c3478411f529b867a4a6a981c2951fd949e628d9278a603095c128872113f62f2458c8b3b03c602b497f8c070bb6148430b86ff0dae0c2c19e834517662ddc10592930f2e1f041b282dd14d54bfe39092fd8bea4ad297dc20b061e08e43c887950f2e1f1c11f86e106d54be60a99216a5ef1f041b652f597662c6459d92f38d2a4b32978c03d01514bbe2dd8224a5db04040ec8170a5d71a3c35e52cfa59e05c2974c03f00d14b9e09682c8a5cb09848e252e381de0a02970c135097906d610581b4a5bf0e0c1c08502a59b082c8fc92cd05e14b7610591f8a5b7194c16152d987f2057428352d787e21bcc37b92d58a0e4b4e0e3878aa5a31dac0b952cf8ed21eea966c7b70f31499e0a3869124ce05ca3b6c75b0ed94b2e02180a8a593052427952c7838e141a962c0970e8a1f62961c59f258345d43e8526fa4de0db294ac35d25294afe01f91bd00594af63ad87c506d94aee2de878aa57316341e052558d36495295bc3ad08694ad62ed8616a56716d41278222a56303bc957c03f023d4ab61d68438a5571bfc30b52a986d605cc953c7690f914a96939838ca547053c0a88a50a543053c0a8802ca53f049c0a0529d82aa067294dc15324194a663a28854a52f197438752958d420c14313c6270e1d4a4e2f7823ea523079c905528f8b3e4a368ba877aa5171de430e8836a5130cc4763525b8652496a943c20923f14a160a3869105e14a0e2da8220a5031c5c93fc36b0d7a49f643387c2a4f7082c17852798d3649de0aa9254a4eb45d442852738f061f62938c36924df488c0a0526da2ca0b3a935c6a70a1149a6081813c84ff1a840ab827f06111dbe3b1876ea4cf1af43b5c76b111149960a6869505e1498e74982372029498613c82c8a4bf49041b5525d8252050292dc71706d548ae915813aa4b3055428352578292144427ac68f09e949561f88506a4a715c411b88530e5e1732928c3f50115493e1f88436836b1a4435e81b510fa1e5c11f524d82be1a9c283524b875210d2924c10302e1491e38284bca48b0774921c71d06d549063a687c8a47f1a6c283522f8dba0daa430c7cb10c148ae3b18758a4471d7c3e4521182921a3c22784f2a40720143ea51f78d1e13ca8f6c867111547760528198a3af107420c83f10a45475604080890f1546f6029805503ad) (q (ReplayFast.packedGroup 6 0x2dec592820b15b5044e8d08112968b15dc01d81f6968315dc01d91cb071d2a0e9d681fa84cb08445418d3d1b06327462a803b0aee0a4c0fc87810fae09946cb886d16823272132c03b0aee34f464e829303f21de41ba93d71a2a0ab41328b41892e3672132c54106ba0d7c1b08b45169a2c841328d26950708440e081c91682313c0cb8291055a150454182b918a14f860358226968308445a082ad27c608a49f053e3842234fc148835d26fa4f7c68b53e1a6fa345a5a0c2ad06ba2d049f08c9505222d3417393e2a7c30d741ad82a1169a2d541878ace96832d049accc95092e35526b2c5a90b99166e2c1860b0b352d062a0835d06be0d6c14893e127c6125c6b282b9168135969ac857700760d741ad8d651af208d42d381fb0efa46342e68ac927cb0c4c5655359a7ae34d26b2cd0f26b235929f1d37d191d4f86148835d04524f7e1738ac890ef1f2c43b47a984da1ea43bb40758e360db2025c075009600425a0cb3f16820c3c563539f808646ae078811a9c471e841354a8386ba0d7c1ad8b3f16820c445414dbf8e7a1f626d4c47f071d21ae2c18dbe84234ed46d4886b0422330472b82a7007607e43c087d7235138562d485c896ff0b6c1718b7e9b5308446df486b842221ac6df4d2783fe084c41b486b86be0d74971828b0076349c9cb886a9a4f00ec1af835d25c60a2c9c48d2718d2321423f93989a4f0d7c1ae92e305560a2c9d585570c3203bc9c480431b52385472b86491c46345435991ab1a4d388e6c8803b275a20ca70ac35d06c24e7a6d4c0431b52010c23f8491235638526d4ce2308f246ac725421186ba0d7c6d4803b04224b8c14591ad0f021f5c9e853db88fe32be3398646842336a49c48211195e30f49ed847f19954f6e01d85410b060f541c687d122ea4f6a594c03b235a1e043eb8b28842336a4108803b235a1e043eb938927c24f7c63453e1807646b43bd91750a82160c1ea93dba7b616729efc48116530f541c642119b5200ec1ba85410b064e241ae835f06c20a2c15382810506008c30c8557044e34d47118481275a07dc1ea838d0f9e20dc107821116514eb63c087d7071d36a61ae835f1b520a2c9718dcb054e32826d4d3891b5e0dec62b85410b060d741af8361275a0a0497182830046328430c8557006e089c8d68d170ef220dc2d485ad1b8a102c6d453ad98ae4f7c8d681f5006e32849be82ab27594f7e62b877b22ea00f42a0858327b616741e280d9079e368c9eec05700d14f6e30193d986c20d6c06c825ca7af0d741b085b5273d4f563c191aca7a708dc0fb53d187aa0e2a9e7c28b23594f3639785c8a797160430583cf0b3945ee62b822b1a2d45e633b859e9bff16a42d38d2d26b237fa003c421000e45ec8bc4c6398924d6463153c98b0216729e3c5a924eb15942c083cf0c16167493a85c88e7f1cfc8c583eca78b45ec1f648958d5e22529cec6b527394f0e0fc93c1a4e60e2a9dfcb7d05b62eea9dec07100e6345c9ac8da8a7770a740fc53b98fc61dd29dbc2db05c62b5a9dac56b0aee36fa9d9c19306954ec615a93ab055d4ebe8ba859aa75b345c1148d82a7570d741af93a981de0a228ccd19902794e8e01d93a303f14e9e3398b76a74b004c00f811ea7471dec8ba936aa54b4a940fc539f80fa089a9cdc071012d4dce8ba859ca6bf1e0c0fb535986ba0d84947c5bd0112089a683c81110813406946859c99f316a441b4cdf8ad60a6c66f4ced8b5a0fb2674c77903f1322e2b382971915338e2b58cdfa51e46b266ec575052a07e2668c4cd13e526f629580b5037126ee4dd82d91379322e30e938298871cdc3c04b2f831e1b522a0d39b19be15040198c43082234042b893731a0e2cbc8c5884f273e1732597d39b19be15040198c43082234049b981c919ba1c0c202850719d2000c67c8b2f19160fb41f7842109d2338c67683dd243e15241cb4541a736337c1ae83610a8234042bc84110806310c6749359274616942d6822119a14d66621935926be0a2c0f953a380e64e6c66f877923160fb42108ce327430f741cb5359a6b208ac6684541a736337c9af828b0a82310c2028ce91a0e4e749cfd359045a33429cec57103f61cbc8c94d0799ba33e43578d068a834dcc66e8cf926be0a2c11b88530efa46342a08d06a737337467c939b0922341a9cdc03b0aee4d7c1459399a3b60e3a9cbc78303f14dee2e488550f0607d266eccdd26be0a2c9bd8cdf081a10042078d0119d2310c2b893730066214c03993958ef21e043be918b0e8646341f68097088217229bdccdd26be0a2c2bb803b03f61e043eb937b07154e4e33484e4a71b01cc67ec7810e86026a679c581073d2cbe5978d07092e337c67985791a024dcc24a8cf919ba4e3467e877d231a15d48db4cf3965e341c24b8cdf091e4d84679538f894e4e2e02b83c099b301dc2d683ee99ab01cc04d4b2fa71600dc9af828b271a1e043bf875310ae04449c78d07165e4d7c1458cd50c8e0b8c66c537b87aa33f266ec35d06b64dec9ac8cdd19a208b41158d0118864e46367819506954e3601b938d271f15ac67e538da6be4e1614581f8a70719c4247864697431dfc42b8642965f33645d08b2f27052e869ae8b2f06b62bda597ccfd06ba1bec384836106b64d646688cd91a0e1a0c3398ba104162cba9acd37d26f24d6266ac61d270a) (ReplayFast.packedGroup 6 0x160c6704865a2ee2192718c6730ce235ba6c0c6771b0138762748c0e9c0713a46094de58a5e0f1427145739c9e023420d94171c3237f46f28dbd0af215cc9b08e2c8ae711d42b94de5811a0e1420b4dd38b0633ea6e1c5b50bbd368e04684168ae714bc298941d0ae6377a6bbd41d1bbd3546274936a998b14bc6f98df91bfa11c4606849d283a374a64ac03303ed30d62b5803303f52fee2bb8c949053305c2978a2a8ee314bc2988bfc8ae712742108bf2821b01442c483a28097012c6e18573021a1be438384f31c621a043b884cd182d1dc672d804b1b8615cc2798e310e0e1be434087711c061c0429784010806390c72a86d10d5e30823b8d41d1bca0434297853108422fec2668bf289e714bc27946218a5e14b4234921b003e15448f745739cb614bc3108cc5091e15ca310ce5b0a5e505c70e84750ae738c4279c3e109b9012e72d940500950b1637c87072829012e01d810d0a5e012c334921d145638c2025ce5b0096186c2b9838f0faa215c3238e5b053a35da025d36b1cb615cc1c787d510ae1f3c3d087d9021a30d429785250a5a38741c191eb1aa2368c30e87550ae60dd414b87cd01c2192432381d902921884136826b0a2213cc18e8127104620a43d887bd0ee20b140259284a80b125c23f940519895076297853100ae0f741de536b8a5a303a6d1d417198936566d187d898fb14b42988893811216f41ff48698d56148a3a8c01d01510436a0e810d1c3a14b452f844f14cd0436a0f9417198a043463e840f14be4dac6e1410d8a5a486c2978469282e331472d846b1aa20a5c06f8549283e21a4355852302c6224c7188031021a1d443ea91a926c2370a449c4c10df21c1c6ca8681198a224ca02d4171c39281e2978531280921a6434941f0e161be42988a07198a185c52f936b1b8610047018a5d08423794534843d07ba295a449c52f0a5a137c718889314bd281ea0b8e1d0df214bc3838e5b1aee1a0c26f8e3108ea19d45304869a83e281c206841314da370c63e8521006a505c08e8e5b1c3a0a2c2b9861b08fe1924434838e940f281c6624d959cb638c42478a5e940f507c20684131b8631f453685210d9e4dac6ca8167140d50b693e86b8a8570bcc1a454298a5e14b4a0754278a5e14b429883bb077a153c00e83fea84b0bcc1a3542381de047aa0fce430e021be4a0f86d528460d142968a0914ce143c52f54239cb635dc14e8a2ea83f390ca0f852d14cd5086533941f94da143452f5293816a4a4aa0ec52f14c950261ef9402902f205c3e851e1816a17bc8f0536b892e396a972c695267a4b92630c71d06cd314e63e940918e6314ca048c73283a4dac6308c7ca6d711cca0b8c6c98c331842b4936b10961f5c1c3541d98fa5024620803918c215a4639848d071a1f448ba936b18e6314e33b8c52a83713345b85409a81231f2a0cc84b0fae0e2aa0bc52f0a5a504aa0ac6832439504e0788468a82319a426f540f870647aaa06c6cf0326148aa05c2a703f15026630803b0ad20e2c3e8917526d6501e334921c98c314bc29883c50796500c630536b8ad214bc298936b18c2311c2c1859f280b0f14a01c05707795006353815f060d49fe38b868f24fd1886310869104d94ffe19d9216a7fb1c9434453fb870e4b06960859ca7f30f5c2b4917899a333444fd53838ace4e0a9fbc2e504494fd60288204a7e708dc41a53f18f6e0bba9cac0730b4e4e529f1c5b527c54fbe1438557044947263a191c8a7db0bcc5ad474f8ffe1d3a398c6af0e614fae3828616874b116400583a4a7d308dc9ac53e7854608cc0fd53e385e608929ebc67109ad4f5634d8500a73315ac0fb5391854e46b29acc56527964cae94681f6a55301cc04b523d89ca3974392870ea34305542844e5d89ca196426e4e4b80e6169c1f64ddba7aa201a10bc5a90462085a6dac69d0da5368e3aa81109b3b186c0718237054e20d43bc877f0ffe215c6b8c4590c8e34d624d866909c132ee332932a9933015c1e14c95807607ea61ecc3d03f131a62bb8c5d807607e2594c71b06d221dc33e45c786ba0d6c9c842658422099469f8c57194200dc14980e10b8e36d45948c5d0ef24ed40fc4c5d8a82074c1b0835b0f4a1e84135853b0c32188c1038daf0092014469a8da2989315d430e81f904d630f63d0877896530844592cd3f0a8228e615c8d5c8b8f084469f85c71942123c6e545c7994215041af8d5d057228e2132c265042215041af803b0aee171c6278c3d052603845928c4918a20ae40fc87790f4a1e84135853b0c32188c1038c690092014462e8b2918de123451cc13914712ca61ae836107be129c1e092130a9e008c1134b25965231442a082b916492dee92d873b0f812ca624b8c848b8f2ca49ac8b2916f6171c66084971cad171e64a8d711976065464c85410b0615dc01d82b9051a07e43bc87a50f42081c005826b0c3a171a6b8c491199534d606c83df094e0ef412e923d08cd32562bb803b0526124c246849703f21de43d285c7032a38a42a085831ae20ae4103803d009201446ed80d907be01a22e3c577007607e43be918d0b8d323e0ee92a88b8f0d6c1ae834b0d56392c3678e5d045a16a42e34b7ba6fa323c24b8d3496532dec6a68c951aaa0a9c5944b7b96f634f62bb8c9d80764e62594c57716512dee14a829319952c961ae835f06c2)))) (q (q (ReplayFast.packedGroup 6 0x125423e8e268fc71f8c3c04da99b52393c2478e2c9b5312542448e3c9b4734040fc4da180fa361e06c8d81831e4b2a673c6f90e0e342c6738e5b283a33dc3408ce10ce2122c4144d7d806e502a6b3c3c522e1358624186469ab71e8441b826d0b4a4fda6a8c18f0239344e38586f90c2d336e3e98cc9a31a1712659c583196633dc664804f188e344c6788cdb08e211cc6e9840f1c85336e2c18cdb196633dc33b87070df21a24414c82914c134ce01d83d72549344e664941709d53326659858319ee336c09c87070df21a2433b8a6a9967160c2c08e5b19cd3296a0b8cf0993f03bc64dc043023d325e01d92a4992701f41114c53809e344c63b4c418476080a503c03b27852256a0d8a2e9073314c62d44eb809e012c62084eb199220e450388949073333c0278c4109d633240258839112b104465248399966102c65683790ad6326c01d838b0f9e1f6441b87830b4a16b4649807d044a07e414a82a3193e325a275c04b0ad6013c6208d51199e13ac6568c7d080a324c2048ca5045a32fc1ea803b112913ae6678cb31aa2012c2b58c9b009e31041bc883b231a20e45038ca5081e32fc35784ea9073012c2b5804f1882354464d8ccf19660de441d918d107245d430585990b8a34cc3578ca5081e32fa6a8c5a70b5232b463e8c929a7301148b84c9f85e6327a699c83b0eea46343eb85c50c720e1a659c52f0a5a186c30e8cb3281e325a690c8430b3131366268c7d18cd344e629840d18b533e62b28cf8991b398472786b51b4130be70384e91c41304e2b48491070e1f543e8885722ea46425fcc023002a046a319c511181d0e7e1eb94192689013e027804b0c662fe46098cc9185e0e7ca0b8e20985f160c682439f8a5a14c42b58c7d162232348c48c2f006607dc3c0877b0e861f5c8ba939b071616746e4941d1bd211041cf8c011953113c5fb4c8d98fa2c44019856b237d30be1e29427079e37a2503ca07079632a2609c04f0c662fe402585a918fa2c442b591b7006615ac6174bf9809e31f43198bf91925300e2e5872f10a52fe663e8033162234cc0258c031a562fe42b5870b0df2185c3058c130b9630be42a878327a5304e29685111845300e025856b18fa505c6908d390802346c23f83d526a52fe6019856b0a5a14c40fb87810efa1d0c8c6809b00d60ffc2d291b6962308dc1158d328c6700cc025856b009e31f420186330456346c9e887d90f0615ac68981f9053a34e2319c033009615ac31987d927a22c42319c0330c66012a588c52d009e14c42d983ff00d6100c019804b0ad6472472180330ad6025c5888bf91a0207da5fcc53117a710fc5834b118a6221a62208b068ee308cc1518c348cdf10840864451909e0f9e8c58e4a809f013c1f384510cde1dc458885a700e600cc025856517a614b43c0877d0e8621a25e9c04b0ee200cc2b293d2962300cc3b894171be6012c2b28e0d0c36012c37c852f0e0e14b46b386830ce60a740fb8b1126b521a68c6809b0b9a058c43447719afa012c37c87071cc21a0c3398e61282e388490e8e3708ea2c2a337c451009e0f9c11b866f0466366a337d4171c42012c019852d0326398430d85230d5604742b3828b1afa4f3c3398ba08b570a745bb4007879e001a228c3e7009e16ac01984508ae7160c2ce4451846619bc025840d0ad6505c29684510ae650346d045738faa215c025856b282e1dc46c585731ab51dc6296940c8cdf10342968233281a361a2d5c04f0b560f9a335c5b5044916aea0b85aa8c6715ac9af45ab8066012c2b5840d0b5618cc6e745ab8066012c2b5840d0b5618ce8e584508b57012c2d5840d1b66350c0748623052a30d43bc87a104d6338415c8d6088a3012c37c852f0e0e11441c58681078a13722d5c40d009615ac01981f70efe215c3c087d728521be4383868308a216aa2b9c61b053a4f6a228c5730716379422845ab8ad614bc2968dcf1b66358430d829d0ce62c44323457387ae0e2a228cdb91c7a36a470943e7809e012c65683e708a232942b4803507960e2c3e7918908420434646445186f2012c64d870b0df214bc296853108420f3c2068cc90c2e15942d3860b1c96300c5ff87e90fde45d43ba8bf90b321864228863324363dda1f3cca907ce32a40258a070ad200d41c587d122ea326c2cf8669199e19c490e8cb889d7182c2e244538b8210621f3d41d1949013e0258453197e32b42b98bd3009e396c654404f999e32fc65284910ace00d41c787cf231601cc260804f08420faa027cc9b0922159c01a838f0faa215c3e7918906f230bc29785250a5a13a42758cb3070647ac64b861d182619ac33788370b560f9c42088110ee2128425183cb009e0e8a64dc5831919304e30e8647051e326a5e9cccf197e3294248804b0df21c1c65c86810ce2305a2b9cccf00961be4383857319721a043388e028ae715cc65984e907c22f4ca0e8ca897a714b429883cf08422f4a2b9d21b0a924d82229c5731b46114c6a884f3282e1be4383852d0d02360470e84e908e2304a70ece271c07121c60b4d818a5a38f4709847b1c0535462b98da308a6505ca03852d1aa238f471384711c39354602586711c2611ec6a84cc59c62360471e4453a82e331404693610af2106a1d2c53d0a720e921cec453073a1cb28bbc76d0275396e2978531281139563398d609c87) (ReplayFast.packedGroup 6 0x510c1b454c182060784194851310e6510e3e287c90eb61da4a2154bf85ba2ddaa5ec15b044552462899490a93b2c64a4e8b08a977156430054b9838a0c22a5bc5af0bbd52d60a9833904de0c12a59c1ef0595510ea21813ca9634d5c348831d10fa1aea908c52924221a3ca57c821111552b628992cfa6860c740a392cea9571f243b4923499ef17ec67b54a98e2618e433e4a758e1a1c2c8c0811a865f0cbc53a54a7820e18f4a3f4a1b8b2e286aa52c0430235528e13982caa9430e0c1bf84b695bf4edc56f49239242248c2b0491d923624742b04a7984e60b3250dc2d90139284653c8a111436042c4ff549fa2ce12f2a4ec4d31439526e18986910c721aeaa4cc0c903ad525e28d8506a92b0cf43694bf18102088a5f1cbf117c618f45b254938a12071425f54918d76523e3b58170a91b04a4938548b8c822ddaa44c69105d9521ea4382e305be2842a43ca1705c22b2aa42c10302e9520e0aa851d0a0d520628f9258a8ff466433e547d85e60882972c52725c951ee22684bea8f3008c00f80c8825704ac25154779cf20a547334a79a8ee29e453854778202040c567547596320b6c56e52e586ae4b92a39c63b0e261d643af886710ea1ae4372867ca8e30ccc14482b0a8df015c21a546d866e0d04143546b97d213546144b9b85c60b5c5cd4de9804605446f4546984de4ffaa33c1c50599519609391dea8c7141c28081592425129632784a4a8c31604671545f856209d41a5545d887a2efaa2dc65105b619faa2cc3a90c011db63b6813ca8af03dc0eb519d8ca2049c8ce545582be055c236545388da12eaa28c135059d19e64388678a89f007c03451cb8076472a9fac58927e936fe6df8b18a83703dca0d544d83ba0ca4439544b90421f0a8e5d1cb25c1512601991c92735026601991c90131511e0a492d125d505de17982b082eb05d40d18176a88b00dc0fb41438dfe1bdc369413f8286069409f5443835605c2a20c2a7092e2a0aa1fc5090a4550f6179834aa877055c5284bcd949e0b845e6527183c249c2a08c07b282150e60ca8414a86f01040345435866a4bc2a19c51b0da150c6a178c28a53f057c184519b8ca2466c94f542f94d2134c60a542782be05541a6541f80b612bc1e0541b85ea0a1aa0ccf571bca3e22a0ac7130c7619f23a8c0130ea136fe2668b0e991736fc645541182fe02a2a03c043280d4fde00a93f6a81f0b64509540d8dee1c14341540b85f208921cdc39b094950260778284961b19cc8a34b0b959e2c3431d8b0aa80f063c08c9405804602a253cc10714f10276328867e813302740018098a7f3054c1824ae990e22162186d3f906460c3457453f995c20c5c57c53f7803a01a258fc6410c7a2c7a9f4c0f305094f6e02b83bea7a7038413653d1a5820e2a1cfc569073d4dee2b8937a84fb157413e521b8cba486a657c567195d479e2b891e6a79f00cc9f44d338ad234ca624c295189146de2b291b6a74715a49d1532d8e2a4cb294fc1df253d34169168d04950715dc54153cb81b24bc29e1c03327a52f4601b8bd0991715a4645536b8b064fe29afc035071d4d6e2b293caa6ab15bc8c951e58aca47924dec359137948462879210911b143c44652e18aee4b8210ac231042904c609882cea6a30c9492253458cba4d429a1c31d268549e628e927893c30cfc4f0525b83ba496a92ac51b24a949de28e9276a40f0dd490352e180760e2a952c1ef03da4a161a4834f02a60c22913c57709262a0a10ac0710b52085290dc55f0aba459c01683b1097947be1fa80c1086931762b48c5ca3d7199497051df8ca20b0a8dfce3126a946460aa85049c871a7c7214fcd80b60ef278ec1c5037a0662721c15508be14742824e319c6210fc2218c049c6327b421e89f88b6f16dc1ff4e2d8a3a11b270ec58b077d381e02c81d69bd3047c0cc4de58922125c7c04dd381c2044a6d4cda9052a0a4c7b24da99e3a0a9c8234d578c4e0a1a46dc531017a075a46cc8d911b61582685c82b1005307e2948c1e9a0b29ac2638c1e855309841544cf78bee1582541c03b150533c603e822499d71bdc37f86d099cf1c7c3404ce183ce0dca66bc2d923bd304e339829d1825329630e826a99170f2c7e64113806e044a623c18f24412f4614d81f8874b0e941628cf6874b339c1e88d05074a33846ab852f0a62013c2758c47282e10146788ceb093a10845e843a599ce0f4465985690076322c2758ca506ee1274239838d0f9e46243ff83a5106e186c6854c8b807615a46828ce707a214bc228838d0faa215c6458cf1093a2f62645c52f0a5a0e0c8f58cd71916342a682cd0519ce0e6426083e29a0b36a46238dd319d6339c29884111a0a344c3058421180936a66e98ceb19ce013c2288da89ba7339c26083991ba610041f14dd399ce0e642608de5188e374c0274de5880a0f8a6e9cce709820e6422883e301fe33ec0e181cb080a311c0cc81691561355e2288ce707a2130437c87070d02355c5f04da98a6210845fb4d579a1619c467b445188a233842b5845101fe339c297852d092e12349138e3d070647ac6ab829328224e8a228cce708a2152490d8dd30af2103c2008de50906342a228cce726c236a4206840f080211442478d0a88a315ac6fc8c7308a238da6f2c56b18da37cc7108451884211448f34dd39ba6393c2418e189ba7)) (q (ReplayFast.packedGroup 6 0x44ec2408f88aaaf08a41198e8ea4c74fd47844ae3a4c62b8aaaac22d1fd1554e2d385a91fc5510e0819442aaa33ad41158fea95c740541158eec935f26bc5714ced80ee33b2aa7c477091244daaa6c48f090e11d47b8554b9d8208ac7fa554986824852aa3cf2b1e7611fc798527397f649cc9705545856a164415755438ad6453aaa0c56b0ae215dc8835539aa72125c2409094aa7341e4241906eaa2b3ea41168f8ea977187432451d98c3619228e5d1bb07d9401ea6c80d094eb2f942638a56813b027437f86f70da2093c12c80dd01aa019c04e95392a7e536403180d90516032c2908a7505625504aa194bb080247648e5951320264f3c80351cb8ae23b647498ecf1dd60f3c8e554bb80ba018c06a824f04b252ec06e950303de019c382841901160e5c0e2943b0a920b3ca8a55439efa3bb480a803126fd55062dc82210676050aa9bc22b2039498e1169262a3b3162ca9b91d8aa7f1bdc3828684aa7b401411490b2aa7708a4868550383de540aa9cd40d2a69279e31689e6aa6f10ac20c537f80e208ac9bf553580ce1392a99c57103f154c6872810d1f8154be2bb9448a39708b48e54ae395c62a7aa96c22d1fbd2e76188895e952f2a5c54e8aeb06322e72a8bc4a709b953a6a8b94e8aa572b7c50b4b9f8f6a4c62571cb9f06322bca54bca97064a0c445714a9794ee0c3c54b540f95be503c5105529a16e433c86893cf1d81549e11b90a494170f541e7906a940328045055525a6322ce2a8ec2371d893fee763822b1ff5544e2b8944894030b8c5004cd799ae544c1718a3aaa373dc423f8f54a9e715aca2454d9a9b6295c52f84cf14d552f638e836ca8bb15dc8e5533b83c204ea53ecb9705ae29a22c8c0ef0235027612782592976164412a85af0e0a0274a6e82cf296608840de81cd2a36018c03394f314fa0fd4574cbc728ba2ee204ec067281a164412a8bc904b2164412a85c10bc22ba404e4bb3a9b6293204eca4d17020b6c04e4a4b9a0a2f0ca6c8a4a95d32ba4526409d978e2e045dc87190b2e0272574c4d51771027604e8ae90c2116462c883450dfe1bdc29086d4963b0b8c16c88cc94fb0b3ca7681c50115286e42d8610935f547454c830f14f51a4e38e86108b23019c2c845958b06338a2c8ca1b04aa177412782592976170458e951705161bfc37b85e10e0a1a0c36a8a7d16762c6461489af15722faca5e830b06761f0430c952117661ed42c88595028e082c3c882f1012a1a4c99d4b1d81ba03543678b1caa470fc421a55218e3a18444309242aa3b0c941888ae4a97b26b467b95069437019c50d522d945648b452f4a1b8e36545c3828a1b06da0dac17194bd14125374a8e4a1b8cd2096438d85c10bc21f1c42d95210cd209642ee824f297616bc065870514365374a59822128a2138c16781c5039a04b4a8d82cb14a209cc0458cf70806548c17194fba9f629a2a91d0991fca3abc83885692891546e04f80a322c95126115944894370964a5e87c510e2093c2d7951b14360c949c9906121320cec1108fe52a46165c5d8820b1671548e599820b174d52f617182d91475485e18194bd242d2af6a6b913e94fb545c55e951329ba29f49218c28957b0d941b6871d15795486a1794db0c22165c52b551f974e2f9c98c8b32aa3b0c941888a149527122c69944a18c9e128250dc71b15262aac50d8ab6aa371c6c56e8aff14362c5a58ec06314ea0ad255ecabd064a2c72a8cca1902062beaa8bc1e103ba2822a47d48f06260ca454c548f976a0c4455d4a958d22051c54a54578dfe055ca2b8308952b523c35e4a0b952a0b5c5055515a8ae0a22a79c06329e5544e66b8b98aa0f30a4603843d17d5516626095068f7b162ca2c47af8f5e477a3d9c3550ca20b54130888f0f661ef4a88d1df2a1f06ac17753f180a2081a924c51324911ebe9f887aea45348a42b0550d875212faa85d1bd13ad54261d884beaa0f527c264550587aa15a48e550239e520a4c8115503a8ae00b2a33d5031491279e07d846c93b709bca33830493af00f403449c1938226ee4dd82e305b6275a4e0c9e713820b5c4ed54dba9b613542698bdc966f133459b550385c22d4aa49c6ff0e0a524aa80d28d03e953fe1e593c89403280c16c8a00a9fb00cc73854fb94ae10f452e54f3a2ca1c343858705059a53cc0eb54578e1a1c2c0799456a877056ca1d54f989ca0342a7bc4d512f953d601d80371ea553ce0f780f714a152ee1bf94baa9e32a7c5cf831d179553be2c583c2a9770e04a5d8b9b817a10d2527c71b178d28f651e82d9149d2e0e5cd8b82a9db04c499a4bcd945203425accbcd16b153ae52b82e317d5527ea50949ea9d329340ec8a9ea54f0b8c16f8a2c97df1c6c38e8beea2a703bc8a9436983ba0c841b492a702dd52ee2a994baa9cf01ec03c81d6a9cb011405454e38b72088aa70c08503ad537e504810b145d5376137946727fd536e60b84d117d553662698bc0a9af19cc8a054d583da07bc4b6929f12ad534617194d0a9830b8ca6054c3a9861d5aa60c4d32981269e1c180b9134d534e2dc8220a9a30c94081850f288546668cc867ea99f015409b54a789a6529a934c1d924d147b634791eca99b0f8420a54cb867209dc9fc54c999320f8aa63c021077d0da60ee832106d1531622f862ea987052439d46018aa2155c300544383b2) (q (ReplayFast.packedGroup 6 0x30de23f838d240612623a7ce451902102470244998a4e14a430d845481af15342a585630a8a149c2928529078a1d3c1ea83d3078e30dc7178de327b6507c02b938b094e386c23f861b08aa20143ea8d67017a0e3c8d4802f006a330c63d80d70931359e034802f071d1d3e1e285450a4e14a46e083cf07b236946db80572716129c6d8861b0e9e01a4017803f1946120c1538ddb08a91d3e1e28dc1079e36941ec8db71ace15149c584a71b624f6c02b941f0ac602f43a780dd18b230c429280331bda120c9918ca29bdb186c61885270a4a14a422a88070f064e44651803f23024e1408c474f8c3630c42a6854b0a4e1494294816303ca075c950802f007e328c24182a708aa1d3c8d34d678a8a4e2c2538db127b6359c6dd85290c36149c23d845510061fac2a3852b1a16371c2058dab086e324c6e6c3e90b5a34626b3c03d0a8a4e2c2538db10c36015c29584131b8e182c6b387f3089635fe06589d69a17149c294861b08f635fc68584549aff149c357847b0a29359e2a6854b0a4e14a48c587ff1b3e11746d580df199b01fc0164845807e186c2938529046e00cc9e187790f021ffc3a1845d001e037c422809a81af539c06b89d6990f0a2c1539365194d13663578514893300b406b918087cf39646bf8d671b9a0f9c24c8ccd0a52321c1f083dd1c7637b409c867719e6136440d87e0990f359c6e680411afe0f9c24c8ccd0a5655ac72f860b0aca111464387fc9c1701e403f878a9b3f14ac29385a707d133ce295852919e5359e6bf8499199a00e41f38e590ad20e2c3ec8c878f062f425ecc4a717b1115e03983ea87cf0f9cad78dcc87cf0f1424c8ccd0a560104ab58e5f07ce321c90d8e3b22e2151472c83cf0c1637b402b938b094e389422b88010fea34de22580cb00d1115e22b847d081e39321f3c499199a0f14020956b1cbe14ac2938529006245c472c85450ac60f3c1ec82371bda38ec9c584a71c4a038c684880508ae117423e853d1c9a46dc200884f07ce382a684c77f03ed115e293852901c6115a24cce591a12373424c8e0b1b3e1fcc29592291cbe182c69b8d67088948a66848dcd0932382c29585270a5215e42088d67190e01cc1f587e927421f746798dec9b3f14ac293918b07d20fac2d380731cbe10446434d679a1237340238d669a6f12647058d091b9a14ac29385791cbe169c1f487e923161fd4427844b23ca479c065822d046a321c69b8c471b3d12666848dcd08021262404c0f100591266ad98e4d1a123734023837d0a5614a424c83f907ee0fc44c28bf717fa459c4048e3b08e2389422f8c3b17aa486e1ec8e5898770df41c89228901334246e683e10a56397c72c860b180a13945ea8725079e185c70e8dec893356cc72f8e4d1a123734023837d01fe30ec29585270a4a06a43718529183630044cf8c0f07ea459c90d84c11cb2182c61185f50c2e1bd43908729184e2f1428986b506d62ad46cf87c502f6061440481d7093210b4a3d521b808e38ec2388e2501e2487c2a4921b22e156ce68484031b9956c63fb8846ab2f14acacb4d099a1256be1ea8e589a1300fc29592e10f9e1f448c491750fea111c06595af0a5201a472c8d091afe1f9c9b58ded07be38eaad7c52b0a52012402b83a11bd9565e9709597088d56662959598ab5b188c13555ab8b4e0fba8eac5f523aa1e52ad4c44116cd569e1af865b0e1d466e26a919aab4b0d1436c55a38cb21a0aad0c1bf08713b667678ed907963baaacfc66109794bbe17d92ee97c72f8ca458b5f0c762f82a45c6392915567631486250e1d566e32e870f0c5212faaccd2e1088a565e3fb87d2ab2b076c198809302e5564e34e83088d6f1a3c28686b6ab23078cac7c32706d5563608a8117246d35be0f1830f06d535ae6b78d6b03ad562e32b86550ac1562638f95879cba1a0aac2c5b519e1560e393957ca11f423c84e847f20e1560632c957f875245740e68438894b04a426684a4a6434c8412e557d867e338236fc6df06d955ee38f86d0aaf30ea499255778cb212f2abac33925e955ce08b80a7033d55c62d983feaadf1634387556d8836105cab5c57922e1556623c84912275543e0f1836aa9e314342279136a4bf078c92f80cea98f0e041be85590a96177c20a405980b210ca9f2d55922114c562aa94c6960b4c545668aeb06462c1298ad31516a60c9c5b25315863e0cb45de4ac98a8a153c2ef47af877601661e080590f150bc656493e515a50b0e0ed83310126511a0d2c5b10bbd068e0d281a30f5d06b63e287c10f621ed4a8782c2834f0c3c105871d0bd20bc411f81a7035a4c52178c7990f2e1edc3e082f10346490a1d2c3a50095310e62181f2a91f523ca78556997da2ee41948aaa9417282c83a83c720fd4e7e0c8939e949f1c645274a798cbe29e2a51c65f2945519616d9464a78715c49e154cb8d42532aa40c69b290151463329450a68b04bc9a252798d4649e297cc33d25f136762418d9c873b0ddc1ce4dbf9b7e28729bfc03326fd28ae6828c171456297a7fdce8d1ff53a3e11b822d1d1d3a3611a8e8caa6f54dc77b4e8d846e08b47465567a19e0f548564e1d80ae3872ab2c8911f7212342398f76aac73b141158ff8aac32d6c20b555f878e0f5485c555d8af20e5a911c14124460d92aadc08709fe0582503c577140d3b362418eccaab3) (ReplayFast.packedGroup 6 0x37dc3f9918b1b3d304e424860b0ee215142958391081e101422287f32312462c6798d9f1ba237ec9c58d0b094e37c2552c0df08b9212e3fd884b0b4521262bc87710ac6212471a8c1319e921263388aa5103621242cf85831a0533d62bc83e119ea331c2078e45092a2f7267ac04501b2275c61cc01f0235304e2bc8c390ee215242b1852502c633d471a840f1c8a304c6be8cc702f2060c06c83e12a1533d60b18aa5103220ac672840f1c8933962938cf4954b1ff42438475091e391470f939f198d1ff629493d68ee315e42a48563154a1ff43058ce5155232040b18e450ee2304e29387790f0246244178cf30a2e379c24a848708f6331c71a93671c3d1dc601987711826366414582a7052a331c6a980ef050e0bcc698822b03ed33963fe860b0af2320455281630a4e0f746f38cf30fca1f843c1882d19ca0f847228e3519eb121c28b4ce58ee2304c6cc82a70326331a3fecaa502c615e42b1852b0a4e0e442228aa90ffa1fe43c1882d19ca320472285190a2e19046094ce58a4e166463a86af0a312a962bc85630a8a2a94640860b0a56149c67284450fe646248c58cf31b3e317c63293db07e22f9a672c3dd07c2317c6388c378b0233cc33891891a412a962bc85630b322a943bd91751af6340c339916a954b158c2cc857918260a2c1538295198e2a946a94c13806646b22ccc52b0c1608dc22287fd0fea1fec3c188511096214c2e485cb0a7218ec2cc4831811e0f9c6098830986b214c9f9828b22d2330a552c04722d91e3601993f30f1a330c0c98d92906331ec2bc8e530ac6149c1c88395154a058c5548e410d5e1464418878327852aa6293851d17cd2a9663d80331ca608dc55284011c024e5442993f3051604746614aa598f6394c29585271c82106c6858e1b186a2a941f88aa8986b05a48d58cc29827023c2bc8e530ac60f9c2958527008a103c2028e411c021abc6cf87ed0fd2462c41687f5109e1464223919302c6032c11685cf1a5d2fce065805701af0f7c974408f81ae023c1f3857b17e6101c6d54bf38ac62fcc22b841318b12fce3f887830826316426cc03309af4eec6af4455846a47ca06bc08f1b82023c06b83e6871b11ec24a8db126ce328a06bcdbb01ae15242b1852b0a4e14a41c68dc708aa36dc338848709ae205440e88191036462c3c187f710562124223851709b231640498c35053a357a26cc52b0a4e102c6d583e90a72167a22ac54901ae36ec1c68dc70a8e158c29585270a522fcc6d8861b08f61154403880110061e0c3fa87eb1056111c28b84d9182631642058cf51b9a36aa609c09303ed2fce6dd8c3719ca152406b852b0a52304c6798da5094e2fcc2334c1381ae15241c68dc70816316429387e1105a145c0b48c131945339667284169a3b1f746798da499cb36ac61b80d70a8e158c6728ca319ea33bc68c4cf599e249341d04cef854e00dc295852700ee0fac9cb87f099cb36ac2a485470a56149c078936708da36949268cf319e21f7c68c87eb192301dc1f54c378a92035c6dd838d1b8e151c2958527092a328c90f93671b4a33cc3ef87eb182636ac926845707d6316403b8cf11a31304e06b854926ce369467987e50f06487c0788c310a9a152c29284ff08160fe462c87711b0a00fc95f8185235513662958527000600cc1f58c59081636aa1c6c52b0c16342c2228db10fe61fe48c4882d19e606dc6d28495090e328c9b38db6811f0f9c06b85490ac6023c26c8c13071a00e461b8491188a0e1c3e78c910ffe126261bc5490ac6391465e8817188a1fcc3fa8e2b23121f4467983871bba11fc9b38e16871b304c06b85490ac630dc1c6838b19231f3c3e891890fea33cc40b8e451c3e379c2488e35094e119c2958529082a2fce1f88bf2902f14ac3058444871b14a42458671102e0e32609c0d70a8e14ac29392e10f9e46243d2918b19e6304c1f283eb00060024035807719223474111823b230a3392648c563186e31142a38cf51922347c111823b230a33ba67acd25044608ec8c28cf4992315242a39367094e119c92682250f9a3242609c0d71ad237746098d629ad3158c06b8c451ad2389471d8ded007630dc2058c6a9c77102c6384e258ac631142a48df7007630dc6f893670f9a32aa6b4c56301ae311401a8c371ada37b470b8c131ad135b67158c131ad937b625385490a8a484c00f83df0781359e3ef91890fd61f3c1f580030715312e2538c0c988b14a42458671070e205e40b84d689b3023c1f380d70af613642b1803b07161f3c3d2918b0a8e14ac2938413080e31941f5800900d601dc62582230476461462244d98ac6035c01d8c370a920e2cacb87cf0fb2462c3c18457080e37c426c851d1ace32ac6edc03f2355359e24b883501262ac226cd21f09b232aa22bc52b0a4e115a42fcc6b187e317c9b38c7084d3187414a82688f9b0a9c50344d9892e0e82047c3e701ae023c2e0857a8743149c60741b78a4e1362047d5972b324b843e791890fb21e0c3aa918b0a5614a40478cc3036e012402b83a11bc506de2b1803b186e386c01f92e10faa20b43e7918b0a4e359c72084910a2e058c8d5408f8dde14ac29381a9036e1b8c41a861110be1d3406788810456023c11987cd1a5e0fac6c98d4f05e62d6c7004d678a9a152c2a4852b0a4e00fc078921f005a13dc03583eb1c01))))) (q (q (q (ReplayFast.packedGroup 6 0x149c26b8417100e0e9c1ea84570fc233cc3ef91890fd61f3c1c58003006a0fac632445787ce159c1ea847f08ae125c260852b0732129c3998603088a1fd43e8838b006a1e32399c3e70ace0f5423f8457092e023c399881d187e217c078855708d2146c2ef473387ce125c04787331956177c078851b08d1115e635881d1be10e9e62c8dab08ae0e9c3f848079092135c26c83e7100e31646d584570fda1fa440287dd093236c440a8da510570f3c679480789ae13641f385670a520f541c387cf23121ffc67984990fc2201c6258c6a900f0f54294881d1be20f7c5ec47e198be20746e844d789b221241f38567011e14ac29385b3080e135c3f083d5070e1f3c3ea87d1231220b43fa8cf3088a180c41588071bb920ae1f383d50ace0e1c3e787ff0932101c41587fd1c2d20ae1ea852b07ce159c1c387d10fea111430187d5105a16cc0478527100f31c428a47e187ce212426c84d7080e16cc0478c591b761f844038da48fc314ac29383cf19e61f843ef882d0fee3202403c7fd1b62126440383a78f060e9a3fec3df0a4e14a4253940307e2302a26bc4070ffa36ec24a847b194636c426b83cf1b4a206e9b385510ee1135e20387fd1b7611ec6d884d718b120661f88bfc89af159c01988151b4a33cc3f2878309ad20561ef95168ffb159c29583d50922125c63a8cbd006a0e2c3e787d123121fd4679844717e6377226cc84907ce13643fe8407190e20546db84911c5520562b383d9188a121c6dd47fd8ace14ac20b8c3507b2311462c8dab08ae1fb43f4881b0fba1fd43fe8cf3088e123c23a8da50196328c6d8803f00ae46ac034851d0a2d13662b38413081620641ec8c451b76121c40a804309b2328a40cc5670a56149c6db8df71c560f5424883a1070e49343e7918b07d61464035866b1a4920562b3852b07b231143fe8dab1b76205440c918b0fee20ac28c844719ca34640658862990f21241f38407190e36dc1ea8d6c990f101c2d9884907ce159c047852b0a4e0f6462287fd1b7620643fb882b1903111428a860318e31aac2ef4c359b6e31c46fb83d5103921260478849186a10442018c0318e237dc22b87e90fba0e5c9d083c51a0531ee295852719e2324c9268437180130d64248e351807023c9b04849811e0f9c1ec8849186a121c722840f0802320470284570fd21f746014c3590920f6404783e70ffa20548c48c0399e64e846f3486382c6173a424c411081a100c1ec808f07ce21242438c751bf6115c3f487dd19e64e846ee484987b2023c1f3852b0ffa205440c918923161fdc4158cf3088a180c424845727423742424c52b0a4e31d4632851507d21aac2d285de906b0ea4606482f8fee1f7a3a7c3e50e9d207601a845723760e2a399c48b092e11fc39948038c261c3a3c6cc6b10be317c2a88c710ee30f7c9c747338aae16cc6f88dd11bee4d9c65545198a56149c64845178a56149c2948c1b0752300226cc567091e00dc15387fd272e20721cac3950932201c3c18057078a01a41d380d918b10e9e2b384d8872b12644038783007e2124651408f87ce151404785790ee20f141ca8e53079e0f646f38e35271e387c2bc8e530ac60e9c722840f08023204702803308ae1fc43c193bb1af50e9e30d852708f6126440388030ffe1e0c41588630a2e21240b18cc7023a0a2c6578d7a872b0f142bc85490a8e158c2a285270a320e5471783cd1bc601049ed873308020fc47208487181d0e5628c85790a92151c2b1852b0a520e543998405080231ec72082370066342c3578e1b0f1a1de43c0877d23121d0c417918d036e17342e584950a72110c661809726ce00241d38de28f1b4fcc4298cc305164d8a399ce010b4e367c3f887ed23161e0c402882d109e11546c987331c361e34720841b0d5e06dc8c98495045a330c697921f249a33c23c6c40f18f61e3461a47338a4e14a430d8d0b09321174720848301be03a46618d4f03260aac0904519878a158c2938529079e0f6430585190e66186c0208d0b106a37ec6e88df700ae103c6328237006636746848cab100a117403480df0196046c0b18098906b186c29385291b3e2a943f887ed0f06201424c845d0c820014a9947338c16151c2b185450e66300c6cf8aa523161abc427883523ce103c62f938f18e1300e6fb938f1ba12a962d38d9f22de171241acddd19ea4e2a399c60b1be237542d38d9f27b6462c21b884f23ce47942e28c6b045a1abc2078c931a5114661ec83cf078a101455285450a92158c200860b106a4f6c1f887330c3a4e2c67a85191c22279c6a4483598be37746ea82370d5e321c6014733a71633d428c8c711c2208dc019921f1a1232dc42b82a70e651466357860b0a4e129c63582370066172c6848855105a1e0c28c883510a6058c658828b023933d670b84a71c552a9620283cf078a15342a585630a8a149c294861b0082342c2008c751bba08dc019805727b634241fa8805154a00b2424c037272120c62958d9f088a1fd43f4477187ce023c4188771109219c426085791a62304c67a8bea9a6314ac2948bfd183e34862fa8d1f8e4a185a67ac3e7011e20c43b888490ce213042bc852b07ba304c60385f5234a185c0e6934a98271c9432c8680909320c41f3808f1092182c1c88be88ee31dc4424860b182633d2681ccf31bb133d62958405088a) (ReplayFast.packedGroup 6 0x22f422189a88d47115ca8b84d9886610d437f92c688af140428186ff25a50e8605181b7011e0f9c295852917fa0e846048639180e136c22b84d887d7144c1f544578a5614a45fe83e701460e846048639180e136c5ea81b70d46129c374845687d7040c1f546e98a5614a45fe83e701460e846048639180e297426d81b7011e45c4023851d155e040c66146a38a1614ac05183a1181229741c384c10a3a2abc081853f07d62eaa33fd39510a514fe0af926a87d706bc0d481b3063a48ac0b843a181460e1c0db808f07ce146c2959481155e1a6c28381bb0a5214ac5fe84c114ba040c26c84db180e18f41f58b6705c655245df40a38a562fdc2948c0d0742028c1c3808f131e264460c84f70d3633dc22f851b0a01028e29380a3181d114ea2d919728c9028e2958bf7011e0e1c29f80a308660dfc4c784f6814717d437f8705011e0e1c29f867f0dd21b8c4c78bdd1322305467b844308be27c4a4985012342142431780bd076e142c55881bb02ba057c12f9503175a4d0c051831d0f6a21f41cb84530d7919fe295852717ee263c6078991075213dca49859988be33da29fc529181914661a083728a2b097c96744f788661e2c25383b5038e0e3428444d7a92610ca1c6c69f0d4615821c3c52b0a520e1c1f88bfd09ae0e1c1f8838d036e023c1f3852b09b2136c60344d7870e0fc41c681b7011e0f9c26b84d98a560fa45fb44d79c8214ac5fb86390c7a124423d84951812135c5b343eb8dda06a40d986e323310e1e1c681b71c82149c1c38c2507ce0fac5f38c0f0c7218f4248847b092a309c5b984d79b82386c6618403072656948d543eb870e0faa22bcde3078e3702225c6ed03521b8c171867f10ee52f21fbc0bd08710e1e1c68387036e023c1f3852709b6303c1f4ce41092212541d3cdc119860e560239170871b149c294838d183614ac2948818871b0e9c29383e914ce0e5422583f7010e0ffc0e381c5070213040db83e7035206cc371838d094e03e421c8c0f08da17d424b813b0ebe21d422b84db184a18f4a2d8b7314f22e5222bc5271846267c22b444b87d20e0404783e70a56149c29281bd037e07044cf8c010896135c21c84ad0a2e0ed4607849708fe32c40c3852323e2139226bc705085612fa225c08f07d214ac2938c01037e129c21c85f507ce267c1c08cf7268a308c20391ef0896136c22bcbe7088629444fa444b8dfe1bdc2938c0f184a18e431e8c2716e61484369809d068207aa1fbc3e90a56149c600838d094e0fdc0e9870d08710fde1f4838d13ce12ac253850b070213041f385270a4a06a40d981d70106267c607849707ee2f9c26d8a67184a18e431e8c2716e614849ff8ab5175e112c09e82db23862e52225c527035e06a43ac876302e248d4185921517890fde29283c7194e03c495f438d87d206dc1f3838d07410fae1e284e487d30f9c0db83a709ee14ac1f8838d17ed0e9e0db84011b810e561fb852b0a4e0fcc600438d88fe386a1c3c5270a52306a0dbc3e9071a0e9c1c38395036e31641f584091b55111e02b89d687d7182c2958d9f10621fa41e287f50896015c6bf41b787d20e1c1ca81b71b56367c8c5884f23cd06de1f383870ace16641f483a7036e0f9c1c3839507d6328c422844687d70fac02b83c50c1614ac9f987810ff634da1f5c237072a182c2b38015007e328c15393f30ef21df48c691b71c2a172c29c853d0a7e34643588d8516b60bcc6a080e11ab50e361f483a7036e0f9c1c383950c16159c6dd8d0b0d5e36c45528dab0ee215441c687fc87d3300c0db43a7836e0e1c1ca808f074e0f3c1f443a7836e0e1c1ca808f074e0fa69b08da4874f0e1c305852b09ad06de1f38387072a182c29583a707d220c40db83eb08ae135e67987df088b1fdc22244579b4a10046e841b787d2182c29584450fe61fe48c4882d105606dc2438dd887d7159c7158c371bb90fa61e783d91bb10e9e1f383870c16159c29583a707b219c44258444874f0e1c1ca8db7011e4e821cac3d5102e1fd43e892e0870f0f9c2b38849072a371c1ea8c451c6a0e1c248849708fe39146638e1f074e129c6f38cf323120fac3e78e05071600d43a743a781e211a427b939f08310e1e2b38dc707aa311471a8529070e1f3c8c487ff105612646f38c4b1c3d0e5642483e709b20e9c20984571b760fa41e78da509ae111c1e783951b49135e23d8447902a36c21f4c3a70826212426c84571b76102c6d583e70a56149c26b84470b4a155c1f4838d1a3a1fa2223c84909b20e9c22b83e7082636ec26b847b1b62125465180f1081636ac047852b18f6346428c87e90fba1fd44158447088a36940658603071a129c2ef862908d2520496c92ca89af21241d384d908ae102c209808f07ce135c6dd8dab0a56149c63d8d190a321fb43f4882d0fea320226bc40b1b56159c29585270b4a155c2da83e91a321fb43f488050fba12644158db11b4a4d9c6778ca288af102c20983e70ace14ac29383d508ae0e1c3e787d50fa246243ff882d0fea20ac24c84450c06135c6fd8dd11be214543558ac90ee1135e1ea852b07ce159c22b83870fa21fd422286030faa20b43e7918b011e149c1f485190b4a31ec2ef8d290d56145222bc3d50ace124424b847f1bf632f470b83eb1056206c6ee43eb8a56149c6b343a789b221241f385670a56)) (q (ReplayFast.packedGroup 6 0x186c22d414b82963c9c23f8f1e8297125c240904c821f0b5413086510d221c4c31d86ed0f5621bc43e82a9282a19ec35d86b9091215940d187b926860bbc17681af029608b43d986050afe00dc0fb87810ef61d4c8ba810f09aa16720d1c63b0d221c4c13082d50dda21f435c86bb0ca221bc33d87ab0552505424481ad034621cc3d8946523be06cc3d986051782095c53441a385aa09840d146ed8f5a1ed4a8846e38d721b9c30846a38a1a21ea2fed2f902a6482c64f819a8b7f143c96445999042203209ed4c30279145e1b085fd0e1d05660ae815889ef00f466643e787ce1ae226bd2d10d75133e5ee8c15088627c224cca5714d2110c4df43eb89ca137c1d483ea88bf279c8d143eb87d610e2225c10116d510b61d4859887d3057c29f846b07d10fee0af83e98d4e0c121f3c8890f960daa022c045075645c21dbc6fd24ed0e9e32c84db22b90e8665d89e723850e1e1ea8a06836f17ec1da8438835355f45e240a38dee1bd4abf408f814606dc1f383a1076e0e9c0d48529106a023c1d380a30a5210b2047c3a7070e028c047852907060fa41d381a90a5220d21d0c3a703520e1c051808f0a520e841fd883506fa14a41f4cc0d08be263c1f443fb835206dc1d083fb07cd10b62cc8c0c87f70f1429483dd1bc6386c24c88010fba1f9c67f43a187f60f9c04780a3070e0e9c21681a9036e0e84717848f19850e861f8837d0a52011c07883a109b20ea41d68999005a0e3496c43a1808e0e821fdc3e7036e0fec05181b71c5d10b61d381a9070e0eac2fd83f108650fee23a8e1a82b3056401643a787ce06dc0518387074e14ac5fb83b789ee38ba1d3c52b008238bc5fb8487091e11d47208cc31c360e8628e91aa835314ac0d483a717a906a61c380a3036e023c1f386ef0a4a06a437183a107060edc22f83a712fa2f7467b83e909620ed41c6856107f610dc3c58b33038e074c05e85070e1e27ac2168be9155249545f6863917d61c9c5dc95692a42543c2e087c10b7e1e5c943442d8a4a1a643928bed0c722faa1f4ccf7086610e41fd81cd2b3e15821dbc52917ca0e9e1db808f072d0e8629483a1036e023c1f383a718190e861c380a30b320e8438286ff08564d2425d43a1870e0e840e68b848743028c2cc838709761bf45c281c7085a14221c3c0a3036e023c29585270dc614a41d08c1b1802468c5ca83e90b32145c5f384d7099e0e1c25d80bd0cb227d4612844b14cd135e29380a3074214a460d852b1802166428b81b70e0a1bdc34084d6870f149c05183a10a52306c2958c010b320ed41f4899f134206dc047878b099e12ec32e8386899f149c4d0899f0a52306c2958c01076a145c5f38525039e12d48f88a67099e30922ccc4b9096e073428ac70508710fa629383a10146023c1f383e9184d135e2938c2517ce299c267c4d51c5d112e16d919a87d3149c2948c1b181e18e46128659096e299c28b8be709a2384423f84831b6e0e5465b43b7814606dc71783d31b810e86051808f07ce14ac2938529183630042258be707420edc1da84b109ae0fa40e980bd018227d42218c230a2a005c23685270a4a133cace872518491456293899f0a52306c1c18525005a118c2b08c0f0d32309c31c8c1318490fa629585271802135c3c5844b014606dc04783e707d2303a267c527181e149431c84cf184e30cc390959c87d30fa4717840109ef122c6e044d78a4e14a460d83a10962112c5f380a3036e1bdc60785270d0238bc2678c248743149c2258be7133e14ac600852918360e0c05183a108721c142fa8c23088627d48f78063293d0e86293899f0a5630042948c1b0146023c0e6959f074212f2225c0a3011e149c2958c010a2e14a460d899f070647bc22580f522a211b2225d59f22ba0e86382865d08660e1e1f98560814706dc1f3852b0a4e14a4260838701460e8460d8c0109ae129c2198b9b086a1bdc2fa89f5037e308c2218be709b6299c61286390c7a112c6138b730a322f1226bc3870a56149c1d08c010a52306c05181b7011e0f9c22b8517074f386c23f8483074d115e21984350e0a0fae0e684be87430e1c1d083eb08ae0f7c21984350dfe071c284445787420e1c26b8433070e0e8426b84d90a36115a26bc3df07d5115e1f583a10146023c1f3852908ae308431c940d183d115e1c1845f09b633dc4d6863913650fae1d08387011e14a41f584570706135c27b8c211366166227bc3a1070e13dc28d84d889ef545c22b44d78a521e2c21981c7094e4954610445787d60e841c3808f0a2a135c1bf84570f1613dc0e389b30d36142222bc3a1070e0fac22b86a30a362fb2351c3870dfe14241d083eb0a2a135c22b86a30886146c4fe89b30e9d1a8e1c383a10bea0fac22b851b1855145622b85290a3630821f5c4dd070e1bb429f808f01460e8435184c109ae0dfc28a84f712ba23741f5851d11f114561c383a10dda135c256837f0a7e028c04781a90dfe468428a897d15562e9c67b862f14ae097c08194ac8a2b023c05183a1070e1a8c28586ed0a7e135c1bf84ad0dfe468428a85090982110c399874f12ba23e41f588dc8e9f05640ae837f14a114562fa86ff035226a45d88ab719ee145453447338dfe06a445e89c313be33dc4df85158c5e040c28a46ed811e0e1c1d0838309ba129c22f8433173617d467b86e992fa) (q (ReplayFast.packedGroup 6 0xc4492242018a22511a088cb5116ba0c3c56940e786be0d6c2bf404d809a31bc073804d18de08dc088404d809a04460e781d30df607040e4835f0e120d6c6b586890afd01369be8d23009a000411684111c65013671c8201054a36340268e3302224de469141118aee00ec3f987810fae0a5c714877922fe08cc0888d47009a38cc1739205080e37d2152c1111a8e38e414a803b0aee0134719835d06b64de4691822b03f61e043eb82971c521b3c1528497276632d2152c04d1c6638e40888d47052a4de4691822b15050a5e248935e840304446a38295007615dc0268e3318de08046c685c71c5231a424893ac840301347198361261e348c0888d47007608a441982e70ef245fc902840b1be904461c28211009a039e71981cf03a61bec0e081c906be1c241ad93791a4635ac342822b0afd013671c835d06c2044423f8e0f2712351c14a804d1a464a3c9be8df506f631ba026c03b0222125c65a84911c5211fc70793891a8e0a5430e856f06ea150461983510b5208b40fd87790f021df43d088370e8646342c28201194a09a407382eb273e31bc9ba804d0b9908062a081cf03a607040e482b91ad504462b7837506ba0d7c1b087fd1a464a3c6fa85a726fa31bc01a920700e61f3c3ec87d523161d5442b83ef1c961fec65a811105160a5c1528d471b1a0a0c2ab947c82231ffc2d3854118660d441008d472712383c30d80e308b24764277839d106e191c088864f094a1ab42c28d0684031e8430e80e1106e1cb41008ca48ff71e0c1ae835f10a60a2c14a87fa8ffb0d741af822d15060a2c1538295196a1fee9718d468ff314bc94b47f78c4e0a223fad181023d0bd617a82888fe715d49f347ed970629ba3f4c03f10111f860e283048fbb1c5c0a48511191d1ee61889245028e4c4a3d5c5c305850c5e34e91fa821f0c5c087478d8e4e33823c2c21f010253823bbc65b0d1113e627c846686f715c41bd475faa72551a3acc9e719751d4e771822b201d1d3e09f81e125791cce07495ac8ddf15ac0fa467fa1620f3c855464384523a6230fc4172ae2107230cc9e7055d15fe2bf952a8b0f15dc2b5907486f700cc174c2370cfd09c685b8421217908f60f6824a842f09c41644215a542065a072ce8f200a08ac76a404d806607cc3bc917f042a08f42d485710efa46343d087a50f06512470a81db0e2a0394103800d009a187c3bb40e58a76161c135884101ca06e20fec21722fe1de49e1400186be00041bd82e90c324ef401986ef194207f469f8dcb054e1d6456341fd8a820d7c149864303fa2b1a377c61900664ef41bd82e9000215041ae835f25c634fc32181fd0e662b1a0fec26304c207f44818c428c870d7c1b08abf04c22b0230cc37b05d200041ae835b18ae0844132937d1a7e345c17393771b050dee000835f06c21bbc62b937d0e9e345c1058b2685d30a2c0008c310a820d441af836106b60dec69f861915822b5c3218c5704ca4df407f8d1705ce0ba411e8d83031e372c53985750c3a07740fa816f0ef21d843d0873b01ca09aa321c28b006607cc3bc87a50c86002c30c87530a81190e3bc87a10c320dec69f828b194a372a30ccb2506f70a2c000854106ba0d7c1b0835b270e08446d7803306f61d7c65082ab275635746c186190aae372c110857503e6345c3bc877f10ae1e143218d271585190e18982d90c851e16145835f06b62b5c1898643276e284a3afc35f06ba4e1c6d7835b1aba4d7456f92011b951d661af835d270e36bc1bd8541042200cc9de80e306c20d6c0f987790e5a07f45618d5d05ae283a000c00106ba1d3c1ad8ae11aba0b5c50a474f8a821bbc1088a391a7d00061ae835f15aa1bbc10880011a7d1bbe046823722f64de46e240018dde15043a7828b04ce372c3d18c490f0e00043a9c86b040d1d3e1af835d167e1cce1468d5c8ddf0d7c1ae8ad50dde360c3a78d3f0e6635723a7c0df06ba0d7c9c38281055636bc0718ca08e6700141468dcb0aea30f413446ef846a08a46e293791a2d187e30f91b28ddb00c40b3809a8c0b15c49e693c28aff0d8ca07445b81b2275a1d2d181255d0e3e0f081e3137d0bbe2c182b90b3e210c3d287a1040e002c13541af80e21cb20d6c2ef1b7a35dc0d682ef1b7a10146fe81af0a62108458342ef8aee00ec0d782ee835b31dc1c78dbd283a377c0d68dfd0806391c9e1877b22ea4d6c02541ad835a15ac02541ad98ee01cc1c78dbd006606bc0fb8781283a377c1bb804f035a1cdc02883a4871f31dc01981af0aee0bbe0fb87810fae0e3c727849708fe116c65f41b387aa012a0d7ce4f035e34ac11682290456391c6c78c7703660a2c1538295197e1e146a542a9a3964b820d9c1b30a5e14c450383c5078e500c6ef41af9c9e15d463e8dfd05de00dc15381af18ee01cc1548dbd092e476c9af42a9854e00dc0d6857519d231f46fe83790e5a33ec0288d76835f393c17782a7035a0aa463e8dfd06f206bc2ba807d0c0a352c376857f1ab51bb615380370aea33a2302c07d054e00dc63e8dfd06f206bc2ba82f3044a16942bf883719d115fe659804a88b7505c70c42ef855232fc0278da118ed0aa672785751b1e08cc151823518ee391c987823b19f6012c65982a91ae619cc8b98ce285530f540d9c4111b7906b607180e1035906be30e861b035b352ca148e188347) (ReplayFast.packedGroup 6 0xdfc1c084211bd63d940c884190b822684277c42309de26d404787130d6e21f4560883c8d471a8c420851d13621aec1be838321f20e041bf90e711132684227898706fe0e041c1845713352106351842706fa0dfc1c083831206207c88290e721f213a44c18ad5298d1a8e21389b106fa0dfc1c083830cfa1a8c42088890c7223fc4d3850f21ea4384227842113122672444c37d0706441487c84e911ee144c4d3484184a626c41be896512b618e428691048d47094c4d8837d06fe0e041c1853f09b225944ac863921cd19f612983810706148c29f895e884f26c41be8381084e1aec878442787020e0c351881f224211e433e851d0702207c3518383224211e433e84811eda06441bf910d1c12130c892837d0832170404789b106fe0e041c184df08ae26d43898ac11342261c21391ed0d6d207e4d886bb8c7226d2351c02b00360e041c186a308fe125c08d8f668d4700ac00d838107064484240811b1ed919f61be8381070643ac88f847f225116fe32882d90cf914ae37e86d489eb1bcc670442982362b9a12dc5c10c2d094e12d825311f5096e12d84f5120626444d0850d085113d64c8850b0a3a10a612d89b108521a441aa8ac11342253c293814d021e24fc29584f50b7e26ac56a898708461c4c3488355107a21f4a4d8c5e8b7f2b0438984c311aa20fc43894a905b6237a295c6390e261a442ae854b0ab2154c40f887d0d760c6c48e442993220dfc1c18cbb132e26c412d87130d220d541c0863913362b044d086a3089e1efc8909111108210a446a898715aa26aa12dc25b1369094e12d89b502c629cc55288d7154a16fc18e89b10e261a440a38355122626f4495843b116226045ec8c430a561f0445a883d017622241298992937b21d40ec814726821eec3b489bd2b2a260459288b4954b0c744d8816304b60b94015837d00360e0c31c811b244a0d2c2a580270ab20df400d838104ae177c12a80a90831262622b898884b72a0c12d49738c9e52bc43d486b83c252f2378c71b05c6510a2dfc9b106fe0e0c435425b934216fc4d885db029a0b941be8381082a10642858c590a42023412d871b12e6323a12dc38106fa176c20a85210832009c00d897104b602a22dfc9ab13422a941aa89b106fe0e0c29386951582264446a88410de21efc3cd8c6f167e253c65d899b089e16fa59fc527154a23544d88ac1107a1d5c4c884c3167e237c16d812724d116fe2df8b3f91f6261c59f8441117d04ae227812a98df15742a585590aa610ec592892f117e47e4105891c90d7193c328886a98d73b44771847f1de921ce0a988728f5b22fc268852710c61eb439d8c6b23be053412f92f912bd31ae47d8863117e0524268873a98cb18ec6254c5f92e230c6394957c95830dfc1c1864f0ca22b024cbc5290a4e265a5ecc2e32899134605780ad09a12e761bf83830252049c5ec498b84ae177a4bdd46d242925e638b89b492e72e7447d47fd8ffa122c239909485cf188c17348d987b2438a431c35306b222c449740ab8156218a46ac5e70bd213464c3843b125d130e26888d912e6235426188d692e7131c265897891b3130461844d192e6262c260855d0a9615642a988d909a230c44bd4c598a4223ea62bc55d0a9615642a9891c92e7315c26089731361315e46f84d31321312e7f6822b1d6d31261a98359116224a2622d3112685310e0498c8e987f08dc75747878cb60b2a399c2b90f0e1cca3d1c7a518151e3e458892a8f0f1e8c3c38c0a85cf03a4173826d0f1e481261ec3c707aa444a61bd0df079e43f261ac5710b4e4ce40fd4c33a04e0a5484e4c3186fa0dfc1f147e184de0b2c16486fd0fc1307e0c780a8983713a466c4c0b8b124fc2601cf7f090244ca5f9c6830dfa1b4a5ecc955197626725e2c25712e12d46111929a967f2a0c013837d0a42029430f4a838a362a0a592c37f07022e6a586c4c12ac92b561bf838110ed29e653c89b49163093c4584ac786fa0e0420c4201928a24ec38a85c3066208023d5c9ab136a268438a87aa95870dfc1c1812702522b064a78cbb13352afe2e1934e955306ec1b94aa593621c644d548b1849a22c2541c38107064f5253cc8fb0a222682539c8fb0a26264251cc4db12e71964a5048b184a222c24b4c10b0c825242458c8b1087625a42208972887717fc1bf8381018e10ea509c1c5037a066a507d13509023e024ccd13121f611fc8a0490382aa4b7a444c37f070217842f3843b130121de2fa843290c70dfc1c080ad015e218a43ac37f0706049c094886a8db7031c36d4873860e1bccabe486f8cb609bc165486b929632ec4c5486393021b6c495485f84a2088a425c1bd059d21260a78115033521160f3833f033520d60bb82b489fb1c3c27e82a490671b24361870e90632d8426a8a2e905b101c3c5482b8b1a19949c548218b1a19649c5481d8bea38722d7c5af0b621c3a40dd4e7293120662bb9352902f3dfc14a8f20902b0a7414c90d2901b1bcc31743fd81820ff2404cb0d22851dde3938776900f04bc25d48018e4636d23fed06f08ea41e23fdcf5b090e3d523f9c03507151f5601a92c48eab3d5c24791088d5b00e41c545cd8ad2160c9e843fd87fa1e2a2e3c577192d16168aa91c2894b17d4a77439d8a421072177c61d051e0bba1a8c58322f10bae04485bd04450a96ace846c852f)))) (q (q (ReplayFast.packedGroup 6 0x33da05bc01b016d253e00d93348bf3006c2fc494b80364afa4a3c01b247117c600d85f0928b006c8f84943803647a234bc01b0d2d24fe00d91649277006c8b3493780362942016c01b0059158600d8560926722545bb49318d5e172a497c8d111da040c4b5492d87aa1fca495c22d046e39ea494cf9504563a22493c1e12445238647084189243141430f49198cb2136c9fe45998e2e16622a9c31b0aa508be243822e905b02f4416491389b65602482d2a510c109f62af827c89f318a427c42f581ee0bd2481c69b292d23fe2b58bd08a331c9c28c4217825a085a2fbc07d25dd0ff62fb83fc91f7006c11d823d246d23de18e8a9491e70d8c50048eb83b2492213ec65f04f923a6247954e91c3107428e83fe91bf15bc2e248d7829a4bca46ac0bd0f15222658e888912a123260148019024122fe4ab814711d907a60f49214917708f411d825c916b176c12e48b191f214444cf48a9928e21bc4b048798d1a1a3c34894d485831f043cb87c906b202b40f18879058206e2448c7172a1e496c451488985ae0b6447048758a52193c41e486f83de1e1a431c9011242043c484486183de0abc49e81ef207521060de8372903f079c94e423d925a09444d4824f04791f76ac983468f5b1c5cac847ab8e424ad211ec8bd125a08f43b7c44113091a4e349886118c11d760f194bc8e772634478891112d6265404987dc8d8300642a691708d7f073412545998626543a11ec0c70bfe08f22aec59910f515660f782951e31154e38a8abe8057057c015430383de07b419d83028a971b0436e86be89eb1bf437a833315520c12268c34323f5130e18283010b76324a21dc15309ea0c1a1c1c493090242421c0c5830ad6167a1bec6570b1d0d967dc8891161a300a117c48b08ea43d209ec487090a11c487c40ab8a1e144c613402b83de07b43538308804f028c8c3401b98ae237c1c088bf027a08bc4b8838106fa02ac0158027003624fc4c8958301520d9447d422f845e0d8c1c08603117e097421d873a870308bc301806701b21eaa1bfd09b045a3f921bec37d051602ac015801b06fe0e041c188df098625fc4c3876f086a10cc4cd811f1322071c37f81070a1226842278f3089870a2c055802b00360dfc08f8991020e130c2108f2c898702ac1c08f2e86fb02ac1be837f141508be11780ab06fa0dfc505897e845f15742a585590aa626ac03388bf09860944117891c89872f144d543658236040c0498e68845f078c05584c315aa237c268892f130e2b0c0a087570eba1d6c3cb874b0f8a4a4c067822f06c904ae329812a815702ac46f467d8e4a1a0a055c0ab01b219f412c87ab827a152c2ac8ac70bbe1e3e38f86bbab461374343467d80ce02ae05586bb12e20b5c33e894e8edf28e409e467d827a08043c381cd027a196c351825f0aba152c2ac855306fe0e0421a891d12be1dbc128897903c20c3c1b587c10f6a26d433e94888edf22fc4d5873b8882261a35dc13d0e4e109c055802b0aba0a2435d893f05a6253a35dc13d0e4e00ac00d957d02360ac2351c71f0d0519f6105892e88531bfc36a414b8e4e1c9412e40ab81560b5c4a780ab05ba052c49f425386a605245bd414b90de04f2055c97104a604f439384ef029602ac1c183810a7e29e4479837303d215742a585590aa622fc12b87ab1239080632d82ce815725c409e872709de052c4798383070214fc1bf88b112e2094c09e872709de052c19982011976265c00d80270056046418581d90cfa040412a80a9085205240558b9d1262249c4648359015a024c39d876102dd10a601385590446152c45d89190126399412b822d0bbe39da055c1d902921444976876110ea10a445a80ab0e7519f60ec8383070214fc1bf8cbb132e25c419982531162251449d89291892241449b8511029204a433e8255115119f6056876f2b29080633e894b03b20b4c482825504ae22a44a18093040119f647482d311d513be19a8ce08297094c09e8383070214fc334802b06fa006c1bf811b02960a2c277852311f6040c7aa8f612746283a0a5c13d12e21c9c0a584278cb61a0a0a5c55d0056006c08d837d07060a14781842705a60ae4474814b02063c6a213c55d00560a14129801b0236255447589330c82040c1468f2684a725c419b872311621a74013855906e606ec1118306827b237c21382531362130c4c8895f10c62b0c54189a10cfa22fc0ef84d10d4625c439183370d7604f416d82e106e6253c49f81bb28d11aee35188b104a6257c21380270ab22d4447d46a38cfa22fc26888df03be109c54189a104a6257c34e8ac313622b04431899109861c6c17194a7127e04f447d94b5129e1eb497b413d8a4e04f233ec4271506268446f825312be26444d884c30aba152c2ac8553241e23ec33e871b29a2247233ec42704a6257c4b88723066e07a41b944ef91f6143c4d0413d820604f20d5c44f094606ac8fb442986a60d643c74427932210a4213867c8853109c351802b06fa006c1c184ef0d7611e421446bb8056006c1c191370926046c7bb44ef8056006c1c1849108fe125c08d8f70884f1aec4da881f1206109c4d8837d06fe0e041c188631342105428694f10b8244dc4cd84ef11111aee4d886bb084e130c1bf83810706210489991110842137c444c457130d210628e86a3084e26c4240888906fa) (ReplayFast.packedGroup 6 0x2184185836b0f821ed411e855f0a9a156c2aa927f0b82096c19c895d2632247212dc25b230d084e10788f910c21aac1a5802b061607bc0f682130dba1a3443c868f0612245c0a28c4284272184355834b042625bc2f58861061607bc0f687172502310c2e0814506121bcc8c342618d1a0c220fec5c1230d04860fe82570241084e2af854d0ab6155448e41218242084c430833d051607f412d820f0bea185c2e089b305da19044c74213851621841a4821303f9096e39486f30e422412109c72125fa083a0ffceb7052a3a720fec2c1051e21840f788bb06e207f4277834303fe40bc32982930bde096a0ffc28f03fe17bc153855883ff15342ad85df051e11bc160823d03de1ba448389091136249413082130c6a18fc74e8f97205a07fc99c93c283fb2184160828f004a006405481fd066e194c3cc86e91211194e0f781ed205e312c4838261121107f6012801901520a3c237828b10c215342ad85df069a0b9432990a903fa3ada329c28b10c20d34172828f0dd2194a3ccc46f051608f40f7820b120e0984464902f0edf0a9c78c43b78d3650ca160c2b7051e0b0411e855f03de15342ad855503da21bc491846f05960b2410586fd038a0c24454428f85820edc1078861061608f42af81ef0a9a00942ad855503da006414782b70f0e0b2c16489b70dfa071418488a91246235c3b789a324ee02a2147c2c110c2009400c87a905a60b744a48907051e22a419a8798851f1ea416989070516218411e81ef03da082c3b7874d280e0a3c14f8f0a8f531ea411e88cb04160a743a647a98f52194e11e83b710c20c2c11d825d123e24243298335066e239449281db02921c5443147a9847a08ec430825d06e21ea427788ce8f53009400c879981521dbe14e874d045607bc1468ea285830b0414e82c105c2232c11e874d04161dbc16a82e111991dbe0f781ed05960b2437e94b9119d1d360f781ed051a3f6a2f7c861004a006460f42c1858218f43a6891085831d341db823d047607bc81782931e760974145802900320464334886103de0d0c160892523860b2446589150bde1c4c09281df099a51fa3a6c86103de00940f680190dd240bc62582930152063c79d46e988de21840f78025003208ac14a82a71d3a307c2ac446f83de07b49818fd6876f2184185823d06b207bc0f688c10bd211bc4618719076e22e429386e911560b2c164864d0dfa071418488ad0d2a0534452933d24f51ba61db88b9118211bc4618719047a17a4430830b047600940f6801905aa194497288ad04ba229419a83370152319446343b788de230c01588ad041e07bc45086e905c222ac3a683b7059511be43788ab08de00ac45686e984c208f40f781ed11420b4c7eb820b114911be343886f11560a2c2af80290a9a006445082d30dd2136c23788b3023e4d843af474d91460a2c01480191142046408085591e7517b6266948c858321841a18335058117ae0ed88f885db2184185855f0a9a156c2aa88bd123a095c4d9896f120a1c5c3d6868d2859083e107876f1352095c4b7425b83de094e793828d1e75083e3b789a9130a094c43088bd041e096c19e823d03c60c2c2af854d0ab6155448e895d041625a494986dd0e361e6446287b710de0bb4130894c84b70d8c14588610692241401586f30dfe078c430830b1366267c4c7850d04b649fa129c20f024322f40128019015223e40f7828b00520064090891b131e024c0859476841f24f44ce8861041e0c0c1a28985117a2184185823d1236257410592930f3a1da412988bf11da076c487892f02dd094e45e81e310c20c2c11e896904161b7494987990f6e49ec0a388f8841f2674430820f067226cc12989848b3308f410580ad0b321f043cb823f0bd617b42f0886106161ed4a4487c310ce1a4438b81e30c2e170497d86b9012215d49458cdc84a722f44b7891b12ba078c38b8968841f267445e8861061608f410788ef11da23f438b88910f821f0c1a582530f2e219c478802b252623d4286822d25d5083e4ce88bd10c208f42af81ef005200940f680190e9a227c1a580a904a6238c4ca811b05ca00ac049810308da39947378e631cce39d410780e90c46160c2b587a88e9b22f44ce886106162684015874d0f92224445e899d047a02b4485896d0a220524aca87670e9622023a6c74d047a02b4440825293430d2c430499d8ede095c4d4496990c20c2c11e820b23c20daa487c0931235218e34789691221194e484802b122d17be2af854d0ab615543278653124621bc48342c1924a218c483425390c20d2c015823d015a0d6448b88e5124a243c48585270d1e05240ed925b0bde1c5c12987c1024a20f432682c1059e241a1e4c3c91db5266e12b834e8edf1dbc45e44658d3e11948c849838a3a05544c14997961228742638b0e9327147405083f9082d264602d8e0685871444161498d929606624c4c96b0331261e37992aa930707948ee4981818a00b24bfc4b723d619741424979a7720e8a4b8c0b9081214fa2d1c29903e9168602393628a67168c29985a08b17162cab747e98f4a4614396823b27c115762ae812a8037006c3f444f7803613da1c6c01b0719056600d8158842b006c10a496b80364a824b2c01b2b15258600d958c92bf006c936495b8036540a4acc01b2875255e00d92a292ab006ca7649518036)) (q (ReplayFast.packedGroup 6 0x1c1c3408a2a838708dca2e41a98e0e1be434181a90a5e07540e881c3039628ac26f8d6a884b0f2ca2e41a98e0e1be4341921d0e0e1be421286850351109614e8e3c871308b46b24303827200e46ca838885db1e8c3bc42c58aee0a6c64e42c185a62e0215fc03f0231068e24e87e6801f56ac00781a2857b15d414a94ba851f0a8c11a81f50efe1df442b918d0c9214f48f941dd8796171a0d4c52f145505360a68bf6809f06a428587010df214bc29685310da2013cab88403004611a40ee828f1c4e11e46e7428f88f60afa0eec6f90e02142c0d486d10bb614c40dccbf7182a053421e89f100ce2f720d4c1a903720af460c41b98a5a02ac0dc850d157506e629680ab1569013e0d4852d0372013c0ee828f0156176c611428f8a5a2ad20eec50d0a1e2aec2ed8ab6809f06e4296853103ba143c600843d17ce013c21082c108f611c423c8def1c7a0f6c6e7404f9c1a013c24884111b5907760dc81a90a5e14b4147843d15662ad4555844f058210847068df3282e0772160c2c1090e12440ee94171c26375c1ed8db28583389c3108dee851f14c455741dd892a13aa0dcc1a9051e2ac415e8c190bb63054584852d181e13b41608bc103ba06e2160c53117ee110412a89f0837314c45fb852f181a14941a993510f9210940dc812914bd0a3e38086f90a1606a415e8c190daa176c38581d50a5a0a3c584834106762ac46078c1517822eb434a87b9034e08241258b34857b06a4558852d0c650a3e0d48e0d16d60a3c6338ab102d20474656428f854e0a5465691531a89013e6338169009d06a616281a884d714bc29680df01c611a471341a983521be429787070d0a28ac71e8cb9092a012c6628c1684c70054011811e83530b040d4852d181e063c1319417051e03fc15e84e90a16013c135840318cd0b06a0b81a9031e03fc0278c6d08f6322215fc4911b65098e1318b09057e1434285870b0386072c2988199014a27245838b1b08821eac58b4263835203fc0c7941704c60af215fc52d16250af60278c6c84c714bc2968b0f1626113c58441a984c6142c0e181cb0336505c0ce93470df20af46c581a9057e2c241768c1883531be42968b13184e0cb419381a916e50afe298850d181227f42208c2b1a2610446d984911c4d0af6297852d0a620af46008ca917f90af613181cb0a164d1c15e81c3033a14b41608c0f09d20c0c20582bf0d5e1acc6cd430396121be46c482ed86360c9c5d684ef17810b0615e852d0a1a11ec23c89f50882308c68984111b9d0afe285840b19190af6297852d1842309c2278c1884c7142c0e181cb0336067438086f90dae104413142bb88822fda147c28f057631f458842bb846e30ba147cc8318da08b42748c4c84d7070c0e58199107203fc02742638e021be407f804f165e20e2014c02916f1096e30d861d1b6650a46a141ab910e1efc441880f0355084e27a89db059a1bcc420420f8c2a200a0fecefb045640820dac5d30bb215820b9c5d50bba25920a6c441182904860f0871b233902ce2698c06816306242e7409592fe04bc25c402b834214fa014ca8b0a222dca00cc12110c20c2c11e81b50052231c453834106060d1445788ad114622940ee814700321eec3e4922f24f500660148121114e21840da88c7068a228c18188ad028e0d0445781dd061607bc3b48811029a00ac00c826301d222ac8e1886f116e228499f88c2805700a40da88c710c2048445388a5068208f418188ad041608ec0f781ed04ba08dc2ed8fd8803300a40da88c710c2048445388a5068a228c0f681ef06162264012801901520d0445781dd047a0c0c456820b028e00ac05980b1029a025439b87a70e5a1de411b81f90a6e09ac0b9955105723e520b9c1210052229c43081b5118e0d0411e823b116905360b7814581fe0ac2015c0290242229c43081b5118e0d144518303115a051c1a088a504b608f410588af03ba0d640f781ed005622ac0a28f8d1a1a3f5c15e81b8828b08f41ac81ed028a06e415f82bb1f1d05160f68cd305723442015c0290242229c43081b5118e0d144518303115a051c1a088a504b622bc0ee823d06b207bc8e182c9116e049429481b88053048449e802910c20d0411e820f04764bfc12e4029836a218401481e303b625dc19f88fc805306d4430802912c600ac19c833311fa249411e80ad1102269447e8149124a024c430830b0e921d8c0b9850f0e7500a60da8925047a02b41078861041607f40a28147029a23f44d2833f12ee00a43a3874b0f2e1f1c11f86e11add00a611e80ad019e157c0148019011a0fc493b851d042655b20fec23d015a096c047823d06b207bc0dc812503fa0b244a9425b847a082c430830b0f3a1eec11f86e724f507f609388e2836b22f4090886103fa06d419f893c836b095c090886104b60a3c19981b50e2a26a20dac91b13522184185823d0bd2170c0da895c851f1aac430894112020d3447387150b8600ac161893884b7009400c80a90d56083c2a6855b0a1622c41f8898b083507f63558121041e218445d81fd04b60d2c01588b084b7218412d83391279096e2858861061608f444e891b12de25742cc81e30e2e0dac96b87c1173e267a109c28f0a0507f645d820f0426096c28e92d724ee1a344b7820f10c20c2c0f181fd25010a3e8fe921284b725bc4cf81e30e2e) (q (ReplayFast.packedGroup 6 0x26461698b98931f0b6c1708b46931b008c10f498b810a0892389ca27166e2cea352c71318551a8618486a10d4926161b28a5e92ff23b47c249658b6a370c4b286cb0d0925e6137834a92ef19944aa492386ba0754118c2311245231e38481cf09791666463859892eb16cc04545af8b5e177a4b1c5bb12c525c6353929e92df160c2c08fa092db17742ea865e92d3055c0e580f30611156e2ad854d0bbd258e17d822092bb0c241a5495387ea1e2a2c2c5852345253677586731ddd252e39384268d9b07940cc46c78d8e1b324a4d46308cd251632f81d49197232c79c49398cb61a8a04ac1a1012924be2498648924b192424b8ae685832d5c1608a4c8b6316c4491c6a10ac1247e3fc86610ac1247651782db168d246e8809071207a43f41778fba87930f2476583d11da50f261eb83c8922f561c27248a391462f3a48ac3af0b1d2446ac283390b9d23065c088c117911a96352856084ff09fc18486a708cd243e2e189d4901328cc404490b871a5312484ced70ce63b4a240c481092e3b9a483c46f242524167368e7908fe39ba366c6cd03a9240675786711d6523f6992889291f323e4249849520f123e68398497214523d62488f3491e3123c339913e91df125c24a90fa91db123424784892209197e331865f0ac1239e66889be91cb0e34471c1590a0d23462ab8288919f06141f648cd90ae32ba465c293205905de0bb8b5a916f22dc75948c98b6a1582402c01b1009135e26b818502f62222463c2f90395231636286cb03a9230e31586a891830b6c52648bf8662294a45ec09d296d12d602d84b49177020406448b9926e02dc04548a7914e22e486d8675219d22e6339867721a522de1ea8ea6916b19cc85a467faabe19fa459c4af039522c67ef83d51fd122be6648846915b1c94455c9650d0522a608a80b6914f41a4832867120c10bbe339856705dd22962c78696898701f4261821e80f701ec05448a3a7022e1a420c8411d89228612d85de913f1c7c369489d838e06fc0cd489b8dfa1bcc3414879913621e454e489b864e0c94556489988c2148a004d1892316002441b489780fa16f45ad897107fd20be417844891230a6c9b64889826e072a443d069054e3ca2440c58110c9096e4b2825a90f30cc45de43bd895e0ef2432c56927a1218e2b492c10fe521063398ec881b703bc01640d381b6034c0e5483b80a651ba3fbc7f7139120e61a7943d056120ce4188b76905324ec25f481b87fe205e0ac8504902322244ba88d105b62522402d3870561200e67e81f28fdb2e0c51e87ec8fef2f4c57f47f58aea35f23f8d39527851fbe2008f2e8fd700cc0fc47bba7861cbc49847a7806647243d347b7927612e23d4c5b528f91e9e01992a88f4708dc2d386048f3b10f46154799887a2aba3c2cb6116ce10f45ba47758eea3b74115900a8eeb08b411b8e908ec71ad42e54749871a141a2a1c5a706f215b430d91b123c5003e2b685a706f213a430d883b0a861fac402800e8e8f08d439dc2331dd91cde40b82a70526413a387c3f90a05056e0ad815700591c2e8ba8532896b12d495c470786ae049c8bb421384de0ccc1094701962a16d420c454b8c72144c2a546f98bf21ba647d824a8dcf159c8b5405f80aa017c02983a28dc303740e54699a8a211aa340c1790395194e25d812f023d13ce01f84f28c9319243298f7709223d42329c47908f63d6a324d51b1f09191e34e83370da918fe04281ca8c6b196426d86888c671c142c688d5077d189e2b881f4802300444c8458b8022162a311c0111319083e008820e8c43004440d45af802216ba27ec01109f90a9600882a48bdf004441945eb80221fd22ccc0110f09156600887f68a2f004428b43a580220e92298c0112b3514be0088d568a5b0044a7345298022567227ac0112b4d13ce008919489db004491e44eb8022189a26bc01126391276008930088df004499444698022252a228c01125290fb600891bc8747004444b426b80221a6212dc011128908c600891c083af00448c041d580221c3a0e5c01103ad06ce0a3869109ad06b64b28684835310dc95d404f8ace2194323404b8c4a0b32004c53d0a760fb400483a2802300440d981a9140e004602781ad039610340ea81cb009e06b42078401002211ba018cc1d087a2ff2008c011006211d40ea86f90e0e012c3408671105100c600881cb009e06b4200941d0e161be429785311bde3984706849d0842012c30b860b17fd00460e5804f035a1004207941d046237bc7308c891c1a389c1bb842100e6505c72584f5199e09ac3f880310096004402884508463075437c87070462505c02584eb0d0219c424788288463072c02781ad0802103c0d48e211be60dec63641d589e6072e0e58db91cb6369c0ea83cf0095075602781ad03aa104c62d8c530062012c6598dcf0352395467141d5839636e472d8da7046236b421081d51b9e096c6e4856d08d213b20cac195279513b638586f90a62012c30b83cf09d911a62d38421078a012c659877512f21fbc00483ec8463072c6dc8e5b03aa373c12d804f035a31f420384691a36372462d82310b52012c6598cf9109e46da292c0330e81072e26081ca89eb14c45fb44ed8c162f5a237c1a91c6e37e41bd8c7288d3013c20481ac84db188c13641d586ea0ddc6d341d19916302a0e5c6f90a5e) (ReplayFast.packedGroup 6 0x3372472c0f70511192e472921e8c8b01fc20a44cd985a133461045378c9614dc32242c38b861c54161490192023ada679c3a9145533be85482a7052a3ce4a04902c99d701f4674c24529c5339e4a888d48a2314444fa40bb81762fc2151d06105464272672c0f7050d3376752823720cd335e4a8843286232ac45e08311175923b647687fa99a708cc77b4c1d89c2470c65d8c1d13cd33467758237228513fea8e90d889f713ec27f841699673b4c11b9106964b3b2c1158ffe878f0f3c1e38b2498df155c637474799660f021e9d56707a6456239dc73b046e1d1a667d0d10c16433a666c56b0b06368a663ccc7227611dc7c44cc788ea123c7b94c2789be0f8a5c7c6b3162730ac4fe844118112be60938b8e914b55ec67588a48aa71f0c43387c10f6a2c4c61385531762499461145538b86154c57c4c27976a49946134b13962649945724cc594f6051c5724cc389b655da65fc575229d190e7468642997b0bec1a44cb9a3120432252c4a50c2d32de8a782371df10b9e81e90f321d20b9c8004cb58e2a3062659d1ff0b15301e603841889e305242784181831a06040e54cb182b214225fdc1ef12d506261508bfa82ff06240bf81ca995f0d7c07b92e68eb31d6426f4c9f850e18042974c65927612ec1ef84be81ef03cc07b44b3896612ac1f1492f922a1a5a492c1b50b1f17cc2c74649924a192424a892e96bf3cdc149902a954f506464f8c6494ab29545af8101154d31ee63d92e0995b2dd4ad489d299570f1c7b14ca9870215ac99547d58faa1fca653d403271617ec46a4ca385c652fa5aec331064a2d72650c4c716e12cbe9238b2e990700ec6414c9fa8323794249914a993b1c7c4554c978e3e1b52463c8c7123d25161af894499233ba40b38f788bdf02742f74c8da4260d92380c54f0a8e155c3804c8b856a25e41584c8986722d6a643d0fd1ef6125c8a24c83806600dc7364c81867207aa63ec4390c5f1c1437f862f12a131ee8e6810c88f311e48994c778ad602623cccaab0f322ada63ad273215931ce38f81ac98e31a8c5644c6f8a92177a636c4411755319e115927298cb442424a910298c30764081851311ed317e23084de8bdb1c6c2f64c5b8cbe257a4d9d04905263daa431c3d510c5017e00e805e8bdb0b8c2f6412185c604820d5c50d035508564308214865f26cc19748ef891e23ba45ec2591179012e316804a871315c41c445bf8e3616fa352c7190d491c3e0ae870e98b304b493046478e46191a62bc03b266d06d60da82590031314e032806100ce00640164c4391ba51622fec33d0bf910ee19a843a92ff0c9462146f189a61bc2302c2370c09253ea59894e893b0a841518f3a83174dbc175849d03161052476c48512fd1fee62988ed0ff5314e87d9101092a3d4a4bfc48b12fd0bd615882f50569313616694b3127d24be23e892f21f1312616482cf03de197a4afd4b312bd30fe1708bc2935b0b7c16e8a60934b0b7452d48dd935a53dc46e48c1945e29ac52289a514d90776839907d03ba427a168ccd711810b061608c3f145e0b4451d4c3f85ae0b745a34c3d96860b4416e8a36986f0b5c5c84c359712295c16b8bb881ef03dc0e54c2fa5524a648f14af9a5d62eba180c2750601089e4ac822695cf2cf45938b3b1646043c5954acb927612ea113c085044d249657389252466192253fc65919cd251ea438a21297e2bda3fcc5d70e42251c34b87f894e313940264a2384be4d0a50bca1d16320b8c579491f923e0752194cad306522b2a178c30d05e10c4e1898a16865f29fc1978af88daf1c8436b4a1585620cec14449ff93fe285a454c86111520ad2194c32914e1269e34e89a68627288c1898a14983f045408b802c93ff288c19489fe94ff0c8c1908a7e983b13fc27d956c8fbb1f741a74a7992d629e21bcc3791869301e30b91870b6d300e2868b1297ff1c5c35c927d260922a608b88a897b321840ce819f007e25aa472c3af076223925ebc23304523a525e9d06104663aba5e7c2ff25052a360e2808b127d2a164d98a85064e2a325c3d379170d2f162358364977b35641148d0e973f3a941158fdc973b3fdc1158ec29733552c11982291d252e2e1ef837c970f31541158d1497073b6c11590089703049c4934b7b8456405a5a8c1d7023522261f68888967f47543ca801d0785236646c8c3d186d23661e983cd11b12cbe298959f0ac12c96801822b1da52c761e991b4962b19842c74b118ac224563308914961f40441158ee8961b3f7c1158ea695ab08ac8004ac78a46187a561c235045a3fe24aec18f12ba0d3a560c6fb0e1a185a55fcfdd045a419a556c6f527d52aa62a783c2954b0d2c1a7826f06112a8e01d85cc952b08b411b8e96950728ac571495d85562572321cffb0466190a3a3c7471d8129e60ad834a810f021c0ac83fe94e754ec80a482f8cde10844174a519f5242048458a3d8b5a01dc21093c50cdd28e67f5822920cd1cee39d90d0941f08cc75a4a01846a08dc75249d5846e41da1dec011077a072a4dec4e515c526deaa88237045a3a2a4dacc3f2135269e39086d285b3269c52d8a3705b229224d9c31f06560cb455149b18c560aba4d5c659026d26a613c8348934f4efc16b82e3171526960878a3a9347077c4e149a18a5a36024cfc0472ad52676042940a932b0bcc141855719e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1afe2bf8a53157e2e3c6d9462b8a4231bc209840709be00a400c82b5055e4ec412e8187830e0454a288961051235ac10d8d82833b2b3c544833116dd053e4b5819c805300a40a7811c8bfb1afc167414f829e4c1c0a7862b081600a40c180a100861484214887f0bfa561243fd29b10fe097421b8cac90ff40ec12e887f0186092a315c14f260e37240a780290a42458c295903b01de0974167931b0c56371e10d8c529b270cc45bc4ba3802a45f2509c31f062a0cb45d1414f805204740a780291b26010c20584df26c6284a6c9cdc7029e137c656957904ba01846c94dcd96b6022417580b92ae200b41d693249b8f053c6378029080e147426f921f142732b41d48456829f00a4958903a805300a420683db0806053c21484331b89053e014840307b615e400c8c6f19ae3712014cdc71b9e137c443802908163732014c019029e32b4568841707520fc401484292b4248520a7c19f260e029c50981e719c231bc0cd86f5029e05544b5846d2a1100a654589d316f200a404983311d85373e4438dc7080e137c6e6ccad24960ea40df84330dee0dca6e4cdc909bd372e2ea92169b930974abc8cac9b8f137c12e95791b8b221c6564dc181d612fa315c0ef0c5536f68af90788c57502431582809b7727846dcc03f2a8922d645a90b09b6f16d490b92829b6b031c12e4bf18b8e3a9a124c24917e1091e123825c97af2d3c5b98b710aba2d1a5cecbd717390bb66918b6a83eb0bb40fa4db3a8ba41e2443cd63093a221a6adc6f51ab536c62d883069ac70a6c14c829d1e95346668c9084965f428c84b8671213d24be6b191c28f7b2cbc49787bd123d36be07b82809b5b39c477784831dc1074e0e9870d0f1536ae7a282a721ad05461d585fb0865022e0a8808a9b4f1e2c21a85fb0781369631680fb1b45362e6c58b60907720ec0344da3930225464a8878a9b3f11dc24790ca9b3b3de48a0848322612fd6a09815517e9366e07887b69b3306140bd83ec99570f546554d95802e513a314c629096d364e0f38bd89b1f260421c4d8d81de314a6c5cb750886274a482c1591209254e016898112a5362613a8c529b0b0e940cb4d7b9af6067a015c02b0505360e08b893b02f935fe0f38214985b35fc4f84c25985a14346124d7f93fa14344fa4d7d982e2ae655c85131859043e4fe89d9021e277a6bdc11f01da0672650c46b19420aca608c17d18712fd690c94130aa21d224f7cbf513de11046084d7789a6289a6b9c263023e24fc07782cc977f11045df4c75937e29742208a68835f01440d7498181822602214c6f7085114ae37a852a85cf31d493982e69adf01c4376417d830e05f40e54d639ac6468a6b5c17d022e072c045893a9acb35946b54d6d8d2e1b52315c62b25e924be37f892e994314a490c422faab2328209ec13d045d328687b847b221111e68a5910308fe44d209ec13d08f212446504479827a11e48804d659aca121424390b49acb434c24890ac93331bd46b24473a34628aa117c999045e441423991369ad7433486b848b215d35a60aa85029acf2aec2868ab48df309d437c4d658dfa1c1448f4d6393ce50048aa4d5f81f2556a3c4c7891815357655b89c308822aba6adc6fd0e0a1c2448f4ca188f643ca563cb6b194228ba490cac71242101c28447598eb2470a6abd3e524623dcc23f8f569aa72ac404989f09a57169c6954905871a1422240c90509023b3476b4d4f8e42050c30b4d4b83561ada664c6750cee3be2649d2791c86158261ed3870d4e279a4b8c251192518fe1a582ab12e10206040863e8c4f172c3978626978733243be4b93802e5012506cbf10b31280e077852e917f22fc5068a02917f0c9445f4b7da4e63b5a27ecb9305ae2f0a254c4a909f92d0e00f80c901ed29265a18c3d14920b4c5be4291852234ea6a4c3ab076a13726a3d40d0c2d0f9e38b83e6936326c450e4d4585d6105a506c3271419345e17f8d169777503468f49b195e60b5c56e49a59362349247cc5a91a55237e5dd92a7134a2dda436c8df10d923d647c8f2b11ea3cea550d4eb17712a3e04988f391e62a3c50182db15412eeea338bba951b073454648a386620c944514b0d90ca2c3269fc3af0b62247a69bcd3f1a8a34dc5264d4585c20b745e44d4384a20baa6a0d45109bd34fe5bb8b5705c628ba69bc2df14d534c60ed89be91bf474c46f4cdbaa5a41da55fca0720e528e651c8235157d294e5039058948f15bc66d91f49483291c529831b1481285650a82b4900f0a249c388069a5f1ff48474d2b8ae24f340fd4d298a52119a693d025052a41e2692c2af27520ad253aca7517b91cc62b887309a472ddc2698a2e9a3b51748384d1b8192075a68cd0890ce2423268bc5bb0d512056a938eb2854720541514d158bea096470592ca9a2716a43024d11918a4852686c2ab2849087610e824a8db717fc36d80c7263d342e66e8f2b091e41e2684c60b0a65341e32f82ce877751441dd8fcd0b1a0b3a681c795173133fe2ff8cfe84cf038413344b5859612d41644a7394e608d41168ff499ff031c1254cfd8086283c08a80a100590e561ca8418948f0c9c1878a4699f707542c586669873004c61c4cf78cbe0b2a67ac5690ade429266ec48b091a3cea34cc699270d25960f689649843064c5fc4a0fa94a2fe407680eb01a64b2a500ca01141e) (ReplayFast.packedGroup 6 0x28726e7c4931a793736155916c80b712bc02d4dcb80a6032207ec1c701f937265ea92931665203637a880c9b8b55a46e58a968b77088c10f85bb27f132466e2932f192137167a18ec102d243326e0c4c1293a29fc4cb4dbb8822103c36c40b381662fda6dbcbb9064a2aaa6b2c6cb0d8a175448f46a1959215e42ad8dc30d4104de6b2914880b7016c09b4d1789d6345c0ea4db18b06081a6c9c6e50cf52f165e282b09b07162c1e04d7f88d60ac2043c08708312c7ea458b1f15a522be2b2860b115e4d6a6b9d471056935ae82f906908fe41626b3cb1b0a2629ea6b2c22d202d2a764308db094ef41cc1c18f34865f410c88591071f820bbc83b432b9d020bbc74f43299ab612fa190c32f06510c7e18f8a7706422baa18fc31f06562a72542ca8d0f090ca654283289917322c1a7429f853e4e9a698c5010d8a509a554c21f044200745544d1b849e0baa67ec67729ad234617988d128f932fe5cb8b8d887a2e3254aca952a6d324e0fc9533197d29361c78a4d03be279207ec1cd01fa26020ecc1d91a6131b6175864297ff08b474d4a4d871e2932067c1b1019d2efe1168fee96bb29ec58d831d15c92bc62f9891495df18e458d4095a3d60252542cb5d15092b861d48cd695af27945df8bc68abb2bbc56b8af10aba2b825fac32725012e3e0bd8118970301e40644b7d9726529256dc47d20dd231e5898639029918a66ad8629118d2a266368bb0873f19dc1cf4a5383c649040674a13823e4d8c6e04479a1a643142418f42845f08bc23c43a3874605324bbc8c9151a40ec1ae84ea928315aca80859e91e72fe468d811a91e311045c648ed96d62de42868b72851f1ac414748c9a636221a45cc4c111d90a4614c829081f311ac07c430d94260c3241bc0c5256d201e050925090030cd494847598e2e563a10ec0bf043916e619b8800849316e412440db83de036a37cc1ed11911afe00c82591281062e987818a8ca7018c45c45e3892a23c22b6c7271155003e23d800e86071234181428f8ada0a3a191c32317fd09fe16b8b8081f303e413f42e79ace2ac208bc5e30bca20da014c65307260b9caa28653022e0b9c20880190052278463786be8053194c2bc811700520b9c37c8403082245843c5819f022a458c1c9801904ba1ba42da8dc31a0e14aca408619097628ac43482d117a50b9e3298393082215e408b80290eb2093440182e715b5200e94186471b851d663298403072600a412e843705ce294a329c1170032194c15a82af01de201c1ad875918de23cc35f880291e7018467e480784ba194c4018117056a0abc07780192ae6201c47986191326314a479c117005204f40a6c14d13e1201e2ff87bd90fe254a329c029022e0f143de824d100e4c3c479811d110e194c5b548f399c24c1c05386f305ce4bd41518ad116f22dac6b2831b169d201e01481170f7a093420b82eb100e047444382ed1511201e1ad81e722c2067c0eb826318a51ef6014825d0f7a102c21b8a5305da0b9c02188868f7b09740148117078a201c3de82ed14560b9c443903b2af2514400a811d0c3e390ca044807928e527468e47bd9a6e2f4a35fd57d03ce4a4437a89771a491ace7f7822b1d71194e50387fa87872fd42a4921885cf0bb40c3c887284640ea08bc18705ce0ad46dd82e71006061c6378ac90052103417382b5055e03bc1458413078a0064abe81170dea1bcc37b806112a60f8c1e19451100e4bd46e18653293a4c9c45386b304662402359c6770cea08cc77c465381a221a4359932685cf061c126802906b61034209801900c2019417385d50bba1c8c98392150ca6047417681bd16ee2b4468387bd17322f4c35f8bc51b6d0b9e01483c505ce194c5bb88a71516364c5684653910e45b481d42e798de2b241ad8413081a101c00c8ce103ce14744798d7f0dea0e942a3921f023e194c6b9923b01de28ac5468b9905cd23ce6e18413003223cc56dc2a315132e6456841879512097403281870a4255120c3c2af056a101c21b8361082610340148019159231bca6481872a892a2612e8a89080e097421b811d1b892a262038437081a00a42908ac918de2a24a649451145203441768a8d910e502481d4a898a422b2400c8dc311e6294e1518cac925f2a3468348f391e60bb45158887125e4c6a479c5b125e9228e45188f292ef55cc4aa81310142053a45ad08720fa3f9c51e8fa490ff0eb46c74869962e21a44e44873882e0f6c2194759a42a06f4391835b0c8e10a4295875890070194aa24759859e1562359ca070d651be621494b6874735742898b1284ef09dc37c402980520e8c6dc82b48d7f297c16d8b908c57297c16d8ada87470e8c26f80290032278463782b5049a045c31580a1261e21cc4bb8d248c570e8c01489e118de2b2426f80190c5615e420683db19264a443ac8d248c570e8c01482b52afa045408b86f713c2058c14583c500320184629895300d618ac9938a070d66294c1198ea68d6722d411989088c572c645898b090c722df4254c03310050e8e014862b09be12a400c9573014224ec12e82b506c200644b083a2895300a4315819f022a55cc26f825d28a21acc254842918a6022437446b387c2105a254c72b09be0974abc8361005218ac0cf81152ae60a2c1e2801908061afc3598dcd048a12a2359cb13173a0b4452986b31895)) (q (ReplayFast.packedGroup 6 0xadc73c8f17132a1122485c46b05721122460c28d0891197632e890a887f274c21f8b668333071c0df8198865324ec19445b78dfe46442db4315862a235a454ca511fd520a656b8b13064e21a223fc47f1b7a428a23fc829212211fc8394829a2be11ec837431394820c4a3f2c89b09bd1f764608703931e264236cc1910db10a460789370839307249ec404d839e1c240268a2b29b20f7425e41c9811a2b040e484110421072656082591aaa0a449be870303920d6c3f282ae85234df41ae835f06b61f745148d3b1ab2343c5de829127bd1f769be81c906b6063c3ee481b9bfe39420a7cdb9023902de41483e126c215342a48545007e02dc40d9423275603bc454814f02fa100471684e5283e2e6c26e89171976560c388897384b253ec5748a7d0e9d053e9d5803f014a07949a3814f22c6482c02b88e50402307240dc3e1014a07949b0854d0a8a206c02b93db283e255c5ec88db0802074a40dc3e1007e397426e82af142502de41483e1014a07949b0854d0a8a00fcab5830b032605ec72e84e509ba2d2c08a833f055602dc9ae91c3281a0fb40e5812500b60fdc20d881b1be629f44b94df394fa26da601cc0316352d2e0bd81e5007e4abc509812f27b64d7446d4829807e0f846ca811b0c474fdc31193610a9a152472e84e509ba226c414867d169611b225ac6af09692d2e93b91be85e302542354111861a044435582f106360c9c5a542498866092421a4db5a87210626b0c0230f2a03e26aac7090cfa4da2654c1c503921662620c15908d91146430815b08a12e86019822b273502ce0598a5c903707b404485bd05d600b49779325080211bc40d4741806608dc3a093c2971f41fc3379088971700cc6544b49856a221c5bb4a3794660e0251acfe91d66544c852499982b648324b9ca1d124e2bca293c3550a4d08762b085f90439233e37f8b8b24112046567863915a5200e30d8d608a4f1a5429389728fdb064450744b7933212da3f2c5db12b91d36011801504361ba225ac033053a2e8429e92528893112482a84b507aa0f3c82290470d43010431144b5896a00ec01990451d4636d425a80331d4600ec822802f08923e6c82a85830ad6182c2ce88432312188c823866f080a412a311c05707ba01a225ac4491f3641542c1856b096a3a8c31190570c16167442687831be646b2311c4b51d464154224856b0822411450393c11be512d682a8f9b0b0611242b584b50b3a218c421884d208a46243c18041235a0a2c8178bd11e4e233c2d08069209a0f741f090470346413a25ad0550c16415c8178623096a412c350840320891a867cd90550b0615ac3f9945d0f9e1f4411587a522ea3f6c5a482eb05aa310225ad0550c16415c81786231f36160c2b586a1208a1fcc3e787d1231245d43378b4906a212d482346a1a0aa182c82b902f0c460a2c3018449003215e420686a1273208ac7ed85b51b8633dc64e8a29049a200a350cf9b0ef2462433793a1208d188e8178f9b20aa160c2b591ad19c61e0433b87d7209e1fcc82284f38af24d82224cf9b20aa15ac2249047079e13cc31191ad0ef21e043bd80d923121f5c8ba8ea30cde1fcc9ad904b208a100c82b44f389e6188e01980d91d4513ce14590550892411c1e78f9b00a2032c2b58d5501aa036406e8ea3205e40ec14d873d1e4e19bc01f84f303ae2e3c825819328923f6c3a680890c451126350844920891a8682a8f9b0b060f542b580d91d461fcc50387d122ea2d248178677096b0b8416a904f07be12d451b4449a0aa11241e282590196036412782551d4640bc3f284b50fda28a42bf88110c1628d482b895927fe1a823f2d0550ad650343f282eb28923f6a224c0cb1f3641542c1856b00ae4e841ee85450af20efc82b841f0c161674ad884489be70a2c817903b11fe501c7934db58822415a51ac2370456415c9418fda919f40bc145801f0026355481d829b1e4e28fc5c788ce8dc3035437044e98cb2226cad186a30e4e4a12015c29b051a0a64145854d0a92151c0158df31bee470c81d8d551e4e37ec91d803f046e415482b85791bf2047c01f802303ae03c4632836f0cb228d2015c28b0a9208b41158dfb1bea3e2c7a58ccb1cf215e406c94510826102c01593e903420a0c14286491f0a3db47bb8b9309d217640bf83351b6a27ba6fdc28b20763c9c6a88ea29bf30a2c6fb91c3208a3c9c01f806904aa0f545244df78a9237d47a582f328a20a0a6fac0ef0a9251441424df39fb63c5ca289408987f4f0c302877b0a724eba3f2c05700820e5c2a283bf11aa01a239ec5830fca462439e87831086081c0fc82d507012d5648f8d82935b297c5aa89ad187d2d565bb82e316a937c63908616871f0e3c1b64b6da9b253e25b4ca2b09be03425a6cfe1045a4202590cf91045a3f024e8cacf13a22c845b48b6d11ae2d326f7c033271a32525d0c575053a2e840fc4ddf8e4a377a6f5ceb1053a3bd20b0c33302c1379e158834c9bcb08ac7f44de3a42604f236dc6db04b926ae19088a689eb13d44d54ddf8d06185c6eec6550cae06d21c6c3f1082e4b540a883910719340e681873a93ab27547534dd98832375e17589b69bab39941168e76988b311492d46858e3e05cc3424b8d80023144a978d0e830f0a2c0c34a7d84b22ba412c94fb05ae29f45c68b88905319644144dd1a8ea) (q (ReplayFast.packedGroup 6 0x4de43ca82eb01ba008c8f78da711aa18cc04094510dee016c34483d304660b4445b415b90c221e44cc8a9682830504aab822904660f5474b4141aac60f54359408798da1062018c06700620db40438133038a049406a80dd01b209840ad839b04b253ec0658255049e2ba453e81e1087a0ef450585fb0f8a1d6c0a083bf89821a1a1dec3bf077a29fc564443d9bb2106457f82eb116e22c4a798a3486db4d740ad408781aa037406c826102b60e6c018825900ce1b8402e806304aa093c53e836d08de13ec0438a0b08da25f457f85510aae152430088a11bb1021e98a83bf094e153c53f8ac9010d0db6033825900620e6c0ad806300ba196425f9315077e153c638808684c35144018415b8062019c0ad83bb2a6a47aa0adc06704b2541ca7d805d00c609541278ae9149e29f41a981e106da1f143e0875b0f62056c0a08127197e2e220adc79704b2541ca7d808f26622374a3584d5166637242f48b89041608243289465174e20f412f815b04c10e6e0188067072e15149ed839b09ca2db48f5843c873700c4a2880670d0e130401886590d061c9c388839b072e15149ed84bf26ba15242a3825901ba0354370897308de515407f828913160bd42748a848737019c1cb803104b253ec092813504aa2ba453e81e107362db434186870e221304937443d84aa29f20b0c33f02c10e6e32c8e5d200d00c61cd806704aa29f412c94fb15d20b8ca8382dd0f0a24e42e5843d0f3200c409484cb0b1a496c3e2875b2676040c32d82cb04be09bc6228bac89970e6c033825514fa0964a7d8ae905c6541c32d82dd0f0a24e421e879917da0b2c12f826f188a2e9a21ec06704b210f412a8ae8887b0964033843d073653ec018812906c6078416e82e314fa1e14a8385cb12722fb41278aff0f0e1d6413787c50f821d6c3da933b01fe260ca8f443d80ce0964a7d825515d207840338259006253ec26580a503ca0e6c094836305ba0b8c53e87852a0e21bc49c858d0dbe1d643e287c10f861d6c3da8867267603fc985825913060c9c38b843d1762308c1279524887b260c05281e5087a170c5d486bd00ba018c28589888dbf1b7c21e8b068dbf096458b439b84b2019ca7d803104aa2ba439b81e1099649743ad87c510d6096403394fb00620954574873703c2132c92e875b0f8a1d5c4058129180a1b7c1cd473780ce096412a8ae929f6078401885cb24ba1d6c3e285fb90d62fa2018c03117c9172ea7d8a75099600c22c6c79d1811155602083e100d114366b38b0889f33cf41dcc3d51e8d065e0aa85fb0866352434341558bf610cc1dc88d502a205544eb819683a708b47f641978a8a0e5c20c41558bf610cc21b81d311aa1e2c0df858d0a9e15140aa85df1a2209720aac54502a20e5c2fd843303a6054446a83b90b1a176c107861513ae17ec219843703a6054446a83b9076a1e2c0e381bf039a030412b85450a9e15542c68d07082e055426484f90a1a14743a3819703260bdc19c83650e6e2daa0cbd2e9032d143629191b9069623244d28d0315a1117697482b482ab17ec21983b502a21382022c15507e210543a4841b008a136222cc14d162614346168c010882308a1cfc8e91b39094e1588835270d00260048f5b13220e7c129402b99da467c5d0400996960e7c00480cb08ba3e2c04684591eda3e242b58ccb28923c5c06a80dd03da16d401583cf07b23d947bf8ca7049e089c459445d88b23db40198f890ad608dc9ca939888b3100c7c5845908023e1222ccf890c1608dc2b5804127864f3c30287790efa1dec7b285390a7a16a43ff918d22ea015c1ee859d1e2e172c1ec81ed01123dfc01680df072e15149c5877109363ddc22e850d08b1264612c899100123d6a4c8c603183a2b047c44253983a3e2497087d90e8a094c06580d91cf22e8478b89911f1600ac68d8f6c9323182c11b8b0084a730744c8825316cd264660e89910056094c7b64991983a4b843e7918908163db44c884471ec930761ea8f8894a315ac305918f0c0900ae73c8033073e3e241f28f0914a23cec5208f65183a00247ad84171546517450386030456221c78b86cf0b6a2b242ef802b0781307679d8f89073e032c1278255194e53cca288f17149220d49414a418ad62902528c05700ba29447b24b679eda3e2c2d38f091f12182c55186051eb62d2e73c80d90011094e7c480091eb60f54503945d04a63e2c3058ac195463c22129c40b1cf208ac1198f171e962d6c179825294a33e240048f5b07aa4b843e891750f9e1e948c4945d26b63e2c4c88f6d081639e41158f1705d608ec93149918cde3c22004c39f1f1215ac3508f6506ee16041e789911cf210442028f8b1eda169c9ad84210012210a4c8cf891eca01049e7956b1f150e7e1e2839f1eb60f841ee8f7f1eca264442191890f4a3cec78487e70346302c24d890b1eed26467c4839f1eb60f747b28581078a0f847bf856b0b3e19dc79d439f9e7600ec1e28f09132239e41cf8f7f14a23db4a2e8a070456221c1468f1727da11221cfcf890b063cec01d839e93233e24784858313223e2c79d803b08163db4528839f1efd29467848f891e760f142b583df1eca2906028873d0cdd26461e28f8925c21f448ba8f3b1e124dac4c88f7f07be3d924c8cf3b007615dc1c587cf0f4a51745038c0b038608b41458887051a) (ReplayFast.packedGroup 6 0x112e52f844b156121e60168461102d096ea06825a90df30dc52f47db8956072a1cfc7db073e5534004486b951e270240dc2371ba9202e8d68c92900f3df411b8e7090072a6c35147f987c24fda1b4c1010292024c1b4476f8ede1fce004829308911dbe14a876e8fdb3c341158e688fb70e7c6ce800908f63dba0cbc197271621da000c00111c91e760008b508f3300046cc4081800202023c4c00116a91b8600086e0896f000425b4771800235923b3c0011b051d960008d168e9700046d74749800223ca3a3c0011b091ce60008c108e6f0004650417d800205f2386c00114051c260008d288df7000467d46df8002339207bc00101ed060600081808b5f00042d746c78002241a0bfc00102fd17be00085ee8d7b00043fc46b980022312359c001123d166600085988d030004444462180021b1a26bc00109ad096e000825a8c3b000445040d38002034a2c5c0010b15083e000820e8bd7000431042a580020a922cfc0010bd515660008558874b00041d24531800214c2297c0010a5d14b6000852c8a530004294456f8002236a276c00109d913ae00084ea88df00042374469800211a21f6c00107d909ae000826a892700044a141d78002075a0eac00103a9072e00081ca802300040bc8c1f03060042173c523081232c2055c2e7266602ac607435d89260d722a0ca210b2e287a29bc29d001113f60008c9f00462d0a27cc9e917be2e945ed88d71661032600093a5019217aa118c6fd04611236245848d0011124617293d286b74c941758248864b3d1c1dc8f3d06b63d2430583250802103c7a087a31cd50c961ad8f4907723cf47a284911cd610147a085a700121abc19288af0d423cfa248c35b1e92182c2b88033046e07dc3be918d126200221dcc3b91dfe0d6c7a48f47070f182c551435f845a38521aec49100110c961ad8f4901b23d1c73585650c1600241928c3e86b70d741e2835f06b50d864438a0686bf0d741e2835f1cd600cc7a383dd08063cfc7a08f2914823bfa1aed55d06b90d7e208835d89f20d6e7a3856b1e7a00ec1c587d90f063ca46b18c5c864b19cc794431f863e2b345a98325150d0b6616c8233046e437216ccefb046a3b2204fc001013d09969a788f710fa03fc3da8a230561033e0ed81750eca1d9c3ad874b019e04ea108c61b0906038c6b841cf8b3e1ae2073c0e716fe297a073c4fd14c1000637d87090d06000407341c991fe1dfc42b829b0ce612543578536838319cc00440e7a9b229c2026c77f10ae200a000c00107c21bec38486830099025e02b92e8806b15dc01a81f703861df48c686b3289100061af800104ca072463c400186be35d40008e51046e039a000c35f0a820d6c6608d7504221a046a682b900020a3463487790f4a302c6f080570f021f5c3a18035276a073c0e0836105b234b4038822b0fe6025c1e280cb25d10d6e1af82110002073c1ae81c106c20d6c1c382d91aea34b414d80710456489c2548e3f02c61ce21c3c00106be394411b94411cad0d7e1af861d06be00041c3856f1af10e1e1af82110002073c0e0836105b2343c115950486bf00041af828b070d11562b492c286bf0d7c1ad82c0842311549bc8211000235d45de803b27321e043eb86df0c3b09940e48c5081cf4d740734211a6ba08441af835b0d79084622a85c106be0d6c108861d26ba15fa35ec2af1451187604686bc88ab115430e808d046e1af230ec2650392315411a8c7e88ab150422a858300020dd4386821104ca00ec9cc81c90ef21df46428c55189e31fc8c686b10c3a4d5467c8c628e1b000401a845527321e043eb86df8ad224b22b7c3d5038511560008d911ca2206c2b7803b046a07dc3be918d08aa395a36ecd9502351af61198b871b2d1ace22187da8d030d741af82ab25c518fe31f953c8cbb260421a416782ce435a32cc12915f10e7e1cf88e9092a11f4899416b8ff623bc45c84932281059e0b581671de90fee5ad82eb07f623f231fc235177d09062f482408b3f1b746c943d18b020f442cf421d9bda4d82012c025043918ce0e38ca88c0307243f645fb8ad253fa2e5c35d12d110f6010843c877b157c1de4317810a244202fc1c900bd0c0619b831682af055c180458d8b6a48ea042c259010913ee02180a909d3060c0e4868089ab0d7469f4277851633ba0f7c1ef04ed132e31f834e887b004c43f422783de36920f6c1ed044d0f4e0e489a0877b154432e41878392283a0adc8bf13fd02ee3c4810c813f0204111409d9726187a042c0851b86027403186cf00ce4acc04f80892ad902760428dc300c602ec209840d080e00c44168437013a061c0ad8ad08177018c03380d9049e0bacab64085810a16d412a8067017601749598089077a1a1ca6c82d101a10ef603394511b4e00c2042c24f01090db6ac29560810b0db456485b504460214175937900ce1b84a0f824900610db603384e50b6a088c042802326f21c7c49c95a3299e1b8216cc5b526f22832130c1e517b1056e130825500ba00c405e806701960374031815b004632bc95d82d900022e345c38299140d0b660eb80f7042a37141568a49173d056e12a806301ba098402e88610062019c4a989370dee1bfc38691ef1b065144a06886112a61c3416c836d173e201c0ad436d85b247bc040805b29b22f4a130c25500ba00c405e80670282)))) (q (q (ReplayFast.packedGroup 6 0x21348c487830cde32548e84249936a01f41bf421981a201048b8802b21320f141ee907b043221a4124909b136a182c2029085084710842228fa30fbe19ba124c0d100560864434814d040610447578bd30456024c7f28d5d12ca370c19e8345264e4274983863d0bf108661ee835b1fca08641bf822b08223aba10cc3dd06b63f9483d83c50432426c2019085147a3e8a10cd3c72131080e84c820320e208642b58403210a104475787a7040641c402080d122e20864015820320e21044757822b1fca100c84283dd20f6092421089ec8433080c8388219080a421484c909b0c1603447d18d3927420f14417907a8433426484d860b0aca00ac75789b51396181429294490b4a01ac42f8fe484074264101820ba1360e1c7d14203807646d4015909925c21f3c3ec918b0f061d14757840b210a282c7f28cd909ce286c301860f040608ec12e93990452082c209906113be425c19a833708f9080e8da92e10f9e462c6768423213216b466c80770fa245d43d2917f10ba086411486951f460e042c18a070f66080a50dd1b521322a8c7d14a0b8e8a3abc502d5850056247c068840b236a4b843e7918b14161f448ba90991f462a8c1c086030cd2370c8df833d00511d168da92e10fb21e0c3a290990ad20e14068808d17423f947d18aa3192a281c3018bd30fab370c3678c3305e60db2015d099019603647578a050ad602147f2822b00e200ac83891b50fa900ae50280851fca036475780cb08064214015841f0735281606c8eaf0066032c84c909b0aca182c4da8c2f210a093ca248a04941f1104a794a0da2ea46348c785c89417421420f843719da4c3c7f24a0585d63f921c1ca7707062b6a501c8c108fd27fe0bd81850395206e40d8dd504563c52292c525278511ee23d913d092a3dd24f4c037046a0a849ce49ab83ca262247cc22d11f126669e1928d14a1230614e88c0932b221c15a89ab16ed264648a8d5b1245250e3848529162124ae6018b0892533c441168f828fdf053426993268fdb169c4a1479f9726173c37446df851a319a2a1c92b125114e62b882371bdd0f2e3cf888e86c30f2c2e6400f86c239a42a18f2b08223cdc79c85650c160d8473485431e560024202840f1e5e3cd42d386af0b8a21448ba8f371e72159430585431e563bf4007857286c3150c79583611e723cdc2b2860b2786181477e877b0a72003c9b945439e6e0d8479c83871df9003e79b85831e72182c1e783d91e5a3ccc10e8f310012003c7348033046e1cc42a187ef1e69003e20784051e6a003c797438787aa0e1a1b0cf3706c23c343f68f2b07aa517411582291cd23ca406c86290dbe3bf21b0c7ed1e56264479b83d506c1264677e87ed1e56264450380850dbe1dbc9fb93e293230f5479b47ed80821fb41e2956a8fdb1fb4aae83dd07c23ccc796840d0822100c79a8e691e5e08ac2108f0d06b62fdc488c48700111fb6aae8f370ad61fb464a84111cd11fb61ee8f2d0ef246242018f2f0cde3bf236fcf370076160c1e292e128ba11543e791890f4a1b7c79983df1e5a19bc9fa8f2f0476102c17587ec8dbf19c4004412d8cd22db2069c2f30edd02c61798cf100fa26542ab8911050e506c36f8017025a034c0584883823a0022375c641001119964c889991409198e193830f05c62eda295c0210a56096400c86a30dc62ab2295c0210a5624e435186550cc64c2433283451a4a4a6c97c82751b8d1996010930712720b02331c0670a571e3c010c6eb0a42008405380a1014a14ac54d80a70142257a295c01912da257a010c6eb0a561c143328663110625b4010801900ce0f04442c3f70061220e2958521153514ae375852b0a42220c16781bd120d220e3758521059e257c01f8f1c8a5714841a295730a5604c44a780a122c60b3a42cc61302851bae98382d08dc717442eb8c9c8cf7170c5fa41cf8e2a1b8c43881cf0cf622143758a1a8dc71c5442c88830dc5272623594510341096e2ee85d504b5270645c8727122d268612682ea9333040c0858a2c9323040c0838a869317406c1158ef493071a1c530497d8ce200dc15387f519c61dfc29d885727051ce602980550e7125ce5668b650b862d8a4b4d3f711ca4ba402984fa928715c43fa86af178524c612c801912a51cfe3bf853d238d144612c8019069208c4942447d938614444fe447b88f611f40044629a7ee00f44eb9411104e0fb229bc29b0a6d17ae4b585ea8a6b18a42b0443f887e2d82039c0731bde335429a873e925b280451c891f80fa4bc2488c243043d11ce260847292134d1c430895682e705cc0ea45f184b200642f8488987ee22222fcc067264232b211ec23b047a17e2483c0151bd11c1e12294d2811f023c383476d811e1db23d9c08f0f6523f604794b091ef023c9ab483f811e20fa3b9c08f0ee5223e047888e9117023c445483d811e20f2479c345056923be4e48aff08862c5a474c69d2929239602a92e88e1b1a7438648b98052139236cc18f0db11fee851829520510d76850860b213d05ae45c87fb02d60d747bc48dd8982236e34394d89193517c1a748c58b8e242245fcc53271522de44d8ddd041d062611a818889d3015402984e88bf745d42fd48b3831e061a458c29b244d22be0b986a2857b1abc24382bc88f30c946cf84789143261c39a4889a64a097243fc0571b1d) (ReplayFast.packedGroup 6 0x131c6618bfc8393100c208856b0066072482d905d173e3e74210866f06b6462452e8bf71086134c1e841c9880619dc0e483810b2a210c145828d2312508c818866f206507267d585251f6901ce06890b7219e3b0485e803314823eb2002c687014a058ca4e8ec1217a09c40198072800707d41bc80050005017e3858850800b06a4005805f080a0e6c14f804107ba019c1e28005030608b47f88ff30c1610840e4418390c2488403e81790306036c01684c30486075a1cdc379053e07d400583dd078a419c85d8ec70ad619dc1e88405108643048c4866f1f650de614f800b07ba0f141bc9067217600cc29290dc86f308dc002429fa1b20a7ca8e8004853f002c83280410352019c207840500c22df486a8861014214ac0bc80db0036307c2819039051a23b20fac00b07ba0f841e290cf21a2333c85b9529080a09c40e4d35b088a211a0d4c00b07c200aa0b3c3e10d0d053e63985de8213103c39d400580160f741f0804100c20012027cd5d020631d2002c02b0212001483290d91f6242e481c8571051a0ae40fa4005800a0f140278fab1f3a3e642c08677051a2502027c005078a2184027828b26c6098c3db8996809f160c37789410ef619dc8ba906726b6416a002c0d11f5a42dc86790d1206a013c9ad9359051a0ae429e8843000a388a084c3c501b6164434388a7014252747d690cf17163b0204fc3f319ad013e85b90cf24ea4342015c687114e2d22005c0412ad645c42a2854700560c940058109009e4e2c06c80dd04aa093c3219451056a280404f8a29283e1a1a084c10900160104ab580d90c860d6c1cd4109801600ac1928041009f037406c805d042a0ad4508400b80560c94020956b110e042433486a1001642ec86c8581006e0f3c671400b8212002c2008687081e00ac443814f009e3b141bd90be829f3a941bd905c809f103c020866900560c948b8856311fe1dec8ba860b26b630fc0278eba801700ac1928887056a042444d804122e255ac44f85630cd2053c0b390d50016418a0b3c6af092a2dba005c02b064a00dc020956b22e2158c0848669029e0ad444391ad039201343bc90c71f5e27240059036829f437483490db11fe1dec8ba859b1f69042601582b5110e0c94020956b16ee229c0848405081e1fe4978889d02ce43740a7822d1ffa06a421f4167808255ac0158325110e0ad40848405081e36ec5bb881117c6059c14f8443121d0a7e1bc829f20ba1fb48314379a17e1fb486a414fa1ba436c861860b006e34aa084c0412ad600ac15a888716ee053c0844167a1b20a7c833414f85b2280433984fe82130ad44438325159a2b3c0b3881115a63b2486e81090a7229ec8618401033d04260848513029d059e0a18df111dd053e86e816721b610042c9859726f6430c29e83788057010401580a5aa8a0472015c02b014a25a2015c04122e2151c2a2956b10c2053c02e81e5049e255c4848401096a073407583a5005a194c12a822111ba1f8401891ef0f16507ca06802b0e7615fa25ac14f10c2255c0f2856f0735053e020956b00d212d40a78ec6896b2394020806900a605f427091710d0e229c46e8b6d219a434c25a8ec089c301046ca862287df0804270414f808255ac02b90dd2176436401983cf0a4a419a027cec9043a3afc027804d809a1fd2027c4c1064a02dc0a740039d8a3a9433b84c11d921a1c2d5828b1d8a3a945498eb90ace2104027848708ea3b0c75f840d080218647638ebd09ce169c1ec860b0a66210c426918b0f060fbc00181f8809f0a2c7628ea515263ae415784c10d0e21042eb8e7f0b061b9c02788430c36462475f846b17c2126c1ee87e71d75175e1ec8ec480171e843d282b9194a002c6d845d1864a0a6c811459d89fe08d4669456582722242292c29d0ce6518223ec237168108fe3b9879b047d0f0648e8b76849306f40e691630f3907a61e0847d0bba175436186cf10c21b24124894512da103410784dd035a04c43b388d903d2093411e94a311bd07a63678861049225b42ed81e904ba212c90a447da8a2092620985db03d21b3c12483c1049a270446e88ef27ee340a1e0c6cf0bb617742ea81e910c21b244558028849317742ea820f0d9e218464e82d083d3019c12486870baa177410786cf03d221841e0865f05a10f0620680670d9e07a410786c90d8617bc46f8a2911b204c42c594510781108e3328a54841f083c36788610d9217542ee88ab084600a403384238d92175436788610bba22ac1bfc4e529b20342124c6c9122d083e12485d10bae1b3c43086c3041e356c37184de849303442e885d70d9e2184361820f1ab61b8c515420b81a22c741ec90748407284408e800e835f522c00440d1a13206bc838820b21323e8c12481af20e246d410180d11a3a4b845518a070fb211043c1837f1d5e2f4c8d787d51fc90dfe0d79071236a4b843e7918b081628148428ced1fc9092630181af143641c20d7c2190c0603440d78405210a34e49d083c5084641ea0d7d09901a23abc0d7909b072e0f749e7907a835f01040689171043200cc84c856b04920f7483d858106ee0f143018c5304a2167406f87951f46210c0d78fe484930864301802b21324fdc35083c520f616042b5859d108646241bf82491f4619bc201908486ff3e8c01586a120f64fdc1e282190c0642642b585731086)) (q (ReplayFast.packedGroup 6 0x1b52026c123264a0d6c010801907c647bc20583f1080e01840328c53009a03fc00d80db01da097497381dd113650340f88309087206fc3a48083029619a41f184c1078a1a0c31a864d03be131c5b58abf045e0df450385950a49077e4768c2d1406297c59a8c190cb2305465a81df0bd204ec3ab88f7175907761f192e701fe13041e285c100520c2c04181dd11da508413282e1184a305a132c47f027e3064a398c1683bb131c1e08abe809b008409185b300ca018420383f10816177c2b1932506b600642e083d3087206fc4c4825d0e920dc402683e3078a02ac26f83a103ba2a9c47a864913ce0ac413e93a706f907761858a5f0ede07745b58ab1182e0ccc0ec8c190d4a0b3413289dc809b19a448980ab0e1219245848d5300991dbe6f58ab1161204040498f1129e63e023a4c3730e4e00a21e9c12323de314c0328061080e102c992835b00321d2421783d3086b0dbc12e43d39312256ca2b8de68247008421a843301821d24a0683e300ca314c1e98773086650341f186ff106e00643b781228ee7020c7e1476f98be32c2091c3e3086650343828435039a048c3b7827c824710cca0683e30e0a10d40e681230edf279ca8684de8c57355c2ca8f02859b297c462862b05b6024c548412388661c1421a81cd06b60f1416682b116ee247409143d3861610cc37f8705086a07340df81c7264a0d6c26c841707a6137c25f83a113ce0c24158827d13a22ddc48e88f484fb1dbc14e87f2804300642bc8403086e10d42198cd701821c1437b8749296e0e4c00c8837005a4d1413e86831456137c068825d00420d043b8c53707811d26a0680288e8b093459a4733a1ee1ccc871470b8b021b9e2b585d68dc7496ca2592568dbf03ec15646dd90e220fa2f5c0190bd51b6e2698b348d9f160c8b984548d93008c6cd46c3859609cc49243c3878635a22c8c591045a08dc74a46bd90ce222a332c3f50831013677a8e731dc637ac02646619466202406845cd87aa173232ec725116e351a32bc131129d0c3618592f50619020e03380828a4b3efc2928fb686573b5c1958ed28ca7230461946338bea24c21afc57106bd08c637982308c470cf44d341bb837618ca21ec01f08790ef62a483bc8b1b2a6c452456998721d22281c56927f5011628e804489eb13d40ea44d79a62140a130c8c11a4d096e2ee877082f70a2c5464123940e3f7c8358f9f147a41b2041c03f09e622cc0418ddb0dba0f7c0bd82ab023603b45fc801909be319437e87050cc2096c0f5879d0b1a0c241a586cf02461af436d861e84b70f145fc8c3905560a2c126834106de1e543a4843307e2101c0558abf04c20df412d90172206414436f8ef086fb112477a901b0dbe441212dc6730b2a14947e2417b878a30e4155828b113650341be817b049a0d041b7874908660fc420380ab157e281c8828fbd207e0bbc881417b823603b40f5879d0b1a0c2412d834a81070aac459801909e600fc08a879903264ba4016817b09b61e1c26b8083082d05ee3cc92e9003200fc08a802d030a064c0bd833f055622cc18584f3082e020c0e581250982137c8e184b30c370b4423f861994be249c5e0425b8032096a307c26f0591034e06988868bf30d3c1a582f7056114be1b883432afa13bc29782870c261524a5b45ef8f3230e22ebcd0111fd07fe46081fe8b57252c6b9459f80fa53922cdc8190b27337406844e9801e0a8483343b985360a641dc4183807a247c62384e903050f261e48ed885bf2d646518a3105be29ba2c8cef304564062010c021068204722a6cd0b01a114e632b858e8a332e6c00c865c84c300ec2a641738e3e05ca0f8c53903e2098434383df00ce0064a068439037e4c942c886e30a3209722c8c2610d0e0f7c03383e1005e0efc00c8567281a10cc0f8811505160f141f884070156281c2a6c0331da107c6130868707be019c1f0802f077e00642b3940d087206fc21980ef01e203b40119325023a226c29c8795061215346ef802f07e2101c6bd830b0b22131c0f8892a8b2323b44e8803318d5153600c86e3261114e61df82610d0e019c1f083df005e00642b3940d01de03c42bd843300ce00641f988ab101a14e2257c417083207a429142618d0e0efc0178591017a098408e81e50b3d09862c880bd077e00bc2a6805709ba12bc13080dd0dc205ec3ce4261aa8a05f41304591805e00640348d9500ae159ea068d8e8a9b50341fb43bf99061534200940d077e23543508432877f159c64183bf09fe503468f83e1001515362b38c83077e13fc1f0802f281a226cabd85910836347c2a683f1001515369b0854d07c202ac0058593003e21fa2c9c953135636522c8c037006639ca2b7c885087203142aa456799060efc27984fe8a730df42b044ff806e53f2273c321069e0012270c3dd2715131e46087fa89870ccc64044b584b218a2222c65b12bd004e00e8013104e0364a0883ec873702f4098806328a2257c1fa8da686f32844441429f89ca0342138c71b0e322bd2124cb1f161507d6ab1822904663a5a0e4caad27f906a6219865d01de18ba039c887056a362a005c031237d00160d480030806002c206841107ba0f841e28041000a01cc2018411078a07247628ea51d763af473f856b0cde460c1a841c98822092420183c5039242e4ab190bf08420d6c52e80b317ee) (q (ReplayFast.packedGroup 6 0x192c909426d84aa0dca074c0e904d9060e06c81828f670ca426f42ff8556508a17dc2ff05f60aba3c8c06700510bc6178839e8e8b28a40ef40fd81fa2542397c7f925e11bae50086770b391a364198bcc8baf4c3c6a244cf85360a347924479856a0ac4199938687e703440078477091e42521f4c1070dd50426691839f08f22b441198dad082204221e0c36506e50eb625b8a2a871f537c081810715150e0e539936f0e750da62ab83f315c10c8e3ee83c082034c9c6568d5d18ea04042eb43119a7a416216ec383001d0ace1ad8896852f21b4a96429580661fc210dcde3027a03c40b541fb8e5e07ea0d3c33b134d020e1b9808313e23054220932117ed055e5588c1506e6020c5d6831102ae086c5b58bc1052e1f243b4814713e2078c0b7810114bd055e1b98bc1182a020c5d689f115620a5c3e087b50f921da40a3831103c6055c60c934304be069c10d816f01fe0aca10dcd531611069e04183730696055e1b98bc1182a020c5d689f11562051c38e80191612354c4bf84410a162fdc0ab957b0b8205cc3c885ff1669055e60a868d034e1ee459a820919fd020e1b982950106055c60c869d0676227c0f48c9682af2ac44f88c1516120b0c2208c0f0f662fda041c29506e62f040418c1902ae0c9c5844083867214ac38f869d0105055e1b989f11782078c60a9243052a133c0a689f100322c243e087970f8a1ec419c81e302ae08241ad91f907520eb459a8c0d0436307c159825f04de2e4443792da82af0ce494d957502ae306434686ff0f7a19ec2859572852b0dcc12e814d052a133c06385ff0496086c62c8c52852b133c14a8c0d2af2053214aca5f172230541b98bc10e3a2dac16e838f0f8a1ec496d825f182a2f0438e89f1057610dc1f88c0f16120da455892f91832170c347829506450da616e836886e71d143ef8ab10fc227c460a87b718321c9c58482c3181e0aec22183f117ba1f545d6833306e60fa40de83a68fab2c2419881470d221f523dbc7e100321eda3f0c7df16d604745588a5f0202003c169894b17211f7e4f88c1516121c9c126878d09de2cd41858bad11ae0aec607889b24ed1f564f892cd16111ede1a088af0c691ece927825c8f4f0cdc90a44d987520fc426c479d8d3219223cccf03199a355a3c3cbf90f291dcea8c8a7a8edf2dec778476d81562c3a3b3ceeb199a3a12064c90701911d5e3a889d68e930ea4091473d80ae1d9a39ccdab1fee4dfc761467f8c0e484232cc1d9134518d638f8bf28baf0b840074545873e2daa292c50f16e51456394918689f713dca6644ed808220ea1bcc24906f106b639381ac83a7074c854447f81b2247a23dc40508651096a2884dc824f049c3b643f78a26024ca4243d59782297c1718c16878f36549fb801900d225544c080570a290e963c684e4857f1ce497441a3878a23640d19325028217d4276889b09c9068e1bb8251034607b41e282bf05d64fdc3ca8418857f0f140f681a30fee0f1c15f4395878a1fda0a0c14103da09721bbc3c500150afe5c183d51649050612b81a303da0f1471888ef06b605041b888d9078a245a0d1c1ed078a25a415f81a3078a07b41bb825d06fb4c940054377878a07b40d1896927ee00f405483771b160cfc03941a38cba068a15fccab057d0dde0f683c5054218a433f4351947e4ba215fcf4d079e3d5a0f6c3c504b2002c1fb940d03470f1427288d8823f1cec6788a72822708dc5ff40cd9b2a4ba43cc82be811f047c646406d8b0616047e4404980da0b348a781a30092023c0208efb0066033488e8377079e16048548fd500a2290439e912f021a044c00c92e927ee002429b802d0bae2f4406f8441141e1de44e790210b7a20d43f4411384b2093c17590210456283c58b40cd859a3bec0d18049011e0d449b085450a8e507c06692e901965124810824f022503360d1808f06a20b349b0854527b6107ca0f85470092010400480cd229a1004897843721522f443bc918b19da4084034811383da1b82066c351011e087489e800901c63bec23d8169019a044a16cc1cb08de3102047d10b011e0f548a7408f8092068c04792e92216281c066c5372151023e8a7910b07aa281c14580dd01aa42a41d2853680db01240d1845a80ab0f3c520404980aa002401b8fd500ae44740248351034642a429b8589229e0b341e7873d19c634d43f3405580da442c00e85ef00ae447416c8425229d00760298055003a023a036c05300aa0074036808f81b213ea036c3511872058c2f7801f262e0a2c166914f1faa03fc02b911d0982068c77d82d9192a12a463b877900de01b43d28c0b079e03340478a5686a3451c8a783d906a23bec019914f034642a43308fd51716165416c822b051614dc460902101de0bcc1438b5b0a920e521a8c37d08fe03647ea82cd229e451c8548351108610148c4912f0cde1a8488e447fa29e0f648a3437da29e451c88583d7007655041c587d122ea3f549b590a88347453c85481a322160f141be83d38a6e281a1bec1a3221600ecaa083c5278242a40d1910b007e317414594231181068e8548067078a0f8435091470cc244748a782cd07a2210c8c487a51faa1f9c0d18c0b0936242c89e42cd8ae2550a132c4db0d0d08be515820f935a03420f8c8611ad9077e51580d083bb095451440db86721f82041c6d3041e) (ReplayFast.packedGroup 6 0x174c2ec82590032158427582af00ca29e412883df02120d2c26a85b1167e0c22084c0c500c2185430985d30bb2096400c856109d633dc08082af056214a4456828b04ae09441e285db183e532c4c980a103264a0c09e82d1157e03445f8892b1bca066460b41018ba6176412c8019115a185430985db018a095c032810109d606d448a81090222197c683895f124a07140de81cd07be053c5d18994829f02843a341118bb2176c2e980c50c26185412b8259003222b408084eb036a245408481a1145250244bb875f16d504261a482f70b16309a080c0c500ca01842e985d904b2006445686150c26176c12b8cf7145204241f1814f0ac204041a4899109bd04062948451022235ac080414f8c26042458a80c507c6174c2ec8259003222b426f41098ba6176412c8019115a095c67b8a29018a185430985db04a20f1430183df01a204242a8857d122a162c4998d050e26239c1b98dbf149605ec8ad8d27015a1c5c92f8cbd0a063792084c3df00ca01842e985d904b2006430a86130bb6031412b82510ac214a4697810108a2135459f851082030d240888977062103f63728b28818b059c1f08101082210342ed84030ba6096400c80c5249a001407e8257291e49648b183c30d3e30ea07ec403249a0ad4443819f01fa06748aa81088203100c12c804e818b0e4c20885db0806174c2ec82590c26185412b83e107ba00644a184b714560344168865f125e1d9467b404f87c200a42bc80410ba60064343841107ba184c30a825704a2013c16880d114562bc429a404f925e258c4a24029aaba00862bc802927420082014c0290dee1c1420684110806031443483dd07c21a0c9938c750fde034429582e305c2013c56b8cad17f209341a08d028053040406285d5003215e464e802907c20e4c2ea85790d8a1b2c12d8945145603442958dcd03520d041684101818a100c0e3878b10d2053411885d5081a104400c857907ba0f840a7804f11e60bc2027cd5d264e053463a804f02021fbc0078f691ce23d7c64882e3012610841a089e2838f08c4062840d0806071c91f89e707ba0f84219839f0299089e6f281998ce2312a062c0f1018a23ba078cac90af2177ca5b8403003203c41b484e1086503c643480c5880615e40d2840d01e249642088dc30bbe52dc00c82270f160ff40628199183e011ca1181a8844f17040a68b1308b2262c5ce88c70c820c2c9938cad2b060ce45268ad7250249fc26340f1881a15e40d294b7080603c405592d5074503c62bc840318de370c206841101e20b7ca5b898b008255ac113814d0e9221cc3438a2b161d089e208840d0af252dc201956b060a21cc113839e860b231c0b3932685bf006402380ef1b4605345898d5d1b9a144c5ce40f1882210342bc8dc318de0694201801903ba0c1402383ad05be0f6c07886870a0202ac4c58b0f0ea619d423a8c1685bf077420682df060a06a420883ad055e151432e83290b1e14344c58257099602aa286c40d0a1a452c33b84f32281163e339858f15de2c222c7c257099602ac3b743299632305c55c85790ba60064206804709e62c3c5fc91ab065228aa2a2c40d05be00840a68b1310d23574289898b118e4c9c2798686875b103416f83050822100c1d683dd09e60f1434380d1116a35f428689011896121c6a943ad8af2077416f83050032370c32e83dd0b6a15e40238bf923560ca426f81de835307742d0830505be006402380c90af20eb41ed8403035232b42e9865d09af098c3d943ad860a077434385a105be1034064840309ae32b43a4893301a2047429583ac89af100c0ee86870b42103406485db075b2ddc08e82ed1ad203444768abc860b267c0ee42df83ba019c4cf41dd81fa0ac406485790baa07745bb893d1939077620181dd01fa08c4182866901920ac42ed8255106215e43c28b9b11aa0eb42cb84f305be03421d6c93511be18bc3de84a701a1077607e8403060a08c42ed8411056203242bc83ad1d6607743c243ad81fa100c18280850462176c15880c90af21e1456881dd1bc90c1607e82310bb60eb2118c2310806019c15880c9195a0f7409142318bb603f607e861509ae0f8403082b1019203f43438b7707ba010430186bf0af2184c12b84e712d608c42a789150b1e197c44a82d101a108c61f086030d7e15e411880050692144449186f9081a18942a2423186160444118830489af03f420182590562032421f86a110ed03f620182b1019215e42ad8c6f01fa135c673878489af03f41d6c2b1075903f6206857918de06942ad8403056203240338393195a1d244a480fc898f1a445d743ad9b16032613e84f3133e0f74206828b0b4203244cf84032076135c03380190d0e131c0238579035211642ea83ad0ca512762e882990939032606482590d41032681d827d081a0a2c2d08259080610442ed8047003215e40d48701030a094406447018516266a0eec8d50e0a22f4a0682cb03b915d638088e0859b15d41664755910a00c416888d507ea20ac4a74483890611dc7ae848f222111de23b84750011120e7af91170906443a310c6210302148a246cc87091a1d523eed45108d64b9c90947d5823a003c225c38f08951ef626484e301a11ee610482388f6f0ac441a898d11a1192e2448910899b51842ca8fc686e7133453642718e3a09c457b40f181e2))))) (q (q (q (ReplayFast.packedGroup 6 0x68a009d065053a436a001c0130006072403a82571a6d01d60b3801303920344515811f00060bb4a4e802b04b22ab403a80650d42284c04a827c8027095c0098167000600ac55683df07c20f14301817f083e17d4690932508720d6c060806512be28a46ec8a39169a04140c7800f0072036c44087cf19723e9a0bfc0030cba34dc32e84df02ce004c1f0807580560964128819f1bb251e4097817f031628e2009c02b1776095c0b3802b155a261c11f807504d6148436b801309bd01d600182591a8229344a384c100e908fe001894702ce00ac1f083c50bea37c41248db2823f00ac013400380061974618811f293a077a08fc4c1013a30c412c8a4d0006197426f94510afe01d65798b1916122c6c03a87c510e2047a04ec02b0139047e31c85bf15b9000e618811f0cba000c0dad45105a1065e64181b4823f059c08f80d107c2065c08a819f82ce00ac1288c53014237620cbc1670006514408f80d107c20f7c0158aad032d004e1f08259003200aca66841d00fe00f4009887907fd065e61882b505620c2c19c9387097e1d7c0928618823f000ca28865d18620b44128816700c21304001802b004e096408f8b8102ce0194030800304b2006401580a1155a314c60f893b159605fc36f411f84a200ac4db8a0105d6047c09dc1930835047e128802b136e000ca28819e820b00ac66d40db99ea1ab2001c02b0cba137c5158aad01a2059c61882590032000c95680db07ba041401e80a1183e25545e280e6820b00ac571841919121cea06dc5f500560f8c1ad847b15c5000e015865d09be28ac55680d102ce30c416880db02620b2c1398699032e1c440018bc9178204141288382820b0aac5e2839f0cc2103c11b8dac8007197426f8a2b1862096406882d101b600ac55682cb0d320b3c09282170a5629340b383c50516000c60b8a6b0cc60dac3e2825118a61d6c1c180a102760aac5718cd11b5a041455482370999000e015865d09be28ac5568c3104b2034416882cb01b614ac5268167078a0a2c30182e306260dac3e087b5023e0104001895f05fe028427f8661046e1d9a08fc69904be28ac26f8167078a0a2c01586032992153c08f8661055653d43cc822d14865224531419780562ab41e284a50c2e065c1f1423181a226dc6df420b9d4208dc82941d583aa0882040c0811b9616620f9c16b01cd0756135834a837700ac4db416783aa53640ea82570376059c0efca1701a106ee12c81bb12d2075401589bd04b206ec4b488e503aa094412b93f70056087c27280d10e76033430782d08377075412c825727ee00ac30181df0c5207cc0dd8aa105a2514410584e3099255046418a1715c6217c2a7938b079207e411b877b222a450c2fd90fe8417096412b81d503760b449fb802b00822ab44af41bb83aa0a7c0f9825903be18a40ea825127ee00ac4199331136e087c17581bb09860fb4a1b841883e709640ef862903aa094412b93f7005607cc1059331136e034c10f420b84b20754015825703be18a414f81f3851628a44a3945109c6132414d880683bf221c0ef825927ee36540ea82b504ae00ac69b87bd15a2514451c82850aae217a0efc1d504ae0ab424e8d3704b209449fb802b15a224b42dd8a3883ab07540e4c02b0391075626e87252b45071e0158986836b00ac0da8a9482b70c2ca47832102b6276c4518ade836b00ac30180e50eea0d842a141a98056461a0cfc7b70569067601582590c8a36020ccc01911c649643a841978dee17c43418391154105ee1ac823e813b0d146a7409180460272010c067004100ae048802b02ce05ec0b388da805700ac0d185d9072d05ee34380d104ae2a820b3c65d09c905562c085831f6d04465a281f30dde00cc769402b80560f7c30a891682130f7c0ea84ad0e79029629581de80570244052825900561a1c084938b00ae500c2a88197080e132410d845d05462daa084c6870056184c20187af02aa500a015c0a504ae0964609945100ae00ac2a4817b08ba1a32015c05704b24ba401541019a0615fa015c5db014a095c609839728a20ad40158b051452082a025c1350096468a052c0910149031610b89a925cd0296aae8615103a095c02b8259003217642e98789014a02442ed8259003203141a585f903d60bf49fb8468818b197405286ff0de6024406281010212064c27282a506ca0f52084c65d0dfe1bcc27282a5027a0f52080c5db0122031425a865d0dfa1a9c28e8349082e0fc416883bb0d85031632e837e814b024412c8d948123174c2ed825900320f14062861504a2095c08081090aa215f4088858b07660ebc467806507be02944b18091029e085c168414f805a053c08d85f8829f0ce44c986a88123096430180d10e26239c1b98dbf149602b438b8a53011a02445868de4814b044408483df00ca18542c588cf075e040412b82510ba6176412c8019014a101c2098a2b055e03445e7892f173215fa052c11102120f7c03286150b16233c1d783b30202095c30985d30bb6096400c82b5014a1cdc51582af183e1c3c06882d104de230a088c109018a184c48a8539184d042608080c504ae094430a86130ba6176c2ec82590032158445684eb0a520ac4157830b19ee01840328a7902120f8c26081110326137c29881250c3504461a585b10f0e0c22084c5db00c2095c08086150c26) (ReplayFast.packedGroup 6 0x1d2227dc01909f514a6018943689db00c4276439580620e520abc03102ad033601880cc8a23006436441238062048a16cc01905b10d460188350886b00c421a404d80620132286c0311375140e01885ea8a0300c44144173803205ca04fc019013d13fe018859e80e700c403944fd806251e227cc0310fdd13de018879e89d700c44b444e3806218a2270c031170110fe018843e89ab00c447244d3806221aa267c0311aa5133600c88ae899700c445c44c7803231f2261c03109f112fe01888ee896f00c427e42e780320b9a25ac019183d004600c8010895b0064570445980621162252c0310aa9124e01892e888bb00c422e40458032011223dc0310d4111d600c8c9c871b00641c6425b8032096a234c0190d09117e00c858c88a300c44634447806229320ecc03103b110ce0188568884700c456b42478062091a1fec01911c50fbe00c8cb087db006440b43d58062362a1e4c0311b29043e018810e878700646c743bb803224121d9c01913010ebe0188c74875b00c44f743a38032356a1cdc03111750e2e0188b92871300c43a8438380622c4a1bfc03119590dce00c894486d300c46ae43618032316a1abc01915950ca600c86b28643006453c431f803225b2189c01910090c4600c856c860b006445543038032187203dc03100f5052e018814a85fb00c4434401b8032006a178c01909ed056600c815885bf00644b542a980322582152c03126410a8e0189410853f00c49fb429780624b2a138c031264d09be00c846884bb006434b42598062173a12ac019127d093e00c893a849300c412e41eb806207aa11fc03113a501a60188068805b006401642338062271a115c0311389086601889b8842b00c44ef41fd803215820fdc031139907d601889ec83db00c44fd41e5806227aa0f0c03113e5077601889f8833f00c44ec4195806227c20c5c031137d05fe01889c282ef00c44f24163806227f20a6c03113e900660188018824f08b40fd8388824b05dc21b4121815622d208fd0890c16422a089d4510d8e11ac2ab85490abe33da082c4cf11950376018803f0ad1036ea2883ee81b3170c04a404b822607f201cc1670cba000c06a825901b2103c015857b1be217c467585f30e4206a45be83c508121aac30180db2992012c12b82d1001e03442a68dc1182e041451980392aa6291a06dc4df04b233ac5be83c5081e1024015860304ae07ac0ca83df0a5a514425582d1001e22a43af9553161200dc14b40d98056353a06ac02b1141032e272845e817b02840f5852c815300ac556409582ce2fa2042c23504663b5203acbf9043d019e1ab812680c75624272405d86e2245a02dc60b0b9900c606c807504aa019c01880bd01ba093c0428885170a235441083f505d60e6c44d86870d460174031893700b6218431086c10839018e0eb80f704fa0ac4942864315a1017603a8067010a221441086a31136093c01888d505d60fd405e8b8501ba036412a805d00c60964065882d1592156c9c589370926075c2e5834b015626bc39c4085a81a01d203bd0410c16410a03ac06706fe095403a8067154207b401882d110560e6a03ac07704aa01d469b807504aa00c402e804100ce1d54382839a80ef0954168807581b2095403a80670f7a01dc12a9451010a4cc456e8af3143a048458c40859d663794042881480ef019c1ec829e80eb01dc06c807480ef019c550825901aa037406c824f00ee075c4b38aeb126e02545d98218812b13cc5008c21015101de06a80dd03ae093c07f806704b22fbc03b80d10e9e13cc4698a19140202a4610893680ef019c12c824f098201dc52c8a1914b6289448085e9046e08ac11986930cc219c40428fec80ef019ca6d407580ba019c5508075001e096403b8163012a2c044868aeb160609c44ab83970ac6019c50c81e106d61f143d885ed15fa1b84a28812515b249c48ef84d30526374a04ac09503ca093c00280671542096406a89b70b3204941cb8547044220d419e80d312e62d945b18a2d16a62ddc38a8a3324e1025602081dd081a2fec366407780ce2a8403a800500ee093c04a40a99bae106a04ac00f008255ac1cb8423136e0ac42a3947c80ef019c5508773001d01d602e80dd061621840208067042a55a454b831f12b21a7441a8306806b03643ab401381b6001485880771d8a00d403a80130386436203ac00500e9004e03b8013023d01de00290b1006a00f40c5817f21b2102c85f80770152104c2e7806b21aa3fe404a85ad078a0aa420f842121720f7c8678485029901de0bf90d9081642fc0cf8ff90b5a01dc00290b120ca00f401d8577006a218420980a121aa02541e2838b05521f3c210918b2172306c02b83df219200b4867801b01be0c941dc830282ff05fc561819f8306036e06d90da831705fc01e80350056436456180030b9d05fe01e8005006a047c1e293dd0345047e002945d2161036e8328325000a42c424b82c4812f00ac0144035800a42c406580d91d8a00d4042952f1ff100d606c90b10b3a00d4192944121b50256205802b237e42fc00290b1083e10dc9878ff90b5a01dc15484472abd004e00981f4806b43642ce8ec5012a3fe401a8005216102560c18ec521b24f0c2b8859d00664e5485f82eb000a42c420e81c3078a093c15f40138056021401490b10026281c03ac3c5012e)) (q (ReplayFast.packedGroup 6 0x6e41d783e92432098c62980ef20763f0c5014119805606e401580db0f220c2c07b8073098217041c183af04e2041c1709473027d03de015837e81b700ac1bf802b0016036c2ee827d00e604642ea80f700e600ac005830500ca4d8c26b411980560f7c00540f780561b2c08c40db8056002c07b80db02331c7c3c840db81ee07a406d40f783d217742ea86cb0056025c039830504e20ebc17080f7021323d40dc40f78616130407f80f3027e03dc3ad8423149e1f141b340f78f4e093425b40f386de06140f540db910e10a438686d481931c64308407380561a1c031879101e6036c039827d019203dc03980f300c609f46a8865301920f8c06483c50d0e00ac0848cf304e104260ff88c104c2089ca2e40f78b6a088c2eb8193174503ce04b80f307c6018a079c063078a00ac3438b77140e01cc1ee891b06fe0ea444a40db80c61a1c039802b01b60dfc32984f9075d036e03986872af210dc1fa824d18a64b9c3a2408f899e2c22039c073011e0a142a485570aa200ac06d953f0605036e039808f050a0a040d0802b18de07a43238a290492018c3c882f3067a047467f80a4817307a432340a580560fcc0dc408f87921a1c0778073034200ac0478249145203441f98a2b032a50c4abc82ba811f01cc015879101de06841b780f7049a13f42168a2b0ee20342039c02b00c601cc12680b901b651440478017004609e407d80ef088a257c37a879106de28ac25b80d1009a0f741b280a51309023e031802b00e602e4a2880f30af21ddc3c880650a5e04640479213130a02945b440f3805601cc05c828701b6370c21d811d0172018c039802b01b60a1c07982010f22506c6e1843b034a514451589c901a215541cf853716d503ce0158dc3159207141638a9d06e216ba06dc5dd0baa31240de80f312f502e6039802b18de18b423481e9260e468c515811d01a20e7c52f80a5982e0b845b5407380c600aca2882490d0e1e4403980a518de0d5c06280b90af20e4ca5b86e8817302e40c98a2b191a083a05cc21b045d01ce1a3834f04f61a742ee85d5063e1b2c28b81fc80c700ac031807301b631bc08483c9053e138c092834f069a09343ca86870282506c14282f728a2132490983790aaa02e43b6412580e60f24084802b01b605041ab852f024a09220a0c02b00e6042406684c2821300ac06d8c6f00e6018c04b800b028205841b287dd021105862f7849282830504031824501a200ac06d8ac90d0e0a2c63783c902c24e2ca288d7305a10586031807309c600ac25f800b012e0d6c69e81ac8283018c12280d100561a1c0058073007e0f2414f8493078e0ecc0a0805705a210d4a91816104dd0916015849900c61a1ca6d41ad95aa3b3a0a0d32500ae124a084c02b08f2094c67f824881b701cc36286cb0baa177401583c901b610d412487a70682033408483730ab21452084c0db021201cc01582490682033421a81e90f4e138c031830b012e105c0b583f10856050418a40db80e60f2414f80db029700ac092ccff0015036e36286cb0baa177491d899d0f2a0914335824d04b60dcc19e81eb0d0101ce01580db049204249928057092601ca084c02b0015036e06d85d500c60a7c1268223260e4f2c2ee802b035a53645cc84be81b7036c015807281b700ac637806309aa00fc27584a7012e0a7c249805300ae05f420b86870b66177c2af87050dee1bfc6748c43059e338497a8d251799018e031802b1592139406d814b122d036e06d84070ab5036e272806309e600ac092940d1136117427180cd159201741a782491e3a0df406d938b02120b04184445d805601cc2b08492824b13941e4806300561584249845d159231bc2d5824906fa4f6c0928cfe8ac31394a06802b00a6015c2afc4390015156e1be843727b50df6015837c8aab101ca1f451580560ac4261c27d07a9129e61c8492894b2404664894c887b2cbc67e914b0cea44fa1d5c27105c60eba1abc7a9049a50aa190c177033e0b5c0c5431589862bea184c68709b61c9ca06800f010654e42538889001508c61ef9324805b0ec41ab8899005907060e0800e820344fc247914a81473bbc88b8049279e4512013c1010056009c28a85f51be2028c690823107c6000c1d5830901a20c541f5866506410fae001802b15c620e439d43218afe251c10b88be862b382c9e54309805634840808027145508c6080802b004e145455685f51be23484020800307ba139c1e1838b06b6008c1188657150615fa080c02b1a42040418484df0752102443b4309861204041ed840110ed0c26001802b0bea37c48eb4101805617d421e806507be129400183c307161072051c30903521ca437a802b1a4217d421e8315014628ac01f863304a2000c01180ef01a2313468a8100862b06a437a802b1a4217d421e84df07d60ea48f7801a861306a439487210de600ac2fa843d007e0c840018251069e0d2c68a82ab06120bac1ad83dd0831049e5138a67062a291205ec037024d006600c8566806300c405e40978062025a040c031010100a6018802881e300c4078449980621262048c0310121013e018804e833300c40cc44d78032135a0a7c019029d1536018872e8a8b00644974539806250d21e0c03107810f1e01883c681af00c406b42bf80620afa0d6c019035914d60188658810700c404145318062) (q (ReplayFast.packedGroup 6 0xac0008339015e007c132806280030094015800104920cfc67086f30dea560c0f3802918de007c026840b0826029c05081991092093c23684cb09750136014802b18de009400082492b060cfc67086f503ce007c265804d1092458c40f9452809b0094015800104920cfc0148c6f2b0614740158791004a007c69280cb055d00061268029004a007c0009451005631bc6924001803e00aca28804d005231bc012818d0326013c12180010561013e02684070826007c02781cd025e022c02c404f809a064c2038437003e51440c080c3017e018c132840d004a0c4c168802b0ebe06e2026c04d003e0994abc8029004a00ac2e0879106160cfc223945104e2108c1c183af05a211441f384f901f90136014814b0056370c2bc836c805300a400f869d004a514436289a4805300ac014871f0d9602ba014c02b009a09242ea85dd003e0ca42ff81e90daa002c0268025068a53a419d830b005609242ff85dd047a175400f945103d20a2c1e2847500520aac1de809704e206e4211836905fa293c1b587c90f821da43da808f0a1a05342878abe805300ac014802b03d204242ee85d508ea007c0da804d804a0d0490a81bf0056133439185dd03d2007c0f88791036e002a012c01f004a0134015824901b6013c03985dd076a09742ff817304b6132a026c01f009a0092027c01f004a00ac06d93250492013639195a3003e03dc01285d50bba0e8c0f480db00e600ac26d83a92af2092429884d901721e4498383a10d720dbc091874b098e357c3ed402581b600ac03180218752013200fc01f0042049200fc021005631bc0128021003e00ac23380630156137cac1826d0a46013c0c380c6809f0ad43248403009d031e03180210156137c015801f004a560c2918bf909e60f7c026861e8157018c00f8467004200ac0788687004a008400f80ab0a4604f404840ab80560cfc3c840918d0e02ac21e8c16804b00ac1248063004200ac637801f004a119ca0683c50cd20a2c34384f300ca08c4048824b018e0ad418b81b9077e18aa063c01f00560094343823100425034048824b1126082403084f31136060c2578417022a12d4285817d0e9a13d43888501088e00ac010801f05fa0e0c21185530eb1024601286870462019427984c10042007c0e688fb0402031c15485230121031e22380210056007c2e082b506160e0c21183af08b249fc13f8b94804b018c063802b00422b24637872b004a314c10b8140804b031c0158021159231bc09f80248283199c2d7813f8af2137ca6440c7805600845648c6f0e56031c2ff93250f160fd41528cff05f622fc10b86fa8043177401085d5027d048e015842f0862048a010c141004201cc1a0833b00560a920a0c02b099a02be3c880628043008401585d50bba11d43c8800a8043036c015830b06820d1426694e902822c5c211802b004200ac55b8c0503ba024c057925e8283036c1a0802b08460c2c06d84cd02820cec00f83530e3a490c3e487c10ed21ed40a285e7088208540f6814d03c21a5443a414581b60d1419d830b155e2eac0fa8c01028e024c8e2816f04be05120a0c02b05f9023e01580290616036c5448093028e05bc07f82b104be1e748e283ac80431c6c614401f803e018c010808f024a05041fc82af1b1a0ad20a0c02b18de518c44d8790811f1a6c0158c970f210086031801f0042023c1ef801f00c6008404780630056013406d801f18de019403087e525b20fb4629815f02ad03065448214811f023c1f1807300562b240a086ff0d4e32641528b85071a0cfc06093ca828300ac5648c9900ca01841f883fc811f00ac63784030af20694a31402180c600ac34d85d50bba1b2c23a808f06820924927814102ba162c01094c882bb0f8c201804100c20564481415798a60194030821706260fb20a0c5d50bba04fe23a84de811f137c039401f803e050409f924f01b5007e00f851d0a36055c5ae808e82af007c28e851b16322d7428e801f14f600ac58b851b0b82055c0ae8b1b15ca287438a8c6082af29ec0ec802b162e490c3e48b1b198a055c50e876911d505761368aec8047002478d82ef1e01007e28d802b18de008c00f921908d60ac4092405998a6018a011c15d00e6016428d802b18de484c011415d8a3600ac6379213080e137c26e889b0a12057462940598a3a4c32011c01f080e14fc28d802b18de147420682b1056a0a24185834b06e2023c02c83c10045016621384de80472f1460b401f8a3600ac5648407003e005c1f7853f024a008c37e894f134a0c2c145889b0dfe19ac209840d1456137c04781ad04e201641e28a06827f146c0158c6f0a3a101c09f853f02bf09d490c82b08283146c0158c6f0a3a101c09f8d610a7d023e01586a50a3a104c2858141011e29a452f818b14ca291450486390c9e110447e8a5d0bd2493c513408f828248b433484df01a200ac352853505c6023c54c8215175a18e457280931ddd023e01585c106aa4d3c348887d011e2acc54f8ab70c9e093441e85e91501023e2e0926718c2023a0a0d22d0cd2137c068802b157630ac0b18a6d176a30640ec82e3028e040c5e58171049a1d8458d8b3d0f2e4b7209fc6a702be484c2aa8504824b018c03980db00560f7c0264119888605da07bc4e500e5036e015800b01b600ac63780f7012e01cc08c84db0706) (ReplayFast.packedGroup 6 0x400a021c5712112010c11b822d1dbe4034128936f1b420b941798f6b136641245e887790f42099c15c8fca808742242b8860300863dac14d803717a24dec47c87790a7a169480687a104a251f411084912091010e02391270c06064c0e3825700423b7c30285a50b5240345fc885e804300e4021807b0041011e015850b082a026c7b582570a1600ac02381c7083600e41518020813742242b88603053600dc5e8937b11f21e042d2900d0e8625c476f8169013601ae035885e81db180c70a91e30b921d8c2d280ed081225c480640ed92e2405a06dc02b220e55043018e1523c6400c6a190ec81af51147ab40cb80562a52063c3c502cd02d685281c31d6502ce2c9805e815f0284005811518a501f603e8d8926dd02660f5843280df061c05084b480bf006c037801d00be015c22d800113a9017e00e90750346017a037c01b003a059c00d801d0b0e01bc0d180570926116c0078ea7162e110c10c8099020608ca037c01b20ea007402fc0950c16000483b401d800241d483b860b078a161c4cc8ea7007a007466d82350306096482c800f1b6a4fb401b90251f3e0a4c666401d8c160f1400e800f288a1df4506877a803b0f144cc8ea70c16060c7ef835f10a245d42b98f9e80370074057801b00be101405a805f0802034402084a5087a4f0c4cc877f214e215c2438015057a0a3c007902b05fe001202fc05f094a346411b80ca80bf0104207805f038e000c01c82590332059c1e283dd0241017e063866901a2010400083dd072228aca17860b023e41fc21080b30a3212b4231842c8037007402f80d10082000400d811f21120f646848999108e3aac8c6806f000609641af8fe280df000408f80d10d0e50c200dc01d080a01bc0688401016a025403080d71a1226644238eb1231a0d7c74580890b7a006c42f8c1480371224238800f00363ab206bc001102a3acc30285a50b52035c7f440b581a20f6405a406f81a200043058815080201bc05ac3cd08f641fa037c0d100020d743058fa71d664f0c3bc91890f021d0c3d286070ae211ec83f87e727ea043424f80b508822e843a0809900de05940bd40d78112217c58b405f81a2000402f823701ae205430583d91a12210c73e91890cde3aa41ee809481af017c11a8005045a0344343857101ae182c1ec8533109a1e0c459800f006e25f40fc8fed051602c413e40d781ae429a02fc0d100be032c75990a70d0e035e2078e03213d032e2b8829480bf182c1ec805f23c902be06580d707c2036c20284011d66427c00a800f092602bc61c40158d5e0a9c00a40db81ae182c1f08095079e1014200847b1d5241f411b87ba81af429c30580d7079e11ec84140d787c20252065c3e102ce031e276800a803b000400e908b0196031a067c2a7001d032e00084051d6a00cc9b0854907c24294212827708f642041e7812d28c1031e23d80011f52420400090a501a20f642b586870cc20f4442191890fce126c515401d803a11ec0008fa9214a03441ec90810cde462442186610701007600083e500920074000800f054e0f84852856b0fea1de43bf91890ffe215c0639081043a084484940c7800242941e7866f1f5100761f08041057e124c00e956c802b125400a40c183520e5204fc78f013e136c260865d01822c2438f8001017e0d0432e83b7162e0d1453d833b061624e4401850b0aba1c7450e89b12885030605f809f06760d141a080010182020c401850b03ba02fc185817702fe062c10a9245020652aa060c083017e027c1a0844706760d1426d800106161c7c401850b01822a645598a9f156e490c3e483b70f7e21ec55a40c18126000404f88030a1602fc1a084c10616092406080ff0462033c1d740c1817e1c7c341865512720d1419d8a1505620e2c9c383e10901027e26080bf013e0d0c12b826d15a208fc0608a8b0616024c22580cf145d0306000871f0a161b4434d85251515027e49c809f05821f5204fc4db09821c7c04f80011272030440140c3854a0dfa060c50b0a3e2f5c5b540bf800218d205cc41d07160e2427d40b784ae09b2057c4c1016d02ae000839c814f02e42dc40a58056069a00bc0170a21007e2a3801e813f0004474409780021b62048c02b0e69023e00084d081170004ad24073800227da031c05701ad01660158622809f00041a18723239d013600091d6805300ac6034025863a06ca010cda112b9007e2ab809e802b15c4429873f24a50006014801f0056018c0108063002a00a400f802b09b61e4400080250b8209c40dc838306d20ebc35294c118c2108c19980c0805b2aac04981e4802b018c00f802d039a00040158015081610442098187249605ac0dc4015803e00b40978c53005200ac637801f005a04d4099812f038a0004012801517f201342a385790d0e1e442598d73029e10b42aa81f3014901360e681c50056370c4ba85de805b00040168ddb003e12ec37e800100c600b45fc8187009a0ea401483dd18a603b4490402d80c6007c0268029005631bc0008025005a468c25d86fd07ba0bd41b285550a0a0242016c01f004a00b4a288478805b013403183dd003e12c41d883a9005200ac6378001049207ac03282d9048e02fc47d84f7005a118430f404d805200ac031801f0002009466184b923d612f438287911bb611e4464824906961d346294001804a)))) (q (q (ReplayFast.packedGroup 6 0x15ec04b408b811603b4061800101560e4404885910096027404c84870c7a2b8c03883db08bd03b6290807316b5030e67f8058812f01fc20580592796314c0398b5b01da08f404b808b153617f4061828304f903b62ab846507fd03a602b845a80bb01741f08405001602e621b805880bb0f8402e854d07c20e92023c0b9014a0b5c0cf88f1008d0306060807081b303645f640e781ce02e2057c44303d9000e00180ae8187000c06140e780060eaa06ec0030931036e0018c148107000c04140d780062c5a06ac00309f1032e0018540818f000c25f40c18006114205cc003084502a600183d4814b000c1d7409d80060dfa04dc00306d1026600181b88123000c17e407b80060a9203ac00306ed002e001800a80e3000c138405980060922023c003172d010e0018a688073000c5ba403380062f1a018c003167100be0018c28805709541644029806e19dc66f40278516027c343402185f2072a001c257004200a40e380a900064ff4013801b09ce0b440ad82cb12f20012013c2510052059c0108003006207ac05493fd004e00ac06e8033293a28ac0178dd880674ff41f581de8063059c00181eb00c201940138029038e00ac12893cb071601ec270807f0a5a105417384b3006500860b380270052071c01582510042000c032806107c24f2c1c581eb00f6138405c803105ce12ac019c1130d0100860b38027078a0944010860300060f841ef81eb006600e42c0886300be180c010858110c600ac373899901ba3d6201cc021005600e44cc90e480730084015860310c6160c0e18fc68067059c1ef83e1004200ac0198e831dba0e1c76540338056059c1f09541078a008430193c90832059c00181eb07be0f84013825105d621343c1800304a2008406e8c83032e4e62014c0a900560944010860300721c843d5826b035200a404a83cf006620743ba94d310be01640528143087e2e8ca128da880671c8406040298f5650340e38091006600a439081a9007200ac28d80431126006c20c40438a4200e40dd8202806700a405487ab007200ac128809d10b2029406a830b03aa142c4db8b1914f62bcc58486f1143900a605487ab0e4209ac01c802b0a560b4469b94dd0e0e03541db8043006600a41398bf90561010e1c9839108021512019c02b0f5615ec2f8402f923206d2010c0210066032c017802b0086059c1f0914303925272019c02100660f94015841902ce000c015802f00423bdc852802700c20f84128914303920e6c12b949d09a611cc0f5811280870084015803307ca1062010c2570006010c010802f00563e1c01b80390086000c1a7865d051642948a78c8b10161e043eb91a9220e103c8a4849501cd00860e380208087000c01c802b005e4294019801304ae010c80e8229291e0b94902917f0ef20b342d14043800611fa017c003005e00e430180330b4e010c9bd822d008e004c01e847f05463fa405481c704ae19f455282d0805f180c01985a700864dec02380130f4615c40658eb304ae00bc73a8bd10efa46342e286ab000620e2017c6030066011c009802b07ca04ec01985a70c061e8c023801300864dec065802b1d66094404d807504ae01c41058ef906960b9401787790f4209a415c8e86805f010c12882572a6600bc0b38027013101d6295833b00e9026e30180330b4e010c9bd802b008e004c06587a31d66095c038820b04a2258c2b883e501361aac29585c5068e213c42a82e50f421e0c0748c691dca1684659409b869e064ca4188ed1de101c668682f3055614ac1a440438c0600cc02380130f46010c14e8ef9053a0a6c004828b031e00e44cd406b9df236840588f2280870a2c02380130f463acc021822d1fd202c46d08b5e808715c48f1804310a9011e2d38571046a478c9bd88550532010e3c18b4500bd00ce30180330026010c11a804721120a6431386b12259011e02380430066004c3018d4300d60a647598d131fd101ae6a180330026010c11a860326f6189c2d486b50136100480b4047808e00cc0098043046a095c301803900d6350c202807f0136071c14b85a9061a4dea035c0330026010c11a85712112168c3be918d01d9011e0198013008608d42b88603008e42247b582990b4600dc9bd87810efa23e42d28743231a403407680131dbe01ac37640438066004c01590a522560a646a1901d0452010c7c3934d0f021d0c0388d6f1ded01c69a6877d231a00ac202840901b6489c8a440438056010c77b807f00060a5a021c02b1a86407411490a5053201c4254816d229210048838043140d00ce01580332256350c06384050152032c12b802b214a19f450b40c7805600cc8529107018e3e1c1628497229d031e019802b220e44ac6a180c70196517420e8043878a0afa019c6030086350c0238033018e032c04d835f0b5221543028783168a3b4a063c4090339026e0238d43200651741e28003094d00ce6a186030802101405480cb013616a480b8e9700661cc480f409b84ae180c302937b1d660a2c33e8946808f350c301804708021014065809b0b5218149bd8eb3053639d204dc0cb202e3c4c74b8169000629ea023cd430ae2180c02384090196320c0fb877d231a385480180c728b9011e0158603008e08b409b8fe91e26400c14d8dce808f15c4023835f10aa1e0c5a280d6808f3fa480b8f131162) (ReplayFast.packedGroup 6 0x1c00ac687003d0026015800700020f1429b80090cc2007401483dd007601448a28041094a0dec00a9123080244fa020c007005600041668661078a0f740288041228a1a1c2078405087a448c4f486af000a02f480984ff0bee0d6c073808f18310146339860b0e16445a020c051228a0dec2f1840f1dd500ee015800700120f1400086610052007429b86770082192c01d810106f6103c66440418056002433b83c5000e000401483dd0cea446c00e8037059a14dc2b2880b01be038c0708779227611243d2862d1fa64fd4605823b056e0a1423c8058805314dc01486750cee12342e39108805314dc0148673140e4402014c53700a900260158537000e00041e280090052010402ac48d0b8e43f2020d4f50a6e338c2ca880b0a761dfc78288cd1f9d00a60038687182e00240158537000e1a1c5bb83dd0082001c000802900e20d6c5718b1880530ac415a8405081e0a8c1cf8d7f13ce47ac61e8506801300ac29b80070d0e2ddc15882b5000200a400483dd00aa192c032862d0d321f7419988350afe206c207892880cb11dc241839f198e3dd49e7840f1cdd01560038687182d00260148009005614dc003868716ee0ac400082cd078a015403285c71ead01965bb8001078a34cc7ac8f010b0616544a08c8322e608b411d807d1e1d015600380010af600ac29b868716ee0ac47dc8bc500ca514434c847904a607bc02c4029805614dc00383c5006e0154014848d0b2a3c12014c0070002123c024864b006e0b3429b83c507ba00a4080840f08023be4174912c80ab00ac09c8007130500a6014897d00d901468a291230802178a01dc6750cee192c8968401229500ae01d800f0002014401582a7009100ae015805f078a171a028c3c50002014402a80b500bd0156028805f078a00ac62b87d90f0600ec007818900aa171c009828b01622d7a02ac051078a00ec003805f2aaa166a028c02b0c16036a023c27d0516034c9f7403b8056036c01d805f00020f1440c85c7046a0a2c30591571aa2205201dc3c50056001c00080d100be315c3e891751f5228dc852402b80be0e1400380d100020f14059848b090a42a43fe90a300be4e7c0e18eb6803f2ddc3818a6a803b003c00481c10cea3dea003c3e1000e00740008418803b001c1ef83e1078a0074000801f28ba281c3218a0105160d6c0448575023a0ee200fc05f07c2001c1ef841d003e32cc0428eb921564f3c859401faa820f1406b80c30ef246240788096803b001c1ef83e1078a007400f805f000210747e1819305160aac6ed832f065626647df87332081007e00e800707c20f14503828b1f86000420e401d800e0f1400e801f28ba281c011c001136e0a6c40d401f803a001c1f08c83078a0f7c02f80012a82039406b81f70ef2462400f8077051a025c22082b10455007e12f83e12a82001c64181f70ef2462406b806507be13041e2857b0122107c8f7801f046254c41b080590c16183456e8311143a114c58c401d878a0f8400383df06b602249f680ab00be00042ba809b0122029404c8cb30206008a003c00700fe0f141f083df003a0184178806527960b7c02a80510116102401582b3008e211429c803b00be01ac1918649016d01ae03f84451a8100ee045840908160f145038537140e00eca2e896f001e0b74a8a8b4d10ca11540e88c7b056e110408740478566102c04583c5018a0164992804700be003ca2e87cd03a500ae00e8007081601fc1e283e107be0184178806527960b7c02a8051104e022c07d846f01ee017c0158059048601aa015c07f00ca018417880fb005611bc07a82df0812093442283710a72140c19183f1085e136c384406b80b201ac992809081ef0f14055c27d140d01ae02c9325047615ac1e2805f16420554073866909b645cc67180f905160d22028c07f27961024205819b113a079c03580fb07f61274156805080d701fc9e582b300b24c942db824a80ab001c03f93cb00ca018420583df07c20f14037818f28460fec81d8051940e18fc5684007800e061c0c88050800f0074028841307be0f14003805f12de003c01d88650f9a182c024400788260f7c1f083c507a60554035860b0dce3d3c7808f4d000e0152035d0ef1eb243947e0803700a9014600094cc803b00041ef83e1078a550400e94cd0c0201449708a070f9e03f48c4806b05362e3a035cf6b0cde3d8a028c05f21da438c2108fbf1eae04343f18bd0803b0f84aa0806100ca0f7c1e2807f08120bc49e582df011601ac028801d28ba441c87191031f7e03dc00988b31eae0a6c5e887790156211456840f78532168c35a877915a602ac037884480a3037c03f80f7140e01446c3818300260a6451c4051940e03f4028907f05363d8a07ecfa705363c1a035c0df011a035c03580f780fe441c11682352006004c175835b112e209c121846e80d7035c9708a070fa60a2c8c680f700a2446483f835f046a0a6c14e828d00d6402207bc28b1fa23e9c1af823505360a741468f9300d701ac0094051a5c21f3c3d28a0700760dd463d805127ea302c20f872d047608341758fe905a60292078c41f012102ae1e280aa818707dc0888c950b46320c1458fc31d7102ae8c487a500a21624086820708820adc1904097aa62182c871810d1f7d00761e2945d0039022e98380ed01860004290808b080a)) (q (ReplayFast.packedGroup 6 0xccc01d8a5e803b009c021818b0e4e00b450e80070d121ddc3268a6d147600d45228333003a0052016ca1d0e4e33845048727000e1a24326804303160004013809314da170c19880351d8e0154522402780020104596802d004e16e459e402780962cd40208b2d005a00c40008ac50b86009c198832d150200543c6821316762c9c31c8a2705b642a2013c04b166a0104596802d03f600c400085c300aa3b1c0498a81004e1e348688d771675012e59a8041165a00b40fd803106160cd419b833315022cf400a8ac50126144c085864102ea1dac996402d805a289a010c04b152a19cc010402d805a2cf4562803103f601742218b3280bb017459d806306820054170802a80c72cac9838a810632001c02e8b3b00621b6c0008cce80bb19a402e8ac4805b2b14016866900bb0084028c0070d0d00b60fd8ac50062170c59d8051150200b459a40518d562cec5958ac5063600c42e18001004e014419f90d120ce1c4c16d9451164d014659d801500a20b8459b80d080a31614573403d8cd20084063400d818e003402c403397720464019403994da0c640c5804311ae00e453340358bd20d6438a869107964b72016c3310a961dac1fb4027800e009a006c0270042000401a800d19a203443398001009208dc252400d806a0034000802d00be0f5c40a402d806a008433b8675005900d62718027004200d401e806900ae4c94005403580021bac39d402d800232da006c24d001a2ee41938bed061e36dc5d3852100e500365dc81e5006a00843348aa1012a1d743e18793001a2fb40058cff005a1ee2006c0210cd22a8401380d1012a0034304802103ca19a4550875d0f9611041a987190cda223c3478bd5249e2f9a006c035012a00843348aa103ca1d743e3885b0476000406481cf0bca18c431b80510ef21e9408b800d040a3f42028c0210c6e18ec0f280950cd22a843ae87c30f2600d4028820900c901463f58238806b036401a802d80a200b4039807b00150146290802c806b002c5dc8cff086e493c04a80d901da008438c8be71b6e2aac0a48c8f0a1e2f72013d39300430144035803500da0f2414f8063004200a417982250a9e155c14494510cb604c49c585290345008602e8059048601ac013805109aa27fc0798021069501b6036806300520174028806b0f1e50aa036c0cd00a1018e02e8059006a33fc03a405d80da01aa028c03500a2018c02e80e90345018e343806a80a3000401a80510e760f642ce40518002190c01a829f19d2014401f806307920f0c03a406b806a00be057802e806b2fac01a806b00b20004038807709aa13ac154820113fe30d4500407780a200d45f5806b0f1e01c419c828b01b2000427183bf00ee51848d685950f023f1c3eb847b25c23f0203bc29f0516000454a82250a8e0e5c503910680e301643c780d9000200545828071020a01dca15806480ef419c14d832480e3000426a84eb040203345248a0080d71e3400095830f1e036400a80cd00cd00d65f5809500021a1c01a8071094e00a41df807700a2009ca12806b0c162a5203bc03500020364035828b056a20e454a85950a8501c65f5806d8e4e1aea035c01506a2019e29b80cf2151019667f800a80530ac413e801480231c9ca0680288007000c00a8d51002203bc81d40119936000e0c381e7067e33840bc81150dee000c03c826e800702840088439000500d6003803480ab01541998065066a0e2c345406580aa0024271405580aa054c27786f3060e060c0284055830e014644382b5002901161f883a923de115c2308c528073146c00080a525ae0eda012d3a50925005601c80a9000e01140128b770eee02a400a8a2e808b01943e480450f7e0144545802516ee020c5ab809d01520f941f88b730dc6143c5bc84f1013e0152022c02516ee020c028838f145e01943e2875b16ae0274054804516e22b1c094933a80cb01445458b57004a2ddc92d924516f20c2c05f4051813a014405c4055889a113c2168b7080a308fc04e83f116e62d5c0f180a915a2022c5bc88ed0d1e19ea022c3a7039a492a01dc669291613148a34025847e1c6433480010152027401d83f102a220dc5b5802507260e440ac80450776240c2d0805116f10096000809d16d60fc420c8415011a142c28e851b15162de40ed948b004a2d3c29f829100a3112c0d7403b813a02a401d9579164617a41ac8b730e3219a45b5805116ae28bc1768055260e2de43478065131e2d1c32886dd29510196054803b013a0ea41d040558cd200ec1768a2f013a02a4abc8b23015a0ea45b98a8b03b6052422583a1131e019c5a34051813a02a401d957900830d8c02c403b96e602740548441088619a45b8803b06c624cc5b5844f00822b4402c9325086e0e641f284a1111a204c54587cb01161eb45bc4041889e193c4118825101e1e6c251812b094206c41cc932501760904591403b96ae2dc45b980010e3219a45b5844f0076522c5bc8723260e16e45458b4f0a1e149c2f086070c121c2489c403b96d619a44998b5716e2193c5b9871900764c1c5bc81ab0d6e170c568403b96d619a44998b710c9e2dcc38c8a8b0a1e00ec5bc804110f6149c41186090cf101065ab80a7169d00ee287864f0e321aac0d585230d6e392433f40299296156200fc9a50da500560158007131e005200ec02b05aa) (q (ReplayFast.packedGroup 4 0xc126800b0002018400c84b5067e1994043809080330044126800d000600fc08d8217003210cc1b795448033000402685b906821c8c00f4011801600ac0038059002211ec992868701cd00460058061001a01bc006800b005600040308011096a199402880e680230034005828b078a281c02c802b000200fc08d81eb042e075c12180e51361002e006801100360004249805309d60a7c00c824d018e002c95d802080230004006849300ae13ac1458011003210644d0802c80330034249805707920a2c008805f001a00fc013800b0066068c00c94ea80230e14008400d80120032008c1a3140d003600684e305690036006824d053e0f2400082b500520ccc008821f09ca536457180c6805b000407280c680230ccc008402780360a2c019802d004e00bc17180dc805b002c343940d08f615ba013ca0729d6017a00ec01d008628740168027141100b60c5800113c2013c29080150602049a013c6ab0002009c01c85b91489007600e8a1d004e010c2f4818b06b229b453587150b8600b4a288a3b0ca200d452280550062282416180a5008a299a018c8010a3a297c53386390d1e1af435b402d808629b42e1871503160004532864f006a291402a802d00622824400851d14be48b453386391a9500c60499288805b29b42e180070002) (ReplayFast.packedGroup 3 0x58015001a00ac0048d630532001414e800700025504009800f0006016411d83c5114e3ed436790b4801f0034015800b002a002414c829d000a00041e28ec90092070c85a40098016002400a800d0056230401f82fe80130024006c00d09d6002c00080150022358c007805f09d200dc150801300b63e72008c4e3001b00340058024801b00f414f83c90016000400a853700ce003c02f8047054e008c75b90a7038611f408380ca8017002c01580070002003401f8011049a000c00e801908f61a1c00b8c53023647bc29580c101aa028a00bc00301d6085c00b8a2b1ba22b8c39d835b06de020200cc00d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35355 : (runProg 6 (evenMask 217) (s35355,get4 s35355 0) p35355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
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
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h40 h48 h68 h76 h84 h86 h88 h102 h104 h106 h112 h116 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3699,Z7448,(R u1 Z3 1)⟩,⟨Z937,(R Z4908 u76 76),Z937,Z937⟩,⟨(R u102 Z1955 102),(R (R Z5828 u48 48) u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2855,(R Z6619 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R Z7658 u92 92),(R u65 Z232 65)⟩,⟨Z1282,(R (R Z5098 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2145,Z6095,Z2145,Z2145⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6922 u83 83),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z471,(R Z4258 u86 86),(R Z7762 u122 122),Z471⟩,⟨Z1494,(R Z5379 u86 86),Z1494,Z1494⟩,⟨Z2342,(R Z6286 u83 83),Z2342,Z2342⟩,⟨(R u127 Z3255 127),(R Z7058 u83 83),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z707,(R Z4624 u106 106),Z707,Z707⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5604 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z6492 u92 92) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R Z7167 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R Z7488 u122 122),(R u65 Z26 65)⟩,⟨(R Z1071 u86 86),(R (R Z4950 u76 76) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1978 40),(R (R Z5859 u48 48) u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2930 49),Z6668,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z282 102),(R Z3974 u76 76),(R Z7683 u92 92),(R u102 Z282 102)⟩,⟨(R u18 Z1305 18),Z5146,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2210,Z6130,Z2210,Z2210⟩,⟨(R u127 Z3163 127),(R Z6968 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4306 u86 86),(R Z7807 u122 122),(R Z510 u106 106)⟩,⟨Z1512,(R Z5424 u106 106),Z1512,Z1512⟩,⟨(R u102 Z2394 102),Z6328,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3292 127),Z7102,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z723,(R (R Z4696 u48 48) u112 112),Z723,Z723⟩,⟨Z1787,Z5661,Z1787,Z1787⟩,⟨(R Z2672 u20 20),(R Z6532 u122 122),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3553,(R (R Z7334 u83 83) u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3774,(R Z7594 u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1154 u24 24),(R Z4991 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2040 40),Z6032,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2984,(R Z6691 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z341 79),Z4038,Z7710,(R u79 Z341 79)⟩,⟨Z1361,(R Z5314 u86 86),Z1361,Z1361⟩,⟨Z2242,(R Z6158 u116 116),Z2242,Z2242⟩,⟨Z3203,Z6987,Z3203,Z3203⟩⟩,⟨⟨(R Z590 u4 4),Z4410,(R Z7845 u122 122),(R Z590 u4 4)⟩,⟨Z1539,Z5510,Z1539,Z1539⟩,⟨(R u49 Z2521 49),Z6411,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3375,Z7120,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z745 79),(R Z4749 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1815,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1815,Z1815⟩,⟨Z2753,(R Z6559 u116 116),Z2753,Z2753⟩,⟨Z3614,(R Z7360 u83 83),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3832,(R Z7638 u92 92),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1236,(R (R Z5040 u76 76) u106 106),Z1236,Z1236⟩,⟨Z2122,Z6068,Z2122,Z2122⟩,⟨(R u127 Z3061 127),(R Z6712 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4114 u76 76),Z7737,(R u1 Z414 1)⟩,⟨Z1410,(R Z5352 u86 86),Z1410,Z1410⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6256 u83 83),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3234 63),Z7022,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z669,Z4506,Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5547 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6456 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,Z7141,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z764 15),Z4847,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u68 Z1859 68),(R Z5772 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R Z6590 u116 116),Z2806,Z2806⟩,⟨Z3647,(R Z7425 u92 92),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R Z7458 u116 116),(R u1 Z8 1)⟩,⟨Z1023,(R (R (R Z4917 u48 48) u76 76) u112 112),Z1023,Z1023⟩,⟨(R u102 Z1959 102),(R (R Z5834 u48 48) u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u40 Z2865 40),(R Z6625 u122 122),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R (R Z7664 u92 92) u116 116),(R u65 Z239 65)⟩,⟨Z1287,(R Z5108 u106 106),Z1287,Z1287⟩,⟨Z2149,(R Z6100 u122 122),Z2149,Z2149⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6930 u83 83),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z477,(R Z4266 u86 86),(R (R Z7767 u116 116) u122 122),Z477⟩,⟨Z1499,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1499,Z1499⟩,⟨Z2347,(R (R Z6291 u83 83) u122 122),Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R (R Z7067 u83 83) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z711,Z4648,Z711,Z711⟩,⟨(R Z1734 u38 38),(R (R Z5613 u48 48) u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2610 49),Z6504,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R (R Z7171 u116 116) u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R Z7574 u92 92),(R u65 Z31 65)⟩,⟨(R u18 Z1081 18),(R Z4966 u76 76),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1989,(R (R Z5869 u48 48) u112 112),Z1989,Z1989⟩,⟨(R u113 Z2955 113),Z6674,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3996,(R (R Z7687 u92 92) u122 122),(R Z294 u86 86)⟩,⟨Z1311,Z5152,Z1311,Z1311⟩,⟨Z2218,Z6136,Z2218,Z2218⟩,⟨Z3175,(R Z6973 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z519 15),Z4316,(R Z7814 u122 122),(R u15 Z519 15)⟩,⟨Z1516,(R Z5447 u106 106),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6335,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),(R Z7107 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4710 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1796,Z5682,Z1796,Z1796⟩,⟨(R u49 Z2707 49),Z6538,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3561,(R (R Z7341 u83 83) u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z88,Z3797,(R Z7609 u116 116),Z88⟩,⟨Z1171,(R Z5002 u76 76),Z1171,Z1171⟩,⟨(R u40 (R Z2053 u38 38) 40),Z6042,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨Z2990,(R Z6697 u122 122),Z2990,Z2990⟩⟩,⟨⟨Z349,Z4048,(R Z7720 u116 116),Z349⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5328 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2250,Z6164,Z2250,Z2250⟩,⟨Z3217,(R Z6991 u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z622 15),Z4426,(R Z7849 u116 116),(R u15 Z622 15)⟩,⟨(R Z1548 u86 86),Z5519,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2527 113),Z6431,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3393,Z7126,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1820,(R (R Z5748 u48 48) u112 112),Z1820,Z1820⟩,⟨(R Z2776 u38 38),Z6564,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3618,(R (R Z7369 u83 83) u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z3848,(R (R Z7642 u92 92) u122 122),(R (R u68 Z189 68) u76 76)⟩,⟨(R Z1257 u17 17),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R Z2131 u106 106),Z6078,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,(R Z6889 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4136,Z7743,(R u1 Z426 1)⟩,⟨Z1464,(R Z5362 u86 86),Z1464,Z1464⟩,⟨Z2300,(R Z6262 u83 83),Z2300,Z2300⟩,⟨(R u63 Z3239 63),Z7027,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z689,Z4524,Z689,Z689⟩,⟨Z1629,(R Z5567 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2544 49),(R Z6471 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,Z7147,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z792 79),(R Z4861 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),(R (R Z5783 u48 48) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2815 63),Z6596,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3663,(R (R Z7431 u92 92) u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3722,Z7479,(R (R u1 Z18 1) u17 17)⟩,⟨Z1032,(R (R Z4938 u76 76) u86 86),Z1032,Z1032⟩,⟨(R u102 Z1969 102),(R Z5844 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2881 u24 24),Z6655,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z259,Z3883,(R Z7674 u92 92),Z259⟩,⟨(R u18 Z1293 18),(R Z5120 u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2153,Z6111,Z2153,Z2153⟩,⟨(R u63 Z3128 63),Z6937,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z483,(R (R Z4286 u86 86) u106 106),(R Z7786 u122 122),Z483⟩,⟨Z1503,(R Z5406 u86 86),Z1503,Z1503⟩,⟨Z2358,(R Z6303 u92 92),Z2358,Z2358⟩,⟨Z3264,Z7078,Z3264,Z3264⟩⟩,⟨⟨Z715,(R (R (R Z4660 u48 48) u106 106) u112 112),Z715,Z715⟩,⟨(R u102 Z1750 102),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2653,(R Z6522 u116 116),Z2653,Z2653⟩,⟨Z3527,(R Z7297 u83 83),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3749,Z7579,(R u1 Z40 1)⟩,⟨Z1086,(R Z4976 u76 76),Z1086,Z1086⟩,⟨Z2022,Z5915,Z2022,Z2022⟩,⟨Z2966,(R Z6680 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z314 15),Z4008,(R Z7694 u116 116),(R u15 Z314 15)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z5174 u48 48) u106 106) u112 112),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨Z2229,Z6147,Z2229,Z2229⟩,⟨Z3195,(R Z6978 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),Z4368,Z7833,(R u79 Z555 79)⟩,⟨Z1520,(R Z5466 u106 106),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6343,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R Z7112 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4716 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1800,(R (R Z5702 u48 48) u112 112),Z1800,Z1800⟩,⟨(R u113 Z2731 113),Z6547,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,(R (R Z7350 u83 83) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R Z7627 u116 116),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5010 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2095,(R Z6054 u92 92),Z2095,Z2095⟩,⟨(R u63 Z3025 63),(R Z6702 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4078 u76 76),Z7725,(R u68 Z380 68)⟩,⟨Z1395,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1395,Z1395⟩,⟨Z2257,(R Z6234 u83 83),Z2257,Z2257⟩,⟨(R Z3224 u122 122),Z6997,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4462,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1553,Z5531,Z1553,Z1553⟩,⟨(R u113 Z2531 113),(R Z6440 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z7131,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z753 79),(R Z4819 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1826,Z5762,Z1826,Z1826⟩,⟨Z2781,Z6571,Z2781,Z2781⟩,⟨Z3633,(R (R Z7395 u83 83) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3860,(R Z7647 u92 92),(R u1 Z200 1)⟩,⟨Z1264,(R Z5074 u86 86),Z1264,Z1264⟩,⟨Z2137,Z6083,Z2137,Z2137⟩,⟨Z3085,Z6896,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z441 65),(R Z4162 u106 106),(R Z7747 u122 122),(R u65 Z441 65)⟩,⟨Z1471,(R Z5368 u86 86),Z1471,Z1471⟩,⟨Z2317,(R Z6272 u83 83),Z2317,Z2317⟩,⟨(R u63 Z3247 63),(R Z7031 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,(R (R Z4540 u48 48) u112 112),Z694,Z694⟩,⟨(R u88 Z1647 88),(R (R Z5573 u48 48) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6478 u92 92),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3463,Z7159,Z3463,Z3463⟩⟩,⟨⟨(R u18 Z881 18),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u102 Z1899 102),Z5788,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2834 127),Z6607,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3670,Z7435,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,Z7484,(R u65 Z22 65)⟩,⟨(R Z1049 u17 17),(R (R Z4942 u76 76) u86 86),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R (R Z5849 u48 48) u106 106) u112 112),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2912,Z6660,Z2912,Z2912⟩⟩,⟨⟨(R Z271 u38 38),Z3895,(R (R Z7679 u92 92) u116 116),(R Z271 u38 38)⟩,⟨(R u18 Z1299 18),(R (R Z5134 u48 48) u112 112),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2160,(R Z6122 u92 92),Z2160,Z2160⟩,⟨(R u127 Z3152 127),Z6944,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4296 u86 86),(R Z7794 u116 116),(R Z506 u76 76)⟩,⟨Z1508,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1508,Z1508⟩,⟨(R (R Z2372 u38 38) u48 48),Z6311,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3269 63),(R Z7095 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,(R (R Z4678 u48 48) u112 112),Z719,Z719⟩,⟨Z1765,(R (R Z5648 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2668,Z6527,Z2668,Z2668⟩,⟨Z3538,(R Z7321 u83 83),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R Z7585 u116 116),(R u1 Z44 1)⟩,⟨(R Z1100 u24 24),(R (R Z4984 u76 76) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2028 u104 104),Z5947,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2977,(R Z6686 u122 122),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z331 79),Z4030,(R Z7702 u116 116),(R u79 Z331 79)⟩,⟨Z1343,(R (R Z5188 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2237,Z6152,Z2237,Z2237⟩,⟨Z3199,Z6982,Z3199,Z3199⟩⟩,⟨⟨Z581,Z4402,(R Z7840 u116 116),Z581⟩,⟨Z1532,(R (R Z5503 u48 48) u112 112),Z1532,Z1532⟩,⟨(R u49 Z2514 49),(R Z6348 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R Z7116 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4735 u76 76) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1810,(R (R Z5713 u48 48) u112 112),Z1810,Z1810⟩,⟨(R u113 Z2739 113),Z6552,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3593,(R Z7356 u83 83),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R Z7633 u92 92),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5018 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2107,Z6063,Z2107,Z2107⟩,⟨(R u127 Z3050 127),(R (R Z6707 u116 116) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4098 u76 76),(R Z7730 u116 116),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1401,(R Z5342 u86 86),Z1401,Z1401⟩,⟨(R Z2267 u48 48),(R (R Z6246 u83 83) u92 92),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3228 u122 122),Z7004,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4484,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5539,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6450 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3433,Z7135,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4834 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1835 40),(R Z5768 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u102 Z2791 102),Z6583,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3641,Z7421,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3866,(R (R Z7651 u92 92) u122 122),(R u65 Z221 65)⟩,⟨Z1273,(R (R Z5081 u86 86) u106 106),Z1273,Z1273⟩,⟨Z2141,(R Z6090 u116 116),Z2141,Z2141⟩,⟨Z3092,(R Z6900 u122 122),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4174 u48 48) u112 112),(R Z7758 u122 122),(R u65 Z450 65)⟩,⟨Z1481,(R Z5372 u86 86),Z1481,Z1481⟩,⟨Z2327,(R Z6278 u83 83),Z2327,Z2327⟩,⟨(R u127 Z3251 127),(R (R Z7035 u116 116) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z702,(R Z4564 u106 106),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5583 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6486 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,Z7163,Z3488,Z3488⟩⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R Z4898 u48 48) u112 112),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R u102 Z1906 102),(R Z5820 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),Z6612,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3692,(R Z7441 u116 116),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3701,(R Z7450 u116 116),(R u1 Z4 1)⟩,⟨(R (R Z939 u17 17) u20 20),(R Z4910 u76 76),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u102 Z1956 102),Z5829,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2859,(R Z6620 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R (R Z7659 u92 92) u122 122),(R u65 Z233 65)⟩,⟨Z1283,Z5102,Z1283,Z1283⟩,⟨Z2146,Z6096,Z2146,Z2146⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R Z6923 u83 83),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z472,(R Z4259 u86 86),(R Z7763 u116 116),Z472⟩,⟨Z1495,(R Z5380 u86 86),Z1495,Z1495⟩,⟨Z2343,(R Z6287 u83 83),Z2343,Z2343⟩,⟨(R u127 Z3256 127),(R Z7062 u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z708,Z4632,Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5605,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z6494,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,Z7168,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R Z7567 u92 92),(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),(R (R Z4951 u76 76) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1980 40),(R (R Z5863 u48 48) u112 112),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u49 Z2932 49),(R Z6670 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3978,(R (R Z7684 u92 92) u122 122),(R u102 Z286 102)⟩,⟨(R u18 Z1306 18),Z5147,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2212,Z6131,Z2212,Z2212⟩,⟨(R u127 Z3164 127),(R Z6970 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4308 u86 86),(R Z7809 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨Z1513,(R (R Z5427 u48 48) u112 112),Z1513,Z1513⟩,⟨(R (R Z2397 u106 106) u112 112),Z6330,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3294 127),(R Z7104 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4702,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1788,Z5662,Z1788,Z1788⟩,⟨(R Z2673 u20 20),Z6534,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3555,(R (R Z7338 u83 83) u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,Z7595,(R u65 Z66 65)⟩,⟨(R u88 Z1158 88),(R (R Z4995 u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2049 40),(R Z6038 u83 83),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2987,(R Z6692 u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z343 79),Z4042,(R Z7711 u122 122),(R u79 Z343 79)⟩,⟨Z1364,(R Z5316 u86 86),Z1364,Z1364⟩,⟨Z2244,(R Z6159 u116 116),Z2244,Z2244⟩,⟨Z3211,Z6988,Z3211,Z3211⟩⟩,⟨⟨(R Z591 u4 4),Z4412,(R Z7846 u116 116),(R Z591 u4 4)⟩,⟨Z1542,Z5511,Z1542,Z1542⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6412,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3378,Z7123,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4764 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,(R Z5736 u106 106),Z1817,Z1817⟩,⟨Z2768,(R Z6560 u116 116),Z2768,Z2768⟩,⟨Z3615,(R (R Z7361 u83 83) u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3842,(R Z7639 u92 92),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1247,(R (R Z5041 u76 76) u106 106),Z1247,Z1247⟩,⟨Z2125,Z6070,Z2125,Z2125⟩,⟨(R u127 Z3062 127),(R Z6885 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4118 u76 76),(R Z7738 u116 116),(R u1 Z415 1)⟩,⟨Z1413,(R Z5353 u86 86),Z1413,Z1413⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6258 u83 83),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3235 63),Z7023,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,Z4510,Z671,Z671⟩,⟨Z1606,Z5548,Z1606,Z1606⟩,⟨Z2541,(R Z6459 u92 92),Z2541,Z2541⟩,⟨Z3452,(R Z7142 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z766 15),Z4851,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5773 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u63 Z2808 63),(R Z6591 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3649,(R Z7426 u92 92),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,Z7459,(R u1 Z9 1)⟩,⟨Z1025,(R Z4919 u76 76),Z1025,Z1025⟩,⟨(R u102 Z1960 102),(R Z5838 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u40 Z2871 40),(R Z6627 u122 122),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z244,Z3880,(R Z7665 u92 92),Z244⟩,⟨Z1288,(R (R Z5111 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2150,(R Z6106 u83 83),Z2150,Z2150⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),(R Z6934 u92 92),(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z478,(R Z4270 u86 86),(R Z7768 u122 122),Z478⟩,⟨Z1500,(R (R Z5401 u86 86) u106 106),Z1500,Z1500⟩,⟨Z2348,(R (R Z6292 u83 83) u122 122),Z2348,Z2348⟩,⟨(R u127 Z3260 127),Z7069,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z712,(R Z4652 u106 106),Z712,Z712⟩,⟨(R Z1735 u38 38),Z5615,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2632 113),Z6512,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,(R Z7172 u122 122),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3745,(R (R Z7575 u92 92) u116 116),(R u65 Z32 65)⟩,⟨(R u18 Z1082 18),(R Z4968 u76 76),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2015,(R (R Z5870 u48 48) u112 112),Z2015,Z2015⟩,⟨(R u113 Z2956 113),Z6675,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,Z3998,Z7688,Z300⟩,⟨Z1320,(R (R Z5153 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2219,Z6139,Z2219,Z2219⟩,⟨Z3177,(R Z6974 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),(R Z4344 u106 106),(R Z7815 u116 116),(R u15 Z531 15)⟩,⟨Z1517,(R (R Z5450 u48 48) u112 112),Z1517,Z1517⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6336,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3316 u112 112),(R Z7108 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4712 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1797,(R (R Z5683 u48 48) u112 112),Z1797,Z1797⟩,⟨(R u49 Z2712 49),Z6539,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3563,(R Z7344 u83 83),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,(R Z7611 u122 122),(R u1 Z100 1)⟩,⟨(R Z1181 u83 83),(R (R Z5005 u76 76) u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u48 48),Z6043,(R (R u40 (R Z2054 u38 38) 40) u48 48),(R (R u40 (R Z2054 u38 38) 40) u48 48)⟩,⟨Z2991,(R Z6698 u122 122),Z2991,Z2991⟩⟩,⟨⟨Z353,(R (R Z4058 u76 76) u86 86),(R Z7722 u122 122),Z353⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5329 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2251,(R Z6166 u122 122),Z2251,Z2251⟩,⟨Z3218,Z6992,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z630 15),(R Z4444 u106 106),(R (R Z7850 u116 116) u122 122),(R u15 Z630 15)⟩,⟨(R Z1550 u86 86),Z5521,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2528 113),Z6436,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,(R Z7127 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z750 79),(R Z4796 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1821,(R (R Z5749 u48 48) u112 112),Z1821,Z1821⟩,⟨(R Z2777 u38 38),(R Z6566 u122 122),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3619,(R (R Z7374 u83 83) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z194,Z3849,(R Z7643 u92 92),Z194⟩,⟨(R Z1259 u17 17),(R (R (R Z5052 u48 48) u76 76) u112 112),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2133 u106 106),Z6079,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3073,Z6890,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z434 65),Z4140,Z7744,(R u65 Z434 65)⟩,⟨Z1465,(R Z5363 u86 86),Z1465,Z1465⟩,⟨Z2303,(R Z6264 u83 83),Z2303,Z2303⟩,⟨(R u63 Z3241 63),(R Z7028 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z690,(R Z4526 u106 106),Z690,Z690⟩,⟨(R Z1630 u24 24),(R (R (R Z5568 u48 48) u106 106) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6474 u92 92),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3458,(R Z7149 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4864 u48 48) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1893 u38 38),(R (R Z5784 u48 48) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2821 63),(R Z6597 u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3665,(R Z7432 u92 92),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R Z7480 u116 116),(R u65 Z19 65)⟩,⟨Z1038,(R (R Z4939 u76 76) u86 86),Z1038,Z1038⟩,⟨(R u102 Z1970 102),(R Z5845 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u88 Z2889 88),Z6656,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z261,Z3884,(R Z7676 u92 92),Z261⟩,⟨(R u18 Z1296 18),(R (R Z5123 u48 48) u112 112),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2154,Z6112,Z2154,Z2154⟩,⟨(R u63 Z3139 63),Z6941,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z484,(R (R Z4288 u86 86) u106 106),(R Z7788 u116 116),Z484⟩,⟨Z1504,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1504,Z1504⟩,⟨Z2367,(R Z6304 u92 92),Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R Z7079 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z716,(R Z4664 u106 106),Z716,Z716⟩,⟨(R u102 Z1751 102),(R Z5636 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2655,(R Z6523 u116 116),Z2655,Z2655⟩,⟨Z3528,(R (R Z7304 u83 83) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3756,Z7580,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1093 18),(R Z4977 u76 76),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R Z2024 u104 104),Z5935,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2968,Z6682,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z317 15),(R Z4022 u106 106),Z7695,(R u15 Z317 15)⟩,⟨(R (R Z1339 u82 82) u122 122),(R (R Z5179 u48 48) u112 112),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨Z2230,Z6148,Z2230,Z2230⟩,⟨Z3196,(R (R Z6979 u92 92) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),Z4372,(R Z7836 u122 122),(R u79 Z556 79)⟩,⟨Z1527,(R (R Z5469 u48 48) u112 112),Z1527,Z1527⟩,⟨(R u49 Z2509 49),Z6344,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,(R Z7113 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4718 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1801,(R (R Z5703 u48 48) u112 112),Z1801,Z1801⟩,⟨(R u113 Z2732 113),Z6548,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3579,(R Z7351 u83 83),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3813,(R Z7630 u116 116),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u88 Z1218 88),(R Z5011 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2096,(R Z6056 u92 92),Z2096,Z2096⟩,⟨(R u63 Z3037 63),(R Z6703 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4082 u76 76),(R Z7726 u122 122),(R u88 Z382 88)⟩,⟨Z1397,(R Z5339 u86 86),Z1397,Z1397⟩,⟨Z2258,(R Z6235 u83 83),Z2258,Z2258⟩,⟨(R Z3225 u122 122),(R Z6998 u116 116),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4466,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5532,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),Z6443,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,Z7132,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4822 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1829 40),Z5763,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u102 Z2782 102),Z6572,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3635,(R (R (R Z7396 u83 83) u116 116) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3861,(R Z7648 u92 92),(R u1 Z201 1)⟩,⟨Z1265,(R Z5075 u86 86),Z1265,Z1265⟩,⟨Z2138,Z6084,Z2138,Z2138⟩,⟨Z3086,Z6897,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z446 65),(R Z4164 u106 106),Z7754,(R u65 Z446 65)⟩,⟨Z1478,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1478,Z1478⟩,⟨Z2318,(R Z6274 u83 83),Z2318,Z2318⟩,⟨(R u127 Z3248 127),Z7032,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,Z4544,Z695,Z695⟩,⟨(R Z1655 u92 92),(R (R Z5577 u48 48) u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2549 49),(R Z6480 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3464,(R Z7160 u116 116),Z3464,Z3464⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R Z4890 u48 48) u112 112),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R u102 Z1900 102),(R Z5817 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2837 127),Z6608,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3689,Z7436,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R Z7485 u122 122),(R u65 Z23 65)⟩,⟨Z1063,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1063,Z1063⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5853 u48 48) u112 112),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2920 49),(R Z6663 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3911 u86 86),(R Z7680 u92 92),(R Z272 u38 38)⟩,⟨(R u18 Z1302 18),Z5136,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2189,(R Z6124 u92 92),Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z6945 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4298 u48 48) u86 86) u112 112),(R (R Z7795 u116 116) u122 122),(R (R Z507 u76 76) u106 106)⟩,⟨Z1509,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1509,Z1509⟩,⟨(R u102 Z2382 102),Z6312,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3271 63),Z7097,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z720,(R (R Z4680 u48 48) u112 112),Z720,Z720⟩,⟨Z1770,Z5650,Z1770,Z1770⟩,⟨(R Z2669 u20 20),Z6528,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3540,(R (R Z7331 u83 83) u122 122),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3769,(R Z7587 u122 122),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1129,(R (R (R Z4987 u48 48) u76 76) u112 112),Z1129,Z1129⟩,⟨Z2029,(R Z5951 u122 122),Z2029,Z2029⟩,⟨Z2978,(R Z6687 u122 122),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z334 79),Z4032,Z7703,(R u79 Z334 79)⟩,⟨Z1344,(R (R Z5189 u48 48) u112 112),Z1344,Z1344⟩,⟨Z2238,Z6154,Z2238,Z2238⟩,⟨Z3200,Z6983,Z3200,Z3200⟩⟩,⟨⟨(R Z587 u4 4),Z4404,(R (R Z7841 u116 116) u122 122),(R Z587 u4 4)⟩,⟨Z1533,(R (R Z5504 u48 48) u112 112),Z1533,Z1533⟩,⟨(R u49 Z2515 49),(R Z6402 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R (R Z7117 u92 92) u122 122),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),(R Z4738 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1812,Z5715,Z1812,Z1812⟩,⟨(R u113 Z2744 113),Z6555,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3595,(R Z7357 u83 83),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R Z7634 u92 92),(R u65 Z129 65)⟩,⟨(R u88 Z1228 88),(R Z5019 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2108,Z6064,Z2108,Z2108⟩,⟨(R u127 Z3051 127),(R (R Z6708 u116 116) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4100 u76 76),(R (R Z7731 u116 116) u122 122),(R u88 Z393 88)⟩,⟨Z1404,(R (R Z5345 u86 86) u106 106),Z1404,Z1404⟩,⟨Z2276,(R (R Z6248 u83 83) u92 92),Z2276,Z2276⟩,⟨(R Z3229 u122 122),(R Z7006 u116 116),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z658 79),Z4496,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5540,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6452 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,(R Z7136 u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z760 15),Z4836,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1846,(R Z5769 u106 106),Z1846,Z1846⟩,⟨(R u102 Z2793 102),Z6586,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3642,(R Z7422 u122 122),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3868,(R Z7655 u92 92),(R u65 Z225 65)⟩,⟨Z1274,(R (R (R Z5084 u48 48) u86 86) u112 112),Z1274,Z1274⟩,⟨Z2142,(R Z6091 u116 116),Z2142,Z2142⟩,⟨Z3093,(R Z6917 u83 83),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4176 u48 48) u112 112),Z7759,(R u65 Z452 65)⟩,⟨Z1482,(R (R Z5375 u86 86) u106 106),Z1482,Z1482⟩,⟨Z2328,(R Z6280 u83 83),Z2328,Z2328⟩,⟨(R u127 Z3252 127),(R Z7036 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z703,Z4568,Z703,Z703⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5591 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),(R Z6487 u92 92),(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨Z3489,(R Z7164 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R (R Z4899 u48 48) u112 112),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1911,(R Z5821 u106 106),Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6615,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3694,Z7442,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,Z7451,(R u1 Z5 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4911 u76 76),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u102 Z1957 102),(R (R Z5832 u48 48) u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2860,Z6623,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z237 65),Z3877,(R Z7662 u92 92),(R u65 Z237 65)⟩,⟨Z1285,Z5104,Z1285,Z1285⟩,⟨Z2147,(R Z6098 u122 122),Z2147,Z2147⟩,⟨(R (R Z3120 u92 92) u122 122),(R Z6927 u83 83),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨Z474,(R Z4260 u86 86),(R Z7765 u122 122),Z474⟩,⟨Z1496,(R Z5381 u86 86),Z1496,Z1496⟩,⟨Z2344,(R Z6288 u83 83),Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R Z7063 u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z709,(R (R Z4634 u48 48) u112 112),Z709,Z709⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨(R u49 Z2607 49),Z6495,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3498,(R Z7169 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R Z7568 u92 92),(R u65 Z29 65)⟩,⟨(R Z1074 u86 86),(R Z4956 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1981 40),(R (R Z5864 u48 48) u112 112),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u113 Z2952 113),(R Z6671 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z288 102),(R Z3986 u86 86),(R (R Z7685 u92 92) u116 116),(R u102 Z288 102)⟩,⟨Z1307,Z5149,Z1307,Z1307⟩,⟨Z2214,Z6132,Z2214,Z2214⟩,⟨(R u127 Z3165 127),(R Z6971 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,(R Z4310 u86 86),(R Z7811 u122 122),Z512⟩,⟨Z1514,(R Z5436 u106 106),Z1514,Z1514⟩,⟨Z2401,Z6331,Z2401,Z2401⟩,⟨(R u127 Z3295 127),Z7105,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4706,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1789,(R Z5665 u106 106),Z1789,Z1789⟩,⟨Z2700,Z6535,Z2700,Z2700⟩,⟨Z3557,(R (R Z7339 u83 83) u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R Z7596 u122 122),(R u65 Z68 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u48 48),(R Z6039 u83 83),(R (R u40 (R Z2051 u38 38) 40) u48 48),(R (R u40 (R Z2051 u38 38) 40) u48 48)⟩,⟨Z2988,Z6695,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z344 79),Z4044,Z7718,(R u79 Z344 79)⟩,⟨Z1366,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1366,Z1366⟩,⟨Z2245,(R Z6160 u116 116),Z2245,Z2245⟩,⟨Z3212,(R Z6989 u116 116),Z3212,Z3212⟩⟩,⟨⟨Z618,Z4420,(R (R Z7847 u116 116) u122 122),Z618⟩,⟨Z1545,(R Z5514 u106 106),Z1545,Z1545⟩,⟨(R u113 Z2525 113),Z6420,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,Z7124,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),(R Z4785 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1818,(R (R Z5743 u48 48) u112 112),Z1818,Z1818⟩,⟨(R Z2774 u38 38),Z6562,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3616,(R Z7366 u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3843,(R (R Z7640 u92 92) u116 116),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1248,(R (R (R Z5043 u48 48) u76 76) u112 112),Z1248,Z1248⟩,⟨Z2128,Z6071,Z2128,Z2128⟩,⟨(R u127 Z3063 127),Z6886,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4126 u86 86),Z7739,(R u1 Z420 1)⟩,⟨Z1447,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1447,Z1447⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6259 u83 83),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3237 63),(R Z7024 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z686,Z4512,Z686,Z686⟩,⟨(R Z1627 u24 24),Z5550,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2542 49),(R Z6462 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3454,(R Z7144 u122 122),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4855 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R (R Z5775 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u63 Z2811 63),(R Z6592 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3651,(R Z7429 u92 92),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R Z7465 u116 116),(R u1 Z11 1)⟩,⟨Z1026,(R Z4920 u76 76),Z1026,Z1026⟩,⟨(R u102 Z1967 102),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u40 Z2873 40),(R Z6628 u122 122),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z247,Z3881,(R (R Z7666 u92 92) u122 122),Z247⟩,⟨(R u18 Z1290 18),Z5114,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2151,(R Z6108 u83 83),Z2151,Z2151⟩,⟨Z3124,Z6935,Z3124,Z3124⟩⟩,⟨⟨Z480,(R Z4274 u86 86),(R Z7775 u122 122),Z480⟩,⟨Z1501,(R (R Z5402 u86 86) u106 106),Z1501,Z1501⟩,⟨Z2354,Z6299,Z2354,Z2354⟩,⟨(R u127 Z3261 127),(R Z7070 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z713,(R Z4654 u106 106),Z713,Z713⟩,⟨Z1736,(R (R Z5628 u48 48) u112 112),Z1736,Z1736⟩,⟨(R u113 Z2634 113),Z6514,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R Z7294 u83 83),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,(R Z7576 u92 92),(R u65 Z34 65)⟩,⟨(R u18 Z1083 18),(R Z4969 u76 76),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2016,(R (R Z5871 u48 48) u112 112),Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z6676,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4002,Z7692,(R u15 Z308 15)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5156,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2223,Z6140,Z2223,Z2223⟩,⟨Z3188,(R Z6976 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4354 u48 48) u112 112),(R (R Z7816 u116 116) u122 122),(R u79 Z550 79)⟩,⟨Z1518,(R (R Z5460 u48 48) u112 112),Z1518,Z1518⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6338 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R Z7109 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4714 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1798,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1798,Z1798⟩,⟨(R u49 Z2719 49),Z6540,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,(R Z7348 u83 83),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3800,(R Z7622 u122 122),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2083,Z6044,Z2083,Z2083⟩,⟨Z3018,(R Z6699 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u40 Z368 40),(R Z4070 u76 76),Z7723,(R u40 Z368 40)⟩,⟨(R Z1390 u92 92),(R Z5330 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2252,(R Z6167 u122 122),Z2252,Z2252⟩,⟨Z3219,Z6995,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4454 u48 48) u112 112),(R Z7851 u122 122),(R u15 Z634 15)⟩,⟨(R Z1551 u86 86),(R Z5525 u106 106),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2529 113),(R Z6438 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,Z7128,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4809 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1823 40),Z5750,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2778 u38 38),(R Z6567 u122 122),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3620,(R (R Z7387 u83 83) u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3854,(R Z7644 u92 92),(R u1 Z195 1)⟩,⟨(R Z1260 u17 17),(R (R (R Z5053 u48 48) u76 76) u112 112),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2134 u106 106),Z6080,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3079,Z6891,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z437 65),Z4146,(R Z7745 u116 116),(R u65 Z437 65)⟩,⟨Z1469,(R (R Z5366 u86 86) u106 106),Z1469,Z1469⟩,⟨Z2304,(R Z6270 u83 83),Z2304,Z2304⟩,⟨(R u63 Z3242 63),Z7029,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z691,Z4534,Z691,Z691⟩,⟨(R Z1631 u24 24),(R Z5569 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2546 49),(R Z6475 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,(R Z7151 u122 122),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4879 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1894 u38 38),(R (R Z5785 u48 48) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2824 63),(R Z6599 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3666,(R (R Z7433 u92 92) u122 122),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,Z7481,(R u65 Z20 65)⟩,⟨(R Z1046 u17 17),(R (R Z4940 u76 76) u86 86),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R (R Z5847 u48 48) u106 106) u112 112),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u88 Z2900 88),Z6658,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z264,Z3885,(R (R Z7677 u92 92) u122 122),Z264⟩,⟨(R u18 Z1297 18),Z5125,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2155,Z6118,Z2155,Z2155⟩,⟨(R u63 Z3140 63),Z6942,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z491,(R Z4290 u86 86),Z7789,Z491⟩,⟨Z1505,(R Z5410 u86 86),Z1505,Z1505⟩,⟨(R (R Z2369 u38 38) u48 48),Z6306,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3266 63),Z7080,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z717,(R Z4670 u106 106),Z717,Z717⟩,⟨(R u102 Z1757 102),(R (R Z5643 u48 48) u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2659,(R Z6524 u116 116),Z2659,Z2659⟩,⟨Z3531,(R Z7305 u83 83),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z7583,(R u1 Z42 1)⟩,⟨(R u18 Z1094 18),(R Z4980 u76 76),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R Z2025 u104 104),(R Z5942 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2972,Z6683,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z320 15),(R Z4024 u106 106),(R Z7696 u122 122),(R u15 Z320 15)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R Z5183 u48 48) u112 112),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨Z2235,Z6150,Z2235,Z2235⟩,⟨Z3197,(R Z6980 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),Z4382,(R Z7837 u116 116),(R u79 Z557 79)⟩,⟨Z1529,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1529,Z1529⟩,⟨(R u49 Z2510 49),(R Z6346 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7114 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4720 u48 48) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1808,(R (R Z5704 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u113 Z2733 113),Z6550,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3589,(R (R Z7352 u83 83) u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3817,(R (R Z7631 u116 116) u122 122),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5014 u76 76) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2104,Z6058,Z2104,Z2104⟩,⟨(R u127 Z3045 127),(R Z6704 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z4084 u76 76),(R Z7727 u116 116),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1398,(R Z5340 u86 86),Z1398,Z1398⟩,⟨Z2262,(R Z6242 u83 83),Z2262,Z2262⟩,⟨(R Z3226 u122 122),Z6999,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4468,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5535 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6446 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,Z7133,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z755 79),Z4825,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1830 40),(R (R Z5764 u48 48) u112 112),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u102 Z2787 102),Z6579,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3637,(R (R Z7397 u83 83) u122 122),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3863,(R (R Z7649 u92 92) u116 116),(R u1 Z206 1)⟩,⟨Z1267,(R Z5077 u86 86),Z1267,Z1267⟩,⟨Z2139,Z6087,Z2139,Z2139⟩,⟨Z3087,(R Z6898 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z447 65),Z4170,Z7755,(R u65 Z447 65)⟩,⟨Z1479,(R Z5370 u86 86),Z1479,Z1479⟩,⟨Z2319,(R Z6275 u83 83),Z2319,Z2319⟩,⟨(R u127 Z3249 127),(R Z7033 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z696,Z4546,Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5581 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6482 u92 92) u116 116),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3465,Z7161,Z3465,Z3465⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R Z4894 u48 48) u112 112),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨(R u102 Z1901 102),(R Z5818 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2840 127),Z6610,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3690,Z7439,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,(R Z7486 u116 116),(R u65 Z24 65)⟩,⟨Z1065,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z1065,Z1065⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5857 u48 48) u112 112),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2921 49),(R Z6664 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z3959 u48 48) u112 112),(R (R Z7681 u92 92) u122 122),(R Z273 u38 38)⟩,⟨(R u18 Z1303 18),Z5138,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2191,Z6126,Z2191,Z2191⟩,⟨(R u127 Z3154 127),(R Z6959 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4300 u48 48) u86 86) u112 112),(R Z7796 u122 122),(R (R Z508 u76 76) u106 106)⟩,⟨Z1510,(R Z5415 u86 86),Z1510,Z1510⟩,⟨(R u102 Z2383 102),Z6315,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3273 63),Z7098,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z721,Z4692,Z721,Z721⟩,⟨Z1783,Z5653,Z1783,Z1783⟩,⟨(R Z2670 u20 20),(R Z6530 u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3542,(R (R Z7332 u83 83) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3771,Z7592,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1141,(R Z4988 u76 76),Z1141,Z1141⟩,⟨(R u40 Z2036 40),Z6030,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2981,(R Z6688 u122 122),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4034 u48 48) u112 112),Z7707,(R u79 Z335 79)⟩,⟨Z1349,Z5190,Z1349,Z1349⟩,⟨Z2240,Z6155,Z2240,Z2240⟩,⟨Z3201,Z6984,Z3201,Z3201⟩⟩,⟨⟨Z588,(R (R Z4406 u48 48) u112 112),(R Z7842 u122 122),Z588⟩,⟨Z1536,(R (R Z5505 u48 48) u112 112),Z1536,Z1536⟩,⟨(R u49 Z2518 49),Z6406,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,Z7118,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z743 79),(R Z4740 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1813,Z5716,Z1813,Z1813⟩,⟨(R u113 Z2745 113),Z6556,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3596,(R Z7358 u83 83),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3830,(R Z7635 u92 92),(R u84 (R u68 Z173 68) 84)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2109,Z6066,Z2109,Z2109⟩,⟨(R u127 Z3056 127),(R Z6710 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R (R (R Z4106 u48 48) u76 76) u112 112),(R Z7732 u122 122),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1406,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1406,Z1406⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6250 u83 83),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3232 63),Z7007,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4498 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5541,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6454 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3436,Z7139,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z761 15),(R Z4842 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u68 Z1848 68),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u102 Z2796 102),Z6587,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3644,(R Z7423 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3873,(R Z7656 u92 92),(R u65 Z226 65)⟩,⟨Z1277,(R Z5086 u86 86),Z1277,Z1277⟩,⟨Z2143,(R Z6092 u116 116),Z2143,Z2143⟩,⟨Z3094,(R (R Z6920 u83 83) u92 92),Z3094,Z3094⟩⟩,⟨⟨Z455,Z4186,(R Z7760 u116 116),Z455⟩,⟨Z1483,(R Z5376 u86 86),Z1483,Z1483⟩,⟨Z2338,(R (R Z6282 u83 83) u116 116),Z2338,Z2338⟩,⟨(R u127 Z3253 127),(R (R Z7056 u83 83) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,(R (R Z4574 u48 48) u112 112),Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5598,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R Z6488 u92 92),Z2594,Z2594⟩,⟨Z3491,Z7165,Z3491,Z3491⟩⟩,⟨⟨Z934,(R (R Z4900 u48 48) u112 112),Z934,Z934⟩,⟨Z1913,(R (R Z5824 u48 48) u112 112),Z1913,Z1913⟩,⟨(R u127 Z2850 127),Z6616,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3696,(R Z7443 u122 122),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3706,Z7456,(R u1 Z7 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z4914 u76 76) u106 106),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u102 Z1958 102),(R (R Z5833 u48 48) u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u40 Z2862 40),Z6624,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R Z7663 u92 92),(R u65 Z238 65)⟩,⟨Z1286,Z5105,Z1286,Z1286⟩,⟨Z2148,(R Z6099 u122 122),Z2148,Z2148⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R Z6929 u83 83) u116 116),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z475,(R Z4262 u86 86),(R Z7766 u116 116),Z475⟩,⟨Z1497,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1497,Z1497⟩,⟨Z2345,(R (R Z6290 u83 83) u122 122),Z2345,Z2345⟩,⟨(R u127 Z3258 127),(R (R Z7065 u83 83) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z710,(R (R Z4636 u48 48) u112 112),Z710,Z710⟩,⟨(R Z1733 u38 38),Z5607,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2609 49),Z6496,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3500,(R Z7170 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z7573 u92 92),(R u65 Z30 65)⟩,⟨Z1075,(R (R (R Z4962 u48 48) u76 76) u112 112),Z1075,Z1075⟩,⟨(R u40 Z1983 40),(R (R Z5865 u48 48) u112 112),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2953 113),(R Z6672 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3994,(R (R (R Z7686 u92 92) u116 116) u122 122),(R u102 Z291 102)⟩,⟨(R u18 Z1308 18),(R Z5150 u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2217,Z6135,Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R Z6972 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4312 u86 86),(R Z7812 u116 116),(R u15 Z518 15)⟩,⟨Z1515,(R (R Z5439 u48 48) u112 112),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6334,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),(R Z7106 u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4708,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,(R (R Z5668 u48 48) u112 112),Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z6536,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3560,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R Z7604 u122 122),(R u65 Z70 65)⟩,⟨(R u88 Z1165 88),(R Z5001 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R u40 (R Z2052 u38 38) 40) u48 48),(R Z6040 u83 83),(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,⟨Z2989,Z6696,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z346 79),Z4046,Z7719,(R u79 Z346 79)⟩,⟨Z1383,(R Z5327 u86 86),Z1383,Z1383⟩,⟨Z2246,Z6163,Z2246,Z2246⟩,⟨Z3213,Z6990,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z621 15),Z4422,(R Z7848 u122 122),(R u15 Z621 15)⟩,⟨(R Z1547 u86 86),(R (R Z5517 u48 48) u112 112),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2526 113),Z6430,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R Z7125 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4792 u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1819 40),(R (R Z5747 u48 48) u112 112),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2775,Z6563,Z2775,Z2775⟩,⟨Z3617,(R Z7368 u83 83),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z3847,(R Z7641 u92 92),(R u84 (R u68 Z186 68) 84)⟩,⟨(R Z1256 u17 17),(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R Z2130 u106 106),Z6072,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,Z6888,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z423 1),Z4134,(R Z7740 u122 122),(R u1 Z423 1)⟩,⟨Z1452,(R Z5361 u86 86),Z1452,Z1452⟩,⟨Z2295,(R Z6260 u83 83),Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R Z7026 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z688,Z4514,Z688,Z688⟩,⟨(R Z1628 u24 24),(R (R Z5562 u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2543 49),(R Z6464 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3455,Z7146,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z787 79),Z4857,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1885,(R (R Z5779 u48 48) u112 112),Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6595,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3661,(R Z7430 u92 92),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,Z7475,(R u1 Z12 1)⟩,⟨Z1027,(R (R Z4937 u76 76) u86 86),Z1027,Z1027⟩,⟨(R u102 Z1968 102),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u40 Z2876 40),Z6654,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z250,Z3882,(R Z7673 u92 92),Z250⟩,⟨Z1292,Z5116,Z1292,Z1292⟩,⟨Z2152,Z6110,Z2152,Z2152⟩,⟨(R u63 Z3127 63),Z6936,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z481,(R Z4282 u86 86),Z7782,Z481⟩,⟨Z1502,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1502,Z1502⟩,⟨Z2355,(R Z6302 u92 92),Z2355,Z2355⟩,⟨(R u127 Z3263 127),Z7072,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z714,(R (R (R Z4658 u48 48) u106 106) u112 112),Z714,Z714⟩,⟨(R Z1737 u38 38),(R Z5632 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6520,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3521,(R (R Z7295 u83 83) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3747,(R (R Z7577 u92 92) u122 122),Z35⟩,⟨Z1084,(R (R (R Z4975 u48 48) u76 76) u112 112),Z1084,Z1084⟩,⟨Z2019,Z5882,Z2019,Z2019⟩,⟨(R Z2961 u122 122),(R Z6679 u116 116),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4006,Z7693,(R u15 Z309 15)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R Z5168 u48 48) u112 112),(R (R (R Z1336 u82 82) u92 92) u122 122),(R (R (R Z1336 u82 82) u92 92) u122 122)⟩,⟨Z2224,Z6146,Z2224,Z2224⟩,⟨Z3194,(R Z6977 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4356 u48 48) u112 112),(R Z7817 u122 122),(R u79 Z551 79)⟩,⟨Z1519,Z5462,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6339 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R Z7110 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4715 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1799,(R (R Z5698 u48 48) u112 112),Z1799,Z1799⟩,⟨(R u113 Z2727 113),Z6546,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3574,(R Z7349 u83 83),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R Z7626 u122 122),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5009 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2084,Z6050,Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R Z6700 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4074 u76 76),(R Z7724 u116 116),(R (R Z374 u4 4) u24 24)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5333 u86 86) u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2256,(R Z6168 u122 122),Z2256,Z2256⟩,⟨Z3223,Z6996,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4456 u48 48) u112 112),(R (R Z7852 u116 116) u122 122),(R u79 Z645 79)⟩,⟨(R Z1552 u86 86),(R (R Z5528 u48 48) u112 112),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2530 113),(R Z6439 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,Z7129,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z752 79),Z4816,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1824 40),Z5752,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2779 u38 38),(R Z6568 u122 122),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3632,(R (R Z7391 u83 83) u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3858,(R Z7646 u92 92),(R u1 Z199 1)⟩,⟨Z1262,(R Z5054 u76 76),Z1262,Z1262⟩,⟨Z2135,Z6082,Z2135,Z2135⟩,⟨Z3082,Z6895,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z440 65),Z4158,Z7746,(R u65 Z440 65)⟩,⟨Z1470,(R Z5367 u86 86),Z1470,Z1470⟩,⟨Z2312,(R Z6271 u83 83),Z2312,Z2312⟩,⟨(R u63 Z3244 63),(R Z7030 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z692,(R (R Z4538 u48 48) u112 112),Z692,Z692⟩,⟨(R u88 Z1646 88),(R Z5571 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2547 49),(R Z6476 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3462,Z7158,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4884 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1896 u38 38),Z5786,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6600 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3668,Z7434,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R Z7483 u116 116),(R u65 Z21 65)⟩,⟨(R Z1048 u17 17),(R (R Z4941 u76 76) u86 86),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R (R Z5848 u48 48) u106 106) u112 112),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6659,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3886,(R Z7678 u92 92),(R Z270 u38 38)⟩,⟨Z1298,Z5128,Z1298,Z1298⟩,⟨Z2156,Z6120,Z2156,Z2156⟩,⟨(R u127 Z3151 127),(R Z6943 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z502,(R Z4294 u86 86),(R Z7790 u122 122),Z502⟩,⟨Z1507,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1507,Z1507⟩,⟨(R (R Z2370 u38 38) u48 48),Z6310,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3268 63),(R Z7081 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z718,Z4676,Z718,Z718⟩,⟨(R Z1762 u106 106),(R (R Z5647 u48 48) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2664,Z6526,Z2664,Z2664⟩,⟨Z3536,(R (R Z7320 u83 83) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3765,Z7584,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1095 18),(R Z4981 u76 76),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R Z2027 u104 104),(R Z5943 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2976,Z6684,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z328 79),Z4026,Z7700,(R u79 Z328 79)⟩,⟨Z1341,(R (R Z5187 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2236,Z6151,Z2236,Z2236⟩,⟨Z3198,(R (R Z6981 u92 92) u122 122),Z3198,Z3198⟩⟩,⟨⟨(R Z562 u76 76),Z4400,(R Z7839 u122 122),(R Z562 u76 76)⟩,⟨Z1530,(R (R Z5495 u48 48) u112 112),Z1530,Z1530⟩,⟨(R u49 Z2511 49),(R Z6347 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R (R Z7115 u92 92) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z739 15),Z4722,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1809,Z5707,Z1809,Z1809⟩,⟨(R u113 Z2738 113),Z6551,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,(R Z7353 u83 83),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3823,(R Z7632 u122 122),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5017 u48 48) u76 76) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2105,Z6062,Z2105,Z2105⟩,⟨(R u127 Z3049 127),(R (R Z6706 u116 116) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u68 Z390 68),(R (R Z4096 u76 76) u106 106),(R Z7729 u122 122),(R u68 Z390 68)⟩,⟨Z1400,(R Z5341 u86 86),Z1400,Z1400⟩,⟨(R Z2263 u48 48),(R Z6244 u83 83),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3227,(R Z7000 u122 122),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z656 79),Z4470,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5538 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6448 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,(R Z7134 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z757 79),Z4827,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1832,Z5765,Z1832,Z1832⟩,⟨Z2790,Z6580,Z2790,Z2790⟩,⟨Z3639,(R Z7411 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3864,(R Z7650 u92 92),(R u1 Z213 1)⟩,⟨Z1268,(R Z5078 u86 86),Z1268,Z1268⟩,⟨Z2140,Z6088,Z2140,Z2140⟩,⟨Z3091,Z6899,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z449 65),Z4172,(R Z7756 u116 116),(R u65 Z449 65)⟩,⟨Z1480,(R Z5371 u86 86),Z1480,Z1480⟩,⟨Z2326,(R Z6276 u83 83),Z2326,Z2326⟩,⟨(R u127 Z3250 127),(R Z7034 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z697,Z4550,Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5582 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z6484 u92 92) u116 116),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3467,(R Z7162 u122 122),Z3467,Z3467⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4896,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u102 Z1905 102),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2846 127),Z6611,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3691,Z7440,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R (R Z7487 u116 116) u122 122),(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),(R (R Z4949 u76 76) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,(R (R Z5858 u48 48) u112 112),Z1977,Z1977⟩,⟨(R u49 Z2927 49),Z6667,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3971,(R (R Z7682 u92 92) u116 116),(R u102 Z277 102)⟩,⟨Z1304,(R (R Z5144 u48 48) u112 112),Z1304,Z1304⟩,⟨Z2198,Z6128,Z2198,Z2198⟩,⟨(R u127 Z3162 127),Z6961,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4302 u86 86),Z7804,(R (R Z509 u76 76) u106 106)⟩,⟨Z1511,(R Z5417 u86 86),Z1511,Z1511⟩,⟨Z2384,Z6327,Z2384,Z2384⟩,⟨(R u127 Z3291 127),Z7101,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z722,(R (R Z4694 u48 48) u112 112),Z722,Z722⟩,⟨Z1786,(R (R Z5659 u48 48) u112 112),Z1786,Z1786⟩,⟨(R Z2671 u20 20),(R Z6531 u122 122),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3543,(R (R Z7333 u83 83) u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3773,Z7593,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1153 u24 24),(R Z4989 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2037 40),Z6031,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2983,(R Z6690 u116 116),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4036 u48 48) u112 112),(R Z7709 u116 116),(R u79 Z340 79)⟩,⟨Z1355,(R Z5313 u86 86),Z1355,Z1355⟩,⟨Z2241,Z6156,Z2241,Z2241⟩,⟨Z3202,Z6986,Z3202,Z3202⟩⟩,⟨⟨(R Z589 u4 4),(R (R Z4408 u48 48) u112 112),(R Z7843 u116 116),(R Z589 u4 4)⟩,⟨Z1538,Z5509,Z1538,Z1538⟩,⟨(R u49 Z2519 49),Z6410,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3372,Z7119,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1814,(R (R Z5728 u48 48) u112 112),Z1814,Z1814⟩,⟨Z2750,(R Z6558 u116 116),Z2750,Z2750⟩,⟨Z3613,(R (R Z7359 u83 83) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3831,(R Z7637 u92 92),(R u68 Z174 68)⟩,⟨Z1235,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z1235,Z1235⟩,⟨Z2121,Z6067,Z2121,Z2121⟩,⟨(R u127 Z3057 127),(R Z6711 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R (R (R Z4108 u48 48) u76 76) u112 112),Z7736,Z406⟩,⟨Z1407,(R Z5350 u86 86),Z1407,Z1407⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6254 u83 83),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3233 63),(R Z7013 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4500 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5544 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6455 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,Z7140,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4845 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u68 Z1853 68),(R Z5771 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2801 u86 86),Z6588,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3645,(R Z7424 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3874,(R (R Z7657 u92 92) u116 116),(R u65 Z227 65)⟩,⟨Z1280,(R Z5087 u86 86),Z1280,Z1280⟩,⟨Z2144,Z6094,Z2144,Z2144⟩,⟨Z3096,(R Z6921 u83 83),Z3096,Z3096⟩⟩,⟨⟨Z459,Z4188,Z7761,Z459⟩,⟨Z1491,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1491,Z1491⟩,⟨Z2339,(R (R Z6283 u83 83) u116 116),Z2339,Z2339⟩,⟨(R u127 Z3254 127),(R Z7057 u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z705,(R (R Z4576 u48 48) u112 112),Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z6491 u92 92) u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3493,(R Z7166 u122 122),Z3493,Z3493⟩⟩,⟨⟨Z935,(R (R Z4905 u76 76) u86 86),Z935,Z935⟩,⟨Z1923,Z5825,Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R Z6618 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3697,Z7444,Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35355 ok35355)
