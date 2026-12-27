import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s38114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 882786896999645204) (lf 57349)) (node (lf 778263) (lf 1080963977066709046) (lf 778263) (lf 778263)) (node (lf 869299194305118368) (lf 7896026204447548293148) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274535) (lf 1062924286098661384) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740061028098481635332) (lf 3440961) (lf 129754720993336) (lf 9740061028098481635332)) (node (lf 101716168335497) (lf 1135026963804553306) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893198023) (lf 9298023796645367906344) (lf 13893198023) (lf 13893198023)) (node (lf 7584211023) (lf 1004418177033715754) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3260781) (lf 1062950674377408560) (lf 13892706439)) (node (lf 3959840787) (lf 7822284257551779889168) (lf 3959840787) (lf 3959840787)) (node (lf 119311307415701) (lf 8855274924974350483510) (lf 119311307415701) (lf 119311307415701)) (node (lf 138554908639444) (lf 630578717843881992) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 963870385950048390) (lf 107214061027352) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565532897448) (lf 1080963973643681816) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555816989) (lf 117661971955796) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653501) (lf 127552744914956) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1204359) (lf 3424537) (lf 111061815083046) (lf 1204359)) (node (lf 2214830097) (lf 102265521111098) (lf 2214830097) (lf 2214830097)) (node (lf 1459212463387459588) (lf 116558702215196) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642281) (lf 9932890132) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033385995) (lf 3195211) (lf 129755526299716) (lf 5033385995)) (node (lf 11745452171) (lf 819734300642705424) (lf 11745452171) (lf 11745452171)) (node (lf 47834460741651) (lf 9298140890235679752232) (lf 47834460741651) (lf 47834460741651)) (node (lf 70926084186217) (lf 101161445851192) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10805715081) (lf 3375481) (lf 1098993765584617520) (lf 10805715081)) (node (lf 7852236851) (lf 954842293893496848) (lf 7852236851) (lf 7852236851)) (node (lf 103367511432038939215151126) (lf 1080963974181027894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393833) (lf 9127559176) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1946378251) (lf 10939727896) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393243) (lf 13825064984) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827035) (lf 983136) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 7231952416195958210572) (lf 909407) (lf 909407)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 134151828045866) (lf 9463472261)) (node (lf 417827) (lf 13825761358) (lf 417827) (lf 417827)) (node (lf 127008023044231) (lf 981870487116922908) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 12348547128) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887580933094851559428) (lf 3424599) (lf 129756465823826) (lf 9887580933094851559428)) (node (lf 129754989936780) (lf 702640713149677584) (lf 129754989936780) (lf 129754989936780)) (node (lf 8043744303020015894674) (lf 7822284274044454305838) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 1004421477447696454) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 3473791) (lf 9002893914660080746552) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 819740897712504856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 981886981401952314) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615707) (lf 7969795155348894924808) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 981891931620196380) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 119854821228568) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 9298140914424935563348) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 9932865556) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 108863597101106) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 981897981551394894) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893197963) (lf 9297942731852075089960) (lf 13893197963) (lf 13893197963)) (node (lf 1639378441600868452) (lf 1826908) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1187981) (lf 3473761) (lf 7969885243834116915238) (lf 1187981)) (node (lf 1071961176664227982) (lf 7822203192758487072784) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672078421) (lf 954858784957300782) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867123) (lf 1044950569250971730) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 954848892909928580) (lf 837759150552727568) (lf 9002920942854914785348) (lf 954848892909928580)) (node (lf 3825655849) (lf 1134999473395925016) (lf 3825655849) (lf 3825655849)) (node (lf 51133398278219) (lf 963875879816708160) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019293) (lf 6789068428839538032652) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914386186389) (lf 92369916264488) (lf 103914386186389) (lf 103914386186389)) (node (lf 516155) (lf 8855193845887406506012) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 1135026961187274842) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 1098959680723877908) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 90119) (lf 3326221) (lf 945837291782946836) (lf 90119)) (node (lf 1319055) (lf 1135014320695902262) (lf 1319055) (lf 1319055)) (node (lf 1153027620231119008) (lf 9297978754052024352796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040927463) (lf 76972189679628) (lf 16040927463) (lf 16040927463))) (node (node (lf 756683911430455428) (lf 3547567) (lf 111063291478076) (lf 756683911430455428)) (node (lf 101166412513416) (lf 10939727968) (lf 101166412513416) (lf 101166412513416)) (node (lf 13893165199) (lf 119858042454056) (lf 13893165199) (lf 13893165199)) (node (lf 16175194343) (lf 107758515421232) (lf 16175194343) (lf 16175194343))) (node (node (lf 9346855575561) (lf 3375473) (lf 1044938474622779440) (lf 9346855575561)) (node (lf 133603213631667) (lf 864770301345923088) (lf 133603213631667) (lf 133603213631667)) (node (lf 972894631594852500) (lf 117659958689846) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147447) (lf 81372987424776) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 105564055535640) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 927843783054671896) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 14228062292) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975676) (lf 6789149493632830849036) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1335435) (lf 3391773) (lf 127554489745446) (lf 1335435)) (node (lf 4362346521) (lf 12886237248) (lf 4362346521) (lf 4362346521)) (node (lf 15369674949) (lf 131951865233436) (lf 15369674949) (lf 15369674949)) (node (lf 132506789388457) (lf 882786897200971796) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 3342667) (lf 118760544075846) (lf 11476770955)) (node (lf 15771984011) (lf 963849490866044944) (lf 15771984011) (lf 15771984011)) (node (lf 102158438002440724053245970) (lf 1080956277599633448) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323242032) (lf 891820484734795844) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 3422724115) (lf 3539321) (lf 127550328897584) (lf 3422724115)) (node (lf 7852204053) (lf 963849493148254224) (lf 7852204053) (lf 7852204053)) (node (lf 135804250415303) (lf 113262180548666) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077753) (lf 6789149491433807593480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107389979) (lf 756694358065217564) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 786456) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12986944728738600517664) (lf 16912449656) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105591) (lf 972854491500707852) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13153894448) (lf 13221601413)) (node (lf 1368103) (lf 14362894422) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 1080949679992864796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 14966816828) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206980094371930116) (lf 3359067) (lf 129756868477016) (lf 1206980094371930116)) (node (lf 91276186993368266130636814) (lf 6420223621556246741008) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1744981) (lf 864786794020339758) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 945866978798223434) (lf 7718199347) (lf 7718199347))) (node (node (lf 1677893651) (lf 89620667195420) (lf 1098979471933538360) (lf 1677893651)) (node (lf 135802102669491) (lf 85768349646872) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426865689) (lf 1080966173204283450) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599027) (lf 8560117987306438590472) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129505521677) (lf 89620667629596) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953559227) (lf 138546787385368) (lf 12953559227) (lf 12953559227)) (node (lf 1876131) (lf 1080980466855444564) (lf 1876131) (lf 1876131)) (node (lf 8658067553) (lf 6936723450620822208532) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 11946131506) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 1135020366734786638) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 8855256902879259574312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941739) (lf 15839518828) (lf 1941739) (lf 1941739))) (node (node (lf 1286285) (lf 3162467) (lf 9002857878166480322602) (lf 1286285)) (node (lf 35737416622097) (lf 8855220860888101011472) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610133) (lf 8855401021365870575662) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389599349) (lf 122610042765400) (lf 8389599349) (lf 8389599349))) (node (node (lf 116558702747780) (lf 927831143100301328) (lf 972885277826285636) (lf 116558702747780)) (node (lf 66524279136281) (lf 11677319192) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 1080969471202164800) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 8707529812508821061644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6936696433977169445004) (lf 13087653934) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564859) (lf 7084333436405832597532) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 1135039055815180400) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 828743701471100948) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286739) (lf 3457297) (lf 8707836061681529323540) (lf 286739)) (node (lf 1269903) (lf 927843788759089210) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 9297996768450533867548) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1004413776973873164) (lf 16040911047) (lf 16040911047))) (node (node (lf 92368641532038) (lf 3260741) (lf 129754989428796) (lf 92368641532038)) (node (lf 1044936279962468488) (lf 131952335061104) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532684431) (lf 138549740404776) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 1004413779524010034) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175837705) (lf 3539313) (lf 107758314094640) (lf 26939175837705)) (node (lf 1089973376620322978) (lf 117657408552976) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098997070629994644) (lf 138550679928886) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7986667575) (lf 91268592222216) (lf 7986667575) (lf 7986667575))) (node (node (lf 84626873552489231146975240) (lf 113262784528408) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665770) (lf 102262634922008) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12839492374438441861204) (lf 131955757547606) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056891) (lf 9002776796880513089548) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 97867943788586) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 981890282822516800) (lf 6510092321) (lf 6510092321)) (node (lf 47834057990151) (lf 9298086840443081441308) (lf 47834057990151) (lf 47834057990151)) (node (lf 131957033582760) (lf 1044916484390510612) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 11476885643) (lf 3490127) (lf 115462277578826) (lf 11476885643)) (node (lf 12684976269) (lf 1134986279256260624) (lf 12684976269) (lf 12684976269)) (node (lf 133605092925651) (lf 819750796135940142) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194349) (lf 1004418178778546244) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570453523) (lf 3391869) (lf 7305739413381651562546) (lf 5570453523)) (node (lf 11363716799950966112276) (lf 1080943082923098128) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9076798002144061571270) (lf 12483231802) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950943288) (lf 882780298319101960) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 878304192388087836) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 113256140750872) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 963883578008715342) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 97866467393556) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1006706695) (lf 3440943) (lf 14496235568) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 16107462768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081278475) (lf 9298239962830412316700) (lf 50033081278475) (lf 50033081278475)) (node (lf 9224444023324234301610) (lf 14966898758) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246859) (lf 3195229) (lf 16375513180) (lf 10537246859)) (node (lf 91277957943849737030778894) (lf 92368640737296) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369429) (lf 117659421818926) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662515) (lf 111057050501194) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677893637) (lf 1335363) (lf 7969876248729490063420) (lf 1677893637)) (node (lf 135801968418983) (lf 783718697226534936) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900403601495457816) (lf 119859653066816) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16846315739) (lf 7969903241739952013320) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 783718705078321192) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091067) (lf 6420223628153316507676) (lf 16980091067) (lf 16980091067)) (node (lf 1892515) (lf 981902374564741206) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 828743699055116308) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 103366441533496) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 117658683703382) (lf 57727649128487) (lf 57727649128487)) (node (lf 13624713357) (lf 7822257249148155150376) (lf 13624713357) (lf 13624713357)) (node (lf 1974509) (lf 909818390569893926) (lf 1974509) (lf 1974509))) (node (node (lf 5301985295) (lf 3309923) (lf 846777889042399280) (lf 5301985295)) (node (lf 62126769446953) (lf 819734303461523472) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135043605) (lf 1080959575597514798) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389332) (lf 1099000919121363032) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3691175955) (lf 89619862126608) (lf 9002984000946279481426) (lf 3691175955)) (node (lf 3825541145) (lf 95663954444312) (lf 3825541145) (lf 3825541145)) (node (lf 138003407790235) (lf 9298239982621621616704) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 101164465455116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 846764701413179532) (lf 107214061633582) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 96716463925156082222497824) (lf 783712103512260636) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443613413) (lf 9127583752) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 7231970434992514236436) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 97867675353126) (lf 1204357)) (node (lf 1564815) (lf 981891933633462330) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 864776896805077020) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1004421473555382284) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812045835) (lf 3211591) (lf 115461874925636) (lf 1812045835)) (node (lf 58827831894059) (lf 138549404860536) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174932113) (lf 954855488033030184) (lf 16174932113) (lf 16174932113)) (node (lf 8855513644349823500462) (lf 1099000916571226162) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956877) (lf 3277173) (lf 108857825738800) (lf 9731956877)) (node (lf 4094107699) (lf 9664659472) (lf 4094107699) (lf 4094107699)) (node (lf 48934106488855) (lf 981884782378696758) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 107761266884616) (lf 16577781975) (lf 16577781975))) (node (node (lf 84628054252200188107210760) (lf 119859854393368) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399648923) (lf 105559559241752) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 131956025983066) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 945832893065068556) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 111062083518506) (lf 4630585349)) (node (lf 105563922071696) (lf 105564055994432) (lf 105563922071696) (lf 105563922071696)) (node (lf 12027736550504384708614) (lf 954848890963263516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 516144) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3227987) (lf 129755928952906) (lf 1155085)) (node (lf 12617859212) (lf 6862891436130552741904) (lf 12617859212) (lf 12617859212)) (node (lf 133605361377491) (lf 837765196256067630) (lf 133605361377491) (lf 133605361377491)) (node (lf 17248952557) (lf 122608700588100) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161191059) (lf 3359103) (lf 8560136028093227171896) (lf 14161191059)) (node (lf 65424633258023) (lf 9298239956233342550032) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 954865383637680186) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955257345633878072) (lf 1044909887320358920) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550627467) (lf 13087506460) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 116556286296088) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 8043744303011894837332) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 108861583835156) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617434119) (lf 3211569) (lf 16375513136) (lf 2617434119)) (node (lf 100616656707719) (lf 983107) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519691862294538) (lf 95668786282536) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 14966997074) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731940485) (lf 3318163) (lf 828753594659766310) (lf 9731940485)) (node (lf 131403384938639) (lf 9297915697060171284496) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 11677925422) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 1099000918181838922) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980732527781374738436) (lf 89619861536784) (lf 1098981670956793916) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 954855485616750616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564376788) (lf 138551351017536) (lf 14564376788) (lf 14564376788)) (node (lf 16846119099) (lf 9002983960264349253640) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 11275624488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472861) (lf 92369446043676) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 1080983764853325914) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 945837291111579668) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 22541666230281) (lf 3522875) (lf 115461069619256) (lf 22541666230281)) (node (lf 31339370061833) (lf 119859854442586) (lf 31339370061833) (lf 31339370061833)) (node (lf 129755929673868) (lf 7822284270745919422504) (lf 129755929673868) (lf 129755929673868)) (node (lf 2072813) (lf 1062940778773078054) (lf 2072813) (lf 2072813))) (node (node (lf 13892722831) (lf 3309929) (lf 945857082320945200) (lf 13892722831)) (node (lf 11216124826914795094032) (lf 837748701971038224) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704470319301) (lf 9298239972726016966702) (lf 134704470319301) (lf 134704470319301)) (node (lf 138554908754148) (lf 1062977062656868447) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14429642899) (lf 107212048367632) (lf 1098997064119582808) (lf 14429642899)) (node (lf 66524816023593) (lf 837769590141796376) (lf 66524816023593) (lf 66524816023593)) (node (lf 1126021967331803290) (lf 13825212494) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139105067245757) (lf 111060070252556) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221207) (lf 963870386754863158) (lf 221207) (lf 221207)) (node (lf 96718788228421268019740704) (lf 6863008536317934354460) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 1004418174752014344) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 846758099980615700) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3195149) (lf 9002893894868871446548) (lf 90117)) (node (lf 86441664369572614215221262) (lf 1080971125167358006) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151800) (lf 8043600157037493141532) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 666609717040283660) (lf 7986798663) (lf 7986798663))) (node (node (lf 9740061028098951421956) (lf 3473729) (lf 134152767569976) (lf 9740061028098951421956)) (node (lf 128105521160359) (lf 1135026965952036954) (lf 128105521160359) (lf 128105521160359)) (node (lf 16040714443) (lf 113260972589096) (lf 16040714443) (lf 16040714443)) (node (lf 7584210991) (lf 122606955757610) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 3309933) (lf 1098979471933243440) (lf 13892968591)) (node (lf 7718002739) (lf 7896071233846752313360) (lf 7718002739) (lf 7718002739)) (node (lf 134704738771093) (lf 105565330604086) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 6789032397843495747592) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 107214597963800) (lf 13745439023113) (lf 13745439023113)) (node (lf 12886417590) (lf 100063611633688) (lf 12886417590) (lf 12886417590)) (node (lf 68725718605909) (lf 119860995244116) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 129751768203276) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335431) (lf 3490073) (lf 115459861659686) (lf 1335431)) (node (lf 4362346525) (lf 107214866939962) (lf 4362346525) (lf 4362346525)) (node (lf 1459221259480481796) (lf 117658213859356) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282160193960349040680) (lf 14966489108) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033517067) (lf 3244363) (lf 134153572876356) (lf 5033517067)) (node (lf 15772016811) (lf 837748699420622864) (lf 15772016811) (lf 15772016811)) (node (lf 63227757748243) (lf 1080956277062631464) (lf 63227757748243) (lf 63227757748243)) (node (lf 62129722695729) (lf 122607895281720) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 720655664502898824) (lf 3424633) (lf 118753430536240) (lf 720655664502898824)) (node (lf 7852154901) (lf 9298113855443775946768) (lf 7852154901) (lf 7852154901)) (node (lf 119311441748167) (lf 9298239977124063477814) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393817) (lf 127552476479496) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3959660571) (lf 13087211544) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 14227767320) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 16912449632) (lf 1827031) (lf 1827031)) (node (lf 909375) (lf 828739303424589836) (lf 909375) (lf 909375)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 11945787440) (lf 10000343173)) (node (lf 1368227) (lf 13826023502) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442498) (lf 8855419025868775440412) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846266603) (lf 12819300408) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206973497100812292) (lf 3211609) (lf 134154512400466) (lf 1206973497100812292)) (node (lf 15839232140) (lf 8855139796094808195088) (lf 15839232140) (lf 15839232140)) (node (lf 8929188018558074372242) (lf 7896071250339426730030) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 108858027245638) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 3506559) (lf 8560262128882793775160) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 864776894657298456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882073) (lf 1080966172667281466) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615675) (lf 6936804508817045258248) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069845) (lf 89620667432988) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389140541) (lf 1135026961187029016) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 1080980466318442580) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 127553281785876) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 111062620389426) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 113260637192270) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772377291) (lf 7084369471799921393704) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091627) (lf 15570108511) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537246853) (lf 3490145) (lf 9002956955159259398182) (lf 10537246853)) (node (lf 35737416622121) (lf 7895990169053459496976) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133264076821) (lf 8855392014166615818286) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131123) (lf 1062964968028889170) (lf 8121131123) (lf 8121131123))) (node (node (lf 116558702747794) (lf 864780748316999696) (lf 7969939303522319876164) (lf 116558702747794)) (node (lf 3825655833) (lf 819750793317302296) (lf 3825655833) (lf 3825655833)) (node (lf 67626206978123) (lf 8855401031261475225664) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889558125) (lf 7453151215494289850380) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88521223348365) (lf 1080956280485314600) (lf 88521223348365) (lf 88521223348365)) (node (lf 516151) (lf 756690507358601244) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 131949449314400) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 6936804515414115024916) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155655) (lf 3375377) (lf 9002956945263654748180) (lf 155655)) (node (lf 1564833) (lf 864793393975787578) (lf 1564833) (lf 1564833)) (node (lf 1597507) (lf 102265050841116) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 1004403881369075724) (lf 16577798375) (lf 16577798375))) (node (node (lf 79174032212100) (lf 3178821) (lf 115461338054716) (lf 79174032212100)) (node (lf 127555698237606) (lf 13087211616) (lf 127555698237606) (lf 127555698237606)) (node (lf 16040714383) (lf 11275075624) (lf 16040714383) (lf 16040714383)) (node (lf 16175194319) (lf 6376095792) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175854093) (lf 3457393) (lf 1098981670956531760) (lf 26939175854093)) (node (lf 133602945163411) (lf 9298023783451228373008) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098997070630109332) (lf 12214599734) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986896983) (lf 666607514862911496) (lf 7986896983) (lf 7986896983))) (node (node (lf 48929945329673) (lf 107215269134360) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064487979) (lf 981886979388424216) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555767837) (lf 138552693194836) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606910140) (lf 7748380185467472363532) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1597579) (lf 3440925) (lf 129753513033766) (lf 1597579)) (node (lf 6509830169) (lf 13087801408) (lf 6509830169) (lf 6509830169)) (node (lf 14295801989) (lf 10469965852) (lf 14295801989) (lf 14295801989)) (node (lf 131957033582820) (lf 909808494965243924) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624254603) (lf 3359055) (lf 13288308806) (lf 13624254603)) (node (lf 102816082649227) (lf 79171279847440) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 9298239969427482083368) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323209264) (lf 909834883244310596) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 5570207763) (lf 3187075) (lf 134148203970608) (lf 5570207763)) (node (lf 7852236821) (lf 981863890047156240) (lf 7852236821) (lf 7852236821)) (node (lf 119311441649815) (lf 119859250413626) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305946681) (lf 7748398197666958622728) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85232590957988797898440714) (lf 819744752848519196) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150620029098) (lf 16107044888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537184) (lf 8043735292514105196622) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 91269397528596) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221666949) (lf 3309867) (lf 13288128560) (lf 13221666949)) (node (lf 30239724216359) (lf 14631329882) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 85769960816668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 13154115652) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720907) (lf 3391835) (lf 134154915053656) (lf 86321394720907)) (node (lf 91277957943850287122169894) (lf 6715371526736136437776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51133264076883) (lf 9298023799943902789678) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577896691) (lf 1004418179181199434) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329107) (lf 92369916026920) (lf 8707908139066776682552) (lf 1946329107)) (node (lf 101717107859607) (lf 1080949679992307736) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769369) (lf 113262583201856) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599019) (lf 9002839845076273135624) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 107212853674012) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187741) (lf 131949449314328) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 9298239993616737894484) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 765693303735009300) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 127555295051826) (lf 11208417415)) (node (lf 1384489) (lf 1135020368882270286) (lf 1384489) (lf 1384489)) (node (lf 1663173) (lf 819747499211669544) (lf 1663173) (lf 1663173)) (node (lf 16175177957) (lf 16375513183) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 3195235) (lf 9002956957358282653738) (lf 1171471)) (node (lf 62126769446959) (lf 783705508053106704) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045637) (lf 963865985822670894) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131093) (lf 1044953867785855064) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237015) (lf 954852740864573456) (lf 9002983993249698086980) (lf 1237015)) (node (lf 4362543145) (lf 927837185984806936) (lf 4362543145) (lf 4362543145)) (node (lf 104576584825608357357895706) (lf 105561170116672) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 91268860657676) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 720662262378037388) (lf 95668451147822) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564855) (lf 95667980976156) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 122607492390962) (lf 15906709733) (lf 15906709733)) (node (lf 3260675) (lf 8560117993903508357140) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490065) (lf 9002983966861419020308) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 927848738104918074) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 105563585773596) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 945832893937762316) (lf 16040911015) (lf 16040911015))) (node (node (lf 92368641532036) (lf 3293509) (lf 134153036005436) (lf 92368641532036)) (node (lf 127555698237576) (lf 131954482544752) (lf 127555698237576) (lf 127555698237576)) (node (lf 8781650092016033906830) (lf 927833888658145320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1004418177570586674) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035172900632860393480) (lf 3178869) (lf 1098986069003108400) (lf 10035172900632860393480)) (node (lf 1089971177395601554) (lf 119856431841296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1761367) (lf 927841585239539766) (lf 1761367) (lf 1761367)) (node (lf 113038991888536552793096246) (lf 9127198728) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 84628054144109948558278664) (lf 116561319460888) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 94905178124558541550665754) (lf 12885426200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 14362280022) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056887) (lf 828739301008605196) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3408159) (lf 101166478721066) (lf 1089541)) (node (lf 10805813393) (lf 105564055797824) (lf 10805813393) (lf 10805813393)) (node (lf 12027736550504854511682) (lf 8043735265026314502172) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131957033566376) (lf 11140849702) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 13624369291) (lf 3539279) (lf 118760812511306) (lf 13624369291)) (node (lf 15906349227) (lf 6198808649475800924176) (lf 15906349227) (lf 15906349227)) (node (lf 118211795902611) (lf 819750797746552878) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194345) (lf 972885278027612228) (lf 16175194345) (lf 16175194345))) (node (node (lf 10134659219) (lf 3416479) (lf 846774592655032370) (lf 10134659219)) (node (lf 1387172460931514388) (lf 79172891050000) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 8191327264458147414166) (lf 138550948364346) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950812216) (lf 909801896485978120) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698127515) (lf 864780749122306076) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 113257751363608) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 981897974907617358) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 101165002326036) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1543577607) (lf 3457327) (lf 753712) (lf 1543577607)) (node (lf 100617059377319) (lf 16107724912) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519692063694914) (lf 1134992876326813724) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941613) (lf 13556768842) (lf 1941613) (lf 1941613))) (node (node (lf 10537246859) (lf 3244381) (lf 129757942218856) (lf 10537246859)) (node (lf 96218744414351) (lf 756683908678221840) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 119858445107246) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 122609103241290) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704458261) (lf 113260637044803) (lf 9002893916859104002108) (lf 5704458261)) (node (lf 7010591510958326464662) (lf 837761893560287256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564376788) (lf 12885688384) (lf 14564376788) (lf 14564376788)) (node (lf 16846315707) (lf 7969939270536971042824) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 837761900606865448) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021021) (lf 6715371533333206204444) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 1080981565830070358) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 846758097833033748) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1122313) (lf 3391803) (lf 107764488110136) (lf 1122313)) (node (lf 31338833174537) (lf 117660831187030) (lf 31338833174537) (lf 31338833174537)) (node (lf 1941701) (lf 837761896110571560) (lf 1941701) (lf 1941701)) (node (lf 16980484325) (lf 972868785353195558) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956875) (lf 3342691) (lf 882806686598234160) (lf 9731956875)) (node (lf 62125695639569) (lf 819734305072136208) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311307530437) (lf 95665565466670) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576213) (lf 127550328922204) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691175943) (lf 107212048171024) (lf 1098993765584699474) (lf 3691175943)) (node (lf 8120639529) (lf 1080959575597105176) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967331868874) (lf 1135012667536113728) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 114852675792889672121417788) (lf 103363488743436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270363) (lf 878304194132918326) (lf 270363) (lf 270363)) (node (lf 96718788228421268288241712) (lf 8855220867485170778140) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676933) (lf 14966390792) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 7453331363877431509012) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 101166210285606) (lf 1335429)) (node (lf 8191210140627507527822) (lf 107214866743354) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728707) (lf 8855301932278463594524) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 76972190040076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 3227975) (lf 118760409858116) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 702640708586242064) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1974417) (lf 9298113868637915480104) (lf 1974417) (lf 1974417)) (node (lf 1974385) (lf 882806688410271800) (lf 1974385) (lf 1974385))) (node (node (lf 9731956873) (lf 3309941) (lf 1098989367538040880) (lf 9731956873)) (node (lf 3825623061) (lf 138548129792016) (lf 3825623061) (lf 3825623061)) (node (lf 65426781003799) (lf 1080963973644025910) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781943) (lf 111059801817096) (lf 16577781943) (lf 16577781943))) (node (node (lf 84628054252200188107194376) (lf 10939531288) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001394393267) (lf 1080969471201902616) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 14630715482) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 1062926485121531916) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 118758665027626) (lf 1409392645)) (node (lf 1335331) (lf 105561169879104) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 9298113862040845713436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 778288) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559947) (lf 3277139) (lf 134153975529546) (lf 15944059559947)) (node (lf 15839232170) (lf 7084252365015470014480) (lf 15839232170) (lf 15839232170)) (node (lf 120410953375891) (lf 9297996778346138517550) (lf 120410953375891) (lf 120410953375891)) (node (lf 17248952553) (lf 1044942872669577284) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013723795) (lf 3383707) (lf 8707709980683172020280) (lf 12013723795)) (node (lf 65424633159703) (lf 1134986279257047056) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 963872581281824826) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 1062924286098276360) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 927831143905607708) (lf 14698111115) (lf 14698111115)) (node (lf 4094124061) (lf 117654187327512) (lf 4094124061) (lf 4094124061)) (node (lf 942183) (lf 963886874932985940) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 111060607123476) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764917767) (lf 3244337) (lf 101167015591986) (lf 4764917767)) (node (lf 127005875314855) (lf 1597560) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233317385788735498) (lf 783718700582027304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639371844329750628) (lf 14496292952) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9731940485) (lf 3375457) (lf 891803990382477350) (lf 9731940485)) (node (lf 855780147877691534) (lf 6715398548333900709904) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 46734814781461) (lf 138550143057966) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 1004421478253002834) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670547) (lf 734172510832263184) (lf 7453376426261984362564) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 92365419511832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777878) (lf 927847084408291392) (lf 1777878) (lf 1777878)) (node (lf 9298289549712696230074) (lf 8707908112678497615880) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663780156267462668) (lf 11274838056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 7822176177757792567324) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 119854821277786) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 972858889278455828) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 118759604551736) (lf 79790579942186610048679940)) (node (lf 57728186064937) (lf 1080983768276009050) (lf 57728186064937) (lf 57728186064937)) (node (lf 1695823) (lf 864783493874843688) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1004400584847409194) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 3178861) (lf 972878680487821360) (lf 11745222795)) (node (lf 11216124835161333628944) (lf 837748703581650960) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 117112149942421) (lf 1135002771931463726) (lf 117112149942421) (lf 117112149942421)) (node (lf 138554908754132) (lf 76974940848136) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 12282159239) (lf 1134996725959720976) (lf 8707908156658962727000) (lf 12282159239)) (node (lf 66524816023577) (lf 864791188308672536) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 131955220676686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180221) (lf 115458116829196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 221199) (lf 981891933365026870) (lf 221199) (lf 221199)) (node (lf 106115557171361) (lf 100066027552796) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449944167) (lf 972852292678778888) (lf 7449944167) (lf 7449944167)) (node (lf 3227913) (lf 9002857866071852417044) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 7969903248337021779988) (lf 155653)) (node (lf 1319067) (lf 107214598504502) (lf 1319067) (lf 1319067)) (node (lf 9445602264933595545760) (lf 819740900531290140) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986798631) (lf 9396019212) (lf 7986798631) (lf 7986798631))) (node (node (lf 92918464454791) (lf 3506497) (lf 107764756545596) (lf 92918464454791)) (node (lf 128104447402121) (lf 131952334995552) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893197967) (lf 116559507521576) (lf 13893197967) (lf 13893197967)) (node (lf 7449731119) (lf 1062942977796333610) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 3342701) (lf 972880879511109680) (lf 7600842263877932630150)) (node (lf 92487031319406406267060242) (lf 864770299735310352) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 134704470204565) (lf 864791192066850870) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147507) (lf 7748263089678137262088) (lf 8121147507) (lf 8121147507))) (node (node (lf 48929945346069) (lf 102265520603160) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416630952) (lf 864793387331960856) (lf 12416630952) (lf 12416630952)) (node (lf 51133398294557) (lf 14227865684) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975724) (lf 134149814779916) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597575) (lf 3244315) (lf 118758396592166) (lf 1597575)) (node (lf 6509830173) (lf 1135009371618508858) (lf 6509830173) (lf 6509830173)) (node (lf 11953940565910645915652) (lf 119857237147676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004648) (lf 747678908379611156) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9597722763) (lf 3260747) (lf 111063962566726) (lf 9597722763)) (node (lf 12550758539) (lf 864770297587499024) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222141603906) (lf 92367030583336) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242088) (lf 1004418178241675324) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1204243) (lf 3449251) (lf 1044953867785797680) (lf 1204243)) (node (lf 4094107669) (lf 963849491537641488) (lf 4094107669) (lf 4094107669)) (node (lf 135804250415315) (lf 105565599039546) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440295513) (lf 129751499767816) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6107144219) (lf 138549404860440) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 14362001432) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 16107110512) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 8560117989505461846028) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 12348489776) (lf 13221568645)) (node (lf 1400995) (lf 14228414548) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 981870488727535644) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726059) (lf 12348809272) (lf 15906726059) (lf 15906726059))) (node (node (lf 1206980094371930122) (lf 3277145) (lf 14496268376) (lf 1206980094371930122)) (node (lf 1433647) (lf 702640714760290320) (lf 1433647) (lf 1433647)) (node (lf 8929206032956583854226) (lf 864786792409727022) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896979) (lf 122608834805830) (lf 7986896979) (lf 7986896979))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 8707836081472738623544) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 10469212184) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 102262635233338) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255332443) (lf 7969822176946659196936) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129237069837) (lf 107212853477404) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311901) (lf 131948912312344) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 116556286394452) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 129752305074196) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3506485) (lf 115460666966066) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 113262784675918) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504331) (lf 100066832859176) (lf 14698504331) (lf 14698504331)) (node (lf 16175177963) (lf 15571083368) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537246853) (lf 3514795) (lf 909820588183650346) (lf 10537246853)) (node (lf 26941189333009) (lf 8043564121643404345360) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327403610181) (lf 954858786567913518) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566579) (lf 1099000918718709842) (lf 8389566579) (lf 8389566579))) (node (node (lf 116558232961156) (lf 10939924496) (lf 945863680062013508) (lf 116558232961156)) (node (lf 8120639543) (lf 837765192095219736) (lf 8120639543) (lf 8120639543)) (node (lf 51133398212635) (lf 963875881427320896) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 7748299120674179547148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914654638229) (lf 1134999476013858856) (lf 103914654638229) (lf 103914654638229)) (node (lf 516143) (lf 9297915703657241051164) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 1135039055815114848) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 7231952420594004721684) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286727) (lf 3408145) (lf 972858889547218964) (lf 286727)) (node (lf 1826977) (lf 12483584058) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 837755299040804892) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 882782499154460684) (lf 15638257863) (lf 15638257863))) (node (node (lf 756683911430455428) (lf 3195205) (lf 118759872987196) (lf 756683911430455428)) (node (lf 127554691580040) (lf 138549404860512) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405532717255) (lf 131952670539816) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 882803389875388466) (lf 16175194287) (lf 16175194287))) (node (node (lf 26939175854089) (lf 3482023) (lf 945863679390810160) (lf 26939175854089)) (node (lf 133603213598867) (lf 113259361976336) (lf 133603213598867) (lf 133603213598867)) (node (lf 9002984002601856041108) (lf 131953610063926) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986896951) (lf 7748299118475156291592) (lf 7986896951) (lf 7986896951))) (node (node (lf 48932092846101) (lf 1335320) (lf 48932092846101) (lf 48932092846101)) (node (lf 67623924949035) (lf 102261024309272) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057693) (lf 119861129461846) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703804) (lf 9002758782482003574796) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335443) (lf 3490077) (lf 134151559610406) (lf 1335443)) (node (lf 4362346513) (lf 927847087293972544) (lf 4362346513) (lf 4362346513)) (node (lf 1026937276495052932) (lf 138548935098396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1080992019110461608) (lf 945837291984273428) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476787339) (lf 3408207) (lf 129755660517446) (lf 11476787339)) (node (lf 129204361715851) (lf 1080943082922508304) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020456222074355730) (lf 1134999473396580392) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132188991536) (lf 1004413780731969604) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 5570224147) (lf 3219847) (lf 1062977062656868400) (lf 5570224147)) (node (lf 1387141674337452052) (lf 981863891657768976) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 135804116164807) (lf 12483035194) (lf 135804116164807) (lf 135804116164807)) (node (lf 66527500640313) (lf 828737101985349640) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361555) (lf 878301993364799516) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 983064) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695200) (lf 954876377143345230) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 93468420816916) (lf 2105567) (lf 2105567)))) (node (node (node (lf 882786900221427845) (lf 3326251) (lf 13556596784) (lf 882786900221427845)) (node (lf 88858040197222780681601030) (lf 1335392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1134992876326617116) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 14966882372) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940491) (lf 3490139) (lf 15570108508) (lf 9731940491)) (node (lf 91277957943850287122169870) (lf 6862945479326081286160) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972369477) (lf 113261375242286) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846332147) (lf 972888576562495562) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946361877) (lf 105564055560256) (lf 9003056044246666379320) (lf 1946361877)) (node (lf 135802102669479) (lf 85769960259608) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987498068) (lf 116561118134336) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16980599003) (lf 7969840191345168711688) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 1134996726765027356) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472891) (lf 1135039055815114776) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 1135023662652391508) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 6936741465019331723284) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355901063) (lf 3506487) (lf 129754318340146) (lf 13355901063)) (node (lf 31339370061863) (lf 116561319559252) (lf 31339370061863) (lf 31339370061863)) (node (lf 1941707) (lf 7084387486198430908456) (lf 1941707) (lf 1941707)) (node (lf 16980517101) (lf 16376389748) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154255887) (lf 3228003) (lf 828760191729549360) (lf 3154255887)) (node (lf 62125695688721) (lf 9297942718657935556624) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995510293) (lf 981880382721572910) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566565) (lf 1062968266563772504) (lf 8389566565) (lf 8389566565))) (node (node (lf 3691192343) (lf 963859940119330832) (lf 1098986069003305028) (lf 3691192343)) (node (lf 4362543129) (lf 954858784151683096) (lf 4362543129) (lf 4362543129)) (node (lf 138003407855819) (lf 1135012667535917120) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 9395634188) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 846764701413228684) (lf 107214061436974) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564847) (lf 7600842270470639566876) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 630578720997998600) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 8707691946493453205524) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 1098959680724238356) (lf 1106053)) (node (lf 1826971) (lf 954865386523361338) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 7822284264148849655836) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1004418175020449804) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3342661) (lf 108864805060676) (lf 1138699)) (node (lf 1400875) (lf 1135039058432458864) (lf 1400875) (lf 1400875)) (node (lf 1974479) (lf 7896161319033439420456) (lf 1974479) (lf 1974479)) (node (lf 16040911023) (lf 97862910967858) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035244966473436872716) (lf 3195253) (lf 945864778902454320) (lf 10035244966473436872716)) (node (lf 1089973376418857106) (lf 9664462864) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48934106587207) (lf 963870382258569270) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 97865662087176) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252200188107210772) (lf 117658683621400) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 954868679756480536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492372788973043740) (lf 138552827412566) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056879) (lf 882782497342357516) (lf 1056879) (lf 1056879)))) (node (node (node (lf 872488965) (lf 3440927) (lf 103365502009386) (lf 872488965)) (node (lf 12953329821) (lf 1080969474624847936) (lf 12953329821) (lf 12953329821)) (node (lf 12027664488512300269574) (lf 954848889352650780) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 14966636582) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3162451) (lf 13556744266) (lf 13624500363)) (node (lf 15906201741) (lf 6420169578360718196752) (lf 15906201741) (lf 15906201741)) (node (lf 133605361361107) (lf 9297978763947629002798) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303419347177) (lf 1004421477313478724) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10403094675) (lf 3506557) (lf 9002857882564526833714) (lf 10403094675)) (node (lf 1499191) (lf 1134986279256850448) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 927843784262795322) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643491687329514818043960) (lf 972852292208689160) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627475) (lf 10469269532) (lf 12550627475) (lf 12550627475)) (node (lf 4362575931) (lf 116554675683352) (lf 4362575931) (lf 4362575931)) (node (lf 942181) (lf 113257751511118) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 103364025614356) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 15570108464) (lf 2617319431)) (node (lf 96218610196615) (lf 983075) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175256455500754599946) (lf 6715398561528040243240) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930667) (lf 14966931530) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1155211) (lf 3277149) (lf 134155988795496) (lf 1155211)) (node (lf 131403384971431) (lf 8855193839290336739344) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045651) (lf 11677728814) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 1062960569982378058) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946329093) (lf 10939531331) (lf 8560262131081817030716) (lf 1946329093)) (node (lf 9076653869361651925158) (lf 864783491727163416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564376788) (lf 131954281152576) (lf 14564376788) (lf 14564376788)) (node (lf 16846250203) (lf 9002956938666584981512) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 864783498371137576) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559197) (lf 6862945485923151052828) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 1135024762163822678) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 882786895388868628) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13745036271623) (lf 3440955) (lf 108863999754296) (lf 13745036271623)) (node (lf 57728185999399) (lf 1135024764781297750) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613965) (lf 837761897721184296) (lf 1613965) (lf 1613965)) (node (lf 16980484325) (lf 1004421475300212774) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956871) (lf 3178857) (lf 891813885987192880) (lf 9731956871)) (node (lf 62126769446929) (lf 9297978747454954586128) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704738771155) (lf 1135002771931267118) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461525) (lf 129749620613212) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838921751) (lf 1080953530431176720) (lf 1044953867785830488) (lf 5838921751)) (node (lf 8120639513) (lf 95665565057048) (lf 8120639513) (lf 8120639513)) (node (lf 999919527894007962) (lf 116562057658446) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 114852675792886373586534460) (lf 107761535320076) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270359) (lf 864791194952532022) (lf 270359) (lf 270359)) (node (lf 96718788228421268288241696) (lf 783712105122873372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 882780300131205128) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 7748479269057321205780) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 103365233573926) (lf 1597573)) (node (lf 1318945) (lf 1080966176089964602) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 864776898415689756) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1044912086343999500) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3293511) (lf 13154091076) (lf 5033271307)) (node (lf 10994736881380117200906) (lf 756683904919994384) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16107815056) (lf 981877084186689576) (lf 16107815056) (lf 16107815056)) (node (lf 62129856946281) (lf 1004413779926663224) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731940489) (lf 3252619) (lf 972892974139195440) (lf 9731940489)) (node (lf 7852204083) (lf 954842292282884112) (lf 7852204083) (lf 7852204083)) (node (lf 65426780905495) (lf 100063611977782) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 115457848393736) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 13087014936) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 105561169854488) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 138553095848026) (lf 778327) (lf 778327)) (node (lf 974959) (lf 1098955282677366796) (lf 974959) (lf 974959)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 11409260586) (lf 4630618117)) (node (lf 319523) (lf 107215269593152) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 8043744272225569259548) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 11946156082) (lf 8255266891) (lf 8255266891))) (node (node (lf 15944059559941) (lf 3342675) (lf 118761349382226) (lf 15944059559941)) (node (lf 15839084684) (lf 85771570872336) (lf 15839084684) (lf 15839084684)) (node (lf 133605092909203) (lf 105564793733166) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011731837160) (lf 1062957271447494724) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 3408255) (lf 9002857885863061717048) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 756690501989793816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 963872582892437562) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615731) (lf 1098953083654111240) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698373275) (lf 963859940924637212) (lf 14698373275) (lf 14698373275)) (node (lf 8389107771) (lf 1080981565829988376) (lf 8389107771) (lf 8389107771)) (node (lf 942187) (lf 981901273442500692) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 115458653700116) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4765048839) (lf 3162419) (lf 103366038880306) (lf 4765048839)) (node (lf 100617059360903) (lf 16912769148) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698537163) (lf 8855220874082240544808) (lf 14698537163) (lf 14698537163)) (node (lf 1639378441600868458) (lf 14967046232) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10537279629) (lf 3408225) (lf 8560118003799113007142) (lf 10537279629)) (node (lf 1071961176664260774) (lf 7084333429808762830864) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158293) (lf 927837187193028654) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 115455097012306) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 756694357259911184) (lf 7969903274725300846660) (lf 117108525670533)) (node (lf 1515577) (lf 1080956277062172696) (lf 1515577) (lf 1515577)) (node (lf 1777876) (lf 8855392024062220468288) (lf 1777876) (lf 1777876)) (node (lf 2072701) (lf 81373255860236) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736230924) (lf 13087604776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1135012671898730652) (lf 8043537106642709839900) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 1135026961187078234) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 81370034864148) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9739988966106397196292) (lf 3375425) (lf 12348784696) (lf 9739988966106397196292)) (node (lf 57727649128457) (lf 119857707155546) (lf 57727649128457) (lf 57727649128457)) (node (lf 12322920488879339945998) (lf 8855301938875533361192) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211051) (lf 1004410480452206634) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706443) (lf 3195245) (lf 101161244229680) (lf 13892706443)) (node (lf 1466419) (lf 9297996761853464100880) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 102266795671606) (lf 134704470319253) (lf 134704470319253)) (node (lf 134706416615636) (lf 6124949611188743929864) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14429642887) (lf 89620666875928) (lf 9003074076237361938520) (lf 14429642887)) (node (lf 66524279021593) (lf 12214255640) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555817045) (lf 13825409102) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719085) (lf 118756651761676) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778267) (lf 100066497658934) (lf 778267) (lf 778267)) (node (lf 141300197728441) (lf 7600878299267658596380) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986815079) (lf 74773166784520) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 7748515297854340235284) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 286725) (lf 3293453) (lf 7969939277134040809492) (lf 286725)) (node (lf 1319063) (lf 1135007172595253302) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151776) (lf 8855256896282189807644) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 14966423564) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454789) (lf 3522881) (lf 108864268189756) (lf 92918464454789)) (node (lf 128105521160329) (lf 131954482479200) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714439) (lf 117659019165736) (lf 16040714439) (lf 16040714439)) (node (lf 16175194347) (lf 1062972119015325738) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 3285391) (lf 103360267518000) (lf 1187857)) (node (lf 102816619585683) (lf 8855301925681393827856) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098997070630109380) (lf 113261912113206) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147479) (lf 7969624018563054534664) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945346057) (lf 107214866432024) (lf 48929945346057) (lf 48929945346057)) (node (lf 12886417576) (lf 12482723864) (lf 12886417576) (lf 12886417576)) (node (lf 68725718605853) (lf 131955623329876) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 747674507178983436) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1204363) (lf 3375389) (lf 11140825126) (lf 1204363)) (node (lf 2214797329) (lf 1135014320964337722) (lf 2214797329) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 10469769244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404841) (lf 801722103908155412) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403029131) (lf 3293515) (lf 115462009143366) (lf 10403029131)) (node (lf 15772115115) (lf 9663873040) (lf 15772115115) (lf 15772115115)) (node (lf 102157552558725185994768402) (lf 1134999473396383784) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577312605488510992432) (lf 1062952873400983612) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 3506553) (lf 1098997064119550000) (lf 1812111379)) (node (lf 7852236857) (lf 8855401004873196158992) (lf 7852236857) (lf 7852236857)) (node (lf 119311441748119) (lf 864793391090106426) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077785) (lf 134149546344456) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959644179) (lf 138551552344088) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109979) (lf 14630469656) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695256) (lf 138554572243056) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105595) (lf 9002956940865608237068) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 12616958000) (lf 10000375941)) (node (lf 1466531) (lf 14228676692) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 9298140883638609985564) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 14966784056) (lf 16040943819) (lf 16040943819))) (node (node (lf 1206980094170578948) (lf 3342681) (lf 127557845188696) (lf 1206980094170578948)) (node (lf 26941189349415) (lf 9297861653864642740240) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206034056095482002) (lf 8855301942174068244526) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 1062958370959122502) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 89619861889040) (lf 9002983986652628320312) (lf 1220629)) (node (lf 101717107957911) (lf 981870486713761816) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 1135009369001033786) (lf 53332287332377) (lf 53332287332377)) (node (lf 8255135803) (lf 828737104401334280) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129505521685) (lf 1080953531236483100) (lf 51129505521685) (lf 51129505521685)) (node (lf 8389107741) (lf 8053850136) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 1135023662652194900) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 134150351650836) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 118759201898546) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 113262784872526) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 819747497601056808) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484331) (lf 15838576735) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155205) (lf 3539297) (lf 945849385739485226) (lf 1155205)) (node (lf 62125695688745) (lf 783705506442493968) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972254741) (lf 963865984212058158) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867093) (lf 118753631895640) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954848892909928580) (lf 13087408144) (lf 9002956971651933814852) (lf 954848892909928580)) (node (lf 35737953558553) (lf 864786790262095896) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626072694811) (lf 981890279936835648) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366077) (lf 7969660049559096819724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386137229) (lf 11678277678) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581247) (lf 6715398554930970476572) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 138546787582048) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 7969822183543728963604) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3440913) (lf 8560262109091584475156) (lf 155659)) (node (lf 1269911) (lf 13087752250) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 8855274910680699322396) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 891789698409218060) (lf 15638257831) (lf 15638257831))) (node (node (lf 92368171745412) (lf 3227973) (lf 12617220156) (lf 92368171745412)) (node (lf 1044936279962468488) (lf 138551552344160) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 113813078204559) (lf 11275272232) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 1004410480989077554) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143082815497) (lf 3506545) (lf 972885277557686320) (lf 18143082815497)) (node (lf 837769598262853778) (lf 116557896908816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098995421161226388) (lf 12214796342) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798647) (lf 7969660047360073564168) (lf 7986798647) (lf 7986798647))) (node (node (lf 48932092846089) (lf 1597464) (lf 48932092846089) (lf 48932092846089)) (node (lf 94902964506261946789871642) (lf 1080966172666970136) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718556701) (lf 14362083414) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609204256956) (lf 7748398199865981878284) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1597587) (lf 3522845) (lf 11408900138) (lf 1597587)) (node (lf 6509830161) (lf 963875884313002048) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 7896134290838605381660) (lf 1630279) (lf 1630279)) (node (lf 128108541542568) (lf 81370236551188) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13624270987) (lf 3457359) (lf 134153707094086) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 79172890460176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953392339) (lf 100067235512366) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107241) (lf 945863680263340100) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570256915) (lf 3375485) (lf 1099005860212703280) (lf 5570256915)) (node (lf 1387172460931514418) (lf 9298140877041540218896) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 118211661586583) (lf 131953878499386) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943320) (lf 846751500763267080) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361547) (lf 837759151358033948) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 16912449560) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450662432) (lf 963883576398102606) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105535) (lf 9932505108) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1105927) (lf 3359023) (lf 14093533232) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 1597536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 1080949680529866780) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 13288333382) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940491) (lf 3178845) (lf 15838576732) (lf 9731940491)) (node (lf 91277957943850287122137102) (lf 7084306408210998558736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327403610195) (lf 116559910174766) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662547) (lf 1004421477716131914) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 1597475) (lf 9003074058645175894072) (lf 46731190542357)) (node (lf 100617327796375) (lf 1134992876326060056) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565912) (lf 117660629778496) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16980598971) (lf 8560136001704948105224) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569877) (lf 1135014318951071772) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107357) (lf 138546787581976) (lf 12685107357) (lf 12685107357)) (node (lf 1892547) (lf 981902372954128470) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 801722100888240148) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13356032135) (lf 3522871) (lf 134152364916786) (lf 13356032135)) (node (lf 26940786663433) (lf 116561319755860) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663117) (lf 102265856147496) (lf 1663117) (lf 1663117)) (node (lf 16980517101) (lf 882796792805621798) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301739535) (lf 3260771) (lf 846774590507466800) (lf 5301739535)) (node (lf 35737416572945) (lf 100065222246416) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327672045589) (lf 981880384332185646) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389566549) (lf 1062972122102333528) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838675991) (lf 981874338628845584) (lf 972892974407680082) (lf 5838675991)) (node (lf 8120705081) (lf 981880382318559256) (lf 8120705081) (lf 8120705081)) (node (lf 138003407855771) (lf 1080969471739166784) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419772) (lf 97865930522636) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 846763051944411276) (lf 95668451344430) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 8043564128240474112028) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 666607518017028104) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 9002839851673342902292) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 11140464678) (lf 1138821)) (node (lf 1237135) (lf 981886984287633466) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 8043645193033766928412) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 972854491702034444) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3162439) (lf 111063828348996) (lf 1006739467)) (node (lf 32438747488267) (lf 1135039060579942512) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695889) (lf 954855486422417448) (lf 1695889) (lf 1695889)) (node (lf 16040714415) (lf 122607492628530) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035244966473436872712) (lf 3228021) (lf 972886377069330480) (lf 10035244966473436872712)) (node (lf 8929061901273685835922) (lf 131951059927056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426915254343) (lf 981884780768084022) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 101164197019656) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252196339615170568) (lf 117660831105048) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916399648939) (lf 963875879145439256) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 14630518874) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 891789696731316236) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 107763548586026) (lf 1409359877)) (node (lf 12953329809) (lf 105561169854499) (lf 12953329809) (lf 12953329809)) (node (lf 12027736546106338197510) (lf 8855392004271011168284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255283307) (lf 14966669354) (lf 8255283307) (lf 8255283307))) (node (node (lf 7453250302387237781643) (lf 3195219) (lf 127556905664586) (lf 7453250302387237781643)) (node (lf 15906349197) (lf 6715317483540607893520) (lf 15906349197) (lf 15906349197)) (node (lf 120410819158163) (lf 837765194645454894) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175177961) (lf 107758515617860) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013707411) (lf 3539325) (lf 846777891189915704) (lf 12013707411)) (node (lf 30239992635415) (lf 1080943083460100112) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 954865382027067450) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445145505848) (lf 74772965097480) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111123) (lf 10940022812) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 1080980466318344216) (lf 35738222026781) (lf 35738222026781)) (node (lf 827427) (lf 1135020364117311566) (lf 827427) (lf 827427)) (node (lf 2023663) (lf 107762072190996) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764803079) (lf 3522863) (lf 15838576688) (lf 4764803079)) (node (lf 127005338443943) (lf 1335416) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328513094792527882) (lf 7084333443002902364200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930661) (lf 14093639762) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 86321394720901) (lf 3342685) (lf 134156257230956) (lf 86321394720901)) (node (lf 131403384971407) (lf 756683910288834576) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995624981) (lf 131953073193006) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 1062972121162809418) (lf 16846315731) (lf 16846315731))) (node (node (lf 5704491029) (lf 138549404860483) (lf 9002983988851651575868) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 11274616856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564376788) (lf 12885884992) (lf 14564376788) (lf 14564376788)) (node (lf 16846250171) (lf 972852292477452296) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 11274616867) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980123837) (lf 7084306414808068325404) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 1080981566367072342) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 909808493555744788) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13745036271621) (lf 3506491) (lf 111063023042616) (lf 13745036271621)) (node (lf 57727112241161) (lf 119857706958938) (lf 57727112241161) (lf 57727112241161)) (node (lf 1941645) (lf 105564391079976) (lf 1941645) (lf 1941645)) (node (lf 1941733) (lf 1044926379995160614) (lf 1941733) (lf 1941733))) (node (node (lf 11745239183) (lf 3211625) (lf 909828284765110320) (lf 11745239183)) (node (lf 11215908654132681310224) (lf 102264245534736) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530389) (lf 1080959576134516782) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513980628) (lf 134155384815708) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12282159251) (lf 89619862323216) (lf 1062968266563747928) (lf 12282159251)) (node (lf 35737953443865) (lf 1135002771930857496) (lf 35737953443865) (lf 35737953443865)) (node (lf 1126021967331868826) (lf 119860592590926) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105067245805) (lf 108861046964236) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270351) (lf 13087719478) (lf 270351) (lf 270351)) (node (lf 96718788228421268288176160) (lf 9297942725255005323292) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1099008067021611204) (lf 909801897895477256) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178761) (lf 7969840197942238478356) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 107763280150566) (lf 1138823)) (node (lf 2214830105) (lf 1080971125435793466) (lf 2214830105) (lf 2214830105)) (node (lf 1459221260487139394) (lf 113260167282716) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66528037642343) (lf 1062926485121916940) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885902347) (lf 3162443) (lf 127556503011396) (lf 2885902347)) (node (lf 12550791339) (lf 783705503086870544) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 981877085797302312) (lf 1728595) (lf 1728595)) (node (lf 62129856946225) (lf 1004418177973239864) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10805715085) (lf 3309943) (lf 115454895603760) (lf 10805715085)) (node (lf 4094058517) (lf 8855391997673941401616) (lf 4094058517) (lf 4094058517)) (node (lf 103366625961301253300994070) (lf 1135007169977778230) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1112522164304265398) (lf 118756383326216) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1946378259) (lf 131952334995480) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393259) (lf 1135012667535654936) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 16107044960) (lf 778319) (lf 778319)) (node (lf 974943) (lf 6936804511016068513804) (lf 974943) (lf 974943)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 129753781469226) (lf 4630683653)) (node (lf 352291) (lf 1135012670153392192) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 963856088607408156) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 14966734898) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887580933094851559428) (lf 3359063) (lf 14093615186) (lf 9887580933094851559428)) (node (lf 129754989936780) (lf 8043483056850111528976) (lf 129754989936780) (lf 129754989936780)) (node (lf 8929206034056162730178) (lf 7600923345159537033262) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 1004413780866187334) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 3441023) (lf 882806688208945208) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 783712100156669976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 981886979791339578) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615723) (lf 6789203534629336137736) (lf 8389615723) (lf 8389615723))) (node (node (lf 8043618171440365453450) (lf 981874339434151964) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 119853210615832) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 981901275053113428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 118757188632596) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 107764085456946) (lf 9597689991)) (node (lf 127005875364007) (lf 16913031292) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772278987) (lf 783718702192640040) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441399517284) (lf 778332) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10537279629) (lf 3440993) (lf 9002857875967457067046) (lf 10537279629)) (node (lf 1071961176664260750) (lf 95667175669776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133264076869) (lf 927837188803641390) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 122609640112210) (lf 2007157) (lf 2007157))) (node (node (lf 85771907383428) (lf 819744752043212816) (lf 909834883042984004) (lf 85771907383428)) (node (lf 4362543159) (lf 92367030124568) (lf 4362543159) (lf 4362543159)) (node (lf 1794139) (lf 954868682172563520) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 666609713886167052) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86322065875085) (lf 981877088682983464) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 756690505747988508) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 9298239996915272777818) (lf 7315726437) (lf 7315726437)) (node (lf 141304157569216) (lf 1062930883168043028) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 9740061023700435124228) (lf 3408193) (lf 127555697705016) (lf 9740061023700435124228)) (node (lf 57728185999369) (lf 119859854639194) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920488879339913230) (lf 864783495485456424) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211047) (lf 1004413778987139114) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222791) (lf 3244397) (lf 1044936275599491120) (lf 11745222791)) (node (lf 3959873587) (lf 105562780467216) (lf 3959873587) (lf 3959873587)) (node (lf 134704738771141) (lf 837769592691966006) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980628) (lf 6272523563778688778248) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429905047) (lf 92369915805720) (lf 9003074085033454960744) (lf 14429905047)) (node (lf 106115288719529) (lf 100062001020952) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725987057755) (lf 138552290541646) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719037) (lf 9395994636) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 188431) (lf 107214598307894) (lf 188431) (lf 188431)) (node (lf 141300197728417) (lf 7822239228152575868956) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047274567) (lf 1044909887320743944) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 7969876226739257507860) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p38114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb7a96ed0590eca414a96dc13902cd20ce4198202a5b300fc21252d78b9a1be2435c92510d54b5634686bca5a701e479652d1836207a216cc7c105b2086a225c06f0c32112a967c0ff01f600c2212c40d08494b362cc87d70b55463e0dc918ea5974b2c26784e909ca3ff2965d2cb09ba13647ff52cba00e13c48b152c996ae0d9c63244c38836130a963c4dd22c94b16079821aa5871f3c2a2858b25724b0611288e703ae20be444882ea54f08c495343ab8e9e0eaa945d28b21323edc26b909c8b5f16642d7442d808a10b295fc60f0c5d4af634486870bb54aee46f8923924a248a95cc599044a162c2d552b78c1e18b295ac06300860222959d00322d613448b352b1a02a45b426d9172a55f1ea43d8878489871b6c26152ad8fb219bc3c344c38286130a955cc99177201e459052a9975a01e458c52a78b321f5c2d5922107ed4a9620c864f0bb54a8e5e38ca500f22cca1d6c3e90759213643d884ca54304e4262529fa52a4a5a94ec02101114a6e94d84d30996426a94dd0bd09be426294cc5a30aad4a5e0318266897f16842d184bea52b185c30987c0a5270a7c1d5529185da3322947c41b0272130a946c74f07594a2e9458fbd09a63f02945c4ed09b642fa90ac7d924294a263ed8404a50f106c26152858bfe015c312808111f21ff646c87fca5070d640bd808ea503105c3068446a397090c3078262909f472c427527f81da0b3a363c6050d8e0ce42df82510fea23ca1d7c3e9075d49f61f4874f075d49ee0d881eca4f31f14374877085c30fb4170527787ce08d420052758bc61892939c2dd24e31a5434885da8aa314542a84421881a1082937c23f01360a72936c5430a823682935c5e3084949a62418468a4cf33646ab82e9163149967e88f2d031643ea931c7c70ee149861f486cd0da20ec292fc03d084d497611f80a30539496e37d86cf0a11109e2f384269127236444952598be21e0c37c481b90f6206a92bc5cb0b9a1d6a92ac5c30b8a1d6a8d3c619234d21262a285aa90231f6c3c54171845e1f4c2cc868307ca03b41c488db11c224ec4868831109e24e4408890b24a60b3c08a81170d521aac14a860100aa026c01a863b0bbe0a74425884911b224743f788ed1082004c2df825102e21c3410187a5033a1cec1d752538d060f9417680ed059949461ec924f8fb6101a926c7cb07e9492e2cc87d30b59492611b8406a48f105c2d285a308954916051829a90bb24ac42e524385ce0bc456e5241a1421794851523f8286131a1a0c3e3068148f63fc888ca43b0f7c90e523b8072108a91cc03123560c2c1ab52378b4646b401881ad043548d643e92339276213a0eac5990b5a0754918c8dd245f24cc41447498e961d242ed522d8c8e1a62132c24304c9469e12191a688130f9c204522b83f60452914c1a50ad5489e34182e70d5548963a884b50aed488e2cc8231243a16b4910c88511c72394471521f87ae1e1a90ec23107f1486e02391cf006148663a381a90725485e1f48757242b1a1c3e052138b420fa43ac87c0a4231b6c0a18312a41f03dc0f8c237024507be0f7820503e147ce2df91f30cbd4836303805d0871482e05885d10b9e172c15781b500611fe649687f8a41304740465207808e48160f3815ea4071d3c3e052018fb21e128ffc74d0f0947f60e0815ea3f71d9432f51f98fc6222a8fbc5c70b82111a8fac5bf23e723ec49588e8a3e318e432d51ef8846197c8f6c88f11ff247447f51eb91f6196a8f4c71d02fe0d5a44fc89f1256222a8f3c01f002e022a8f2c01f002e478e08e808aa3c317a401f84f1084d477e38e817f0a69477606391db913e24ac40051d99046239449351d78412081c17087b706b105a634682e082c71d342bb409382d200640b140918126005404846618c1e0a0c1a5806b04cd197633085b30cb947568e7815ea3a718e432f51d18bb61a6436687c0a39f04d4099821aa33f0fb416f478f8b4a1a5c249478d8f1a1e9c3c74845848e467a3fac7f51089227646c889ca39b1e943558939239724ec48451c99226225e495889e8fc71f8c44b51c7912e24ac47a50398c7618e481c48479256211a8e0c899114122ee31d91c08fdb1fb445d51c58bfe10da47bc6250fcf1f9c47b45bb8c4a16ec37848998fce22628e1c8a3123a22e28e0c8fb0cbd46fe3f8884aa37b197c453c89f125623ea41fc92d107d0b6e1f682da8fe31fc445351bb8f9a1cca8dcc501236d20f6495883ca36f105421651b58c0218928d9c13909ee059a8d8c8e1235f243440851ad82f205f401851ab82f605dc018440787ce101a8d4c0ed05d2045a8d3c06f04cd4696438893b125d0fde1ef83f6a34704dc1894701810a021c01846fb8e02171437d51a1a3420dbc1af836b18d546868d08d0506c231fa8d0c36506e6318a5bdd1a123460dd41b28b7aa34746846828363173946861b7835f06da2e0a8cfc1370da20c4a8cec207041e07b28cdc243004a173c1345199841208440f65193868a0e0a8c8c3192322464c849518f8f5e1e9c15283ae8633463c193831920dd465e822832720b146563d787a703620eb28c9c31d20b94646838918fa1060c8482d518d86da0dbc4d1518b80ce01ac10d518985d60bd457551878f5a1e9c0de8576a30b011c0b35183a306461401a8f5ca30b3c248c1c03700763bea8c0c23107e9) (ReplayFast.packedGroup 6 0x4dee9a493798f660eba9bbc74307294dd62bd921107594dce2fa91b6a6e30fdc9b7c77326db246443f536b818e18943f38802a6d31d34997c1b3265d4c1e98386a8a6cf194c23c53658b5e4b7c0cc40e581ca05740f552f18fa64bc49745363a466202a9b0c2a30ca14d7e1fa930503314d768d58358a6b703c423f53598eb215ea9abc19f03ad4d5606c80cd00614d1e9a38538a6a70bd498b53138d024c4a9a8c2e901da4d3e1fb932102294d363a981b5061a0ec29a1c68305d64d0a9a5c0f726930a7c8cf5347a4220ec29a2d2110aed4d0e9928937a6161aa2419d22f106520be4178936a68306a43a38394a67f0abc15e533da3f210da99dd2f10b5948ae91581d8a673183c132533782de066299ac1b30af14cce2578572a6631a0423e532f88ba15e298cc22526314cb623080b6a65748cc1665329921e1aaa993c45d0f2b06f43ac85788d5b1edc29b46a78d5a1e54353532584464c8e3ea83f6a643204c442531f81ee467a98ec7d707ed4c6e33986f50f094c66974923103b14c5e3eb83f7262b48842d6531381de11f2988c5ed0c5d4c3e48586aaa61b1d342bc530b910e2442984d22f103d4c1e98085aea60b208c44253038b5a4c06471890ea5ff1a348cf52fd8d2e467a97dc685059d4be62f7860d0c5d4bde32982bca48b491435552f58fda2242979c7410ad14bc63b992ef92322372976d2e9256746c408b529f84ee4152949c84d10714a0e3f988daa4ff017c030821aa4e71fbc41b526b8bd618b2934c20311e1493608a86a9248b2054488524381de045a91dd0490bd2416291cc68d05b921e643c88e6a45321c41c9522382861b6c18a52159e76179c79851fb8ee217943b9417187d205c216cc3ed05b147be20c9268a3af0fac91c51c5881a47ba2ddc5e10b750b7e12182dea3530fac94146c7847a1b1a8c0c3ed24e52516121929e83ab08940ea4943a5964aca424c7cf109125062f291fa927f0f7c911493d807249aa49dc74b242924e61f2927e92670fb4949493185e6490a496c3df2499109e20684269257103491d49258c7e491248ec59b2451243610591d691cb103c8e248d9808248221fcc3df07f10b361f282cc853b08fc14e429b847e0a6a22dc41108b5233611691a88b5b16642d64433881e10ca21cc40f08710d0e1f1834284a308f4128424f847a093a126c23d04990b3e1f282ce85930f9416444578822115a19fc3e3067d0cf61f1833c87230f841c842d187ca0b42165c3e505950c16120830491130f7c8c043f587be0fd21f9c3df07e50fc61ef83f088471034211441f881a107a254c413095110d62078434886f103c21b443b881e10ea252c413094912b620984ac894f104c253456b8b3615aa23ec59f08f920c64448830910f22244434879911221e2437c88910dd215e4448856902b222440a420391ca080a416c8e5105922c647288b090f72394466481391ca204a411c8e51045004e43d8012901321ec40447ff90f61ffa3f7c8d90fdd201e46c88069217243448548af921a22ba429c90d10a5218e4928862918324944604919926624c2465c933119521ce499887290c324cc43048ed927623b23f9c93b0fe5232649d88c8917f24ec45f48ab927622aa438c93b10e1219e49d8866920f241c48c48d5920e2352462c907118906ae48e81aa91a7247446948a3923a228a42dc91d10b5201648e8804918724b44614859925a216241dc92b10751f8649587e0916b24ac45a47a592821e9248fc9450f4923ce49e87a491e3250c3d248ef927e1e92476c9390f491c4e48f87128b7f23bc2df48eb91da16fa474c8eb0b7d20ee47485be907323cc2df483791e216fa101c839040520d641b8202906320ec1014825906a080a3f9c831040506ae41281aa80271fcc00947ef8fde004a3f5c7eb00251fa63f480128fcb1f9400947e18fc2004a414c2250b3216b446e89331052068c0eb89310e861dc446d893b10e20c8c1c952eb890211a21c7c3e1071d0e4e1f08392872b0f841ca45698b3615a2290c59d0a41147e2ce851e88ff167c23f44558822115222cc41108b1114e20884528957104c25545ab8b3216aa2d3c5990b4d16a62cc85a8a59b08c496643ab87d20eaa216c4150859058e2d08162a5130f9c944529784864a5a952c24525494a361f4928ca543106c95052e9845e492a90ec7d72439497631f925ca47f1b6c91f51e1881a47828fbc06523ed48661f09218a41b103c90652258b4248920b4c3ed02d14b9e2f791b885bb0fb416e44938b4a124a2b9c5a10ae511a620c8468a347091c8d1435587d60d521acc3eb06b10d6e1f5835a87630fa41d843a987d20ea2133c24304cd098e121826284d3090c134430f848e0c3a189c2470625131e20d84c68983106c260426184860982224c417089114e62d185388a6f168c29b45358b4614d21a9c3eb06a50d5e1f58356862f091c18b4311848e0c4218ac24706290abe12282ae888f105c2234443882e110a222c4170889131620d84c48a63168c29845338b4614ca201c3e7080510161f3840488030f9c200457b8b4215ea2bbc5a10aed15d62d085748af316842bc444b882e112a25fc41b097d494611a9250a3bf168c8ef5211848e48428f4c3eb23d119861218660a5cb17b496a52e38bda1be2970c19525bf237c410c92510410b7e13082670c26)) (q (ReplayFast.packedGroup 6 0x2cdc59086ef226a0f2c599858922b14fce07481e8a26b2bec89a8aaea7cf0bfc90c518785fe0e4a89ac7430dde1f1c5998d678b1208ac9fc4d199a32359a48fc175123d359e51b93f327f61d7437d83d5230e359c3ae86fb1b8a35145e38d1d0dde054c17f8ffb226a4aae09b830e9acf4aac2c48d66a55703a46b3857f03da06cc6df518786fe461c88586ef25564f9a9fec17f0a6d461e1799187193231d437785890e864ff493153fb9bc61f249fd53fda5de4ba29fdcde31a922f2c6e4822f0e86162437793f98a8e4fde2d593f5a5de1dc248fc59d07c21c4417f886f868221bc48f4cdf81de03b466f533b8df2143a51bca3716314a8e3e4933a94fb0b8412a825d070928de6d28a3727e629f468c92a2a56b4b3c17052a3a7e62a2c54483d501d2101c8cc919d03da07bc3d487ab035a06bc0ae803127ea4fdc1bf92a31e5e4ad41ad82e1062a174c15782b8a7ef35149fc8d1ca7eb0bcc1768ca527ea33ca53ec57f14f94fae9f584af0f6215da9f4c41b083215d253eca7d1a330f2c074927a94fb0f540748407233207bc0f687ab02b605740d981af178229fc53e803127ee34641bf93e9193d34666a08d1927f30c3c877c2ff21dd4fde17982ed193e33bc9fac25505c14fce1ea8400a267040c1704a37a7e60f548838a37230e351468e80e905fe07bc899815b061d4fce1ea8d6781d249ec0f681b31ace4bc432982c2a7e307fc08b53ef8e220d029f5c4af0aea14d423291ac82e705cc6d053df8086022c9e0c02102bd4d16377815720294c2698481d2a50b20c4459518785e60bb46528d0519e5359e3a187411a8134161bf8409165b1ea43d593ec947720bc0ec4a3785da4f546794839905a21da414c58d10511a7e150919e83f70f8443887f3072605ac17e835682e730ac94287c9044a16349c1882911ba48bc0b98b3716122bec11283c9080e10049e087a715d60b9c56b837f155e05340eb819d034a0eb45969211230d05ce112938311ba48bc46f88210f921634414928502e635bc6a483c908024f041ae8cf705ca32a41bf8bcb27e634820b9d285044a16349c188dd245e07ec48c88df10421f2441482f305da1a7c9f78d2718fe332414f88391abe05cc68281a106ba2e740a681d703ba07e49f848398dde055c3ba81dd0ca61c3e05c82bc8343094c16e82db0f6e4faa0b9ca3714761f242c688291a4e08949c188dd12324f7c917935711c246bc46f886b11b6166419a83e31ace4bc493191fb11da05cc32a870f03ba076408981a11071359e39d87411ace06f49a283b082e702f405d83e3146e28ec2c682250f92166497891fb11da195438787111072359400981730fe606740d28d670eb24fd29f7c58d044a4e0c46e922f11be20849f782ed05e60f2420093c106ba317c1bf8b7527e632ca34fc7990d3e4bc29fac4af0aed4fce0a6816d03ba4fc6088819083f707ec08581d8a7af1eac3d3810308ba0b84249857304ae09549eb538f88fe11f42ff938f08b14fbe2c687c9105234c29f6c25305c24fae10b835883430554194832303f20684009805506794a169428c2aa7d301e49f3c0911e5d4f9625791dea7c318640378448a7af12bc22453d587924f02942c7c9044a16349c18829250a4f5c9ea8b0915f60f2420353d591ba48bc9ab88e1235e48ac05d80bd27c24f5420353e191c2242c8d788dd1232236c4558d6f1a4e31fc51d8a3727be489c9f08cc91ab64f8e14f92fd82064bf29f0c0ef0d0211f423f81170d521aac31c85ff00ae195c93953df8dca1cf493153dd8792441a9edc0c327b3202444a53d78b1a441c2c6875d0fbe1f2441493d4a50b08942c6938311ba48bc9ab87c910521634883928516120f2457d52858f9208942c6938311ba48bc47091af1216236c919922b017602f49ea8d6f1a4e28ec51b9285199203b43419253022e24e4354863b053a01549e9c7ef10954d5e0a59356a50b35bc942869709394a1614f8a37147609ac112938311c2242c8d788db1156239c3e4859926920b74075810304a6045c6ad8d050d0211fc1f186a90d564f4c32b816d25094f561e48d30a7a703bc340847d08fe045c41886a90c72015c0d2819f08b2228c3f453d18c4a4f3e3f3888ca2af01cc124861d05214546021927f00613fde8ab8ff709e2454296fd2ef0b554ae61128547029e4b7c95c53cd8a0a46da98bc231262d4f2e09b8164a793170c2e986fca77b0a949de48c18ce20b0a28fc54102de16bc28f88c111bd4f1e46588dca78b20b444253c381de04529e0d37f053e101c102820926f54efe3d99348917f22fc46d85aea77b0c1c01853bb8fba49229dcc1ad035e1c029dbc29f24f948de06b9236a6ef068c9bb53b5835a06bc0185377877e4dda9d9c0e105854ec611b924ea75f06cc0f653ada35e20d29d5c8cb11594ea648486a8a74f16bc96fd2df03354e963d487b10f154e8e4048904a7431c543e0539f8d0a11f29cec6d50f814e6e11a93998fba101a9cbc68505994e5611a927aa72722149c8c8e30b5d4df60d8937ca71f1fc441b538d80ca022a9c5c64d055d4e2625785770f6214d2926c0ed0d0649329c3c29f2692084493e538581da0ba408a53838b1a4e063e485aca6ff0a7c3d387ab075e08449a4522791c2242c8d788db24660bcc0768683244e24e413b811682e30bb40b8537d853e) (q (ReplayFast.packedGroup 6 0x2d1e5a3956d177e16345e1556d8b02161c5e4539781e24e5a6b0c4091ac155ae2a788c391862232a0cc0f10d0a5062ab4d30f07f1559e3e992e92acb4c043554805900a1fa2ab1c7d507e54c3e9878882aac308c43eb87410afe0f0ca42936d0ee149b62d1854b24d9557e19a8384aabb018c047555b858e093aaacc139098d13062d185a1098112fe36784be898304e42605523883648fa311c6232a4601faaabc5a30ab555560328444aaa71f243ba5551987615fc61953718f961d049b8554f8c72545e2f39516aa9b090c14548498b3216243738849169f4aec3994b47968e2d3c5a4554b89f210b2901c7d924054f3e9e78622a997532c594554980ba093a126c335049921be384886eaa8f23ccaa2c87307253c5678a83231e11550e2de84aaaa831d342b9553f8b9a099aa9ec09d018554ee04e9536aa7317fc02b8436aa6f18e422b5535868a099aa99c601281954c62ff8624aa5f0d14189552d8e3a51128dec09d0c7246f422b485b90b62102a95c7d107ea24a439955298d9e1bf2a93c1310d9212aaa92c5f10dfd548e176824eaa4318ec32f4929910e24a293ad27511f2224c20f4901920e2402a5ec0412979547e44383f8aa3b1f441fc551b8ac212aaa8cc7f51129544ea8989030cbd545e21291ed0cb5545697a84a8aa27224c8f054ef8bd653baa88c027061d543e435880eaa1b18ec4a0550b813a158422c5429a3a618e4a1455098bfe188aa83c0c72746474aa82c06327fd540e42588072965540617694ff85ea32f2a7ec2ed05ea2d9aa7dc6cf250d53e62f684ff236d53de0888aa6a9eb0fa41f694f0a9e700e4212923d00fd53c616182b90c8a0abaa77c6b70c5553b631f929324b953ae3ff8080904b21ac41254e982de50ec8ecd1d90329539e1769405109e24e2660c2f505da3302721c3eb07ce2dec72154e580ae0202a71c5d30df1390e1c18e42a9c31b3c09c84fd250d537e9ec94b2a9bb00540108164a9b7015c0c48080a9b30c4418785cd004209a2a6bc2af0575535605482aea9a7172c13454d187d20fb4a67c64f016a0aba9c8d39110d9533636084a8a997150c2a58b2496532ca45578541166553262cf80f10405531e30c806f04d150a604e9429018d53162ff8432a987148c0328448a983028c31f8458a97f027406354bd80ca478aa5dc6cf0ded52e60a186db062d4b9e02592e6a96f1b4418854b592824e8c06354b38136031aa58c02702c952be31d926ea79b012c9e654ad8bde46daa55c6cf295317b437e54a787ce0e0aa52c5ff2947015c21c54a18bfe49d2a4fc523251d52763068448a9371b2409884a8a933010ca4bc4fd292b04e40b254938bea13fc21653cd8bea4f32a48c04b236d523e2fa842ca91b17bc21652a18d9e4a82a45c3eb07ce0e02a44c3eb07da521e0318260a80b1a0ca0245218a861482a42c3c31259520e1f0874311d94fce104821127e552061de83c31a4951fe433887ca69f1f5411682f5269d12f62e6844709794e76122824305b912f625e85388db31b649ce547d8e120bfc1b2833e8ee71d0c3b9469f80624b3c34f547b8de61bd49385479a33e0b8415182570bb54e7e078939ea8ef1ea43db86bca7eb15fc3a087c9044a4e0c1e393f4a7f308bc07793f90b5d51d606f9473846607b2a38c05500720204a37d23d084151b60de87590aed4fde3e493f6a8d703cc07a8030a6434c841fc54698346519e3a18392a8cb0f4493e546387a21e2aa30c71b06b5517e3e4857f0b5951761ea8406a78708bc9e1545b8b1a0762290c16f0e0e1482a2cc86b10e9515e9778774a8ab3c5c83f827d2089514e46f88e11246242c39b879d0d495146a1b8030a89f13d429c521b8152091490d544d8b0e16146e3544b8a76152c29f8531174950e61b49438a8930da48bfc16d06871c241a1514fa29e452c395917ea29f1c9c396914ea88f2ea4936d26d1b1d50bea178baca88b05fc29c536584564d925a7c57f169d510e3a092a2a88308ac0cc543fa87a364c2a58ba4a87b14fc2a08baca8771c1c399543982da50aa0d6c1ad03d150de0a0813d043550d6022808ea86712bc29854318a8e3622a17c545174550b600b801f011d50ae3e7822b0a964d92a14c58708b1509e11483c30f960db41fa542587d206c410d542383620ebaa10c1b308c615e29f7c5890a8e4a9a590c0e5164200c2996c0fd265905d60ba93eea83f07948e7541da5564642a0dc87310fd4f469e88422a83348d4166531d84624c72a0bc3db0cf203a4161528d83624a32a0ac6d10df9504e11692530faa4ea6919887d07f118ce47693a88c6318c42e08632a4570884409882d245546c68d88114a76f06c49db471182ea1c44101886d0681097607f825d05c14eb69d68114830b08bc2cc8117101646bc3f988e1030a16baa08c4af0a694a0e2cc854102de4a0c2d7410b83460f84110941103a6042c088882510420642a08c82b104e20843f9810d03215006a0081b7061d503e2f886f8a81b015412851338d2e44caa05c21706b550069089401062150260eb81f90321501e0a6821f03ad501617686a8a8070bb45fa4a37904621b240fc873103d20e641c81d682e705cc51b8d56a8031b642bb53ff8086022a9fdc17706a54fe623e9159915e238289ac0e9079e49ea68cc0e9164306b40ad81ea946f1d7451b86fb1a32) (ReplayFast.packedGroup 6 0x6347498e9e9b73154410682150c3a12fcac28e15025a051c0f581cd16892e966fc818b16891ee62d185a10a2a132c6dc455188ea12fa260c12b2a3512feaab8e5d0f7212fc71184c12aae393430e812d1c46165c71a840f0aa230cc71f8e59174a14543648131099a54526c9c51529352e966f98e59099a24f23dcc61d097e388c26095570b2e04b471a8845068a154672e85a30b42364c3968e9f1c1614542378d8d1d3a158475144bf897e555c72e44bf9d2e2e9472684bf0b2e178c01f84251122231444a881b111622d471a842f0f72381c71f95710aa2512c5d445518aa23962703c06302520c6c0ac8eb11c8e3ab41408e0700324822758ce590a2a5642756c5a30b421b3c2634e979c6a2e940318e4d097e555c2cb85e3007e109444687e70b46168474b86cf098e006472e926d011e09aca504ea580c6022a74bd5571cba12fcaab81470a123a5a74cc2f3022d3a5e2d18e98974b555c74b8ba49d3336042a08d849d2f39740c58df2974b555c72684bf0bc600fc2128895103616845d18ba717523a5c5d485a3174a50f47744e97828e168c2d085810a1205643678125098d3a4e140808e9d231b4437c4e87aaa230d2703ce07039a3982741c5612a86542a740c001084939d614f9464897f132494c84c91cea12fc7408ef709d23ba2740c4ef09c63bc273ace7509c6135c76d4e759dbe13447744e6d806e536a40cc7f9103139a614092969cab011c728c0e902bd130627e84c09c93018ca1a4e378bfe47ca6f5c0e90125377e1b68dd1832a372e98283f48e1f1c3c6284dbf8eca1bc26dac6eb1b9536c601381669b570cc443188748e1f377c2c08de4825b04b4236812d2af61c3a61dc13702bd21369ec80c68f6b08c43eb83f924424b32096c12d1c451eb661585811b4118f631e8dd0825f00648db412d825a39840978db10f5a36acabf8d930b423b6c2b08d9a8f5b3984096812f1b6255fc7328dab0f5a1ed42f087271db61b042648e651b6a30ec300884c9b6b17fc426c0110c7211cc77747b58b423bc477285611b2e168c2d0853f1b191eb62d185a10f5a3bc477284cb10991eb673287b50f5a16843938edb09aa158423987852b0e3bba6d8ce651db236d43938db09b6b364c6d8cdab1d9d364e2d18da1287a364a6d5c501253120de942847c825f555c09740118ac21044a8588a50fe21fb441b801109551fae2088e7b02621faa097c12f1c9918f62a08bc0825f04b47308e651cda04bc3938e5c825f18f40974c3b8b46169473a844b1d8130ce02182812ab921362b08dbd0a7e36e231ec6010bfe165e2d185a51c6a112c728412f807a178c20685a30b4204bc76c8ef109be109444588970b2e18f420d923f1d32090441d8d9b0b4616942278db51b621504aba463d8b42141c77285611b7d165e2d185a10b7a1afca8595591dc904be01e85e30f6a1eb42d084eb084a222c4488907025e141c6df8dc50afe16043788dcd18721afc36186c10f120f4c73e8e92825f13ac2f185a30b42106c91f8139098e1afc37887650ed2178c2068e551cd238fc7248241107618fc1598e36825b21347328e231d063984096812f09a6132c94c8eb4825f12fc2d18eb109be155476d412d817211e4743809d097e04b42b08eb10bc600f421288951012031c0e081d10b0e3a943c18c3a825b3a1c04e84bf025a3ac42f1803d084a22544048e81018d04b672685a50b4236ac6de80b908f217c43298e87013a1b7c10682150b2e178c01e8425111622544488897116a202446a950b1cf616f431e84ab025a04bc7408c330b2a03040f6875d0f9203bc11783b30ede1bfc49a86d11bd6080a740c0b91d0211e2747d3010d513a1e7438ed70cf21bea743c0b926cd3a0e2fa94909d0316847408dbd0b1a19e46e04e818b42162c2c786791bb921364268e229cf71584a93484d8a0a566c73284c90a0a13f428195991cf6026c11f884d1dd23b7c7698eb9082618fc2f1803d084a222c44a8847116a3a0c73f8e9702621b2425480131076145402785f9248e3b12426ce650992141427e85032b3239ec04d823f042a1ed44268ecb1d9e3ab42f1803d084a222c44a88b51d0216f4743959d1d213a1e27e8ecb0826140c76784c90b46169409884a90026145402784451d7d3a0645a88470826026c11f8e831cfe3a4409886c90952004c41d8515009e17e49238ebe909b18fc7408eb10ac2542c45488a5109a1fb4a938e8f1cfe3a0e1c4926e9d0318fc2f1803d084a222c44b950b1cb139fe3688e7d826e0c5273dc7b5042a39f473f8e811d06178c01e8561084a222c44a888f112e22d440488ff2a4e50a473d8e872b3b1b4409b831524b20ebaacdc0b908f1566627e8505099239947268e611cb239542f1803d084a158404e888b112a22d440495271c7e1b4409b8315072e39240e880c6ab2f0d1442255958082478aac9c05d0c0e10daac8c6c90951563e2b087651b3956362b08c2496471d9459147eb8fda1faaac5d2bb0e6d562644f8426a3bb477422c55878eca3702ac2c4f9097d560e2fa84ff292156062d185a52aa955fe27d84c09b8f1d7437c4c3b8b4230ec6e085811b8d55f61c483dcaaf716842d29579816a193c23455778da20c52abac5a5176214fc5d95573a6da1dbaab8c5a30b42548aab7c35b070555b6025850102c92f0e5e486e9178d)))) (q (q (ReplayFast.packedGroup 6 0x567a9c8d4490a964e42afec17d04d157ee06d91aaabf3152c6ab54db8fa6536c2d74dcb845205341e08dcb032d57de09f821aab37566c14655f58ebe23b2af9c55d095e156aaf8c5130ab510ee303843aabdf05fc1ac55ed808a3a92af5c021011555263039548abc30c4c1d64775827e56d20f9c223078a24b20eec8cb10fd076e3ba81db03e607723bac6e90f8e20ac4168923126a49e43ba87972bc107d6374915925761cc20cdc4af28d9065e0cd81f5032d57a60ab92c2a81308842c691592bc6237c46e8111104248bca0455e783f2075aaf2c2fd0661578e2c6915924620772af0c6a30e61577e3e48828abbb111c07f82daabb700042114dd79bc62f2c2a08dd6849f181c02e885b049d576668683671755575e0da870084db09ec1369028abab57541ba8365154157565798363155d437686e837506ca2e0286ecd2106c62f2a7a4c06b04cd3ca686e8f4904e23ca286ec27d04de4372ae9c27904da3c429afc22926bd3eb61918faca0c342bc7dc832320c157460308538ab9f2d5c0a68bd8ab9b56cc6cf55cb99aa33645b495b1195d57265db8bcb1b92151c6f155c7837a0ec2ae2c06f04c948f678882711e45020e91e8082ab4701acad155c39e3e09bc81255c1975656fe6d2854b1b3d56f686386a3219156ee0a68fbeab7321844344f159e2a3c9aaccc7d1045256626e1c0552a6536d637581530a92404a5dbcb4f178a15145db4b4f8a9615246e141ab8f9e1c240b9c6e9169e16ba0a8c6e91b69049e0b98de881431ba43e280ef0b3e089c39989271242208c4588203290623b40ca819908fa049c0508741029a054403a81ab0fd156de036852b089156d61cc8314a85f4c14a1753459892370c9a28de4ab673434ad8c22b0a961c240b687cf0b5e237cad7c82110d6248cad7491f8e86247aad7cebf032a0c8c39955ad8f8a1ba439955aba18e09c481255a98cc2086aad3c06300c20d6aad2c7cf0456152c2d750198646406244ec8b1124d216e421889d24190bde42d82f6ab470d2c13355a18072471299bc543266d567e118957eab3b121c0378446ab37094c1c15599a89251fc1fa55878452561aac8d2e10b5d56360ca958b83f2074aac3c54b2afd561610b8122a59b4b349108888aaff1f5c9c98888aaf708dc20455758c024f42ab8c0572a6545f6394917caacf0444a1c5559a86e131aaa8d58b0b5d552e1298358aa87201ca9e40c98e121cda062c0c900060312a99c0392a6554d60329280aa6701fca8dd23d1255545695d85aea9db08cc06f8122a9d3109c9bed1ed26f9539e07b82daa9b7238448586a4a99353241b7836d179553266b78375173544f6374836f2279528616a8698a93f01743f5c09d0fd551e61028211024551a611981e8a8cb0194223545da79e108aa2dc4871cc151361198122a8972484399462380aa222c44a888d107a1ffc3f38622a88b1ecc3d5878aa88717142e083452a6a008418b47eb84821faa9e8c5e327a150f620894eca863150ca74469fa73a1a7aa14d27128f11c462ce8710a74f08ac9d3528384564a0a53ec0ff14f94936176924ca3df191c8f751d78bae475a8e2c5e7238938d61168e349b7f17946df5413807a108a424c7c510914ff62bf9442a76f1a0ca735385844a516a6b3c7c91acd4d0e3ea9342a6a308b49a853458b1e4d12414c3bd10512516a448944a707139476d4e938c123a4a5d2c22f174915462c08550841b14fc10644c189ae130296cc5e325b1480e1f49202a6fb179c8e9536787ca53229a9c58128994c162a59430a5e30bd4a0952a1879e4df294cc22d27094a161179352a4db0a147674e4d8fba10220bdc17b1c99265e38e8996a4bf09dca9952478bea552a91fc3bf28d1482627b949ea3630f449db5159844a4e0a77bc40d24bd24f6206893c924b08fc49248898fae2222778c4fd25413bbe7778ef1144a0edc4e64ef187720f144d74eef941628fc1df89b29dd3178c4954ee5a8aa09ec791429b813618ec14d4edf89ce109276dc5e908493b668e781669daf010c0b24ed38e3a4ff2767c5ed257d3b2e304860b0f813b162c692f09d8308d4a2e48498a8a212275fc70906813ae62d6915908fd3ad62578eb1836615da756c04501153a763a88e9c9d4701b42224e9f841e081c0f54e9d836612e42bb44bd804205e425e4e978c8e11a2749c6410bd6176a730c611088d3966034821a9c9b09641ac4e4784f209fc82a4e3f9b46362c2a38bae9c6b0ba41f892351271388e11980f50435386636c83148b4b169407c821a932f51140bf84f50a6d26564ca89970bb53856111822d04522a6a290c53f0a41384646988b89c172d340a98c389c0f151c2c5900c982b30540ab814d172930565a18153182937e617f83309be70f5c9d84db98d1e176a5d2c2ed01da46c4974493f8fae24fa45fc0ef0d0211fa3dcc7ab0f661e122d0c6812acd15460d285508b2f08940eb4551844a0762290c7cf287512fe4738887243908363e7822b117e1482096c20d042a1874aab84bf2b0a15442cb8e191db604b40a381eb0c3a04b477481cd0b4211acac68ece8b2f39842cb8551097e18745d285150b46083410a8db9184607ac0a38505025a1ee42b0846b1c2136e628a85a30b4236342c08d8e974b154425f95851c6a083410a861d1c2a04b40e6814703d62e9403180451b72) (q (ReplayFast.packedGroup 6 0x3982b9bc49b057a1924b88c4972e21511ea1f94469a1305bc0b68d08ae6b05ec8eb4739acd21ce28c6d18d147a0dd44c555e78f96579ab99c3b507820f0c60857318ab6598e3db85392cc6106c95e572f8486156c1a5952d0836513ab96c14d10715cae5d696db175d5ca615e82c3079e0abab93cb99043e3062b92cba91b42309c6c787d12e4705bc6e856d38da25b4aa27c55d0ab61edcb31944f0a7213cc2fb92bcae43091415e57118d325c1cb88571fae1a355ab8ed6f11aa55b86b708d68ade35bc46cf571b8fa21f546d2571998520bac5f557178a7e3342b8ac3c118555c4e1d682aeae23184c146570f99b20bac6d2570d85d63362b85c5eb2ce95c265fa82eb189d5c0eb818c48ae0f1efc3d987bd0f563b2cb3a97058b861a62b81c2eb17e15c066098d592d1e354a6a0c1a503463502b7fc3c118595bf62f39532a27b0f0c89e56fb84460f04b5693c503a55a362e7968cadef5bdc17596f987820f0c5fb56f787820f0c62856e38f7e1ecc3de87ab2dc55bd66f1959f1add5bce6f18d6b05d633cab78c2eb19a95bbe8f78478addb28ac1e089b8add71efc3de80a7814e029410d4167802a059ab74c13f07320c3ab73c069088d5b9617f8174adc74a5413456e19ae25a3c60d56df8c12184c14856dda85e511ab6dd68f16895b662a5968eadaf142428886cf0df15b56283813902bd513ea27855aada74e442865305a60a3682b68c17f27220d6ab62c54b2d895b3e0a696a0ad9b09141238a312b8e282ab65c37b2d9546968d28772ad971524b5152e18a8e162c97056c995de2af4b63c14d043e1f1437491d8ad8b1a2434587b70a761524a23966b149e361452684b125795166a2c838ead87488c1ab56c18d1619ec3e2886ead431d042c381a52d41597637487cf2cb958762c6961d27095afe8d293e68dd705bc383854906ea1baab5ec3cd1a5d5ae63e296b890df34b46d18d0b1af20f8443756bb829a054c5ff56b9843e15240a786e723b1598eb318538ad6f05bc6a756b58d9e1bcc2ae966aad6756c460340c986d20322ad7c16d0e1256bab58c7b702f647a40bf8e61272214e237fc7830dfd5abe0118446ad5b088c1e083f4ad57090c14446dd89721b72b54c22f0b5d59162c49644ad4f05b46fc82ff2c56217ab52c5cd0ba61a62af3c14d0782087caf383f4ad47053c11483c50b1e24b4af3c881110a208441695e6ad43075c417c82f24f147660b6870923b15a7e1e1964aad3b1f240a6858d2cf95a6e3d984af2a5a15cc308969988ba48b2b31d6630a6d0326115963125760322b4bc66d2d0d5a561dd810a8193152c3e780c8ad2712c429a56918cda1e12b47c7c5044a59eab46c5d50d315a2e1dc959ead13111ca9656878f661eac3798784946f053417f8195146e3afab42c4b508ba15cab41c04702bd5a06121824706a959fe95d8734acf70f1cb3d567d843e16ac46f88dd104248bcaf3d5e7032959ee2c686e92cbb59742d556798c1218b241cd23f077e068c41c56779cc254b2b3ac6090c5559ce1bf957a9b731a4c6dc56719102218c1984fed82fe59c4a964feb9fda1a8c7f55011a0221a8c8074dd184523742375c1530dd64762b38c6db06b557fe1af95feac7300ecb1c566f9002031a6e8c14d07823742b36c253051959ae29a853102fa111ab34c41b082e14c29c8c24708361b6c2ed4d0586fe34148abc253121903269c8943922ae0322b0cd6191e29599e1919066accb1d1c0d48568acc712c42ae5661848a090ca734739a35a14da39ac7390f261cd2772cee504f25152b2fc1050435169e37487cf0b4d326e37586e91935169e2d3965d91be237449189190e661e5c93c56118a6e5844298565b9b521bac6c54c0998a656c460456598af6595e107853897b7054c5ed5655ab6234426dacccf1b6a3362b29ccf519f656c465a565182de4d7ab27c249051559363a18390a5bf4b7c3b9564b86f6561ab24c44d0af54c263749308ac8f21ac1a0563f8ab658fc2ae564587864b32b21c7c926c95676ace9465051959062798538ac7f12bca96563d84fa09bc814563b8dea1ee26b3c22b10921b9c3cb8d66ac73201406351d9a3b21ccab1bc9970bed58d61ba95b115dd58ce65882ff196d578e0a695e2ac63152cb17c7cf0b5d58ae433962aac5b009c010810490df167c3a182ff02da21bab15c871067a0b1c1c852e1a5c216a2b14c58b044e0dd43e796272573044495c5627829a0dd42a587cf03aa5642b11c17f06b5165e0a683c722b2163446f88dd104248bc0c981f90b2d578e1e395e2aaa74b7caa954578f9e1ba42c69159078e515a61bc14d02a630da680c54b0f9e08acad885af1a02348cb1188dcac4b01cc146562392321ba43a1876eac4308ac2d788dd245e0534ac893a703f204440e952c1a58216b2b0fc2530515587691885aaac371f3c654561984fa382a7e1cc352b622ffa705cfc31c164352984c76f0f2e1cca835c14d0329382e191906a9a5305347054c1f9a0e307c69481a32611585e3e485890b5558568d78112969f2d3c6d256138b1a0f1496654db8456536ab08c1790989583e0b6936483ab07e40ea560d82da3afa98ac7d7262a2222b05c7cf27214c260b6814d26114e461159390ac131f4c2d756078fa6169ab02c7d310514c2610f93090329580e14682532c030e0c14955ff8782) (ReplayFast.packedGroup 6 0x5d9490887b306ba204423a94470ab617148d185092b963efc61b82ed211a2af41e38b1aac0b03e411c80e7093a122ca23855b2ea656ecb9e55f7965637641768cecab6b1ecc3db9658a5bf03c416852c5ab3e2e4a914c39d2f0d46366028d1f231a345a07cc49b01f1064e8d6966281f3064c07c87ab1d8248a20c9c0f90f56064cb399229ae762eaa0c9c0f903262eaa680c35d2af62dea0c9d71101f2125cb5281932e16021c3d5973b249208dc6f983c924b25b84b02811b2d9e5d4c705481f8cf22f320d7c21b103e56d20c8c3bb1a4903e6b8881932e16190403987ab032256fc6808ec1299248a4962954d25be5db4b468233010e02143df87bd0f6e0d5cbbe80f90b4a509440f81af23ae0c5296fc2332b7e01cc3df8de3152635bc9dc87d72bee5d12962d2292e2206443d58d011d825324adf807325be5db4962968dabee5c72962c28101ba08cc04380850f6e4b141ad82b9048e0f3c24b96a52d1a39f49dc81eaa5bf0a0406e87ab1d8256fc043808500e6378c6b787d72bee4b1415c83b32de948a6b8887ab1a023b040c9970b010a0e0cbbb4d01832256fc0c986530f5648a496f92492af659cc6f983c907660d74680886eadef5a746d356e186220c3cb5280f9103d4b7e0c986792e220644a6492292eda56fc03996f72e065b82914c1912b7e1eac91492492af637cc1d9835d2ed548a60c89711189e378cadf80731ade1f5ca648dca9a3b163496f4191832619e43d58d1d2af60644b84971f2efe5c743e687ab2af65c4403987b7287257dcba0922906ad5d162d2977c83230644b84c3750f563474abd971e9a3b5c44043808500e61eac1ae828103223b0406e83831a3a5dfcb8483db05724674962c24504661efc3db835b258a06c49de85a52d195c263d58ec12e3a1f343d58ec10f6e57dc1ad922985fa5c241d983cf04564d94b25963103f2356469288db0e8648a2b84c0dd04660ae493d92c4abef05ac9b24d1d86ba06443d58ec12e3d06460c9971100e61eac0c88d1d249259cc6f983c9076657dc6138cd51b465d446858d2d2de705343a196a6ac571d0cb158920abef152ca1c8d112d1e2fea68ed77f0cf21f34b9e8dcb2e010646afb92492ce60f246f996f3184e34746a28de7043e05340b682ff032248fab79c22b1a1e36a46988c2b05fe1634b9655f7ade65c24bbd9782903f1efc3de813b2bed064eb8880870f5603840c992491d8208dcabd967307920a1c15e92c52eaa085c0139753061e207c3d59249079237cc760974516962f2c5e68b8f178a1f1441457458f5649241e48df31d825814b678e0b092e5a94b8286f8ad9f1a8c5d48baf28ae2d12b02cbc7169a2f3cb028b90a59b0534614481f846e1eac92483c9057a4b140b5957b06ba0ecc6f98ec100e6207cadf976b285621be6248de52d8e346a40fc7ab24920f2415e8237258a05ac14a957b06ba37cc76080730cf6207c3e6942b092e21ba8c6c21f2d9d207e8c68c4b1a8a379c10f814d26ee064640f8190a31b1f4c6d48d31105230aa0c9c19317565c4407092cd0466463424b9792a31b5c440c994c900e605acba28da48327038496682332e425c44bc2918d27725e34b9d8b7b02fe01cca23837503255e363df85a52f25064eb7987d3045616bc46f882102d6064c0a38e9eaf0b5cec24b971101c24b3411997932e225e340399784af1b125c07092cd04665c4404380732de65dec3e9936502d65e32bc9c0872f1b0af4161978d25895e4615280b6a58b1efc3de97552f0e4b12aebc1b92bad5e3e15e86492ef95e36b4697210f6e0af432482a5072e5df4140838323560d6a89cd13b0d4644e2b9fc7d507e94b36b8880732e7e4b34a64978d2b822eac6aa976d2e07592cb81578d81c25e261d982c2a59b5cec96683752e7d4b36b9d97112e7e038496682c307a25e22b81cdcb2e055e2e1ab828106b55e2603987bf0f7a046c090978504360af4bc3c0b12ea94b36b9f977f01c25c7416183b32e020bac9668cdb0b1a2faabc2c16b2e8b50acb8e573fae2201ccb79973f2e125d14a648d6f2b7e1f5c6e55745ae225cfcb7980732ef65e0cba28d56af071f4c6e58d56af03157483d577fae3a152cb9d577dae0e1a64309828aaef75cfcb79970d2bf15de62a58a4caeef5b8c14557378fa20fd2b88d7370d621904b8856b78fa65824b9d88e7029a221cac896ad2d6d375e6d48c2b2c26355a5decdd72eea2ef45e257758a96150c6e94bbd8a7e2ef2bb9d7652ee30d14146576f9f8a0c8c83657598da20c4ab7bd6f72eb15db63e787d11ad15dae6f18bcb189e5a746f4576981ea01c2bb3c1a32c395d963d982b1075a5d52ba2c36f2e8955c62f39570aec701acb7150e180ae01548705761846208941158b42aebf181c008575d892e5c1abadcb7b20f55d4e3df87bd23a9579eb9294472bce5cf4ba9858d2b3e3562baccd71078e306ababd72b1751579eb9e97532bcd5d5632482aeaea75cf4b7b83c71ab15d466d086e91b45579ea2397252bce5cac0a69746ae9f3b4ca23574d8bda59d2ba5c5ef2ce95d2600b933eae4b511cb928d52ae8f1f4cb3e5585840e5612ba2c36d2e7f5cfc5e557058b825c12ba1d59f2de1579e6d38d552bce2eaaba0cd0305d632bab84d70918395cfe5ce82eb16e95cf6b8c8c12ae772e4c1758b68ae6f0384b9b573980de))) (q (ReplayFast.packedGroup 6 0x54437d8feeadef5bdc61457658a961f3c17696092c42237cbb28bf6adb70bb46595551adea064e07c8b1501f202e43d5973d1d82124420183d708120874aa8977307920ecc3db87bf2ece064c0bd96b12e56049cb6d8ab0832703e405c87ab2e7a3b04248840307660f241eb8409043a5544bb987bf2ece064c83d5773955e2ccc56295e3167555463d584912e7a1024103840307ae0f2476080f92aa15d9e3e7837515362ac4bb38aa2960714ec8ef8b02aaa318243db974b2e9a18ac58c955106ea5962aa8d55116295db609b9682aaa317143df907b2b9a15741ab8e7d2446143a3dfc54b154d1ef63e787070a7e55420d7c7bf0f7a5bac08281aeaed75ab41758ab4aecb248c3748734aea304dc72a51d7ad02035407391d6ae8b0dd45c95741ae822c241ba8aa4ae830db41b78aaeae7b1acc3474cc39b6a330ab9dcc1b05da2fa2b9ccd7105da332ab98c2e916d110ee02e843aae57010404556b18c1218a4343868b2d61064e2ad86090c521a2cb95828923ce0104a32808b004a008c0c9572b8d16090cb9c97632e6112463598490ae4b1f2475c571f87ae2042affc2e929fa2fd4aff8cb2ae230f0c1e08ac6ae130ba41169737167e0f145bb4a3d947a0ba44f849ef94720ba44f7498b93160ba44c056e193d20ba451555b392ea0bac4b1449181d21242ac6c21f029a563290fc2ff247d1246304862b2e165d34248853b06ba02e407c96e11b6a0dfc90f96f52b665a34437c86f05da5c1e5f88cb12d8e33d2ad9d5b32e55572eb478da6ab67572c17695b2ae0733cc1768de2adeb36941768cd8adc314ec1ae80f92dc20dfc90f95ccade72cd45558af12d8e2b02ae6d5cd2cb1487e3d987ab243d5b8607c8b2719d614ec1ae87b30f562a7c2ae931b1ade5b8455d968f16155b86b7082eb2c262b0a248c0e909215b8657682eb16715aee5b494ff85d22e4a982c0f9163133a637496f28d1f33a498282ed0d1d4c1667494ff19ad35be56e8ae9156a1f546b1c14d1ba207e4b7d4ce981f2330e57f8d6f162d12462488b298d5e5c2a581d4cb16525a3429f8aa895c7330c5818ae2964f33a45934cc399860bb41748d62a31303e4b2c4ce9a3120bd4b5d4cc399860bd46744b27a60a2cc2581cb0305d62c9ab5bcb9905d22dc2a80c2e919b153f667982e91ad54a465ce82e916e936d6a808db4a31335a41748cf09adf0bac56f4ceb99d646246b782e919ed46268c4929099d733ac59b4b8197020bb45b14bcb97962dd41768aae953f5adca7e8aa505d62a7ab69cb072d5a2b0ab5dc2ed19895ade5cd8aad05d22dca248c49101f21accb2c568d96e22f141768aaaacb32a9c5d582ed16d15146a2882e92df151461e08ac0a60b2b9c1758b0499d746245844c1fa85e4c142a48d8489231acc60f8ceb06fe035407384910f6e081410383fb0a6a0aec90897649a130aec20380a9040a5d92675cc1f01f208e406a80e709231edcb3486090f7e1ef4b83862b0b9246b439c8535087e1244a284c1f850e049a429c54119d520d62a5854319cd0cf609c8506824f049c33896b705260cf41d9810d2d6e03e41ae962907920af4baa80ad2d190cf608682c282930ef4605410d81f2049c34596b7288e156c3df87bd0cf602e407380d5067a0ecc149828d1e3e0d74124962907ae0f241bf83fb2cb25d8c68495cb2dc6307c113807500ee04341f2802100ce167c0af821b1f7e06740df8835106e157c429841105a208fc31f80a308b222a40a48012ac53511cb149725044e55fc6ab8c1310a31f3cb10433dad6e0a4c3d581272d6e03e43d9878b01aa11d4073855b288e0d74b69939906fe081468495cd2b9603b433d82bb051a0a54bb282492dc60bf490882d1004221440af886b1f7e142419e96baada70d743d596b701f21ecc3c580d501ce156ca23962907065c941138dd72c62236c91996cf8cf60aec1468f1f048a0a54baa97730492096408681b505a227a401856b78d66049ab2ccb19157a2c5458d83752d3958a6a238b19157a2c4458a8aff02de1f3c1ba8dd0abcf33541748b14ab9b573458d4db599ae1a3e1748d54824f03e424e848b1b6a1a3c1d9812708e65d2cb4694472e7a5c74b2c821f2b3e5adc6aa52298f7e1ef415e8293051a0e0c1a592290435049e34783b301f2511cb14970b0cf20a4c1ae95e707de049ab64ccaf06d23362b46c3c90f7e1ef415e8293051a5e1c1fd837f2ec6086ab14cdb501f2127424184788d1f36d43478473058558166f18de90b1a313a9a2cb3316761634562468fac0a1eac201837f06ba101c1028db5288e156c07c849d0d1e1a4c3d982c305725c2c33c8677048a0a348cd96e32b9636e400a801f00425a34baa815f075a3a44b6995cd05da361c9a28da52c5230a2b02d6052cb353241ba971eac0b36d416186792bcd36d6a23855b0f561edc07384752c0a59641e496c906ba102414982072cea17146da83571cfa3c7c0c48fbe9b6b0d74149974d051203e4aea90dd2dc60bb4010815f0a2236d2b64d6052cb20f5c1d983ef01f2511c2ad907b024f0fec1bf95cb2d1a049c17695cdad922c62093d5cd024d5a3658d82ed1b4d59663d987ab2c0a101c102840306fe11dc40880d508ea511c2ad82bb2eca4844b2c96751d22141cade8093186e3efab2cd6050f56100c1bf8407040a03e406a84770576) (q (ReplayFast.packedGroup 6 0x2ae4ad682ff2c5528deb63821f02da28dc57e49ef97962bcc5628afb1676087c0a682ff268a20e2437d1a526ed207e07c8aa68f7f043407c82c3176e475c1ae89ef0f7e207cb46886f13d70bb466a486fab7e19e4437481f8f7e2edc4f589ef0f56101c10e810d05720a5416186531a4e35745a59457103d357632982ed167e515c33c8b769a4f1f3c8eb835d0f6619ec2a5963111b648cc69382ed01da5acc168814d049258949d347bf81f22c5408682c3176e475c1ae89ef01f219e43df95cc99cf5bd458c49eb93d62ede086970b05850436074810c973f2ddc1748b9e963b0ba467a8ce7106a27b20edc0ef01da33720d7d4fd166504360d7810d1751064e39c9446821b06bc61387b3163a076c33881932e3e039c06a868b0d1206bc07c87b7043e0434b959465004a008c0318061289e0a2c39c835d06fe511c6d08da30f8a1ba4b63814d28623452086cb1d03b619c40c980e701aa1a2c34487b7052604341bf959d051a090c8cd9763176d338e1e396a099830f1c6a34bcf840e101a58ec1af1aa606bc58e82e919a92edea27873896d70a4c1a5828c963f58ecb4392bc963b06bc580c0f916292b86b5297050df927b637487c5045a0dbca4289292875076e07481db0d1e1ecc6b949eb8706475a4b9ccc112e63572417c229043e2aea0edc0f9035e5a3457081db01ce035411380f9035e20bc3db8b010a7627ac1768a85150e31246f28bb72eea05341e391ad2d4250446ec49eb8a9214ec4f5883513da2fc467a8ce1235a05341e394112d4257da580c1af01ce035407c882f06ea089c0c98b01189237940a683c70f8a1ba4b6394312d42346c6e98dd906fe5a6cbb34b018f561edc17689eb2e0e27b45f8837f23560534201973506ae0adc1e48e7d1fd52b866da81da92e70ba467141db81f206bc41780b90f6e5a34598897112e62b0459a87cd043e05341e396a106ea1ba4a1895f703b62c942c78b1d01aa039cb4d84af235a5bcc29d853495872b0c58041db878e076a561cb1f05d62b82417d703166506be0c980f92a022dac3d58ac30f66358c56181af032656345b5837f06ba20bc11787ab1d822b0c34581af0f9e064c05c87b70b5e23848d78bcf00e60a3412196e323365d8c0378671289e14dc0939756905f064c07c9501105e2daa6b1c66f07ae1e2a5b5c1af16d6152c0c9955115852dae0c98ac30d1635bc6b1822f035e1f3c05c85af11c246bc5b58073052532fe1b7939296d708bc0898bcf01de03b465f837b16d5305e2bf8c169ac703a46b1557f845e0ba4abf9485076a32ea6b1cac3035e064c6b1958d8a96554629d868b0d121edc06a80e7288e2634ace8738a72708bc17496f92afd358e07380f90472064c05c81af15861a2c6b7835d045e1f3c2d788e1235e2f3c039828d07060d2cb7588db24661a243db86712b3a5cbc29b96cf0766358a5e7c22f02262f3c07780ed16d54dd611885aea31308c49c98231231135be6b7819301f254026b7c0e91add4626abf9485076a2bf26b7c1af01f21efcbb081af0f9e16bc473888706ba03e457f96ad1579358eb1492c49587064c07c8ac32a012f3e2a587cf0b5e50ac47081ff2c292b0e5618bcf06ba0dfc8c487ab1d8206bc3d9854b045e1f3cad88d2705da301cb3d8d731a45349ead8854b045e1f3c5f3967b1ae6594a5e7cac3105f03e40d7882f154d2ece115854b0f9e59ecad88af4905f08ac2a5837f06ba1eac76087cf01721eccb1888df11ba208491795b1156e59ecac68af5076620ba561c1af01f22a7c56180e906ea08ac2a587cf0172358cb9d8bcf17652b0e07480f9153e08ac0d7854b0f9e02e4ba08d6f15862aecb3d8d271615475e149828b00c65b8a6ebc9190ed92f3e2a587cf0f661eac5e796209ac70bd41748d6317e52b0e17596d3158622140a68dd1078220b4ac54d278456152c3e787b30f5658c446f88dd11ce208491788872da65dac55d958d179f0ecc5e0c6790f152ece3e7973b2cf65ce251ec2e92b3e0ed465c4979947a25e20d7c0b901f21ecc0d78aaf17962dd4948868b17662f046eb8bce97831eac7608b4d0f661f241e3882922b22e4446d88dd079222ac9178403080e4e7c2a8837f040a11349ba8bc0835f03a40d789ef23ae349aa80c2930516010475251d78f66375e337971e9a4f02e4615822b2bc636a24f7d6f5260906be98280b901f233ac11c89ef147a1a2c6eb95010cde349c5bd87b702f603e43d987ab2e56035407391d7024e46ac3c581af23d1349e05c93052a0230742488d272bfe355aa80cc1d0456578c4154dd7a60a30741ae83831bae349e07c8ceb032619bc0a6868b0d124c1451e89ef045616643d987ab0922035407391ab0f160ecc1e8957f2b3a349ca2796951da605bc6b24c1d983a0ba45fa4dd78922375a6b9c3d7105f19e4408482b99f60ba46b94491aa0257e20c9c6b303261eac248973d0812081c102821d08060f5c1e483b31d82182405c80f90f6e20bcb46970306ea55446788d43189237940d1814d0dd21d0c0e996a71056346c43195e506ad55463d982ed17e233d40a696a12bee5a642bc482f83261eac248973d0812087420183d707920ecc76080b92aa220bc1ba96f6905f1f3cbb28b4b171e2f340d1858d0e8620bc9c2576585da2cfc5b2882916ed5bde30e854b2eca5bdabb3c093186e) (ReplayFast.packedGroup 6 0x1edc29a85390a7610bc399889d26b5075e5bf87b30cf6075c1d6891f1719075e5bf87b30cf60bf490881750e2221b40d288b1177e592423e4195801a065461340a186ea150c383816f014106560068da106ea07f4199800d03ae065434581db1b421f1411387ab0cf61edc0fa814d0dd20f1ca1882d106fe100c20483c9040e0d5c17e92230662219442f88b110e211fc91f842f2a5a34ea168c1fd066600340eb81951b420b441e496c085a307f4199800d03ae0654086868b03b636843e2822703ea05343749431078e1eac3d987b7080e081410382d1075a165c8c68d150e7e12bc2bd94cf05711cfe04986fb1ff5165e113814d078e5a843e286e928625b1cb5c879b0a7634dc69d94111a7d0b4633d87b705fa4844198886510be22c4433847f2c1a10bc29c8d1483eb1f1411387ab0f66053437483c728625a846d78db303ea344c1bf8403081247a41e48205244615da0fac227029a0f1cb508db30f8a1ba4a188daf0f561edcb6396b90f3614ec6d68d3528220f245e741958d16379c6268db706ea167c0fa814d06ea089c3d987ab0f6e347c0b696951a8e0f242038205040e0eb417e92111d7e21b441181950a76150c29a8dd483eb36dc2cf8c4d0f5605343db837f02f6100c20483c9040e351c1ab9695244605bcb3b8dd483af2c04006c33303fa04340eb881f175e0b44345869b168a1f2411787ab04d61ecc33d87b70b1a456446d88ab0dd2515c41493f50ca6165c0778eb908fa1134006835d06ca100c20483c9040a081c5c58b7906ae488c2bd400d881e16341e3915911ba246493c873f0e7a1e5ca2b86e911be248c3e4852103ea17fc2ef950911ea1f8c41d800d0871165e5c483c905850b463e481fd021a2d344148b91079223020ebc33313de075c2cb854b0f9e08ac3d581fd0d1604343d9867b0f6e58c446f88db11ba248c91988ab12321efc1ba86e92b6250ec16880ef27f211fc226842f10720dfc201840907660f2410282072cba0d5c2bf92230af254b461e48398cf608acb1888db115611fc217854b0f9e237c49183750dd250ec6008aad076659746b3857f17fe20e46014aad8f661eac3db8407040a081c29c9211075a2fe41de965d0afe15e460142d18dd250ec3d5867b0f6e2fb45fe8c2f01da0dfcaf7840304920ecc1689309052a4bda2cbc1d70a961f3c4f7822b0f560ccc0fe868b0f6619ec3db96310b2e236c618887127f20dd42268c0906fe100c20483b3079208141038c1106ae0bf491192190af6311a2cbc1d70a961f3c4f787ab06660dd4b1083b308060dfcb2a41d793de0ccc6d48c2b029a0f1c2c687c904561eac3db95e310524564a04811111ba0d742cb922f0806102429d85410a8e075c1e482071a7a34e4a088d4093df03e49828b1b157a1efe1ba96d88d1f488ca96433381f20ccc3df96b701f207f434583330f7e53f43478d53044e076c1749451163a509c5f88cdd110a5b2c0a688b119c25a846768839895e19ec23f847d085e1134ada47bf81f207f434583330cf61efc41c8b9f13de2e4a51bc05d04a127be1b782e92e122cfc44288e322b120e633d80f903fa1a2c19987bf0a9632fc1ba97008f7f5d849488c1d1056337c0a683c70f9216343df8d5b2bc63ae4a048111085e2dec2cb853b0a823b4c6b247bf878e05341b6940886675d043df8b0516662aac59a8ac11c2a5c44b9b86e9029a220443183328f7f5d04bb08aa70f7e2aec58596d916111efeb8887d707ea2214471964b158a456459d468f9ada0ba467a41fd8f5607f4760868e8f3f0f6c3d987ab178107f607c87b30f561edc0fe868f06fe100c20483b307920f5c10e8205040e0d5c17e92230f3e1efc5e5968d0f9e5d945a58b8f10522f323dfc7bf107227bc1768c51181e312437487430a964fdc2bf8577188527be5f88bf706ea152cb2e857f0aee2fba41cd403189d1efe3df89ef029a20e46f296a10aee57da41cc3750f9e20e24f7c2ed06ea05344f78cf5196e1ba46d5923e93df0dd43e688398a9658823dfd703029a1efc6a48a371bd11efe17687d3197220a467d479f96061e7c5e58a9b15462ac4b4686e90e8616349fb479f90721e7c3df8b39155a2cc241ccac5158e2b041ba965d0afe15dc55f47bf8f3e1f341ba814d0f7e15dc41c8b352d422caa41cd69d0b022cba3dfd67d166a20e457c479f95f62cec9a2972c8403150cb9141fd81f219ec3df83b30d1e0f241eb89ef0f3e07f45c083e30e120d9455c8b4b171e2f3417f87430f8a080255cc7cd2eca5a320fec1fd1572301c6918aad1a352ae61768be7196a32c4556c3750a965a720fec67b07c60da43848aad1572314460787c505fe1d0cb06886910d621cc47781fd07252ae61b4879b2b62350a3cdc14d02da0da43cd4aad86d20bb455695b117e12ab61768369155a56c40a686e906d232dcb198df92b725832556c16d06d232ec0a6879b85fe068cb4a960d0f365514434479f97961e7cb6d8d208f3f089c3cf82ed189e35246f4814d05fe28deb0288388f3f05b41b18cb917ea33ec17f814d247e5a5443a879f2c8d27be33d95d513de28dc5568aa115362a8c55887cd07c61c2417f8743040348fc43a887310d623cc1008ebe946f27bcaea8a37156e2ecc5784a3793de575451b854b166a2be45608ce915cd28de0b689ef0e12575451b8ab5158e))))) (q (q (q (ReplayFast.packedGroup 6 0x52046b740118d820042567c6810d063332564cacf05ea0bac5644acf98ae0bb45674e07a73a00c4967806305c1376664c86ef1959374600d8023011936de1168bb09b6b106420a84789b5708b41fb4d6f9ab20ed4699484f8d061aa442782ce9ad34c8408a4d6785123596307862a9ac717343154d5d8ba25aba6adc5cd2dcd2ff65fe9111225613c47ee4d4989da44326a3d111223e136c7ee4d4187b619e43c64d3f87aa492269ec7b30f4e1af269cc0e903dd34de31386290e9104b60968e64926f1f5449b83f297c30a0c3184bd197a22f841758bd6987b105c61e4d3598de2f641db8c769a4f2f5c64083bf18d9348e3e987c91ae134866ec8de50b0e3122585cca70b0e2f7a584cb0b161134566d18d53078a309a689c0371dbd2f0e3248bc2947b194c51e482f844e20ba67dc7152d2533c61b4960c99db1c747f64ce98d0a4d6a25ec7150979338601c938299bf1c74af74cdd8c325712662c75528410f4e1e9928c906f167c41b4cbfa7d24faa65dc0652ba127be4f79608996f00fcaa74cb19b3e36642c08c2898b701940308c518a72156a627c37706f22ee261ec6110bb530c63e785aa985f47b420f4c1d90721cac396912e98230064010808e981f04741614c09ada2477a603c01b0046023a601c9432596139c266900a96032c046018cd705c63552601c2e705e232f2600c7b30f6e14e45ffc20f0aed234e469888e97fb2ff47f084eb1fa92ff627784ed22252fe687d90ff1e5a436413b8ae697eb1f34a184bf18fa63a3cb034bef81ee048a309c61304c52fb687d914304fa3d12585cb0b05c60bc46784bcd8c7e4a4c4924b858fa64c0c3544b31970a2cc25e5cc77191e0dec5ab4b09961231ea5aacb5d16aa0bac5a84b95972a21e2488c8510faa08a4a8f89109787184ca504bc19e5a43fc13b90d8977f4204792827320552ede112814f25c12ece30884870d312ec65ca9322973f13ac2124b95a61621425c8c4d109c645ca5c7c4e909c2133c8044b8b9eda3ebc0e69052971301749394b85ac7a48f25c0c5e921a92de65bc8f231e2209d478b4b7996f209fc139902896f3406c13b907e969b179c2f190d29693184c1324b319e264a7c80b4b1d85ce2d9a585cd6905ce3312584cca305d6316a581d52d0ab52c0662c8c7705d6323257ecb930a8e3532579cc8f191614fc6434ae7991e322c2a58b569577323c642854519152ae62ef90c6955b3efc0c4907a891b12349164083925600e40414a3d8bce490248fc5230aa91486290891e93df1f4cab2498b8faa4c3c99249798aba59042ad492f86d2476248fd7612e4d23d61188229175123ce80484d920012276a178c1f175121e63ea83f890cb14dca23433f8e120cfa428c7d50d511a9e98086a6907343ec8928729224d20ae121828e9053307ca178b9890471f4c983481f829e381a3cfc54b1aa51cfe11887d70b5e488498e4711819e57ea33dcc270a962d122cbc2a1019a0af2290d7610452088c5a444918aba12cc2ad447f82861432168c29f03620f3c1d741fd853e0f4415d41dba2b221e49bb41938a76064a0d7c2e919b627b466841958be23a420b9c7cf02e5049e3e7853f2a2a1482086cebf03f20e4a07cc6e70a8a16249fb400d83fa19c4006879f001a1eac76081db2d7600343d58ec1024e354c07c854b024e076c11381fd021a5c843d5800d1d821a2c33d963111be236c49188ab06ea56c46ac86e90a421cd430e8d4b01de11fc2178a2b1a0620ac6a7412783b60ba466a80f903b6049c16840f983b6089c00687ab1d8203e40d7819509221f242d788e7110e509c6ab41db81f22a9c07c87ab001a3b0457f80f91632076c58a457b8dd215eca1341db81f21eac0068ec12e82049c0ed4333a5de49e2168c2272c62239c443854b06f655fa0edc7d10a964622093c00d079e076a006c1fd021a0034337812703eb0f5c16141278e7e043400681fd0cde5c84344868701f208e409392910666262c38882d10b2e068c2ed83bb2e622e64af496971729049e41483750e7e07d40fe800d0cde1cfc41480f904721c442cb812707665b1441188511aa5049e08681fd001a19bcb90868b0d121a1c07c87b30f6e4ab415f97550056479c2ed96b5024d165e0fe810d103e165a414c73f021a00340fe866f2e421a2c34380f90f6e25e40d787112e9220a41ae8b7b02f6398404581272d6220ae0bf944f1da520a62488a3d1aad1cfe07c8aa701f22af407c81fd001a19bcba08711163208e439f881f15fe208e0fe96c5021a003433797210d161a243d987ab0f6e1f446e88dcb02d601cc09387852d6a598c20b92bc903f07f408680f90c520af4baa80ad23ce48a239fc1fd0cde5112388c1fd001a19bc3d587b328c5165e33582c28af724a439a447d925256b2199cb4305d22cfa168cb8505d22d920fdc08b051907d660982e917d5076e08682c283af091415c419590562cea006c1fd0d1603e43d58333001a06545e38aab16922ec45e48bc316e2076c110859f07ca07d41e4840306ba075a0facbc916920f1c3d987ab0cf61edc5c681a30e8607d45bf837f081207ec1028207125e0d5c93c92230aee2d1a0fac7430f8a1c2417f88f310e648fa0ebc3e50b3e0f1c3e287b30f5619ec201840706fe08141038b7f0e12075c5dd81f524220eb45c681a30e860bfcaa341f58cf6) (q (ReplayFast.packedGroup 6 0x1cc66a93bb2e065c14aaa8447070e173466f91a107ca329463d8b5b15ce324c63387d10452167c07886850e1205b40cc935f103a0ecc3f988ed29e2067439d95e0ae0b126458453bb9916337466a806518225bccac0826d05ce125caaa8e611b3e0f9c3ee93bb07920e1470c9622ae075bcc66e838704d95c060dc9790adf32f64aef8c6eadef08942c092c0ade718c424c9534a547324463792a317b136c6326839f055d09b61368db0add70194a1a4ae995d23daa977d2ef214527464f189d105d62752320c6410c861f02b2fc0a72cbd4a8e3a1858d044a4a8a5a8cb5105da2a72663ccc7080d302638e8c08a9c71bbc2a394e2acb70ef49fe54bb8be252eaaa9c6770cd2176aa71c5892aa52d2e61b8157169545f6b2d8fbea2f71904322931e90df1f242c6886ea2a7170ca7142ad855a1a4498f4b4d969a42842ef909e9ff70f5493b4ff7a2fa45ea6a1c10d1a853fc67fb91531fe213947fd515389ce13a48a94c5f98be0bb456b56b98e3a0e12800d00309c240029e7c41f0c024f3a866d301203e137c81382712199407e80f8271213d42de85b827120412c1e2e996b895d309c47c0493192622c1c5744cc784120b82583c2e505c62c1a574cae905de331a8a6c5e90bc645326d8d01b04e241fa068c0d11b615b8e346800cadb70b0c05482baadb319bc15d56d399ba469c97e91e908955b4613d90c6ad9f488c8f456cb81ee0b82b62c2250b0216b2b17c22f2c5d5b063ec92d4ac471c74b115503aa0652bab5dc2a70eae0ec2b5cc2a32301128e02b84130fc61f8425194a4ad6f120498156b58b9a171431556b384ce472c033919ead63120422356af88f654e2678c25305c120960b6882519e15a9e0d183bf03b11a3e34791e8ad43005c020933ead3745d43519176a4b7496c37c5699858e0a6ab4bc0e903d95a4e1eb8406825b04b48d253a18b464e82b48c62f25a95a362e685c50c5d5a1e36c831697fb13240498bfc8e271fbc389438f83460e3a9ccc23527315a160bf871d23d20d6cb3ec253070d06de0db84b70ae959ee8e78164acef0a1459482e0acc70f8c0b68830acb7596c27784e32195596e86884e921894f1e1c383588ad716b49e3856aacab1e5c1c956538fba100ab24c74f102159061eb9314ac7b4c0c769563386464162995c0550bc653ca353c6a725d104361de810c83ef07dc9958908ac630bb434195658fa655947f540c1a7b20302b15c5d10b9218aab14d3d901892e062f18b80ac4b172c2e1862cac4317442e4862cac2b172c2e1862aac1b3b4c66e8cdeac0f4af435e56058222030aaffc03b0396031aafdc027002e057aafbc60d29dd57be2409534abd3473c76b55e5845208b455555e38a2a48325c4c23d171139261428e48a7b74f6c49555d18a2a5292aa9c7c92aa5217e09584dd065f1b04255410d86ca0bfc3a186e9021a217c19748678fba1af2086c86710e204327f6cfeb24423fb2ae6c3ed0d2a1f02ae2c60d088556e636784f90ded54060dd9500a7330f549cc4a3b94761dc2adac237080156ae2f6862aab5313fc2ae559d984e05345d4558d895e3612233d4fd0bb6119c2bc557f8d9a1b3c7585551837a1d641d6554792521cc2aa2c5ed0ded547e8e19392aa0306dc01844b9a9fa12e423185da897312e438a966a88c7118c2b9536fa6de0fd29acc1bd26b153f63a887550bb553163ec9690a987166c2cc8d96a95b1a2cb3a4161803600b40b04db1802e36c2a27c60b0e2a176a70bc0452719384e02584fb236d383e2cf859b289d012602491b6913f00f49c9889f0845380e7098e031c1e37b42e68e1688b7167c2cd80a30c7e116a70bd4c31c2d4c96a049325285d123e24796e6a9431bbc8de546383ce5db2a28c891083d513e44d87e31146222c22a800308454e4e2cf859b2725380e7098e031c1e482470b543b89ca13ac773542f8b361664a104e118b36167436084d5285e3844252542f8b3616643b284d50b214bd62cd859d09b21b0497a8426a8431d942c852f5a5ea1292a04c59f0b3618e422954038b3e1674a6253eb808a0a1c0465393813a11529c1d2f526b5164e0e68592a6b7166c2ce812b094d4d1622a9325912e233a991c7e329494c862cf829d8b3235e20d3c0570869027e423809f053a069c3f053158fb6100a987c63908b101fe01a807ea60f16341e29284979b08fc5e6530584624c52981c06f2605462e8c58268a60718642235301ab56414297dc7190a6d4bde20d84b3259d4bbe7db832320bd4b862e585c30c5d4ab636c8310a53f596c37786e91b114a4e5ec807916894a46ad48168a51b007c07d826702d149ce36b86d30f8148f638a87c10dae14e2916c4d5213148a626c90bea3b74a0430696e700de05a28ebc60f04cd469636686cb0f81466e14192bea31b1d44b424391a8360e428c4c0f125f524e6342824b127144be2f5862aa2271a043545009845a402286ad53d23b654ea818c22d00f20bbc804d321022d3fb617a88789fd71f4cb544fad8f9a5aa446f88e11246242c397879d0d553d161bd921c9e233d741918f6e9dbf3eb48184eb9846607aa6e5c52f00da112263ec36d1b95317602494ac959300842234ac39592317456a82e918f925ce4b98ac284eb411482a8275202d3a3e30a87c09ccb3b2c3154dd99ace18c26b7c60f0511326e64d8dd898af) (ReplayFast.packedGroup 6 0x269e5378a6c932715144d14967878a501c9e29426929f29bc4c947f1949215044c744ad8e821f2c3b84215842a1f02250c83d13f5115e0d883a8886316742cd84ac8817489c0b8438b881610c4846841b217a10648598415213600bc00e838b1efa027422b88011012225c44a84230b66542c8624457abfe031c8fe8fbe87170e2c81d840b0862423420c90b3082a426c2eb85c7056a432431c91c50eba1d9c37c90ca8863105484d802f003a00f401f8f7d1ca23efa205c38b20760ac420c8415071640ec15984788717105c854841b217a106485984152136175c017840b047e028c31f84a1109649741c4831520ce0e2c84687f108624a6c8624431826210844458897116a1f8422b843129351fc620a909b005e007401e803f1efa48147df44a1883242cc31f80a3083642f43f884590ac24312015c41b082a00ac8b1841922ba1284ac08a271495128652d802b0bae171c20a8a5f0df21ba48b5402b894228ac017801d00560f544dc898f02be56ea015c4a1004a00ac4d3896701c253c41c4894e934f41442508a2b149e00944f48a4305da27745299653131e0d741bf89f72b62296a250d05107de12848468a0f082e291c854896701c228da250c4a1129f269c4a790c4894312844dc90c51ff2292c4a7c419083642cc2b090bc89433c7c0d183b3129e102c20b8419083628644b380e114c2561485990bd215214cc04e805709422922530c0e11ef928661118a1920a2106417a811114a619c485990c90c72471452787c92c39291e82889dd05de0bc44b3849b14a5290e17782e5004a27a2507ca2b2dc25bb41e183b514be46c45074a37882e106c4b395850a6629244a7840b0832125c5218431146e3d4c78384a1013a3d42250c03d0186200440487e1112a12842104a3792ce126c529849714861a04527826b2dfa54cc2f194db131d289e2b09168943f4c8c4454a1980723c7a509c5e929e528268fc84249407546c04049fb8c0e28da4f9d01309b645c24e5c7b10f0d09d61368274903f14ec601431781c20ae2012c317004a207a18bc3171be628aa012c317145603dc01285cf003a53b44e58d05011d272e07b8d3f29da3fec3d58e6905c1271611380791d3127061a682669363152c533483382da0f8c4199406935b05bc2a09364934f106420d8a0f26b2292a18bc96714560c5c9cc93bb093921be2eb85c7082a106c37c850687b308d41ec92888a3b0f5c3c64317945614744dc8317277612742e385cf0fba19c4b4843179a0a08849ea80b9277621bc18b8a1313e603bc4d68a272b02269c2c08a18935b16648ac88dd11ce48bc4d683b31396261c50c81a52cc526b69c285511389269e4c3962714450c5e9ea802f0bae341418b82212bbe0eec4d385810aa2209c917887111ba4f9c2d687cf1409269e2cc89ad134e28224d6d5812c8227ec4cc835d2b6229fa437cd0504424f5405c8a1b13fe21bc54789ad2d4e209c438921e90df00bc20c841b2b020f5cb418a79133a05341dd8ff28a3b26e44d889dd1b6a19c411089c11b6a194c9dd93d510de0acc5238a1f05e6280c28e4a478832106c9f4857304221ecc8cf451d8442105c20d8a65151e286c2cf80ef0d021f1c1f081a30d52243c48488b10406520c45f816b0e0614748ec486f939621ba501ca03142629ac53083bf27f921be11082b9052a21bc1798a1f952e287caef8a869397106420d93e90ae608143d3840690df272c4378a03152e577c50f4a038d02280a437ca1314d60efc43749cb951e272c1e3910694072e142c685811505273e8689069063a41f24e2ca19033a4fa240fc5d7005e171c20a801d0836057c37c850f0aba291c4dc8a4f103e263a4d8c9b11a0a4f544e08db50ce2280c50f8a97021a2a4a4e0c6791b6926c668293bb082a10644d893d508f200bc2eb83170cf229ac5138a090b3e269e17f89cf005e00744d3815f02da05341b196951f9d26c620a8419083611e432989ad13624fa42b9820504221e9c3d984070566467a4d8d3d50f8e34144d88221138229e450d89ff077e5afcaf049c18b5a237448c95e114320f1c9fe49b1938a26c44e0822f2cb526b69ea89ac9397272c2c3858d14f1272e4e2857f138126b66829331136226b408689caa663163450d89ff021a2a2a48ed33127562472af0c3bf0ee5560620c841b2a814eee34b84170832040c2495363a2de45a426c9178a3b314e45394ff983664fa27fad3c326c64e5a537c54b14dd1e3e081878e9fe73fcc7fc85611fe91b9e373854923b14d7eafc8b92a5a3125498152a3a83607ca1c8c743072143368668fc706423ec2866c31f065641ba730d1331cc20b8285bc7c10ada13120ccc1992606125c048501f892e4c0a0ccc19900ca44cc73082e101ee02420ccc1990121324e1738ade898b49cc2624ae998ee0ba462c48d9a99e11e224cc3cf25a1066624b8499033201940478045006650b446c96f3020e337421784470b96324c32992a315d2407c23690b7013a030c4048895084213242ae90cca54737cc9af94f107660f54951535f95ce08dc1e484070f862d5c11585af11b622ac62c8ce91905324e16183c92d41126624c86711601126664984991601324e03288d9011e0af4a1682c31b6256042238e610b961854b5083e907a21f0424d87de903b125ca32419980ca3044a1688d919ba))) (q (ReplayFast.packedGroup 6 0x49c2545c01d22a12a1e00e93549507007495e4a7f803a46023a4c01d0e9129ee00e91d094f300748d54a77803a46b2380c01d0e0100c600e80308bb700742ed4a73877a4f9a1a0c88110fa21ac438834094df3c447c24a6d8eca1972535c2d50579299e8f8865d22c21d948af4a65ac66410a530c26b0486301c5984a5f80520eac1ed89ae920354344808dbe944f091c1219018842b084c10a49d1844a289a419c22d106512b61e284ac91df138447749b98d0626e2202c40513a1296e1e8938694a700f4210412d9c8604b2527c2311fd924e6172893884031f4410049df8962277a525c7d726e929263468cf0948f08c4af24a438fae348a51cc01d058a279c9674a3785222fe251ac3751f8528be3e2930894570894960479b87761e6a513c7c91a39288e1b295ae94030d7460e420186f608024f2c3652d8d27861e3969c93bf1734b4449c3847e50f24dfc4e917210d9e1b39598932b0dd4ad84273a02e41141398f128cb3179c32c498f93ce263c17482ed1469263ead989e690670ba41fc41fb8046090c00d81fa8b8f00b400d815e88af05344ac440593ce0b8c1738a3487c74c7491a82ce8727282c0d189b28053263c0144317862e0a662c68298862f26fc2bf89c28533161c53b41d78b0e501a0cec73b0e821d0cb66417187260a641ca4029805200b400d819d132a27341e0815f134a05340b8419d878606720b8c9e7048609147e98fcd058e3f22014c171005228fc4f385d90b92090c1228a390df21ba488590df058e43a20b8c02902e200a451f8457078e26ca0cec243208e40744f38245058e40d20b8c9951ddd00a618b8247048a05c41f189e7058a00a4419417193be06740b884050b8e28043e3895f13ce09144d5822103ae0aec05c8653249906762e485d90df2279c1628247005a00a4122801b033a43340af83e3106703a4a78419d93be17242ec86f9033a279c41982ed048e09144f083e313ca1ba488549e5848e43bc51049e1805a006c0af90930dd227244d08975829a3ed2419ca2712ee1ba4849419d8b8e25d44f380ed048e09142e3899f1522089c0868a1d10da0f8c1d48a7b138e06742cd8587078e20ca4efc171080a277c5034405848e090c1bf835506a61ea4103840493bf269454c83692b622a324e9ca752c46281a0b8c1711ba2171c51149a9ac422cc2363c235275d05c62e389e113ce09144ae89e313ca0bb4117868302e2274c51589a9046a277c5d286c71709277e2bf89df03665a5a515c743048a0efc2c681a31d8a4c64363c65301720b020b8c94b13ce091c11d824507c605c48ac89a885330a643634a27848e09141de83c712c20f8c4ad49e18b8e2784011801b0112288e2e485d10c5a288a2e3c2450b8d266605c89989447090c598438d8fa61a0492293c2867303a4b904337871a0cdc19c926894371514b0b4a19946626242a08a2e941f03bc8044a05ac4615624ffc3790c4217524fbc5d90b921be24f9c3772061279e4f389f1acc24e7412182452472008c2e48243003659d404589a796620a344ec49a3829a267603c81969333194cb9043ab848e09141e883aa932b03a40eb44ad8b0e12b222bc247048a0f3c22b499381725c824c8c3d7048a5b624c7c2450cf20aea18bc245062d0d06b2a834090db06f443649878fa240224c1c54b2cb9260629193e0929f09dc81249439b46309c2c38d9689a34144268904e9263178c82a481fa596250c40f89f291df139426791649113138426f84cb22cd16162c2858f0b163772437c22504460884582486d848e09143ac83b090c3088c1108962908b24c456145d78312063479a45d58faa55a22e7c0f72541130645a84c0897f1f5c25f45c78ce20aea2a9c4930939106e07792b32d5110661749188882f1f242d544158072280a017d52d0aa5007600e855d005d00ae8e39530803b296c527802b131e569446f8923082e106ca9687cf003a10544fb816d06d20e2c0a38709083112fe25f9374871708acac8402b803a00ac2ea85cf0716171c2eb8995149e007420a841b00e6569446f88210ab614240a38375032d1fc6118836f024d1d1e2ad85068e671f6cabd4549846603745f7438b803a57c41c544198e661b7c28743e38796115a1ecc3c306de22221e9c0f719e100ae2ad802a805f00741c540259bae237200ec02f082a007420d853b0a920f4c4a78509028e057c20d853b082a15241e9894f0a12009443743d393261522012c53b0fe2105c20d952d0bae00bc20a801d02ca0c4c28383d30dbe00941ae83d916f500962a4853b082e106c3f885332cd21edc20c8217092626443d8857302d61c0ca9683e31346281453f8a23045606a417f834110da21a49b3886113e237e41da802487c7152429d841708361fc429996690f6e106410b84931322167c3d8857302d61c0ca96854b0f9e260c4cc898707c61d1c17f8ebf10d221ac43088ef1bf21a141da89808a9314ec20b841b0fe214cc0b5952d005e105400e899d151627fc2a48369134e141c28486df028e21145078a8f02be0f4c50d82ff1d7e21a44308df9076a49445154a0f8836105429d899d151615244d385070bae171c6e34875ac8e21d24d8c7db2d251fc63f88a73133a150c545499194ca26c44c849938a8e264a4f4c7cb2011277616182bd07920aba4dcc7d505d61aaa4c0c0251301) (q (ReplayFast.packedGroup 6 0x45401a9313013a47720aac02913760f5451640bd93ce016c176868300b203b43e9859900520ecc1f293071b6e4d3c98b873f263a0f8c32b8761110a21f444188ed102648cc4858605119a494c4dc803504ee026c392936a80b30c044f3815501da016c17680590d0600a41d981d9017a26ca0ecc1d900520f3c180815500b601644f380ed05da1a0c01483b3047629745148a41141a26344a887c71b6e4d3c6d5859f0e8627cc1b686570caa21f49788e35201221c4a418297006a01540638171013e2002180c0591f9e26da14cc5c904861744315828c83b301647fc89b682ab016402d802912b605541ed897a82ab1a6c7e7898f12c6279c34181551106242c428865306710556a13895880b3016c02c815512d225842cf81d912f61f1c4f3868305322484180895f021a25da180c2470486588c4b6895912ee150c38383752b590a66123824310e2520c91f82ff12be588c4b6870712ed07664a381c113ce1a0c34d80290766091c11d875d07ae263c43089630b8e262c3ea934307ee115c2ef888510fa22c4919939f19d24e5c31f85ff23e60c0c7d84155805205541eb805b145206764f380ed05da1a0c01483b30179055602d80591482279c17681c1005a006c0aa815f033a26920aac59f0442279c176868307ca091c12187c702aa068c3a18955060202e4b908653276e444c319890f0e064d9c0b5833b06b627f20cec14d1f5d05560e085d9005a172400d815f130a1be4510814d0dd23f820a5c6e920b103c6b108a60817b36dc4cc934e80b301641d58a5c80b3016c3e3886d0712279c341869b00520ecc1f283c9131e218402c896912de258c2cf80f1034a1d042c3937107ee247432b888510fa21ec458923311da4bcc67493970c0602f202cc86d0532279c07687c710da0e2434180290766052c4a68a2d146206742cf81a5123a114402c88bf02aa501c4c441558f8e279c341802907660f94413882d24662324476893524a64bcc30191fb017b1b144e14059834a279c076802907660f9411d88ad116622bc91788cb1232215c41887a526ae07649799279059e0164302833b017a1b1428d87128297279c07687c70d0600a41d9823b1b6e4d3c6d58655017602f4442887d105a204c458923326ae233492982cf00aa49bc42587ef081e22fc4a9405b94a23fb402d8155149a00a411781d3062e052c4c883c9144a163401483b3144226141ba8982829708bc2cc89e701da00a41d983e5129a28b4505868510da0eac5188a3f034a16048ac87c9033a052c9fe431780520ecc4f382e90fae4c5c98e93510b1a16042c58885017222c418b8a11144a285c50a939f0fb219bc3a691ff089a11e427c8572862f21b41d58a8083a700a41d989e7135e297c43683c9139a26cc18b82e9262d052eb9293f511b615acb7b863911da1bb40a5415580b63fb44ad8971014225820a5c6e5144e11440aa814b0c062e22050c86d12de16040d2802907660f241d5896312f61f5c98293f506525bda02dcfed14a200a41d989e707ca028402d895b12d225c411281a32032167c07889630e7e4c7498b88850b1a16042c588b1040625ec4b7896b273e33a428c874d089a4ccc4b6405b81423fb452880290766279c1f2823b01da29342cc822f07262644338972101720454405880d235e48cc455922f11c225240d191590aa21fcc0e98a6912ae05540a5939f19d24e5c02d82971cb125261f7894887273fb41c9957d00510e4e526822f0b32279c07680a107123fb4528802907660f9411d866f12fa0e4c4d9894d145a5c8405c8115275a3fd4405880d052e48cc455922f23124e7c0e9855100b205540a58e5892fb279c01483b30fae264c9a840a19fda29444f383e5048e08ec121896505d225244e98a6312aa28cc34289911512266c546810d014227f4b118a709293279c1f282470476090c4dd894913661a144c889cd139225f408680a11356588c4de49d393ce25940768a5107ca091c12181a320622644aef8a99134a1f3c3cd928313a540c64b289e705d228a280cc9912bbe25ea7f6cfed14a13fe61ed80289433090c123962314313fce40480c692734e7c6749397231224e4a6088a911421ffc44c94e50a8248327f6c67106711fc637487f09f9f0f540144301834608842cf89e701da00a41d983e5047604549d6880b101a48cc43888ab245e4e5c8c4923f273e5a9c0e9829700b20c042c381551cb31fa445194c08dff17c437f406d80da39627e6c7c70dd20dbc3b7936d2ac512d625a85069f932a2c0f54fc38466037c7a9cd3f03d53d46849832320b93c4608080309e0f08bc07c41f38afe32220eec1a525e607740f9456b834a08942b54eef845e4bb2762c5311da61c5418943a187420f7275fd09b1e3e00e4864954f21653a6634292de9d271a3c9818cde9d1f0f6c0f74e69809604e427d816490b7216c4fd4e518c223a3a23ec36f08fa521200ec01d2aa5381e00e92b4960f007458344b9803a12e2233c01d08cd37e600e94fc9bbb0074a274dd7803a581a6e8c01d2a0136e600e8e069b6b007491b4d3f803a4ed269bc01d1a6d348e00e935c8e2300743884b1f803a2c7a68ec01d277933c600e95d6983b00749dc4c03803a36e25fcc01d1d252e4600e947a8d3f007434f4b21803a51aa561c01d28512a5e00e8b209527007490d4a8f803a) (ReplayFast.packedGroup 6 0xe344a245bb871a485a2d1c38d14f516861c691d48af70e348e7456b871a1f0210dc38d043515a61ae8e471dca3c4a2b2c38d24e655622b1c38d03be47522a8c38d00da111a29ec00f000a030a28dc38d04861ddc3be8667252a176a28cc3c52609145e2e685c50c59128e6a78541172511461ea838684e309c4311893c8137026c11f805508a1115e5558aa90a7e2aba228d3d32d31113e00a93c08837225c45a8e8287ef2e9c5d4857f175d0f9616182bd054e0f721f1cbcb06e20dac5c943ab8086057a1c9c081103205621c6d5571cba168ca23433b866a0c4a19cc7ad1b350cde2bf8bdc865f4c3c007832e862f038424e4303958e2afc2bf8ac0860303840f840a1845202820b7c16f07150a661158375024d0a5e077868505d20b3213bc3750af508ee5478e0683f707ec5b6854b19c907ee2a2854716e907761f387dd24e5076666e8ed283af089ca24950f0229071614580908057529413f802a833b04ac26d84a882e33b140bc853282ab17b4748414b8e4e107c03bc891111a241c3f385ba80b3016424a8076813f279c1219045013e0b1c80d40a182de377a04fc245206502260d281d680ef259404489a102aa0284011801b00ee022c7894089813e0222078c5432ca102260788155070e02241ba90448113008c121801b011226a44bf40f182aa03c44f380ed01420f94014824704860f5c1ea83c902961f3482c86e9140e28944e6962303462a3453a92831349052e01483d702962a520aac02913ce263c1768a9107ae0f544cf8a95138e1efc54240f18052279c078815505da2a441eb83c9152a043450e415582aa0d941b189a082ab0cd4011801b208a0e14045829881e30cd44c78b7b0706411203bc029048e00b4122801b00ee4164817904306461b0c7d7815f02ca079c0e084c91eda414c480905708e648ec82494df083d028602c8495013e028407889e312ba06744ea40f1813e03c2050c9f707ae00a204fc5c90ba218ac0fd405b8b0e077202cc0290766279c1f2805b0d0601642cc87d30142055417680ed045e05c404f8db7269e4c741f1888510fa220c40992331216233492989b9006a015431d85df0c0209dc32f88fb120623f4423883d0ffa201c3f394af24be0204a59862503460cdc4124171845e03b417687d30b321a0c45988ab10ae20544849253059e045c08a94050d56015401a863b0bbe09dc32f88fb1206211c41e87fd100e52bc92f80812966068cb31409f80b602840aa81d900b208bc4f382ed0fa616643419313117e071404f8b851046158c2b28302813f279c18b844f08a2104407682ed047605c49748eef174a168446d803500ae177c2ff88c90cbe47cc47d8745013e128c2b4417193ce0c5c11782ed0b02158c2b2817127860a5c8d788e12c1105c6208822f13ce03b417687d30b321a0c01483b307ca0c04b1896090836177c46d9227006a015c919887111da540c0b882ce860310bc3e9859913ce1a0c1f28247048614ec19c86ab239a243c48487030a2e4d9c919816b06020b3a19cc61d0bbe17fc53091d311f6240c47e87e3100e1f9ca598625000214fc21c431788a208bc07682ed0fa61a0c9298ff510aa48cc471881312125b1408b94050d5600d42ef9506860714ec21789e705da1a0c1f2824704864edc3548633121e1c0c28b936702d60c0619d835b0a6e27e214bc22f13ce03b417687d30b321a0c1f293c3071a4eb4405861d0a3248cc4768a61059e0cec42d41c582aa016c05081d9262601644f382ed0fa61a0c0e28855121e494ca0286ab0bbe02f20ecc1d9005107164f38029038a076653483d71459071611780ed05da204c08a8117006a1f4c47185ad1fd616641f29313117e02740ec85190a7a080c0e285951fe6235a0ecc0ed05da1a0c0ec89092466494c16794c1238248320ecc2ed0d065014355930f238252920aac0a1005225ec0aa83d712c5074e257853282ab02844bd896900b2279c02d868300520ecc1759317263a08c45d8888510fa220c458923312164e7c9cb89b90bbe3fe44ad8581017b530444b88ba8143016c02c87d30b32279c341802907660f9405e896901420bac98b873f263a08c45d885890afe1d8429d888510fa25ac4b788ed11621c0c674842f0a2e50cc4b640a192c63f3c4ad80a12bbe258205ec05b00b21f4c4f386830d3600a41d982ed01da08bc05e81d90d52208c92693fd121e242440988b12466045c01a81d302aa09ac07841d393ce28b450c893913e9055602c805b017a08bc3e989e703b2493407682ed0d061aa44878813022e00d4484923311622e142c6802907664ff441193b70b320f540e98155290622fc49c851710b507660ec865313ce16344c98ba483b3279c176868301da1f4c0aa81d92652279c17680ed0d0608bc0ec8855059e494c32a86570fa61664121861d060222cc40a8117022a01cc13b8055052e0a344a5430193ce0bb4076868303b2215416792530caa195c3e9859907ca08ec98988bf0822028c02e830104ee0a5c9e18ba5101615fc3b088ed271e1c34385885a8603279c42a92532626028c20882ed01da1a0c16786010c3a195432b87d30b320f9411d8eef0afe1d8453094c1271e23c4450870511ed0a5e43b80290766279c1f2823b006a09dca8194b30e862004478809f02e1076632a822f11c6204c458945f022e)))) (q (q (ReplayFast.packedGroup 6 0x271e05681049387337c2ad49c1888a5194295920b043526f63808b21016d26ee2488c50936f51e4a3449b38f4e0eb24d7c617138126ae721865f06a219042ed49a99c86086c53c86ec934b29e410d49a180ca4c0c730499f8efa1c2a03bc72709ca01dc670499b8bfe26662f1945c93275a945fc49918652424a4c7ccbd16d20dec66c498bae8a355a4c4c5c904d12616032972a92ff04dc018496d8bce30bc32d41a5834a1d0451d495d8bea56e224cc2330931244eabb831102ee244a48dc7490f0920fe19490588feb37e44b047e58ab61f8666f8b7a8a2b174c18844139ba215da19dcdf90ae5094619490ca828711d4235847305860af419d8e49028654d44ad826b04a2491c4808329063641ba128d48d04a213fc19490bb21a2430c857902d1f0a104404e81cd0256017411e963884a3051ca4684c90a160c6c12890bf1ef6429c81190b120ca073401d840f00ba08f404e83970da2031c18a8801024a1f82128c12b04a23df47bc8f7f1ed63ddc7b785150ac20e5c36884a7062222f419a87f513f50946095803b04a242cc85a9021214a418c0c681cd072e1b440ac8311102e0cd42504251807604ac209809d04a242ac813906900ba08f41cb86d10fca0c4441f833513f5245e0df821a92270d64305862a873b0af41ce82c286770cec474c28712b50cee235833b0286051c83b907d08ea11cc7b8894d210200ec04e863929690cee235833a8b7f55e4952946d244a533c315821102d10cee0a1948d099254d4022908329f213e423a847320ee051c83a907d129a3dc4840907b20f2158401d809d0a2a25dcb374251839a106cb374143a91a256c143814304a23ecc282908284a3050c4ad8285050e5234a9a846b20ee1324239901b20ea3ecc83e9081047a181c27d832f20f1050ea4681430a0a0cec128846b2175094619d825108d642d2128d5350676094423590a484a352340a184fb0676094423590b084a352340a185010676094423590b284a35234264895b067611d44b6828504d61cac28a847308d61b048108f79217236fc489891b122e20f445a880711fe5524254825114d90cee23a948d028613ec280895b050a1324a9a897f06763df47bf8f6b1ef63ddc28a85610d82261219dc14312fe523427d850112da256c142826b099254d423985bf067642a485690a70e5618e43608dbf2392542a19dc41111d2430481186390bca1d9411e8607128247cc47d86bf0d8620f483289fb026e0cea474c6c111d2432481286390bca5d7a474c6c10ac20274395851512f6129418e88bd117222d43fa88a31226530498786f1207e40ac836876913f6424419a89888b7f104486290ab217e409c86785150d8208f430386390bca20ec47485bf12ba200441f87ed2a9209442544989872e4aaa4c2c4a5116e2264af1497fa91a13ec282850112da256c142826b099254d485790d121863e1481690cb0ac214544bd84731f0a027486b930f12ee25fa0a1c96d12b60a14135948d099254d4022847508e611ac7e08fb91f563eec7ae8fc5081e0174303863902863f1ca7c84f91f7e3ef428a85612a1625dc4bd897f9152229440088fb0fea1fb48f89549094e0946176853c828718e411e84c90eca250419785e523e623ec7de86bf0d8620f47d8825102860cea4bec5bd0c6a12ac2af846892f715842d985b52a16470c2524977912e22d4987800f094d25c658882e91a9d25be53b8532918b23142a6496da91a54d44ad846b08e60a147d785050992405c7d784fb12a6181c825496b881e104c88a496985e20b9c665496595be2bfc1718ad092c7197c18949618c9611a22b7c56f0429257e6fc857892bb18e420885e50d8247d48f8495b92ae02424acc79507b9255e24d863092ab18e4a854953a0b2413482b901720a6413c11e832e91d7488c3ca9522865f179431c84110ac21b0447585bf11461fb419749519ba2119405b494d9ee241f40e68fb2929711942ba4949a08a0c947d749478b1a15fc61241b9837206d4018408d8bde251c022846b092e124c080808c928f1a2cb3c4945806a581249dc177028924e6ad292211e8924d607e80f3093924867a88fb4923b377439c4909844a152c61881a511ba48bca034463895e118a155c2ab03724dea480c3972445112e240844a91fb01ac033821a91ef050c36d952e91e71b040ce48f18bc246d246bc3a304351b9637288cb83be086a45fc029183a07b245dc0430b4122ce45988bb201613ac7fe48bb89a6135480148b391e64052456c74f079a1e2243dca7702ba3a7a436c0b10435218611a81b1079607a242bc11f0c65215616a975490a3086c69f85a0909713f4a5d46f78dee212c0c7818b1f65212e78b818d1e111bde5568f1e871b1bdc1c686cb0d9a1acc35d856a871b358c37b41dd871a0772036c38d00d920c61c68e50905b0e347e44827871a4ab2412c38d2cbd19061c6864090330e3485b44c5871a131240ac38d2cf520361c696868ffb0e34ae647f3871a57a23f7c38d24791f061c68e188e8b0e347324713871a4a42053c38d014d1c361c692728e170e348d246ed871a462a372c38d1db11b661c68e228d8b0e3476546a9871a480a32fc38d0db1195e1c6941e8c7f0e34a124633871a2a4a312c38d286d188e1c68a8a8c0b0e3493f42d9871a0b62301c38d127517261c692948b8f) (q (ReplayFast.packedGroup 6 0x4e42711c4df1c4527ee7ff89fb20013ffe8b4916b09de3ffa902d4b9054e4e42762c49b00b23b12711c4e51c4525964b282e505de32f2901cc65191e32445ec89e516ad314610f8c50a3fb569c85251fb8346501a8ecd73323b147d635986bb042947761ab968114f14766a408d589f7b3ef412183529cbb397431751d5972605346095167857a47441574a8b89ae2a2c8b351d1857a0e5c1614c79993231e41bd8b58a2eb3d5c891827d22e9473e2ad855d21de58da4efc55b13be15728e4c55b092254b2691d6811a452f261e892230a112ee61ba8d5e971b0dbc1b68bb894af0db45d6498d94ae5de44c64b7f978e2e345bf8bc890cb14ec43251c787a20aba8e0c2a9057946c609f821aa06b437c645930518ed3ca6a9e93a323e131fe5ec83c599220f1463b4c6d81e60aba631d1a118ce567c63f8c6318da04346404bc19e522f02653c08f00ca40d2633cc67194e32940868c72836b06d454347cb9aa634543e55189a31230aa3e5cda312861f2a25ec30f097a0c4247acda31b0a354c69688f50e861bbc8d851b99b462ea46c28d532d46309a3e5c7cb26dd46b66d18c271aa64a8c8d651b599e245fa8d8c7cb2ae624b28d6cc2726ee34b251dca3b1b450c3601482a5075a0c3438051aba98e0a328d2ca770a693b165418ec4a317021c3808a770c4a14e28c4cc0b185a04345fd51819b5230acaef8d30a2ff02c41574cf399e6414a544d2b115124b1c4594d27ae66349a8b2ca770a4601c28b0c625098916b66d882bc804b1f2401285aca2bf34dc2b549098b0224228aec1210236086a53dca7b0ad51e1e014861d0d6e34dc3c3873493a30efc4e85151a08a3c5c137901aa2931f643c546138d1a184a06bc8fd04c9032e06580d7006133ce6798f20a283570c828513f84fa3c7a88ac55b0aba13dca964fd3a32e43c441f8fd2a2271c2ca5447878dbe1e1a885c74d0ad5253e78f894f218d0fce3e883f29b6b1ec46da50ef8ab61c744bc45c99c8617224a3cea3128d43a6b118cdd2a59251e66e9461088507660ec96228edf1f2c3b7936d284d250e4a18947185a16046ce50df9922322c2c68bd8a16f37442ba50b1841e02dc53c40c1807a030452950a78986207a852c3eb14f200c410d813f06b506060c0821aa0d31634610506597b22d5c64889e11915310e36c8c428ad315a4a2a503f8fde4bec2ed4f5d807e3d7250eca1d1abd39960bc8e64988f0fa410d457d8afa311a81dc4ff0df540d6a168192816702cc6e884688e3f29dc53c871ea063050c97c808ca03331dc39f8c8aa02b31dc25f8c8aa0174b2463b49c3870e270a801d63d2c453ff6a238a992606588a46bc3eb11ad3fe65b0837519593fde863827f1e3d235e0bf88d723d11c7e305871e9feb007c94047878fb21e1a7f9cbfb185626545a24feda5f609a25bfc10d16fd3f86590944c9f9f00fc7d7479f97321e7c6b54fc98e3a156a7dec71706ad07761f381dd0e16143a7bbc2170cc20b827b7c0b508f128c65188b149ea35ae42ad4f45a81605a2783c71706b53bbe952847894431c2c5104ed9846a3932765c71d288d350eb648d4316e93b1632885da9d0738641444e65896614ca679c26f204d2dc65b8883519e5397695f94608e6f1f3439b4e598f9e1f146f24a3d8bd228f486b47578bda1de43a2475387621d4c3ab4e518bda1c2c37c4e498a1a207c5d14e47913a2902711c9fb20292d061b28b409c33183c3764de3809a2c826efc70b0e1a14326e6c2d50511310e0798a968e1f1c3c2c6857f18852a1630692fa8b770fa42b585bb150936d63288ddc9b571d4c1d84d1b8f62346a0a2c4910289305e2c68c169ac7032c6da4d4386ca2d8a68dc6510e2d2f165e2814d18911d663ac95c69a231f6435e4ce58e16503a0c0c01f0301332e2ba875a98a305346714c39a3d24f8261bc70d250d260e1158982985f3564612c6e91aad28ee6968a3b1a1508665c38b7d021a2eb2105c20b0432048a5eed6cf23bd2ec66f18d431a352e2647e8260970b047c08c821a96db1c5c2b54b4b8f620e6c1ab4ac787da0b748cf806715292b060338266957f420c82d83231f652ab663b959f19152aae02591b89553156c5204aa585a60d6a54cc53b2e9d2a562e48266952715ac2e4871704cd2a461a6856a951b48440b84a8b89da22ca544c8b309e24ac2321c643150b1d4c2ed4a819b4629a65348da894f74e8438c85da94eb2ebc1b18d1094e32ea468589e5184d29a65d789951a21298e384836502e5297e92c851094833efcb3390ca947f08aca714849845e3c1c3cb8848947704346d04a33970e04345be4a31957a2c6c55387bf163128b66818d5722fe2e4a513c52f043528961158aa494431c342874a1d98723714b098dcc94334c7c3d5957a8eaf1d5c2ed4a17a29e3fda36ecdf90db9285631292869423284427684ef2281284689f84f1229128362758fe8941737146e6858d1871281e6298589189527f627884ef22d127ee27384e909c645b238bc71b0e2e176a22bd4cb08ad27e66e885788c97192c2b549f7885600c24fad3a1254927ce3e687cf1b3d278e2ae855b0a4a143a4ead59f1a0506060138180825b04b492c49d382223df2251c4a31aa51e0661b8b4b17451dee3bd87810ad51fae02a87ea939b47a42ad43678d4635546868da506ce2eaa4e4cd370f15) (ReplayFast.packedGroup 6 0x480a36dc0912b6a1ccc1e48ffb00e63f5450c45c7a3d205fca9686db18b514361b3855b037a024406081990a1a125c46b8679181e0af423c92c12af257cc600874d0a1e5b2c3bf85c691af030472c8b011cb21f7c0608199012206f41b3855b0a1a14ec3188c17053e235c1368c63076607bc69348d7a52e4a442e085cd2be64cea286c12102360fac8f4817f2a5a143436d915d0eea0ae2286c8d70d1d0d9e72c8631037a03041b3944718aa024483d83e30e6656d47fd83c90a1a0af414a8c7514bf0dd45ab43678182066476981bd012201cc1b395b52af61ccc7fd83c90f5214c42588a5f057a3f5614a8a81147646240ed8cfd1a6250e45c343678182396431881bd03323b4c04883e30a1a303c1d9907b24e2092483f83672101143633c83a38cee5b5a0dec1bd0ab606f4608942d070e0f9c1c28091023603040cc899702fe58fc8ae8df30a1a245c0df82b9074643347ddc943211d14361ea81ee837b03040cc8e590c6214340de4c5b8eea4572286c6df070a3b4c54c84212b7a36445d58d9f053236920dec38501820664769838707ce024428681bd16a7511c52041bd868e488ca9181bd22b9094664d914704a2404a4becb532bbe2d824b5c2bd24fe0b0a210c5f10cf2496a063cfbb21760c8c83140c1a85a031c021808f00ca30440b28091180e316c93b8fd509ee25ac281956d09920eac0e0955d020e396431883e31f2643fc87a90d921e643e488185ff047a453401e842101821b04445800f013a125c45a883b12fa43da7eacc5b018e010caae8e590c62329e1f190fb04ea2b9a62dc0c7008630440b283ab011e301c0488121194e13dc1c392c903c2101c3d48c5a994f031c60883ab01220484021808f180e0e1c1f3860503c2101c3d48ca720a1319e7ea84d31fb1305e90d94e6970715bc8b04b5f86da305a59bc55d20a1031e063855d018e270e44e9050818f2e0c06396eb286a13e4a4980610a661deea239050818f2e0c264809102361dec1c289c309ea031c822849708f20f8c2ad957b0e661ea43d3915308d215dc10789dd134214e2063c3851ebe1b7c72c863100e611b482a9049208a178c21283e311162254ada8733112e2024159921b1ff60f2413a8b37018e319c9fa8ff893871dec72c863116bd1dee6088b83012243b427a877b092e11e42ad817f0e3a265c65d89df25651dee5c190ed09ea0fac04884970ab61c744cb8cbb28b64c0c4ef89c30ef6503a876cb83012243b424b8c6b0122046c4d0925328ca4a6c1c350ed8be25b5c3c193b1070e0f8c8224fd1aeb21b44623c13f0276311c1884b8397060e1441f4b839706301cb75914518d72a648284b83970631aa41fc83f208931ae287921118352e0e288809107d6048408d850f0ab6149c258821b1836488c3ba83a305712d7e1c29051208a41543968c6b16be0d861b08b8298d70dc41b18c6a9f973f44881832321d9031e7e58f6d018e414a7e5cfd729823f2a063c1cd018d4b261f382351059245e1f383fb0792245a963ceb107b92d765a88b5ca5471e0c98a527787ce0eac11a92a324ed4b0633c82bd05860f44a6752bd8636410a95acba3029a3082885c7db22154ace22393030b965184234819b06294ac61e494ce8c975a9438546478c8e192a956c3d50d8d4a8e0f0882ca53b35645c989e1182548de0a681969ebf48dc01f803d1ebd4a6e2e589dc907f20fc7d7529586564162948d2972436171c14f9256a50f3ffca9642d98ffa568c16c5283879e31b293fc29f07b949ce09c83aa8ef71dec9d8527195ce2a641c2826c88ff04dc23f4a9590ca2a643d487b1152949be8e88314a07f4744abb4c1b94ca3eba356c6ad207d24466d28bad1222355a5f4c209092520a6ae4882905e22aea5b6c3eb16d92f4660d8be905e22f422b8c57108f146fe15191bea28b011453c90eea287450c8a286a31919494e03289a12c1a1112926c58b0b1230b26dcd42d182236e45804f5d807a3d72922cd87190a0bc46a6523f9aaa12fc6cf5221836245fa67cc06528b5306e9108c1a995b47e4ac94ca98c9e11e2640c7df2425317e269917097a732041758c608be717cc216440593e2101225ac4b5003913462688fae966f2f7c5e98be294032cdc62f4839940220e487f872722053156b68907a96730bb462a4aed96720b9c1798aec96732ce41728cf898eb2f8c6528cad03b631d259bcb3705ce0bcc5754b3799ee0b9459b4c5f98be32a25e9cbd328722cf291eca8f05c148de7ca803b1fa948d601e8f6ca44f097434f522197a20b8c5f94be997a20b9c5f4521fa4ae1722250d04b202e12844454c179902305c63d40f18fa203c290dd48900c6521c07b82dea35355748d451bf84be176a872c7171a45429e00c929ca10b1edc1ad4e59893602424b6c63912d9381e26490a6960f417c7db831f210927f645a9526924b24948df94c0818f52cc063809d21c9215e08c88568a3719cc28d416f8a8205ba078c37b01e11b9e3e286e689d313a44fe49938d5e264a561d39d1c0d29fe2e18b06929727c4561475593e229fa231c7cd1cb10aae3aa8462811b02340a141bb8376252a07dc0fb055522b63ed88aca42f126c02c520b80724f6a0c9c98d03251b9e1b486e6a2d31f34a29471387da1c4a6dbc2f51b6d2f362088bcc9a3b091c68e500185de12fa7ffd1e904be))) (q (ReplayFast.packedGroup 6 0x4272444c88918be13ac7c44c5f9112317c8b550679746321403c8b0e9fdf1ea47f75041a3be5b72477d36311de45b42669172972b1a0c5ca4c4d836615d2620cb951bc9160e62685831881154e2368552a06b18848b44fef8f621edc53d4fe589d6134c8614c0d989a0ef46064fa5a11a0c86865832120cd3e863d887b70f7629ea623cc4706253e2626a91629e870f7490989429dfb3e2432d4e9d991631bc64881db17b1280e01c80551405331663f903497db331474e85da9783044486a4ad7a3da29b2397c7cf2a2a1f3c39747bdab3e355c3de8d4e8b8f171c9884ad38fb22722436c0ad10d92a7609b87c09393126c02c89c8952b34dc90048198a4a206252bc3a52081262e4c5836f14ad284677e82c71dfd196632c842693330a2452f8671152a28441488bc117da156c66f849b1abe3e9480a869b153a26645ab8c8b191e559c6324a9d95ae2a747d08ad2952b28441488bc11abe3e9454a83b315592a56508829117823e945f68d3d229211bc2ae84c90d3603a463f913b152a3d0a508ca1107663e946af915105122ab2508c2c30512284269fc55d006234fc0ad8144952b41cc01c954f20ed28466af8a950ab615747d2849b00b203a406a80e714ee3f944b28a11274a454463f8aac9fcb454480a4a1189360164899816923b64bdc29c4a0d94223f945068fee9f4b594c1eb87dd081208d46af828922a241927d0c99515952a561448a94933326647d24f89a3da108a781c217216126667818fa100723e243008fa513323e8287dd14321f62e628a1c37506da35aa87dc36f178d01b60ad81df00da00c24fad4d113e92a6e1178225153519668f68658a1f3161c6ed50f78c9e02d43fa8a7a866f163419b4d5f8ce214ec1448bec99332d1454095df170d2fb66af8a9519324b543ee87d907c62fb455683b326fe2d6a64cca5f093643ec5f68c9912c9357e54a856915cd2ba637986f50bb525964b28ae898f331e46278ba306fa357a877c70b2a8912162f792be820b12140824c99ac823fec8324ae995d22b4254aca5f152931d61ba8c98952b5a3424d90ef04924afc3078e430bda41ec44e8ae7288e098c30b868d152a12cc14f8315063247a478b90f70f3e291c9548c752e6e2e1c5be888110d651f287bd44723d259049548c7514662a02877c27321db2b9c83d50d9892a349a866c15b0d3d418e3468ac2997717bca484c9b804232ea2ebd2651936175a820c64d0eb5404e2e480d69a4f4c0c6934ff9811e0c4a7fbc50508f13f568cb90469dbf475c13945d7a1f6175c7ed4ea39e3e41ec13c90509c931584492427384e6574c8a84e238c7640ca703c6c50bb536e638b83589a4f337c2218ea30c2a0d6268dcff717d933b630796b2952b467c97e821700ce5b9c54a4cbb803e06fc47e43558e2e0d5264dc18f031a3c2a64bc5ef256d01f601c807c992b2eac3108bac918b224439388c490f308a443c4a1380ae284a595c587165531d695480790a962c52631c61727c10d861b083628c2f477c8d385310a66185c7a44263ac1a098466e826302fa4bea608c6831045297e6088a5e98b70dd46474a5f94be323a62ac765175d0d8e5ab836318c9305e18e904298230dc41b98bac981f023c18a479fa6be1e7a1b0c37106e60d822bec5850b1215f258ecb1d1ab20f1c6094c07a8da4b1a600ce2313f52e6e6ab86211aa92d6e6488c7716ab0ee46374b1d87865bfa545cd591aa615fc6a8405b984e365c02d8da295134ea49cb497dae0200c2490d0bd0d92419a46bd41b268122ce1a3839904351d1e31a85da8db74334490408d8122047404646238e9a35ca0b0c02903ce05822e3c7790d890b8e6fc857684eb0fac04793fa837b1edc68d41b18b824b5a0ccd2951f5d03065aa85c716e60b8c5cd408f827646c2046c08d011e0f9c0608473286a0244603942d1822113c090862303c20b0a060c08f07ce023402180c103320244603942d1822557408d812124ee188c1d5816503c206c420387a9070a47f473f8e7d244633b43a3408f811a010c0478c1102c9023e04680430182396404781bd09ee156c65d87b71b7106f60468043011e01841f183870182066472c907b1b721edc432408d8db606f40488121286a09d41f3860500c250b4022955d08e603040cc808d2af61cccada92710f521eac4bc91a92d965ba44ee915314811b6e1ae8275037a50d40308091008a557423980c1033202341c2927121de4c046f98c0f07aa419213ac1bd0db611cc04880c1181e0ecc022955d033202341c382750a7620a61f18aac8db706f472c80c1008a55740cc808d070e09d4022955d08e6066404683e324e2450a128ca89116613bc54541bd837a157412845c785e22c72128c1bd0122030472c8251070a171c37d873307c620a483d45c784a20e1472c81bd012203042e395b5182222741e4830f1481171e41485c684a306f404880c103323b4cb6e82510df61b6c399850c8db737cc1c34251837a03040cc8ed32dba396431880910b8e1b6c3998c5504a11b6e06081bd03323b4cb6e85c7012237cc72c81bd0c6203040cc8ed32dba29041a284c31c0e4c047248c99192e325464d82988b8f0e1c286c3e320f509b61368b5a86cf3b7c820426d92fa2cf20dec3670a7606f472c8631012203040cc855b0a1a0f9cada87330b8e3fec36d948704da) (q (ReplayFast.packedGroup 6 0x1a9a6d5cc8b1b3e2ea46d080790c420bcc79c4d7197562d5c64a916917593456329835d06fe352468a49e593ca33d46a4ca81113a511c6a48a3b184e2ea46d0819b044205346718d969a9308bc7f99457078e46049fe819b1b353456540865319ea27966858c27175227946d04cf595023fcca2b89e11759339651c82da99830b5434f4c0d981a0eec6604c69a1f2379a59cca2311bd282e11285ae940f282c503858b0b1e379a57ccc91191e322ca2b8bd895e3483c92487a7057207c4a3c8645015a5c4a558c37f23552abe59c8c6895472cd4578810d15f12a865508aaf154604345584bf1a53e41625e6cd591b4e0bac66d49c39c2a5cda47ad3d91dd11ab60f6927b22fd15065f88dab162e0bc457f43a38746351a25acd4d1b0e0bd458743a389ae352203ec039007e3c2202dc05b07460ad44e182b3048a194c1ae84b519ca1484356867900fa14ec5808bcd1822345203ec6790d5a0e8c12282b3056a270c25a8ce50992016c083835d1602443466e9049246a24c4212888b112a1f8c3ff9051208e412c78990551a2a015ca52854100f91ab61d1824505660ad44e184b519ca0a54329835d053e19e48ec91ad1ae20e8c1ae824505660ad44e184b519ca19e4886829f23b2561484684972606423c4a181d3288d12d61d182b5138651e415994750cf21ab429d84b500b6194c1ae8521160230448dc46ad896a016c1d182b513865614a3c82b3048a0d7433c94751602443466e867708da414c4a1879512be476497d96dd211912d61d189c305660a541ae8549053e12d429d867923b246b4847959f249a353225ac3a3053e270c2a482b30cf2476444e908c80b70e8c4e186ad0cf20a34acd84b50a76091415982b519ca194c1ae9193163a016c82397432aa223d46ac44b58746270c356824505660ad425a8ce5a8f23f84a3444b58cf21f7c1d189c30d5a566c14682b504160acc1228383163a096c823800d19ca12d467a4d718a76567c6b84a1d8012482a356c55d0cf21f7c1d1828d056a270cac2947904161914159824506ba227433b8497260651d486286ad237249346c08d8b1a9a1fc450e49c393860e1a69fc0570bfe10e628984389387450c66183a3056a0acc14686791386411c8a6824518ae2c741528d39233a0e0c8c9815d04b234fa8a6c3a30566450c66189c3208e0a3433c8677048a315c58e96d7054a05740ad838304b200c24e1c55d2286330c4e15143ab360e1a89dc49d08da1e3a866c15d2199443614691429fcb0bd46864bf195a231dc17a8c8c947f0d14a6c49d1863e410a1d1c477074526969f091df298d23d66a989d118250e8e4d2947907460ae447a878324b21bec93085031d720f7247ac2b9134a51e41d1867911ea3ae41d9853b0ca60d741ee805b08da1e524acc959128523d633c8bf105720ecc1d1853b0ca60d7404983cf11ea567c51f8d4c9f870d341c14bf185722694ac2947904160e8c5f8914d009a19e47f28fc3076614ec329835d07ba016c3ac913b16024434146514d85720ecc4d283a30a76194c1ae84f70cf23f947f083dd28da016e02d929d1aa5016e4a1805a97e30ae41d989a52b0a51e410583a30a76194c1ae8bf1009a3f9460d913b1f862f3691f8521179944eea73910d91ee143a5f8c2b9134a0e8c27b86791fca3f841ee946d1bd12f366088bf0818f2f340634f0782223e1251fcd59147e2e4a4d2c9a50aba0e8a6d5c2f305de35526add2fd26061d546ad82da934b26941d186790be21be436586cd0fbe140c02c82b91b563a7c721819507060e1c2ad82532276265a6d5c5f10df21f7c1ee83e91b56192c6618f06934b36ac15c8cc3221a0f3c4d2850f2446306a4d2c05902b605740f081e5134a0a3472188fd00624cb424e49a580b20e04a45849d01fa4cb44d2510d9b56330c15c867907ba1274783d3271bd136ae97e849c972b546492f4195832a1f2e8a98f0707050e8e33c83a30f952e0e108820903d5259e265910c8acf159c60d47cb8df61b5e44e8b828d33567c6a6456792e62a7c593854714810e8e33c86990745016e29093051b46016c6138d9717521f2c2b389668d330ae41c3828d0492390c33c8fe506ba1f7c1c1919316d60d3412d82530c822e540f2815b02ba078410d80fd1e221a6409685070dae00725cac2b91fca0f743ac8b9528f236ac00e4b958a42194c4a18cc317293f0e36c8fc2a28f51e475c5145841e0e641ad4fe182b605747f05143966233127f2c243134d3eee23687951bd3250c82943a7868e0d241d38215043505266f48149185937a61e383bb1a65304691f84bf182232f25f8cbf11aa537962c68b4502de308a5f8ccd52686309a5cacb95197a35546a9879f17e12e5649f8d9f172a335267acb1d1f752fc63418bf09047208c67a86831bc9118e23187c90fa637a2788cfe50ad503f607e8f10a27719045d9856aa1ab0ed460550c39f4214d2858c01729613f962e486989ae3304c6ac89d193a2349205bc0b714ed244666c8da50d0624425c1d29f2195289e51387b70a5a30da513c641176630dc5c18a268ceb00a433a87490f110e9e10d83a7181d35b653c835a9883595c2ba4823988235b44118d70988312fc6204f89a43e099262fcc5f1fca3e22245c30f104e0c44047848b2d4923be386928e911322244774f89a45a428a62fd0d12452) (ReplayFast.packedGroup 6 0x11dc8f394f0818f016c14089b30566539c16d805f27fe0b7434a89f1058a1b5c236801d0d7e28a415b837f27aa0c3c4e283671c1641842ff80c6856f016c14089b305660b7416d820929ce0adc108805f27fe07ac33b869513e200743db8679029126ce02d82811366010415a8ce529ce28a24d9c05b05720a8414089f1146a1eac51f8087010a04843809249136528fe140833c946b0a0489996cb093928a600c95ea938b2e0485185e1213d26ce01387b705720b5c85283829327101c4d994f08643178c93a417186422e8c36d885124223efc0b896dc8643207c7f88c0124220c82428c14d146a34a236bc679138a1b5c4be805a8daf1b5c02d89c50ab614ac291808d010e157403281210236125c2878d5d1326529c42849c580b61b5c02c808d050214ec33c865306ba19dc33489c50ab614ac24e843d003a1b440ca96230aca279651889e51501289e1f4830e938b016c03286d70116010c2ad85230a1e157236bc6d719f2016a3b6c2a119c91b5e3b6805b0dae19e44bec497036251923f9c2331ea51db636b805b011a0a04b65805b0cf2125ca328d5d2aaa173402d811b0242023404380650fe61444283899324e60e0c60e876c8fe7016c046889d1c8625f43f9837f1ff229024c9c3eb02fe21424bec3830fbe477c3128a268acb03a42b243a187ba0fa41d046d780b619dc03286790116010c92d96d70dad07a63f981e892e703dc4f88281010e0214a738383054242924a3cc1b10c3279c52882eb1451214e1fe87de909f1244a6348358ab657cc62047bd95da318465582ed15b10e8610d83a10ad51d56b118946898f141c0cb84c689234bf424846eb8eaa4d3467244919ab64c0c2e095dc87633c1c82c414987ba0ec41c1405b88ee016a036c1e300d9016e33c805b02921bac0f894790cd211b4248876d87aa51d2248d47907ce561411b85a501ea4a042f586530eda1e5c2ae962b1bba14e424884f71bc51e5e542912e8edb156c318835d06fe18ac23294470b9a06c40cb8507098e33d43ca8a3a8dd7016c31881490cf2016c14196150dd634542b2c3d50aca0ae2375c37f1fc22c52321c79710c22cca2b3cb710ace5c5c5ba456796e220d442945659d8208d43d5919905c21ab2232c6fb253e22742ae90ca829319e402d85eb02921f7c232820b2b0a2f84b0a862b2c561d1423685cd0c1a182cbb4855d0ab614e4af9849109ee1d6c0268b2112f9119633c805b02921f7c2f5846517c218ac594860d0c16390c36285650ace0f3c92b963f0705159e3ef8f4320a5159682382b918ae2c741d2919d2add0ec6321914506120ec2232c05b0bd618ac661860d227505260a4863100b5052633c805b11de052442782b300b60a0ca739585076617ac30e835d0c5618343058a8510ca4144ba18d53172608ac3de414980b619e4141884f056619a44e287df00b217ac1c183eb0e2e1db41e781490a22141c0f2815d2446588c1ad82171e0629e42308465132615920a4c3830fbe01640a49223068e430cb6e9051164e33ac54f897315c6290c11586ea8293588c2b396dd029241423b6c0590bd60f743b6839b06122fe45b6476dac46511c3b68a30938b17acb3a82dc909f016c33c85eb109e082cac2947928ea18ac0d8805b050619e42f587df0e8a18ac59487b10c1a5b2c1ae886520a22c748499743185d23be2f581b10c55213e427805b0bd60e0c3158cc30c1a31aa427c05b05060cf6899849c841b1ddc3be8744832f0cf42884149801a25cc4448e4311dd04b659883451389016e02d814907ae0f541fd83fd07920adc1f3865306ba065c90781f12b0a51e407580f5154211b45588b310492337451f8b8916923e244d78265025a58fc2ba92fb10ca29048ba849f028e08346cf8da119aa27cc173884e841b118c8c08de5175e08346ca4ab199225be46454aa387ce0dfc376828c832f016c0a483d507920f5c3298aa106ba28c457c8dab032e46042a58c9516892a861bf8a719502274e8c48a3b19321efc8c049c5ac32306a430cac51676577c57d479795422a8c4ca8ab70f7e2bd23b6d05113a63c7a0d5c1111efd052633c805b03560c0410880e128ea49243d3846d0af2250c07b82170ca61db457c8385211e05241d6834516611db692487a70af2250c1bf92490f522bc4558921110ca14e42ad90c4835711dc0d5444194e25a3c7f941ab80b6379c1f382351d821ea422081ab1b560d7432981ab10c208bc76087c30cf216bc4708d71235e1db46478da51b524aa44e281ff2c851db62d788dd1232237c4918d0f0dd205cc5178797077a1db42bf86c7272a34aa687cda7206a3242430cb17154e2c6456886212b4a152c8b441ab9d821ea43e182350cf20f9c329835d06fe2a0422081ab162a2ea46d08a3b1a16089c3748861028e24ba0d5c1ab1fc11106014853b113a511c69c9199233a0574428886519f6110400e41ab845e3b043e181ab211a343c0b6838b21f3051c69c508d845e3b043e185af11c2242c46e891911be248c5118a2f1a1a0ef4a028cfd27aa32ba0d5cb7d03562eb27f0caa71e7358d458c4dab9b562c526f3c6790052016c329835d146234546d58385032e14ec44e944715322b9c0bf8cfb003a18645984197845e118c83285af11be23846b88821235e01e4a20819703fe27149664c95975632545d782f30b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cfa5fccbf920292f8e1cb87ae906320c422445ad81e616b20c8c19107824352502ca0517c51cde95d87369957366c3108d98993f19e4960847899332f6461586211851312e31d8c4a8d331a646c24c959d060a4a635d76f21ad28f651e924098d3090c037803098c323ac29c413f8da204fa629cbc30ad506460c88c1298971794a8947ad8f5a322a622c01d057931066d28c292b96367a5f8cbf11915301668f8c050b0e345a608d051227e431a600d0570bbe41525fcc7ad097e2e6a28ad1d10a2a459a3d6cda10c42367a31ec7ad0c792fc6644858117b11eb629f8bf08c7b1eb431e4bf1984616046c64b81ab7a4142523c69d2be928965238a24960b291c5c0822716092f862dd8a9c9713484c1a495509703291c5128b9896e31f242d74931926241225a4c02709664692546ced315192d0e12991329677178c20f4a27843a07ac2904a25845e28924b1ca2712c52c9e88d912b0ac2448257dc1e102bd1ff638d87fc95eb1034207915a95e338545a14aed8b3216742cf8dae8cff1ba433f4ae3a4c20f7256cc473158b19c400e4165808e059255bc5c904d109c62f1827095433d348aa827d22092a7e54f912283030abc8bf80ad03012a7e7ab81111f512a6e12d89aa917f0b4c4e34563917e504a193d07d211e0c9c868448b860e122a109c2130ac509c601c827093070dd44c14a7fa83a0caa530c53b180129464f8923c89570f9c885449981ba1262003c9f114fd000e01a80391eea01cc8c18f81197614147c284fb1ef61b04264800508d63de47bf856109561fb4001800708e63e0c19785b9114a11624bfc24712fd290e02c849b14a116fe2f685be938301944e0440b8fa6102a489c6d1122528fe00a9164945b2dec51649bd810e26f251ac7b71b691d5e3bf875683bb1f740ee41a58b0e06924d4c24313510cbe26a832e9357091c4d546e5808e1b921c6c5ed0719158e102856284e31804138409b806a026a50bc3c31f991dbe7ff8cde8cff0f0c3b7458386ba285a2bece870afa160a33ec67d0cfe20ea502cc9f0b0232920f7d199102a07ba4c9c9931896314c2bf8c4493cb0cac8d1919093b33c0c6dc497392e616ba4cec37d133902de1078217016d07464c881d1039e3d824e2cf211e4e13ac78c49b382ba056c018499398d216342c08de093233f8c89b81cd1f3d052e2f084e5029525ce1158a9a827f0c4c188813f24f9251e1298cde926f2a3c8cf432b865624444c88fb492230c9c1928fc6865741c4841832b1f6523ae3d48fa0917f00f442648238ad24adc13947af811e0c3a3ccc8eb0a151b5e3cc89368d27464c60d44dda3261b6a245d18f0061110688f8fdd09ba44aa210d00d22f213748b743a188e60072186c383032b477ca23414984aa330202dc2550d3d007602d88e900b6007404640c794c2276200ec67900b60a0400e814907ce503c0ca8497018e0acc1fe94e70c95031e0a48679003a0654070823700b6021ca0786cd0502454c2b285f11d220dfc1ae924905721eacb6580c7061a264c013815f088210820cac05b02920a0433c801d22a61594329837f06ba28c46a489e48293007433c83a1029219e400e866903290e862ec940e832b17c402d828107060654a0783eb0e2e081c4b984970fbe192a0a4c059003a016c1408679074211dc24582b30be249640ca81b10d963a7c0a4448b80b219e400e805b23ce1b5c23b846d0be20a041d081ef163a0e0c74881950df6503c53c84c90d9e00cc7b99087211e4074844905d293e422a1d0c0590be24ffc0308194873328141c1417189ee2c0a063c029057219148da401d80b6007408d8121010e05c41f38679018e0dfc1cc83d507920ff41ae83a1088314ec540844114750e862d0848b0a22391a1ccc3e70236048408e802905720e8432291b513264574013919d07561b6a0b8c05b003a031c36b867902e20e641c186930242047404280871ea6091c4a3469387d60ecc1ae81e122ba05ac0bf80731532156c8289743179a2e4cb218d52873305c402d801d056f048408e88be82e319e415b83dd07d2007402d838302e20d1c1cc915c82e30adc1c1867907ba0fa4159805b003a021c08e8121023605c460d886119e245742368f02856f19e402d801d023a031c01482b90c8a46d415b43a1857200a41d042b7810e0474090811b02e20adc15c80290db60e861d0802729ea023a1d0c701054a0c3a15bc3eb22ba0d1c36d417182be04cc2d09753004e1eec3d783a129e9007600e82b702e218fe1ea8d3882e3016c00e8477056e479c514837f018e19e40b8863f07920c3c60d463f9f7653c20b8c05b003a11dc15b91e706fe031c36b86790ca60d740068171079228c45408a3b1a921106220918082e312742368493042208244c992110a1e15740b842b780b628a436b804302be4ffc760805f0f56154a00ec0c719860adc02d867907060fac00e83cf0c7e306c911850f17e118fe9ff861b83ca0784302401d87060d7432980c71986244402d91e7056e0a0436b86790c7e306c1a486930612186c00e849c8d2711dca78463fa3ce0d74661805900864ffc53c805f20aa411c8298c570c7e416410e87270ed23044411401d80b2007215bc2b700b64f7c06382811986306c24e80590dae0e0c18483490c360076349801c8c37016430d801c856f016c063867907ba) (ReplayFast.packedGroup 6 0x9ca6d7c26f2df936ae30695aa9b1b13dc9474d898c624afc4cc4d71809614049e54d63808646ca6aec2850119356e2f38efc9a930a040464d41889e017c00a821303c61812190c72d06412d566488b55155934e6911952d097906660cc90469a57140c76b4d2999be33743474bb98e964d825c6cba3171a2ee268fc0e91a3e3a3a547ca8f2ea9347e9e68d408aaf0e1c2ab4ca5ab4a152cb3f49cb8f52272a398c7d10e612d0624d92bf165302444cc455787c65b742ab907a95473d7421248d391a6109250ac28b01192766693952c937309ac0468568933f52cc9d1952093131f7496a495186d23012487c499070d222660e808c8d5f010c0468ea505150e9e1d38c468cc71f642f687770cc61abc4cf8e068fcb4844a3694008fc344cc8ed42c984920b223dac54b04561c1c0b9479780f2023479a475b9b3e1ed46aa45659202588a0f7c4c7046e07bc04687970246483c07980f512fe1f8409c85650eb51f861ea815e8eb7322c0a3835d0eb51e5e0f78c8b098e051c11b83e706ba079c90394630b4204e407b85650eb7126c3528b5702de321a0f7cc8b098e051c11b83e706ba126c0148b57191a1f4c0b78c8703de169408c817d1ac616820f7c1ef0e3f023490741ef96ae322c24d8c8d0fa6051c1ae816f190e131c0f7815f187604e42b2d0e9070907be01484c7046e0f9c2b281ee8d4b1a943e9961a8d4b328c3e68ca48b5b13dca4a45a58232084c5c24565811a131c11b83e702b62c843088122898f1a942b284c707ce010c0239479046e56142d28123241e005c24d8df305860af44ee85ad070a0ff41e496250eaa2cc455846ad89ee024a352c3e70086011ca3c8237241e005424d837f09321a940d895ab15451a9690783e709364ec43ed877913121d5c14645658096126c00e44c78936011c0258409803a2aa217bc2eb13724c2c98e413d857a5b6c15283dc80bb126cb1596b52c2a02341428085010e0a1c08e8121092e54d402e82bd081202cc05a957929a24574018871f14ee29e409e81930ab60bdca3681808813047402e8497028611e217bd6cb0f5655ecbad405d893644bc305846d011a046c24b953502860484b1596b5050a0a1c33c805d05ee1574a928e430812584450a888917460dd46c444098242046c0468085010e37442bc85750f4e2854abd87e085ef017433c849b08da023408d96770bd6194c24b814302420474b1596b52c2a0a140428087050e187435682b913b2390c3ad84c70a76156c3f280b70aca10241e482f722ba1dd46a190dd0f861a0c352890f11c61e5c1ba8b4114162dfa3cbc993139d131eb1596b5098e02dc3cb475b92a206dc01846ad8cf2126c046811b2cee17ac24b814302420474b0a8087050e0acc35695b50eb61f9602e808d050a0a1c3f2405d8cf2126c897860b08da023408d9677092e54d4090811d2c2a0a1c02e82b30d5a181c83e8943106a50cca23907a8eb7390c2d096d68c0f2274bc0405d893611b408e962b011a021c143805d016e0856a23855b20f50176046849b2c56125ca9a912f0c16390c33c8b292d6a58541428085010e0a1c135810722ba3744678875b042a1f7c1f79075208a40cc02e901a85ef37cc971405d8c0e017417b44c7a5c6131a68bc49b15a1345630696b099cb15ac1a4882698db10f429b497192e23342629cb6929fe2a9a5dec4951ff92a4647e89ae8cf719ec6154755869a314a2eed1330d2e2a42173c49b15e6159c1738bbc89bb33743aa449989360e8426e85dd0931184602380df18d9177624d96152d6a125c141826b01c24ecc15e8ce50c2257ec2ee8d0f93ba0e0a308d28328991776ac2849b2c2a58ac08395fb0126113c8b392811ffa0d6c0b887170bba17bc3084ce581c203dc90785492d960a7c52880930f561ecc98d83dc89bb345426e4c43ab0a51e41198c432899137667284dd046e048c0799479241e4a6c55146d98a0211e226ec6d919ca126424d93b3012642c4a6e8d41289a0f3c2a487df09b91b66146824319ca5614a3c84990db21264672828d2bf60e0c1a6966d2326125c7fe947906ba126c9d982bd07662f0c6d8856b0fbe4b0423c85790a02343c8284ce581be12640238c6d8232047c2d04aa987aa0b0a26ec28d057a16b442a84dc8db31b64a7680f3136513762b5834d1311126624d83a12766137424d80e107420af424c8301241e0f24b0a8c6c8933126c1d0849709ba0384141835d2c2a0e0c24c8d1707a22aa429d830d24463ff2554c0e1092e126cb0a84991a2e0f44b5a82bd19ca0abc013926f155133960709585092e126cb0a84991a2e5ad415e83b301ee5b2c4a587b70f561eccba5835b263624042ae8ce49a2f0f748e88ffd15511266a26854901e6126246bc8d72e7d0bdeaad82c705ed184684d90251b863c7a246c6110919137626e8d1589360e82554d62315511a4e07b830089bb13741bf8237051a0384a3c920f02460b0c47e85ad07fa262226ec0e10d2613741464693851a464c68b828d070634548a3835d0d260a3412d966d076651e41218429092e11ac4af8ffd1a1d345e146838304b6096415e85f7092e3ff452089df1ddd34562ae8e4694af197c52b856a817b158405e40118c720042687c49b2e3a5d0c8ea8b931aa2304c6aa85812e8d33d68ff89610f09339640f86989983145ca5444998932)) (q (ReplayFast.packedGroup 6 0x31b242dca251609019e03388be90a3104457a41ad893606b2411c2670b9a090c2e0893704c120660f18e4311951f2e74887ca881708bc205430d8a760c323dac15310a11e1e12290f68f0b0f5448b46dd8bda244a34cc26b104501b6023806c8d0b206461b45c78efe171a011c023147d19d61b889a28a3f09148da448b8cea1e32226c5cd0db9105e9438cde87d709148df43d98366290c9b4932f08ba12546d387b3189a06dc6cf87c9092e127c25783d9162e3644249822f085e147c5d543d98412039407e40f981d24ab2012c02501f207b607082ea81f30094071849b10c22c041d981ed01ba0c241ed83cf2e3a3ae40a38b93045635646928743093635543e382331aae262c3cf80f90d324e9c68c815d00e62c84a7641ed8766038c5c98c1303da35641e88d2503460f64a03922f11ba00940718b93043e126c6aa924b2e390f660718c13004a126c8ea8b931aaa5c743e985810b1635446a68d5713160f644ca8d0327ca05bc6a743d9804a126c0718c1303da3564b8e80e10b0235443a695f3258215ca0f6c0e31826009424d81ed0b1a5c720f6c0250936038c5c98d572e3a0ecc4c140e3804a126c0f68bcd01c65c3c1bd83c32b0e5c720f6c02509360f640f6888511c6292cb7841ed804a126c580886103da5c64071970f06f65c6cb5643d9804a126c071971d2b7e152cb8641ed8466037418483db03d90c2660e947885d7126c16181ad0571038e5b482eb1755009601280e2852f19bc1e889c881c7354c93387cf15fe08bc66189652dc619c4629898b0f3e038cad28d5911be23743ec94171042248c91786bd1826475491b8787071604441d9958a81c700949338aff1aa608bc629879f0f7e304c0718a631a050096af3823124ce0dbc184829716360f0c37483d90fe2558444289711626238c50d8b0f004a260c6294025895e499c2c6946d157a2bdc75a810d0f4e009457742978612505c14b8abc86130ba41848cdb282e2fac14bc3c1052d0c261ec888511c658bc2a58c52835f19c469e40e38eba330c61281af076600940718c56835f330c0d787431a4a0f3c01280e38ce2038a0d7d2671aa64d7c57f822f197a1f143ae8cc327ee2a2c24a8d4b004a1a149fc87a7089a4cd2071d195060e0c2402c81af01c6122a012c3eb0eba499c66189652dc6016420b8aff1aa630bc117898b0f0a315c09389710e3a484c2b58a8b0e76009432986bd0c52189c2dd478595fe354c117875d24ce21246a6878515164d7cb2e478595fe354c11792670f8a06cc093897127ca12bc3cf963f0aea05cc22684810f3a4fe46a54417a4ce579c1e18297ac96314a0d7c9650f5205ec1ae81af2bce354a0d7ccc324ce314c3ec87a70a9606bc6ac89e118260f3ca118295092a0a5a0d7cc5324ce152c0d78b1b14621ba4b2287f12ac22c3c4b883c59d6a2c4a0d7c54b035e0ba466d89e10dd259145f59561199e3ad466940e381c649ba14bc49b12ca09ac4c58c53132a569446d923311560a5c6a58d59197a1ed474c885b19d10a5e473888711b648cc1ec8d7f16360a5c66d43278456151c20b42b59a7a126c02c87d90f0a1bcc6eb420b95320e0a0d6c67908e6007453f82b528f20f1407b81f117de0a7c15981ad041647644c8890d04be094c93589b904da464419580931cfa41c4193922516bd29fe1e2805d011a11cc00e961f13230acc1e2820b053e29fa1f4cbf921fd0f161f486310cf20fa415983a1035a56d41f189b920e256d482283c517a10fa61d082b3035a082c32283e9055e57ec19543e987420acc0d6820b07d21ddc08d812111760caa3bbc29307db17ac0e8cd670525072e0e889911f46072c7f442d582fe156a0d6c2b305aa03dc1f68233048a0ad4a7682a1011a1c042bd81ac85ab191491082b5056651ca105c2d50415168e122946d299e42da105c20b00ba11cc79a42d585aa19e4a0742d58566082c04682812b6a390c33c85a305aa1f7c38545a38d961734159820b011a0a04ada8e430be219e43228245092e1f7c2d1420b841623bc7a6420b9e9a1ddc3be82b504161b14a774f4d8cf22b644dc8293056656d415a947928ea3d0e1f18cc494a303dc5284f35803a28521f3c23707ce0234598920f28f2035a339c6730e9229ea783d3031429185607b894a8a6b14d42998615088d3bf6afd897e9ddf3bbc3e787d11aa53bbe6d087d71aad3ac616191c7057907160e2829099af2c5c66b82e519193a964df84209d3f01749f5481b8076108c44a881b0ac6003c0ac4a1d8bc62874a994e9784d60232747c49502853a1e514828c8e2b0e0c14446dd8e2a1b724a8c99312a22d1a741c9b30ab9391e475855a9c2b3fd43fa49aba3d226ac66f4dc38a061572690c7b31d623a5a387c70f1a4135160238d4485bf4bfc16f8dc304d1351601380d381a6057a595c58d165533fe336878c9773531c7f64acb9a8a0da467f49679596259c8874acb89a6137c88e42138422084a348c69117712abe5578aca8ca311bc3284e0ba9a60aba703c5010ab90d6e6b6835b01b25612331d72b00c62852106c5f10cc60832509cf1720ea284c8414de79e2e41fc839932b20352bee09a8afa9bcb12641494de3adaa14421d3c65f074d2f6e0a68bda9bc34efc4994ddda0e209ec13c8f4e858302e414a82c08a633fbc2984dc38c4e0a4a6dac9b90c1e) (q (ReplayFast.packedGroup 6 0x157402e8fdb1fce2b648084921877647ea3f5ccc10fb22dc2106c783005208323a4d017209e3db482690430fd63c4a260d0c90cba23ec7df90b31242431426090bc89af19e426b87d905861de431285ef1522125415e919b07a218bc52985bf242e2ba434881f5004a1d2226bc7570585110622084d71fb213547e34421884226fc5c78fc6991357b41454c43804a4112008d02b1ed6409c8169021204617940084421937e10847e384d5200d135e22084d709de4482339ce430ce51906721864094ff390c53f42df9c860b7a61bce431bc9243e721890e841b390c106461b9c86186a436ce4310d9169672185a48a63390c29844999c861262607ce4319c920c67218830874f390c1d348b39c8622ca2eece430bb91d56721875497ff390c6214be39c862f8a52bce4314ad2f867218c948f5f390c3d740d79c86035a5d2ce4317c10606721818083d3390c0f4406d9c8601b25c2ce431e211a167218684953b390c54e4b719c86444a2e3ce430b8d2d5672190ee8f0f390c3c34a939c86404a53dce43186d291e7218c0e9443390c64d408f9c86023a323ce430c8d192e721864a9383390c8c549b79c8645724d1ce4314f51d5e721875691fb390c6ef48bb9c862882416ce431ca1209e7218e18904b390c5c248159c8623f2406ce4313811fbe72188ba871b390c1c645519c8615423e0ce4310591dce72188268ee3390c41244c59c8613123a2ce4310291c7e721880c8e1b390c3f7470b9c861f02376ce430e89029e72180a68d8b390c386465f9c861c2a32bce430dd9189672186c48c0b390c32f46039c86195a2e7ce430c49168672186048b0b390c301457d9c8616822bdce430af515ae721856a8437390c10d44639c862a4a1f0d411095e2ffa1e5ce4309360164900860315d10ee603c8b9283df15f49a985851b8216346de41a98f5a324464683b903de2b4411783e1035231bc1e585cf24950f2e1e5857f08c63224237879483530f843d681ef15a208bc1dc8c91035202e438f8ae716e11c7e64787ad11ba24643a18c8d07aa1ba423183bd24c5118e2bf86c719110f860f78ad10772323c6468c910f5a118c2cc8c9921be456446d88dd1232173c63783e10e860efc3b987710e42291a2e7c9db13ae4f541e4840b18b107be6478c910f5a2d5c0f787bf193107be1dc83d501ba07ba1dccc910f5a31dc1dc8ae707c6584c64c871f097e173c012471f96aa31da1dccc77191e1eb42a0893916ad06a66478c910f5a06a463b83b92c962d5a0d4c7ad1922350464c8c8d035231641ea80f901d2268c2bf8ba515a207beada808d03de26da0d4c7ad1922350464c81a901be1c7a0d4c7ad1922350464c874315a208bc24e80f925fa268c14a81a928be236c43883bd072935062c6822522b248c4b534d1f80ae10521d7c4ed075d2fd652f8bf49a3313fc9b94bf597b2323c5688c8d190e2d5cae7822117e9345e1dd8fb497a7390c43682ae8a37390c28d496992d22f4a5cdcb9b18ed0cbe793832f1e39335e00b802700b51db600b876c99a70f3c14f82ba94f3390c4f880f729da021c60e83a1070645742cb8a7899870f3c1d44b0586f65cda38bc49b0d2e2f0c6e6805d05151b56332866b0d1a27c414f93492472084412b85db0b761b543a9400784a6001c4f8868d18422c143148716836b03dc4f881b484eb03dc4f881a104a609d415096cb0e023732655cb0507b91db6013876c80b7016c56145198b1a1462649c37f2c8130863379477160b390c33787d922be1af2183c019060e47723a4c5ef052e4f341418b490c4e126c02c87490fb21e2c1e88a9108ea460c15e8a5309922ba4327904d1eda414c80b8f13209e1fac8214a539c8617bc8db9113002e1a34baa42979c86189c24d805902aa1b443a487d915060a5c672484d9c861b142e482908b2b21346c585951b0a163479b484d909a3cec3ae8a531e0211d42378f31242a3ccc9be841e94a73cdc2ca81cd160a3c2a426c595038211dc79b8f01039a024c78545958b2a11cc4268f308b2b3cdc6c28c210b2a15fca0b8d8a8b2b30845298d8b0b2a347c46a8f31242a5142529cf3b0eba1d9437d8f3c909b11dc2368f011e6600f4529809d109931b62378ec498a709ac66b82f319253096135808d1661206e0e6881a979b10a4283474180aa36ba1d7c4eb1f8d06d614f919f05b609543d98bcd036a0eba375c29f0dd5161e2c3874110fe246493c43a9853e0ea41088de0979b0a7c15c4b5f97462cf60ab8b3c95e352442e29208905f21bc4178af0933f07344cf4b49850e40c2582c1c101252c0624d8b2895eb1b3c904408b80ba022a56ad6e310cd2b4e47591a4952313e4a944393806e062c1c94a8f87ae0e1a53fc6bb0d663942531c111017d28fe68b8ad4944b1a8c0888f28943f11e424a95788e8f1d1ca8b4a1b9a9a32141778b0e937f3a944df84ef09ae45c2274c9fb09d22984276917894174a4c55e49e18bc64f3a4e4c8e31415268e6558c88859f1a0c167499186be0bfc19649719e5a43cc87a90ff143e3ba2320c5db0e9219043c54023803e008a372ce430dc91846721861092cb390c6a04937848a2a3a48bc5e723e1244e2f195088f771eec548490d80322d22226c5d90899232e35b8ad290af390c42b46339c8618ca071c3ef01c50c9e2c48326917f0f34b2448ab8e32) (ReplayFast.packedGroup 6 0x15cea9294bb0d9a15ca1dfc3bf1c0a164c71043bf877e047c2ba8c95087a10744258478877f047c2ba86cf077e4a3ca618c95087a10742cf85990e9a11e42f886ff0efa199c01489a3180635e22bacc9529860efc21e841d023e55042b984790d9a54921dfd4c3192a10f420e811f0f4216742cc84fd0a061e54aa085730aea31343d887a7040a083ca088aed187e375469d8497092a3fdc1df8b251ba6194c6db8ac51ac122a68e18430914f4c0ca96489f823e166c2ce859909fa140ca3691df1b9d1bfe27e86cf0dfd164e72f85931ca5209e01a8a628d7f14a42b545918bda1aec312862e88cf309c0ab8d84887b392c413811f0b3e166c2ce85990bea16442358d971af2363c526957f0366119c60181eb087a2fa22c8ce050b3e11cc2358591006a388444f81cd1dea3b445e08e8a8b2311ac08f85f50b3616742cc88a71bde38bc715948f248e4e4c2648e2d114a1fb446a84a50b221afc6e348a788d6047c454948f114e37f2454c11f099213e444f81cd1dba3b44a8f935a914f073444fc599184d217e21d81a71cde35746fa48279c961b269e6811e8a9b500c0d38dfe89c3129425385b5000a1092218c6c9026210c226cc5e30849116e46292d8823f227c7028475023e392a0c7d4091d55047e08f8b8f1cd5047e0c7811f0072313c454846f08b63bd44618ed088b739ac2f484251122235444588971152166c2cc88a70b223b543b4845b1d4e0ac4742418f913e22a47358e0d1d7a136475b411f913e22a4735818f1c1a3af475b811f09b34c942378eaa823f063c6fa8eb7113e383408f8e6b09c213bc26a8eb31c52217c757418f823e39ac0c7854d09d61364413943b1bfa3b7442fd3ff1ac6018402f88188a9b397c0c788a91cd6153401f88a71c0222a4735803f114e047c42f8ef91aba39e402088cf1d8e2cec21d48cf823e4e3242fc0411cd600fc45388a913824e34763454d823e22a47358e671c4237c4a1793ff2a0a233c0328e330fc610ec727418f913e381208fce6b10be047c5f7818f01c213ac44f88a91c3e37b4704805d1c3a1a8c046826b1cd638442a6942f11a2380c3f389128a9b227c7358ded00ba153470e418f913e386c08e8dfc823f217c44f8073031e3834714811f0232011ca76857c831f227c7358bb5031e234c27584d9104e386c76e80470b59234e01c8e6b189e230c453846f1da1229e2f488d2831f00e4735943b189e230c0c784e588de3b320c7c0391cd6338427288a71122063c46a942f1d4226fc779485f9cd60ca46678073186a126c454885f1d7a3a6c24c8e8919ca26fc75d4ce58b321a8c13e8ca2967747e48f0485f806e39ac0a388270bd222a42cd842511161f8c45a81a710be2cec7768ec71dc6148c2ad4b3b9cd617a4212889111aa230ca178edd1da23b0c59d8ee6999f051c4548e6b17de209c01f8c4f023a3804461846f1bed313e73585e9113e22a470f8e1b11a7234ca174c35828e167c2cc853b14c2144424b8dac97df227c706811d1be91396272859d0b3255ac67048c3ab12502244fc89f17de39ac5da803d0bca1094461889097df30d4627846b17de3b42627ce6b176a313c61a8eab113e530c22e8c9b8b3e166457684af1b59313e7578e111d6d30d644f8e6b176a167ca9d88a511872354a178e5e913f2ed4735859f186a227ca1d8eb708d63b442f294a08877167c2ce843a913f313c61a84c91cd62ed42f28eb7104e00f497a8edd0272230c01e889f08463b444458b3b0fc6069c7614c958b361664990845d1b2d313e73586ef176a39ac2f28c350b3e11ac8de8ed0986b39ac2758bef976a39ac3b285e51c9611ac2cf91bd1ca5164e04e859f0b364d142c94bb59152399a59dc52309022bb2461ced71bf915362ce85990e4e15344618b3a914f16742cc88a68b27166c2cc8592915311cc7258bb5115239ac01e85e908da109444588972726394a5dac4771c0922a623b8e6b1c762e3c70684c91d6e13bc26a8e291d5e04e42368eab013a4e4c4548809128a3b5c6fa4b8f89d6397a4e0cedb118b47e4a0148a7918a3b6a413c4eb09e238ba3f5d409114e245a0d3c59f0b3a069a3dad0450e2f3dc478b811120e641d4ab890808d2b01745f788268d271fac37d44bb845a35a21d0c221034907a600e82c282f305e4543415183d2054424d8c4f174636146c382f1183e12fa0f4c1e919090c2e01884bb08250c2624c828883d3333c0a889e706160fbc1d981e9036b06d40c841e981ee08cc2a480dd061207a2185cccf01ee279c185823301ba0c241d08eb886170544667830b07de094c1c18b8d0c0d0c2e4f38151199e1a4cb6587b70eda0fbc1c1869522662e3444e855d06161c5cb01808728ca1ce4acf8bb5186a37141008dba8e2f17b44df430bad961edc3b680f70936252cb3a9603010e1c041858d6c8d27333c07b96cb0e2e0b6a0a8cccf1a9a08dc07b815107431d140218047024505466a6869301c235340468d05174605441d08ffb0f690e866a680f7046e279c5d193d5011a34143d7808500ba05446f986fb093635241d08aa92d961db473087810f6e270453285592dba56f2529c55d1fb526fe24d8a5282a3126c6f986fb1f8e05445c7835d137d2e3e50c95b5035a0ac444e855d241e3f6c02e901082a305446e449bf983e26fa529c05d093218c24dfc0f70602)))) (q (q (ReplayFast.packedGroup 6 0x80a21ac0010f4910ce00088ec88631dfc3bc856a877f144c4b843af85263f0c14643a387062f82163cfcf20910a7682389d11f5d0a6e4bf91dc820b1adc54a40af815e205414640afac062dac10d80af0209078e68a911483ab01849ff41a798360d1441f418fa0ce165208fc3a318ce351a07eca6113f613a41d7900c81a30aac47540cb8fa607545db409b8136368c613858f1b09026e92690691b15008e27a94fa8017194c005802301364274329800b0046026c31c86b30d761a6c24a95c50a26148c84c8561019625dc47d865b0cba28f43ae882c81974a2c6e18c5e8137183435986bb0ca6126c02c869b0bde4b9c23a8e8f092a4a04ae2930323b6005400f85130a4614a468c91b70ad616ec48d84c92716026c06880fd0196027431c811f100220244238897120a11640c7950d05362c9c16390e2831f2504875411f823e2514873411f806a52cc4a281cd1fb103f634d80fd1f4e3e2c7cc8f8f0eca0b1c66d40fd8ac225dc47d8a6d1f3a3e347c882c7124903460688f011dfe28447248f0481a3032c7aa8f0d1e5617943b2803b133d032e31c856112f625dc8f5409b8a461044790903d217e414c8138fc11efe04ac04d40698bda197c2ed40238ca6002c0118475212d008e35986bb0ca61254ae285290ad64a0400f91db0c1a002c24d805908f217bc2dd938b0579002e35986bb1a2a57bc24096b7003e01a4ae291db004614a42b5864712c251b4237933e8003047c00085ed01a2183400580cb01f9002e005818f053a114c06880010016063c306811f0bda0a74315869b0fd613920c7c00101a2047c2f6860d019718ac0f1800109360164068860d023e17b414e859f0b3616642378495067636ca000c0011c9e002c0658e5a82c30a3c64140cb834e032c0b0829d023e167c2cd859d1cc6395c72f818f09a6388402385031aea29146c08d83087e120485b41a7834e0584039800b0b3a396c7318e450a46260413f828f190d069e065800b1cb6398c08f8dc302c2078c72b818f1c5e134c0d341e3823e13d448f416182c237c20efcc39109d063e26d9383127903f6005829d08ea3aca005c18f1cc6047c068860d0bda058400580cb09ce00fc2ce85991be253bc0c5862f01fa153c135804f29d6231a0c7c1610016063c0c58df0831f002c06584e7007e16742cc956b09b1058614e94bd01a103f6068800b0196139c01f8e671a2a230c72940d18002393a065c5931c95002e14e800b087a002c065829d03c6034408f40cb80160a746a2811f019603469e6829d008e047ca4b8c3b1d5e3a34454818e8197032c14e8047023e167c2cc81e7005201b4a4b87450d923abc75b8489099636b2065c001053a11d4754400b80160efc14e811f09fa04e406580d103c64612065c29d023e13f4367928f0196016409c8ef1008e000405280fd0062326c03484df1d85034614e811f09fa034410786e481a30a7408f84fd0d9e4a3c0658059008e086c0688a76819704e402392db02c2077c0f180cb164205f410d43bf80160efc2cd859d0b32363cac68d96834f047c2cd859d127a222c41e88b5094e10c40928e272eb20cd41a284e08017388400580011cc6393c72b860d099a10cc6f88039034e53bc3f68e671122109a005c00b08670a74023896523c60a72005cdf10bc600e40058425111622d40d3c29d023e166c2ce8e57094e10c40928e3d02ca39fc44f97588017133421940018002002c0d3854c80170004005829d0b3e1674020843b08aa3b84718811d027201640d38435009e47940184455834e500a219c4df1db9069e21985b5053a15cc23781a6887710cc00085b508763bac22d84ed1dcd114e23b8eec887710cc00084e708b6398a219c0010b263aec3be94028003164c000818f114222642ba4001853a11bc2b985b50002069e3f1888b0866069c76644339136228c2cf859b1c1e16cc22941a79daa3b442f384df083d000614e846f0b3e166c2ce81a7087610d42198009000216c4211888b112e11546fb8d5d1ce116d600585b5053a1bfc2378ec88dff002c2da85931d5e0a7437f84771dc51bfe2cf859d0bce50247078897086a222caed45b58b2616d437f8df5034e1df644d88a3031f0a7423b846f031e3af237fc5b50b260a7408f847708de3af475594091142226421d94031cde49b475d45b58dfe178c2da94028dff398c08f86cd89ea52aa2dac29d1c1e11bc729459388ea0a72005c29d08ea002c7254575a806217c75d44e1a4be389221ec4751c51002e2cf859b0b3a10f426684e1094e1294002800a89c3167c2ce88b70fda22644488433086a16c4740443d887a134c773843d09a6136c26484e1086222dc44c859289c313840d387e311163ba408f8ef31d2a17b4a0a44e19bfa38bc14e811d145216d221ec4e111161f8c45a81a70876500c9ad843c89c3166c2ce857509c116d6695811e8aeb22dc44c81a7087615d4a01843d887a164ea01843b023e164c2da926d1b8638922dac29d1c6239dc08e95048b27069c6f78dc3023d15d645b8899034e37c401f845b116e2264731843b1aba15cc2138e788ae711dc14e443d9bf639cc6ae8eea8017002c2da8a0908690efe27384df1c5d083610688ee853b166c2cc8d97077e167c24a829c877f0efc2cf8599092e35e21dfc49d087a107422e84790cf2047c2b984c9077d) (q (ReplayFast.packedGroup 6 0x29498181db0dee2eb435d96e309360164395803f212a428c78c8fb71cda015c03487f70ff618d43f188ff0d36196c2d88439288d00fe314919b050a0294135869b0c4e1bdcb71849b00b20a6c7938f211e1201a4271803f05bf18d4a8b429b8bce126c02c869b0536344c273888f174623fc47e85db0c6a196a14dc5e71a3e3ee20edd303050a1adc135869b09c1029e35b8479014e4c0c35d96e30c520a14313826b0d360af43c3944709c106f6034864f0579029e35b86bb0c52189c23c96e30ab61e1c15e40a580de18a48cd8285014a029c2ad80e91316594c72694630562082422791e905bd029e314919b00de029435b8627093601642ae8503152a0af4161849b00b2156c26d898b057a0b0c3ee83c92bf6215454e91e913a629d2052c62923360294822806f0d6e0af42ae96e300de4b9c31486b70c4e140c23c8a1f254a1aec302844d0ab50296037862923361adc05296530aba140c07490710f1a2c72052c0d509360ac4037804703ce46cca31862923361adc02c855d0ab6140c8f48a7720fa2a544278c610556250a037c06f0c52466c052889d20f50296314919b014a01bc0de86b7057a029c5bd41bd9db2024a053c6b7014a0b0c03786292336094c0538025026b5b74828406f826a0294314919b050a1adc31382bd037a012c24a806f20f6511c9818e64837b09ac82292d10e2d01be1618afb02be052476c81e500de41ec54c8656826b0294314919b050a1adc31382bd052a262cb2983b31db2126cb2083c9026a28c4a2381bd14ea28ec8c481db0b1a46044c18b86837b393410296531db2126c02c82532562257c4a18a9e826b029c76c8e4d0792081c10495fb089e33ec4a58e0a80df126c02c93e1260601bc34580a7298e4334151829f11d632aa053d1df120247a2052c0e9089e02949f080e90c52466c14286b70c4e09ac34d8d45288e029c055c47109c1029e24d804700b200c40558269014e0b7c1048e4d2eb5029e24d82d30562029c2bd40ab808e126c02c8031026a04cc129829b037a12541588771014f594c11c40a58c52466c14286b70c4e126c02c80a5040e082405384e5015202ac16f8a351da647a4693868b0d762e92272c047093601640188139092a14d2053c0a5040a011c314919b0d6e189c24d8059003e0964037873912de11bc4af8a351de20ac49029190814b011c314919b050a189c10980470936016440a84e5014a02a4053817f05bd139640a8a7712fe00c410d91e90272195c081853489c3137c78f909b219200e46ad863908de42ca26fd0511efa3c7c84d90c921520444ab844db83c2079426d881510da0a8416a826889b707840f288151d05132e16390490cb2415a244c4cb0912232c53f44cb89121adc313855d093601642f684cb056229fc3798d3718d90ba66b582e91665132ea4986b708f212242ae86b7057a189c2f692a50de629fa261c65f25491226a4988e90bda2d0222fc6bb16e107e62f48b9e830b0bcc11787cf00f2152c1be89ef28564e9c3d181ff03f206121e6c26f1f55091e12389b7023604846788a46868f001c3c5432181c2001c175428f86920d4414440078912132c19086f50bda001c21883510692116c1d983d72dba0a3a190c00708620d441a484cb08b61e0c1d9834708be126c3ab944707ae0a3e50a828f1a3620a208fc5ff0641001e3c1811f08be001c26586d10eea0f3437a84c302c60f4418a80272ddd0f363c1811f08be0d1e36886fd08b60f4473f8bc8823f132c3bf86d10ef2047c1a383d10f6e0c54010813b04ca0f5c9e343478da2091c07b8b910aae08dc1e68a46823f1b443ba84db023e0d1c4db411f89b6021c3bf96730996126c3ab87830da2091cb0f800d09be300c37a85f50c0e130c9e5811f1719137e08e849b2f1d136e24d87570526126c3ab97708997116c8ef83d12445129e5bc8de688b7116c24486d10eea091c25387111049129e36884a70bea13fc37e44a78f0611e43bf84890da2091c2ad855d0e3a265c37a84310c8e30f222dc78308b61bd42ae445b8da2001c22f84790eea1bf427a816308b647bc01383d12aed116e368800708be11e412387790efe122422d843106920f4418a8d27239112261e894b688bf1b441e883150032346436883d10622117c21883510efe1de460784a709120c4491191df051e2de457983d70a19122636883d10622117c21883510efe1de460784a71429117e244845e894f12242fa877f0ef21bb2244c6d107a217d43bf8779048e2a0c21883110e360d441238a83181e0c5435e862f14520a2222fc6d10bea091c601849c800f0f44003846f08ea0ac41eb86d1062a008418892231cfe1dfc3bc83b3048e1224132845f06ba303ca2d952d094e1274422974d1806047c61286f51909129e368824715061acc37a8c252dba2ab2244c77f0ef21b4412384910d221ff43c785db25ca127222fc6d1062a429c188802104ca266436e8b7919be2114579901884cb17241324007a82e1b4418a83d7062205dc010877509121254003845e89131b4418a831109123a1c1a28a2905251226368846f05620c4412385ed037a5d34218445f84721dc222dcc0308be2db222cc53b2081115607684ba87d30f8c1f444538a360a2a21fc28b0526018c55b4001800249a221ec001239910ee00093ac8217000408542038002) (ReplayFast.packedGroup 6 0x1542054c0bd0d6e126c02c80a901a629dc023804b08f1034e00280a90936125405e86290d6e189c02c80d32cd614c41548a3481a7005c0998e1301a611e2054c0bd000a18a435b849b00b214dc2998a351c26044c054847882271adc00285370c5214cc709849b00b202f451a862702262fb40748a1e8227126c02c86b7000a02f429986291c26044c09c816703a613f454a8de8822704e4018804708f102f6237800500de18a435b8627093602f43f0889d057a0b0c952864f299e4ac467d8c09073a081c0ea83a2817b001431486270936016405e92a50c9e14c4258889c817b1adc15e40a796f60a6a052c65f107d00fe002803e814715ac147844c801f3c540d586428017590492d4005800a044c09780a31332002c24a80a6800b003c05180050c520292051c0a30a1a0012051c005050604bc00586b70c4e13d424a84790b7e0af2005c0a3001e001400581130c52189c24d80590d3601f405e80a52dc6117c264812514fe0012092c2df15d102968228faf06360c9482180a5208d02f6002850d022602f4005800f00fa3ebc00281552086028c2f3905309da109444588b509ea413c73d846f209902f6089800b001e01f405180050c4e126c02c869b2dc6117c26495170c6a2ba40ee40a588b63a42051c00f000a1adc0aa90571f8a41b418f9091083a0012007cdc3000b003c34d86b7022604bc00580bd02525b8c51e800521ae3c9485684eb0072109444588b5001613ac35b8627092a028c22190b90a26148c86086c10ac21292002c69b0d6e044c097800b017a04a400796e3147a001401c80a5111e23fc48b8a6d2176028c85740a5884a07e42648c5f123e42ba002c69b0d6e044c097800b017a28f4002400f8d361adc089812f001602f451e80a5024a001679389c514da23ec48188b5112610948f080051e12003c2ad8f1d0a265332052c69b0d6e044c097800b017a04a451e826b1e4a00e402b84232a66222c08887e30ab63e0c35d84950a260294906902a82533c4c82b9059007229b48f681f8814b04bc08986290d6e189c8cd80a503b502f6005812f02263c8435b90cf147a1a6c05e90ab024b00e42118d5b111616e43f195f1294502f6005812f02263c8401c90532dc61adc86786270d3612540518443216a148c62f954e814718a4313849b00b21aec24a84431c2a1afa007c4f70ab9002e35b812f214204bc089833b037a002c2ae855b099213dc289869b213a3c64851909914da1b0447d8903116a201c254800f024a251472a8f74801704bc0de849b00b20cecb7186290c4e002c35d80a30bb619344f1856a814722ec2ae400b87621adc09781bd147a044c34d800b08de214453388fb11fe211c84e8f191f6e428c81b9095212e00dc3b2823f00ae02f4051925d21321fa41c481292446417a1d8c6b7093601640de833b2dc604bc314862708f21aec2ae88bb0bb6278c32341bd86765b8c09786b70c4e126c02c83b108f21aec0de43b186760ec420ec2b114fe5b8c35b8627093601643ec8d370ca201a21d8c12f0c52232c37d85031d222c1a19dc12f20910b563628c0683bb0a0c09786290936016437c81dd0f960b541c1415582aa116c465412f86764b9c20e81130c52189c24d805907621aec359847508d6002c09791831e423f0434d90b5082213142db84e31efe42fc855953d013a04ac02b880489cb179485a84c5a3e2240c27195431efd0ec619d86b7219d0cee23a854d0936016427386290c4e1aec359812f09ca57c419d812b07621b04273854d08d61a6c35b84ef095222e447f88a3098a29b47c144c58222415c4aa904c825f13cc09784c4867718a4313849b00b213a423a86b7093601641d886df152a153427392e70c52189c235833b0a9e3f647ef958f1fad153e31386290936016419d86b70dbe2a5497381111ed23d94ac78f62876315742a684e709fe11d41d8454d88ea044c35b8f25022656a49738f271e121a6c0898efb039a4b9c8c18a6d1206201ca5f846b1e35146e20d8801297d1436359845e89cf56a4273849b0c4e18a4286805908d60cec589857f1629139e35b849b00b2146a181c4e70605146e54a8b1a8a1b18a4313849b00b213a627991b700321aec35984c58d0a29ec262895f0a4a15ba273cb2b165e160459a44e5a09e04447bd44e39efe044482944db8c0a49ba24fc04327fe186c0af41138d661aec74786290d6e189c08982bd0ab610e624a84388227156c24d972b00c21adc02c8489152a1acc514804100b6261435d8e8f050a0a1c31486270e1a176c074849b1452337c4b1972b12ca017c03080b923ce01cc29d80590aba278c28782ab0b76127c0df821b043a2afc6a195d501da044c40591af1192238426d84e312a258bc4c944e38b522b2c1ba96651bb5136e5a385a916fd11368e8871e88731e1c23c429b92c62afa0edd30304d61a6c0ed829b20e6425478c8fb71cda156c3fb87fb0a2611bc3f188ff2946425c2d891f085375b8c34d855d05361324237803912da3c6a14dc49b00b21a6c2ae84c911761d1a0edd30304d642048678f25215a3f1485080391cda13b4a37403fa6060294314919b050a1adc13581db007e42048678f25215a3f1485084e3007251bc736403f8c52466c14280a504d64c0c0ed86270dee1aecb71803f1e2e0a6c839403f84d6189c31482852336))) (q (ReplayFast.packedGroup 6 0x207c23f96dd1d4641ec63a8b588407068c10188770729074e29d849523b61adc001944715322a14946853b0006126c02c889d288e18bc43d85ef03a6287a155c2ab210611aca4784c908ea491c153c2a720f10aae36f846b08e6420484184751f6641f483b87650bca474c48188071ee2073401d94be855300ec0e6851a854f3ecc095907d1ee2253483b803b0a350a6e0888740852f18ac001862e851f183411fd5ab00064c42107c0030b21053e3778fc68197053c2c580ca83bb00f401c8efa83b7054c0ab8b44838b55ec24e41ab808e15ec634417d8d6e11d4161417999be096c4d5415586ba3b644c5412f8516541414941258006126c2f78b288227087c1ba906a820b000c3368d112c760ad205ec1ad263d02ae001828c8147125c783400d81c2028c30487ab00ba126cac289bf0c6244bcabd82892eba00343db954b014f2dec822400d94d60032052c0df17fd028e24d974c80f756140be817880e3149c2aa406f97b62d7a036d063271501a6001895a8093000c149403fa88e2a64afe8864801f017c249400b99aa115458a40058006126c0e2400380060014005806f0d6e003c01f9447113a01240348e6520c6059c0af40698016003c35b803f000a01bc31387e102ce1254227844680930054089800300160014037800f00860a2403686b7007e5b8c15e94470c52189c54c83830fba10e201fc00b008e000c002849b00b2511c07480d514ee125401f844f0a6900fe00580e902725a0a007c4750006002c31480051976511c02584fb00de189c35b849b00b20b0c24a8e8f2cd60a24475830d15f605541fd855112dd000e35b803f057a000c00586290c4e01b4b71800f282e1f64afd849508f2130c67a400f801601b4b7186b7007e0af416180030092001403786290c4e126c02c800f02ce1db489982a308f2287c2ed86bb0fea0b52007c00b00da1adc01f82bd058601240074003809200fc00586b70936016465d85050096041403696e305860af4001805b053e056c1ee4003807e1adc15e849b0016012c02480030472113c2be8495138d000e35b803f0586002c0258afb0766001465d806d093601642828105009201bc313861d04d607040f284951d1e15441448f1f21c20d740018f7d09361a6c08880c510061fe442c807b05f60be4acf82e904ee2cd2024c03f000a002c31486270d6e126c02c87dd009201a4143837f00e232ec282891b1e3e1f7424d8ec105860f247be81110c8501c603482870fba1adc24a803f0016189c002826b1d82113c05e4069800a002c037849b05123b649ef404980da002a01fc03f0fba002c24d800508de11d402386b70d363b04049815f099228a475f403f893603a4005803f14525a0a01fc0e90016001431386b704d600fc2648475093608e4023869b1d7e02ac247857c807f37ac005400f87ba0a7c012400b8092132405296e30c52189c00286b70d361aec00788fd00e211bc0d5800f014a125401f806913321adc00286270c525b8c02486bb11fa126c02c85db1452519403880412e5611bc28891e7288e064c1558a3501d20a9c00581bf04721682038c07108f101a63148627014a5b8c35d80050092003c47e86b700d211bc038d2a5057901a600780050092144414386290936016424a84c90d6e1a6c75f82971ffa5b5c1c18d371ae5003e0078005009201a428586b708ea0b0c15e89011481003e02480a5000a01a42859447096618a4313849b00b25b8c35d86c50bb60aac35b891b1d1e11d415e864d054e15ac051871d00e2029c76c800e80e30294002804900d2142ca2396e30d7618a4313849b00b21b142ed86b708ea0af4326856b0a5a1c742598e8f014610ac0aa803114ee0a9c155891b050601c4108820903d6003e4a1800e80d302942358e8f009210ac23a84950d765b8c3148627000a1adc24d805900d213e409794472cd628d4154896f26060494144412f809213e435d846b0c4e0294b71849b00b201a48a9849b00b2001435b869b0eba34dc1a384c080930294b718629000a1adc24d80590092117c08240bd888e137a024c89d071a45f434d8049093602f47478f1f1efa432486290cb02222c8a05eca3d0d36426c86490c521962b5c5514049809211bc07e81aa814b02f444e80bd000a511c0ed86290c4e1adc24d8059014a1aec3598495057a0b0c3c38125288e306c097890123bd0496034915309ae11e2052c6b720ae18a4313849b00b21aec35980a50bb602f431a84c90d36049482482c72a2d076e05e889d000a132435b86270c5211d424d80590d361aec35988fd0bb618d4b6b875d099506f60df821a8357426c85990c9196e3efa0b3c2c302b30af41e788d882ab03548e0412f951a2b244b141259d1e01b47d786b720ae001431486271e2600dc0c5889d288e0494097905918aa414a097c513099213e4829904f025604bc5a381c102b2205c45a949b1d22410a097c49b00b2125425c412580da3ebca0b867b20a611d40e68f6c81a747441ee40bd800a4142036c06d000a1dea054c0071d2101b60029051015201b400f811280db02a405e86290d6e126c02c80d30272384c0898015113a11e4036815e8227125494040d3913a02a43138005017a034c24a8447004200540379535093601648ef861d099233ec8d1815f00da3c4c82980030e91034e1078207092a) (q (ReplayFast.packedGroup 6 0x6fc10d438d808658021b2c043009600743bb41bf8506505c1e7821707ba07940f0821b008615041498b7b00d506f60de9417012506f6a0b801500860a4c144860f04d2011c00c801716f608fca77806b03fa0af4169849d037a47fc0df8239043506f6a0b823927ae06f21aac283093208fc1c181b1064251821a8c7b116962a741ab41dd83ba3c6401a8f74836b0ecc0da4133826620ea1a3c57b0c661c040914325836208fa18cc1652b69084e4a790df218907b63d58d0882cb084c192833b03da37cc0b2837f1b42309c51d8c51029a0f1c1e48d9705d63ed4aa880d9187505961c2808d0632059410987c7064a0cec0f6835d1b42309c64586e9043e05346288b312862365c1a28d8f092e400caf988a6842707b46f98da282cb084c6f9816484270cec0f6849b068e084a1a7c49b1b3d0d1e1e38c4886770f5419d421383da08dc24d83470792101c1758bc50f4e03647da821318760eb21a3c1ed09360d1c1bf8bb0868f0c640f6849b011a0384180920f01e6328c56c89dd0b960f9a192cba903db37cc24d835d064a07b41c480e105d60f545a28c2d18564624374837f193232920f6c1ed07920f54605433b81ba0baa192cdf3064a0cbc1e481ec865f2e1c69987bf1a610c966f9832506fe577c54043258712070418c8df3093602341c2830101c2125c07980f705d62b641fe8ab1057a2cc46d88754863f068c8c3431989365ad44df92e30eae4ec2182d6b525c5065e8e4819683e70c1464581f319210c1603c83f685f732240484193808a385c8f38192801f019400742f9893a118424942e9ac62336216fc6370879014e2f78052854f0a4c00182758bda3762137c5f51521091e5ca893c80a7183414b405180a2014c21d41db83b64ad2101cb191b4a0bd46ab41c9812630547d9417daec221bc60c417781263eca0b2c49b1b4d02c6058912e82671c1439e86e10f8a10cca2540978006019c99c408f8c1e01fe2f7829680d7025c0358207069e183c10b808f062617140be406b82ee025c142816504d601ac330860f208a2afc0998f17031a3dc482d9083039241ec03f9075293a372c9818513134a41e434b84cf00b6526c02587ed20e62244670407fa106416c55f805700fe1fdc3ff88b5112a338483985ef1c26524483c84c91b2507268418abf026655b4adb907320fa13ac509418d9e2e04447b841658cc205dc55f813302c905de2f68097000635920b2cabf240e464204bc661012e183c0358267069e3b3c55f40978c1e02340b2806b04ce0d3c0bb83352672198410b816b031a411478b9191240e3dc4123919f244e0a54159804b21020444841905b0d860c6472084c920e63bdc4458895111e217440488ff018a14f44a28305012e41f40e489410c6e080a123c60f0d1a49ac53541658c1e01ac13381770cc2085c103808d04de1d140498165048e420c8228f170066012c0e08f7120e6044483e962903f109be307806b04ce0d3c99c8661157e1a4c3468cc0848f024c0ddd4170df5063603593390cc2183c28185ed00ce18b2061c1e103ca086a04ec5cb0b860a5a036d15704e9004600185ef257e0a5c35d80bf1d1e4b9c235847308ea030c2ae82c3057a0e7c2fc869b099210ac27f84f300da495c3ae94170376004411e8247140a09bc0c6940d1086210440388ff0cba3e0c85c8fc5039a0274413426f866a0d941c282a6848f460c8688f2109ca433a0ddccf3002208f4137818d9e360cbc792406d836e06ec03640c388e611d416185ef0d661aec05f82bd25ce030c6d88017004e53e426d8c1a818717bc35986bb017e000c95f92f90f620b7c17040bf8c4a0a5a058cd6f0c61025679f818d1e8100ee7b68e17092e47dc2168473017e414c264808d05022d2482a90170c02025401d8faf0a0a13ec2358952812b041c04a80c31002225c15e8065016202d48268497136e18e4222852f2a16413a05fc0bf21ae523c282924709923f1486090cf025611d42358f83055242e205fce1700ca0ba405f808d028e20742e68065092e111429582472edd0ba670b8fc5020e0194022846b023a048408d90b91f06433c24b844523ee144c709842d218213243608561094a22f440480c5038215f205fce9f2192434c393808d050240ac70b810704d623c447c880708d6047485c8f830076027405f814d17590b7e10b8978856b22cc52341d38bd60a4a0bec0030c55049624d8517256e2942034d2010e9a287a020c0410585019e35d8003011a000c09286b70d1a1a6c03392392da633b424291e9288e3a8c27040678006049424d80690412085c08180671c9a0d4c13991a121d901a600181690c1e01a4092849502fa297c83d8ffd1e92099c0e9844e82fb126c158804701d2594c11c857c80d30494001817d056a01a44cc860f05be08245608e4d23d2000c1f1907b0a225b7216fc125056a1a349a4800316a62f741b08abe856b000c4ad817d0bda000c6c4417d824a1adc001868d093601642f78475090a05f4970968d0c5e0af417083550c16189414f8211041211ac72691a1157e10c45aa84f919950496001868d0c0a0ad44b180190042475c09286eb06210b5628591b6856b000c4ad80030d1a126c02c92e1056a0b844cc82170bde36e215ac0030d6e1a3495f8485069e0d442f6856b056a0a7c5a582ba856b2a745ee870b2446) (ReplayFast.packedGroup 6 0x594abd4049849202aa00dc0950036062c83d401b8312025200ac967223e448c266911080275c546ab4001803a010c02580470066006c00c8017002a01240ae81e905860af4000853b002617dc10d838d0d5a2ff48248f1320a6416491d8425111622444478f6d20ae38e482a8129209e1f8c48388d511fe1d94ad08a1d0d3a1a8436086f123a618d431b8721209a10cc21a88db115e58bc98994212a72157c975904a8027012c00e804703d20124000815d247600cc00c8015002609ac14180032d6a49bc05d838307320cd4b1184c9293a41242508424817707a402380190092004c00196b524de0a0c0ae809d00960074000923b0066005c55489dd01261ab45fe91330db211a42af81bc8027012402381e90586000400a838508a2024c0f186d88003012402381e9003a0064000801304d618c41c2968d24de2ef482840138002012402381e9003a006405d800300265ad4049926f155205641c19685026902ee00e8ae720a1004e0008049008e07a40ae80190506000cb5a926f0992187400e804b247600cc8289049081a10944458891111e415c71c901720b2410c48388ff047a1b0c8298a6d1b7e25043e6867d0e460b7a000c049008e07a416182bd003a012c0ae923b008600cc00d8019002e00542fb821b20b241441c68f6d20aa1c9c5d68a5914aa30ac647821f09322c6405d90491e26415c203842327a201d40c381090ebe1d8c44a8e390bf617f4009819f00010e361358b31070e0e144d783c907fa0d2c42a856b27160b4c1c64407a092052c82a43658b0a3ac210dc049008e07a40218aa92286056602382c3009605620f4c36500910576024804b158a370c00e8047002e414410d86fb0362454c27e815d0f6e07a44ee94470d2e59aa0f4c15d0f66011c161821b0df613f400b8c0723de3fda0aec049008e0b0c15e804b003a370c828821b080e1bec27e8019207e00cc0ae81e8880f1bec27e83fd061907a60d8823f0df6132432f86f90ad60e7c92a855f03d1057600e80491b86086c0d8823f0df6057402382c320a2101c1e494470e3a29c2203c04307ef0ebc1c3421b808e0b0c15e80490086005ca0b81f507a21de43bf8093070e1bcc37a8105126e1bb41d7843080930fdc02183e70512011c0248019002e4744187926f04a6086a1fbc04307ce0a4c144860f003a08fc0b843e7803a297c82240498086012c1fb83e707ee010c2f580491bb10fde021801d208a15a4149867920a60f8c7fd90de83d324c40ded0490846222c82189fd209d05c68228c1720b1059e68a8478812f085c552401d82e2009404b801d037a05c4b3e401d803a010c0558171070e025a00ec171012e010c0258047003a07a40b383f712d6101c89984090c621d5c24c849c8813025c0219142880f05c404b83f72cfa06f21fbc17100490e56937821b8ba6459a0b8c097037a012c0238017002a0dfc2638171003a07a462281670c6207d41fe83c9043636c450082652eaa1ef46078c250dd2588c5fa421b812e011c025817103d20fec1fe801d037a131c00c8017093a1774081913306960fdc10d438d84be37e43c24171812e06f41bf80430096011c00c80172732024c1c682c3057a07d41e483950d664b844ee84070fc22a640b895c31561101e1e483951eee0fec3ee834d05a615ac38983f78ae21e121cac7dd0d7a2624baa438d86ca025a05ed4471821025e02180971dca02f4b208ffb072a0e343298af8871b02f402383950086025c77282c3079259047fd8ab0812f0e540de80430096011c00c80150c625a341f3899924de273404b40bd817a0e540de83e307ee436402382c3037a010c0258015071a101c0498559079e1a3a1c6c999012e0e32203c17103790fde1ca83e3017a010c02580470c623b943da8047017a06f40258d2707db120423c40bd8cee010c025839507ce3b941f181bd003600541f680bd0a8200948bd8417042902f61f1945b042a337c66e80bd0a810fb632989990d721ac4337866508c61cec63b8b57192219fc64743e78bd636221cac0430526000c144860f225e0e521cecda716360bb466d439580860a4c0de828904a6011c00b809d13ba00921b2c04b158906f61b2839d072a06f40258383158a2b521cec1bd0096011c0f48383073a0f5c1e48a708763162c9824395837a0d94001839505060cf404e804b037a0d94001801d008e005c6874395898e0e0a0dec36504d6010c0258047002a0a24149860f04d206f49078b7b072a407c3da439583a60a5a0dec36500860a4c00182890c1e012c023816729de08fcb5a91a3037a127423c845d072906f61b280430526000c02381f503790e564a189ce86cb00541b283851ff6010c1ca83612c822b9c83243959dbe3b921b2c38106ca126c021804b008e00544cc91d71dca2b44805818c86cb150400a802501ee0d940d6882305b50d961c091a10086012c023801506ca475c8d3838d9dca1ed21b2c0f70086012c023801504e639843da41bf892e55e20b3c0430096011c1ce816706ca06fa0b3c04700960e741ca816707190e762048ffa872b0cec1ca41678096011c1ce801d02ce0e8e5a1849c873b010c14482531ff600921cac04306c90e36021854106cb152401241bf8a82010c0258047071a06fc16181e907d906fe0218715071a011c025836502ce0af40f281e105a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c243838d0d132e3642174c22f0dbe3facb1888df0e5e248c38487070e6a0d74174825727da341a174ccd1132e32ba154cd7d1b4a2c646d0825705d10a16107800304ea0a120c4c20f000609d40c4828588f612720c4c20f041a062405c831b0585062614286cd041e000c6d5827500b217b4b3a809d093a124c10b8188850b08fc10780031b56157428184c90c1e56a4106846f1f363e547af8f871f2e32b4213420f8bda08fc31892bf041e06c213ac2850936017413a428589362b6415c93b284ab1a0c3e686aa82cf04ac154406b8c1e0a5c034c06908060f5c141838680d3100c2f785eb0eba10b4034828500d60ac478b9073210200e471191c480d701ac03485eb04aa0a14135842d0bde059c3da406b880610b41eb8c4280d301ac31885ef0bd601a415e406b8c621f6424d842d00d6100c1eb83ff0bde17ac15886b319da4804957835106ae283482292230a1e286a216c40307ae262a201c5eb0f190ffe2f583d10f190fd61f18214841f004400183f50912171c107899887eb00440018cff011a2a3c4cc434181261e047d9421f83460db411183c102da0bfc1a083f50f221e4c43a821e86fb28a4b014369a7c629c212bc25722650ade65e84bf19a9037e06f8085010e222408d82b70fe6180c4de434982ca0e0a032c06510610cae3748c8e8617561429c4301878e25d2136c3d11265084e0799728815b02b405a849283a72b6407ec67901fa09b41098671092e49ac18081d308010c061368213092e19c493581d308061eac104820704da084c24b80590cd219dc338926b0aa60acc61282e11b7232346478ae706022abc5a8836920f50ace66e91a727c21dbc8ef41d383a626e4180426d81fa09b4338808d0c620acc2b483018c622b9c0d49124856719c424b85d10b9a17040e984010806081c10487a911560854159861906b20d82159cc030aa5074e046863103a60acc4dc92fd15ce0d245ae426d842619c47fd849d063202341e48db5191e2b9c1a4826c842703f43388ffb093a07149358477035a286411b808d060251e4ac287a901ae5b9c432821283a715a464740fd9ff619dc33c867103a60c2c195954d0516018c239846d01fa071424e87a707fe021c08d89f90fde0df207ec1d308e60c2c7fd86770cf2125c0a196d724b6227407e907b218a2e8c1ba8a0686fb5b5c44e81ef21890cae18586712d6a074c02e820d079228a40a1831502b10c2e33b86690ce2074c0148401040e0c2c10682852d6a36e44f2430b88e656d40e986770cf2285403193ff24b60caa0e9c1d30ce20742166c05d2d550836001820c858311bc24941b5a4660b041664095885a156c1ba8da302ca297418c809507661e9c7fd8c2d121205346ce8fb3089e57ec000830a830b368c2a58185163610b40c28b1b0936368c2a58d5906f641ec1c389392b3e009453c81b4830b368c2a581851ab20dec1be900119210df66d1854b030a35641bd8a4f1b4e35641bd854b1272567c01282e587662c7462b8cd326fe1b520c2cda30a960b946d3818506910b966d1854b05ca2a041bf834885cb368c2a587cf19220df403c907b08720b9466d8da30ce2262424a91db135a0e147698d948873368c2a58797192106166d1818519220dfc540442d82ca0d261ba907a832f000c1c28349085a065a1a4c003070a19c404e96db05760d241078425055e1aec3598b8914ad10b600185eb0d6a39745e78386832f065c10780032d1a4b8c21683490db510b616186b30576109404e94d50d762e240cb820f00065a349718a570db5065e1618475041e000cb4692e3084a000424a80e9070a30ec049968309ba065a212c6bb0d6e1094346800305760a7c2168cc72336510c36d86b705760a7c35d868d085a331c8cd800328864e6c2128f77000212548ed84391f4a3ff41c244398ab646ccb5c8538884b29fc107c0030d6602743ec866f05860aec67f85ed041e466c3a7842529a910d616182bb013a02fc8cd874f22665352216c003070d10966638386883b1de405f41439452127a022ce1712f1003e23585ef028652b40078044882f047433142df85be323a060c49b018205345e8440f97b62cf2204c0c3089d078e204855b0e3253bc38c87b70f52078caa680c688131024294855a8813101c95793a509fe140c204849b0eae1bd437987b70eba156c289840f12e20094430931f0546391a207c08d023a553472386350c2a009488090f31ebe4712204c7a90129101e3d4809513150e6624d95c0833f23ac569802d0962067a1c6c22b0b5648c44904379a7e250aa0aed2232005056655f815d02b10cd6510826486530de431089ff07f21e74aa3431f858a279c5c88430863b03a4363431b847e06c43058609086109f682b827d1e49079e15d81e705790c1e20785e11c6d0b7e8a7858320f50b66018825515850ae63ab8304847700e478941bd8f7606f210fc3bb063d02261e38088830b18840c2421b89e62bc20f4c027060d022e1148b04808b0114045402d805a2432096c12d0ad1078e3338672837b0b64549419f93e208ea0c3c0470b49010e046818727fe018c14593df27fe186c4b2806503aa010c2d680590bd60ae43228188830f061c562418998c2156a0c3c5010be5057618e83291f6105667e3906f06362afa09ac66f1a2104a60748aa88177113c0008efc812b) (q (ReplayFast.packedGroup 6 0x126c1358121192e2efa090c0df08e600bc090912d04fe3cea090c27b04f23d6a06fc473005e126c090826b0c62037a090c473093604f40b28733024218c40d4914a824304f40b2802f054e048209ec16b005e0484153813d113a13e4186416b88ea00bc24d8ae702d606a45568bf928f2505c69a8e75004905ae24d863108e60e1c8a5413dab5211cc8644121805e11cc24c9080823b15244b5411b819a03cc0f8813c81fb08cca7680dd042207aa06fc27d21a502de36c855c812b00a454382ea810f0a4c6474085800225fa02ec05d05720c22038c37b030a368c29d84be80cb262c10a40358bbe00d4512403b87862d82017c11d00ba0234032802f00e2021429d803b08e65534236889d0a0e144406f9272810b00bc1aa4071812a3bbc039808500e2354c5d48c7d184d01c604a80850a4201c44c582151dde023402e954d092e01cc2d788e7110e021c9b2960f02d626dc67881911d262752043cb932d5a2d12042c071012a262c10a8eef011a0174aa68497010a021c08e8121282e307489a8f53136e315c749814702d628ec1c592c4812b01c43998ffb024210041e48095014746046d04095824201c420083c90e66125c04a8ba914763a4c1ba8214812b0484038840107923fec3998095175e2e1caef8b44812b0484038840107923fec3998497005e047403980952872028c8c495df19f9028e749855b01fa0af2038c02f023a00ee56c82bc806337cc012402f848a00ec04681210236173c38082a1005e0094018846b011a0914090811b0076173c380811d2e0201940b28ffb24e6488c0ac403b805e00c423581ad048a01940468085010e046c090805d093642dc01d807101461ccc7fd87ef0842142c6c3889d03de5a6a051c03b00ca01c4018811b0242028ca0b87ef0842142c5c682aa814701c4018808d048a021408d8121016e01b4150834701460aaa05bc025005d028e24d87df1a0101c6038802f02ca023424d8a79004901c66a4816500ca00bc0d6811b00e21ee4170802480e30594186808d007600c42358087048a021485b81ad00ba126c174403b811a021c24b811b024202dc01d816516060e0a01dc031035a11ac08e855d0db20aac04680870242046c24b80b700ca156ca968b7b08022f8c0ac402f8062125c032808d010e046c090803b00e202dc05191b70b8a00bc3a28c471835028e08e80310242046c0468087092e01c405b8065035a11ac36c8faf058629941cb8d390ab501c601d80a302ca0c34828403b823a023401880a30242091408d85cf0e0221b403890510076059410540a380620914032808d0236048405185cf0e0221b40389051113a13ec41f407189e601c2051c05d142a00c424b81ad00ca02340428087023a028c0d891b70aaa17044ec8269058a05447038440836311ac36c883e8147017450a80a3048a01940468085010e4144a23889d179a25bca238a990a62172c1568268806301940468085010e047408d812100ba00c205bc9a1101902ce7c08f830d463db2018c497035a091423c80312af21d442b685a30bee1852032c08d010a021c08e811b0242019419280b70df606c48a9835104860eb41ff849708f202d40598a9712d626a21ffc3ad06a235241218065016e0c940468085010e047408d81212af61e9c018c49708f202d4abc80310b9e104a1d6c0b706ab047415e435180ca0c9408e805d0936285462280650df602dc192808d010a021c08e8121048a0d447a98f6f13650d4608d81210fde091402e8a1502ca0e0c0329153016e02340428087023a0bac09e896b01a600c428f85cf127502de03285f108da023402e8ad92a9a06b41928085010e047408d81210df606c48a9940f0d9e125c06f84470fde5b5c2ad80b718c1019608e835506a20eb46a483211be60e0cb1183ff0efe1de403282bd0de61bd452883d1299e046c09094170fde1d7402e8c9f0ab62a649238b8109810ffe08e82ea875b0d541a886f50de6046c09094170fde023408e805d0936125c4a582eb057a0a2c64f8bc30556101c218435586a21bcc046805d15b2114a1a8c11d06a21e0c1754351892e0474b9093c9011a021c9b980850236048423c80b3193e0af42cb95790062173c0b14325811a021c2fa8497023a0c946a4816508d6126c74886f907061f7c2ec86cb1ada5e2c78182a10c950c964be808d0bea491ca49805d2a9a0c948a98530864b0234043811d010a04849e6805d2a9a3d4c923846b216e524c239849b288e0ba65c0870f21890b366148abd05ea304a0a7c153029d0b0614f8758852f20fca318170841b040402c82cd2c41010608083052c821d5c318820d0bda0a5c307809d2c56062483d8dd92db601048728b7a8573040414442a9982630ac1548bfa83ef1f4c34186ab03ee27ba0dac0ed106612ec0da887c85531c2413ac73112525472080c275055217b414b81b1233644cc14b86090c1a027456c82c32db610d415d80e705821e9c3ed82af042204041c18d1d07590aa647482750052065c318849d02ca0d541c182858e22561213ac2b90bda000c1c383fd083a0c92107c0010af9062630e853b04ea083c0018dab047e17b4b3a860b0c1e15742818189050a0aa41748d9f1af22c54176825719a90ba636f82e9161a44cc012863f157a089439787090e0e2bbc4cb8b1085d31b7c11782e90e5e) (ReplayFast.packedGroup 6 0x10405283e3282e03cc03d8431018e030407e8176818f010405283e3282e031c06fc0a501be072444e84be818f010405283e3282e148407986df0936031c24b80e102420fd40e5907b17f213d44ec82a88243010405283e3282e038409040c781ae113c15d885705d501ee020941701e601ec07e86f5018d03f605283e3093603042028fb30a0613f4afd801d20f6469417340c789360104b3c80f300f61bcc0638041014a0f8c06b801b005e126c1fa83170a2611e42468970818f031c601407b8936125c570404181fa00bcb5580f3093605ac6d5804110ca511c017807a81fb1ea401787b1109a03cc11f829281e700bc07980a507c60d74b55813d050a048ca0b80d700361e3407e92af0a1e0f44b61413d81e602945bd412381e602945bd80d7027a272c01480f3282e024c1ae80a5003600bc1f18b8d050a0d5c0a88123244505462ae881e827b03cca0b809306ba029406b801b005e0f441f18b7b171a5aac14292af2d860942079c49701e5048e0bd81e9012903ce07980a5005e126c091813d0766243c318907f1736567c4dc8ae6827b035c3c641238246035c00d80e108f1048e0178499024655e43a680e1042a51e42bb84af0c0d048e06b87b9263e035c3c683d1076600bc24c941701e6029410a8e93097a048c0e4889d2b3d048e0178499282e029407e8119804a3f2a079d41702c2037c07980fd2b3a3eca07ec02f01c2561406b92af003611e424b844f0002057c6f189bb2d6e4a0414840f3893618c43d6907e81bf024c2338fb281b7285c1e186d6819f006c01783e701bd029618c802f014a033c1e481651ff61ccc1498ab0819f02940b289b8814b126c31880d7003600bc135813d0512029444e855d092e4c0c07084de814b00bc09e80fd05125aac0b785ed0b8a1704ada957b0f5608dc05281190c22036c06785cf05b226a43ba8158814b00bc09e80fd0512125c98196ab014a05bc2f685c32af61ea411b80d700365614a3c812308f2219434a80f308d20d5caf9851102a230ea0b7c02f027a03f42f682892af61ea400d84972606141c287855b0c220c2a09ec101093103f6017849b02ca074206bcad9005e035c2f5813c81af067c52f819f035a2b6407e824302de035c50c81b10cf2331207ec0fd09922b6400d802f020e129a0b7c19f15b2126c12180d7036232345ab8c8b2b9e1f4c7d9816f0002113c61d8c8723d2098206bc0d701f906c656c89b8833f2b640b5c02f0525054600e905081fb15740e98ad90aba227407bc98b20f5037e06c804c818b25a42c68bd080bb367c2a3875a806b23d4062401b88ea006c239846b016e006c23a8473092e00bc01a80df241e1524ac2896b2b5203dc3dc82e12606017206fc01b2b5211d423982c3076600bc07e80df003614ec24d815106ba18c41c0812d1559054641f80c107c63eca06fc01b08ea11cc24b802f02ca1ccc18c833b0792156c81d811b1d2614540ac405da55e25e201ac035003600bcad48c36806b023c02e40338abe2c2c19b858117c9006e00d8033020226fa019c0330692006a019c16b006a1bec0b58151006600d406f847508d6125c083875d0642400cb6e8ab92166474c48188072a7a3df20b5c01b02c300bc24c8165070d054601a801b02ca00bc9b9890e806b006c01780350486269c24d9621041a126207acbaf168a2e4c28c8ba881af00bc0524035803605941c3802f08e611d400d80f501ae126436f93cd02020294bc4802f08d611d406f803500360594a3c8a270692477c1ae8161029a05420b0c16117762e645e387072a550586acf8b97024e2e7201ad00f1ece40147ed80351e1d05466138c23053230aa07ac01b01ae059418640d782ca00bc27c890e803711d424b802f0936035c83d801b046e071409187a9288e22744c680f301ea00b44fb401b81ae41ec24b801b1a4e2a6200dc01b08ea11cc15e401b81ae41ec3cf816b052a035c24b82310fae006c0a88ba116d20094544415181ae11d4239802f058a03dca76816102a20b0c1d983b11689058601784752b0a091406b8497085610a415182a1042a23ac0cf93030a6d006e0b5824501ae41ec017854702c20b140a8842b08520a8c14f82a100362b4c10a401b89f613e4a5c90831f660c8c00d416181ae41ec0b5854b0fae08c414a802507f221f444192331216336424b802f09364e5c6bd8d07159e1aac165861d0492092c0b0416b852a035c24b81b1004a05aa0d8c34f1aa600bc23a80f702460874a3c94ed052a035c2358c27053e46b4696930d076e235c6cb416b89362ea46a98cd51b3e35e4a0c88788243072c33d40d781ae00bc149802f01ae126c2f781d081af0d8424b847508e600bc24d898b046e071490794792b0a048c3d480f306b2023c149929b01ad037e06f898b024205ac06f835d08ea125c017849b046e0714907958502461ea407a81b10a6e349c1ae8bb905220d820d8c475005e51e4235849701be0d7424d81c50f4e15e43998121036211cca23894322ed04860b5812101be0d7423a8497005e126c2ad855d09e62764ac28b7b038a1ea44bc930305220d8a0d8c47508d611cc01781b1016e451a0d8c1b102d6048406f835d08e600bc0f582df105602920f5c475005e4f348a341b188e6157444e90c882d7037c017835d0bde04f624d8dd88243037c1ae8473005e))) (q (ReplayFast.packedGroup 6 0x3a45c1403181ea028c8d680312c964752032c02f004a1a340018059184251dc69e8b7b004a0e0c5408215012a08640328a3a812b4d2414f8211042e12449a3406587062dec10a8a8118ae019404a93052b3e592c2bf853b113a0f846cd40959a0604346ab406d800634f421f402f805e1f7400180592dc62b5456c8e4d040e01b456c86650cd63ef454d8db880db00bc0018ad515b2594c1e48ad900d900be017849c80f7569446e891911be248c1ba854b077a1ba451786a3194900d60a683bb021500be01a802f27c62d0c04a807b17510256a0b8a3a80f72c546858d2d1b421e6c6134035805e4bf414a913304924f8c5a1803516fa2e1c17f806d175a51f403d8869168a21cc1dd838e806b00bc5a193e32266092401a92fd0546095c34b805900da2b64141807b06d226c41eb87db03ea0814103877301ce016c04a809315d21e3204ac6db028a2ba444e8b8080f72b64094406dac823fec53840359a1a582c6d2402facb200bc1ce964106fe00d4036807b1b4901b679c82ed19b22654657402f806a5964036837f005e0f54673807b012a32bc1768aee812b152c37487c9045643e4497407b932a3432017c75d005e5962036d6590eba3fec017c02f0f7e5bd45184065970e34c40648cfc80832bbc58c8af7021a2c6a01acd9f13d62c52017cabd18520bb45f5402997262eac17a8aa680372b64058400d801a010430587b70f5200a405280d7005e20b448780650036156c38e828916f60384a3c82eb0d2a08cc4b580d304d2113c08c401b805e029400687b700521ea4020882d121e006c10a800d0f52010406b802f014a1edc014882d121e019400d861d09362dec87d94c900da263c0708094803700bc052800d0f6e00a43d48041105a243c01a801b0e3a2dec283860680cb255c020c00d014a00bc1d78029014a0194017800d00820fdc4dc8c7f0936323437d84c90dbe148401a87030036041c1f18c8f0d4a01ec29d8af30c2e129a03dd1bb2a56249c5eb89c918f5019606b802f01ba152417582bd079e533c03d4041814a148406b801b0bee00343db87b10f521c0c014802f09360e1c1f1869900823234647934b013e03841f291d1134605c45798b0902e625a201ac0e10052029406b802f023a00d2020c0a5005247641ee802f121e0f8c8384035801a029401780350082243c03283e3018214941318025146d030603280a5006a00bc48783f480cb035c01a802f014a243c020972128f2003436987b10f52006c148884d0bee176c060871d00c9030601492110cae5aec1198a708083035c052800d0c3a126c0208b7b21f6263ca64871d012b0bac15e83b3052a0bdc251802503ed010601a802f014a243c4ab826b001a035c00d802f0f6a14b410a4035801a1b4c01492e3005e029400683f7006a0a4c1f14035805e029401486fb09fa006c0838fb3004a43cc7c98f2d21fe43f40e6803480630f748ec8fb4801b038406b801b08f200c406b80e1005e0034a76854904250036020809501c200a405280d70036126c2fb82eb057a00341ee8c81037d0256020803101c200a405280d7005e126c2f682eb057a25ac08d83dd1b6206fc060828d0fbe025490940c181c2035c15e81bf014a00a417583dd28da0e1c06b8029014a25ac06783e3292e3ecc0609044808300a406385cd0df201040df80b5018e1734018802f0052029424d80c50c2a126415796df1901031602081bf016a031c01780a5121e173401780e10052029424d80cd0fca46840688a511b6a32348228b09018a273a068c0d7014a00a44b58261089e0562066c031005e0384ac280a509363ef41ac80bb04be0abc1cb8fd317a203040e589111f6901060708040818f00c406b80e12e4200bca3c8029014a176c06386cf05c606fc57182be818f00c406b80e12e42176c01794790052029400d80c7244a06fc15f83dd0ea64e4405d850e818f00bc0708029014a035c04982eb01a6243c0ac409589062e1203dc0d7003611e2020c0d7057900c606b80e1003632a415e4029814a035c00d80f300820e0c1c3807b0062033406880c708620d2c12c82c3012a061c4128029028214249e440d1814a010401780f302020fda066c041014a0e0c7e480f30062035c21893b2806300c42ae804101e602941c38383018e096c121801b09362ba432480e1188900c606680a500820e0c0638243006203cc19080d10dea41446018ffc81a30294020838707061edc063825b00f600c4079849b27922ecc01f9050819b02940208383006203cc37986cf08b22cda063c041014a0e1c0798101005e0a3203dc041014a0e1c1c180f3064200bc03d403181e6010419080a5005e0e0c1c3803100f727c41e98253050a4212014c0cd01b203cc19080d7005e10c4014828506b6209412c81b929ad01060799417008202941f180d1018e1bd403d87b70f621ea406b801b01c211e41fa871d0e3227d4563802481a301ec02080a507c6505c29080f30dbe035c24d80df0dea4e941fa875703c641ec4c6879f07322b9c06880fd0f5a43fa07ec93f0fae0ca419c407b80f627c402080a507c6505c07980fd01be0c7c5c890f12696064207ec07b13e2010405283e3282e03cc06b802f0936031c37a831f172204949a580fd0322377207ecc8d1a6a44e2063c0a50936024c1a081c9248a3ecc178840e80f7) (q (ReplayFast.packedGroup 6 0x1c4c10792bf011e0d348fa804d1ba24952014c01d0062004404893992ca63934b20820925fe0ac452f818d1461009629d84912e9d004600e8031070e00740188029002230945688c77045a009491c8295053e010474e8b5b18de00bc0b4821702aa24b443e88712c9a0bf41a9803518c90046012801d00ce00c401480108083009400e80290d1a00c409a8067002300445804029803a00943468031008200bc09a802900cd010600e803107c6024401280410c3a019c0c4853b00ca01a463b8d57172601e43748f4a80d30bbc647827716ad019657f8b1904ee2a9a020c75d00ca007401883e3004a01a403d8aff16322a9c28c854b157a0b44020407b80d20074018806507c6216c048824900f64c0c042907b15ce0bbc3cf408587c63bbc012853b0b5e237c4358085198a2ab41688b5a810b0bbc5c98a2d00f258fc5458f4680f7125400e4069835e0072032c01d00622c5464582ef1aa5010657f8b152d162bda017c01d006232446ac82ef163500a63468135257e0624034401d8082007401780651a06080c2a080290192354a020cad9008200bc10187cd003a01946818aff0a8200940518d59185e0434692829f19a60af41668b1d01720e846a882c1242251b2032c02f0a820e8c012402f808200bc0328ad1191e322c3e682ed18b24f546378085282e324403d8b56810b322c6378bd903460eec5588d732b9e1d345f88a2a80cb00bc032838500ca0104179808a80cb01041798c531ff62af4b208b1b162a4f54aef8af6808300746aa802f191a314c9ea8d2f008202146d380651ff60252032cda500ca0f546148bab0f7e367a042d64107ae019656c82ba808300746aa802f191a314c9ea8d2f0c6230946d282a110aa01040328da7282e30a44f98d9f175656fc1c2838d069a12ac6584065803a35540178c8d18a64f5469783bd003a35540178c8d18a64f5469782951b4a021443b88e300c9025661495df1b3d02169bb9341185203e46cc40659b3e56945d54041ac823fec6cf8da72bbe30a201ac2ff06be0ed41c89484803b0fbc2a080e3003a00d41298041053e019416d82dd076608449bc404181c60fbc2a0803504a6007417a82030082369c04296231b2227b42a18028810b0fbc101836f003a08b417a80411b4e027c1da973710fa21c40718541006a094c3b68b4305fa488c04292192c9a30a46cc8295189a348416e404187de007404f80e30a8200d412982f504060dbcb8d9417059a00a40d1814d04025bec6c881112c4631f4911853b23bd00d600e82f5045a0fbc101836f0a8209ac07182c51a1a00d404f83b505fe0434b9b8da7110221f4a0b80a310d621c4166947d2dca0e3c04a824f052a12448984035803a0bd4071806500820f0c6d3401d87de080c1b7971b01c6028401a804116360f0c00e8cc305820b3458985872d5900761f7820301c6028401a804116361ba41e1829f2e36484400e8ad919a6474415d82cd01720e6c11181a5180e2c4a00ec3ef0406028490880e30a820dbc01a804116362bbc384801d1f66029489e83cf059a088c0ab847d096a14ec28540a5860a0df4bac40419cea0f443a7820504220ea49bf8fd10f1100d61f7820301420dbc0209417006902861f7854101c6094c04581a1128e0a2414f8b1100e62bdc1da80f10051007600e814707de15040718b7b014202c417a873b0f662bbc02d813701820fbc101870905ea5c6c07183df2d5a220443e8863086602943408af727c62c32058d71b07de080c00e814701c62dec05082f515de02c417e8137255628e414f82d105b60b3412496ad28fe0cfa058caef07de2dec07180b101832af4a0b8cc3008102c6b8d83ef0406038c11196ad1102218c0528af7058209b45898ce3163502961e0899081430fbc5bd8203028e038c58b8d0d045a029405080652e6e027c44082ff10c60cb2052cb17003a038c04a8137255630a451c92a081430ecc1da83a91a5d025617e82f52bb23434b8d83ef0406038c02c921107825ab40328881013e0c44187886b03465b942e685d30b8a008409d80951b22111c630408585fa0edc0d1946710e221f41f79427005101961f7808500ca0b32042c0e3079e4a8466180fb01fe02149f94065ae360fbc10180e3053e12442a082f5045a0dbcb56888110fe21ac48c8065034234340508da714b61d3c1e887ab04da04fc3c440a18e120dbc374847d095a14ec6cc82c105fa2a340ba8d9080cb5c6c1f7820306de5ab4440886303820bd40718ad903fa369c4b586e901720e846cc82c105fa0194198408b95b20d7458b80a5004a150457f82530faa022c101802915ee07f46698b1b2e220b344e186e901420534b3840a5805e2b443188c2518a6097c9ea8af7014a0ef41dd8b1b282e2af2052c02f15a2314c9ea8af7162e18c458c8aa7005e2b440468b150a96029455e8a31029a0f5c3ed8fb50916370c55040a5a82e01ec58d408b87de0ed410180290116221447195a51629028611482fd2c462c442a1870701420c8ca9540a3a82e00bc56c8031004a07f41ae8035806a0b3204ad13325fa092414a9459067d00d60148095013e00d40b68fe51a05027e69282f51a5d02565778aff043e2bda032c14d005100c6338802f004a1a3466b800300b23084a3b86bd00ca2cb4524825304ba3d141ae82e505ba021414a829f0062) (ReplayFast.packedGroup 6 0x19c400883db1a7a002c11884bf008200bc22b804d16363ad4a2f8b1280833364b258b68805f21f49198885102619c40179298801700a41f78eef0936262c03483b3008a21f49198885102619c4008800b162a3354017c0b901da233415e8073052a0b240554017893600a41f7898b00d20ecc022887d2466004424a8017262e2c5466a8d791b42019c20c80730091005e034802f093600a41f7898b0766011444288e3000619c40088d3d002e11ac03883dd1286301c04d84b703363db402081cd1f5e00040af4071805e327a00bc671000651dc69e8069005e00a41f7847912b20414a629373002e0d92017c0b9093600a41f7898b00d20ecc02288851162204c001869b148619c4008947701ce035424a8eef001608c425f853b005e2b7c586845719d210bc39c402f802200bc08a40698022411c33882c300520fbc03480e9163901a6001867100c734f48a4404580220fcc1f8822d163100fe0088da900e22eba005c011001500c61138b928053018c0148d53006230bc0018671002234f401f86fb15fa1574893403f9316354c24d8aff045e30bc6ab81271a9e3564008803f2702236c919804507662c74a1182d1052a32f49cb8061892a352a022cd5726be169a01fc19b151500c60318029185e35646ab849b15fe262c00186711a4a315c3a18d53109208bc6a68d3d2bbe049c6098d4f1d6a2a2c199938080531194264939900061f7433888670d121a2ca3b8d3d131209ac34d8011012a022c034804505024c0c55b9763007e113c03082c70052156c0cd8943006101864bc9050808b4e6424d80030ce251dc00880ab14520eac04f81931d5a41440308044813f000c3388867015633e4135869b20aa0b1c82489e11336436a045c00301150256001809501170dfc0454095a73229c2031c0030ce20044a0b8d3d28ee34443448063113a024c0ed8a528117001414940858626056202ecda517560dd4045805d17562d3cbc0405d80ba30a4008835d1b3e02146aa921d110a238c0458d8717560c9c051405d80220d746cf80850116361c2c5805d1755021604a8085185102560b28b17012a367c1d9835d0116361ca0b8da710923692042cd9f012a0ecc1ae808b1b0e07040ab8da50a8a4b0c0428c40812b022c2ae8bab013e02546aa80a50142369a052cad90f1902860458d8700220f0c9f78d9e812b027c0458d871756054c04a8c2902ca0284a6e93ff282e369c3778165162e089c0458d871b4a2d3c3738f591a1a01e41bf8c8c8143022c6c3814f0145027e0458095037630a204ac08b1b0e00440e081571b3e2eac2ae80930a8e3f6a045c0a118520254052808b078e369c04bc8bf012e22b2045c09f011602846588011220d029604f808b014232c461480111a5e0eec883409f814230a404a8d9f07ae0f2404f8da68147505c6d340a1812a08d46cf808b1b3200441ea91351a5e505c6d3857f077a441a04ac0951b3e35540458d990022369c2bf83c32b824a9a04acd9f1aaa022c0089417185232c41e093168117022c083849d012a369c6cf83d9264e30a404fd5df1a5d025604a8d5507ae494461487db0e9a20443c48ad91b4a4a241028bab02c605341ba84af29c23eca04bcad9254502566cf80111b4a24e45d5408b801a2c5a042c1a32d7901f632a813280f70c341c18565288d01b6008910880c719c41e54029a22e443c4cd9124800b001424d809100060a2c031867128ee34f402c89891c9a2b543ee8867040e125421f8cf910ca41444ef91cf1bad001624d809100524b44002402989360244001866305f6000c135869b1316004401440698ce200f403640678fa2261c50780ed199900ae289802a80cb08ac1178aa6809b2c6458a8b1b161e0f0c11885450b125972020cc2b1846309c29f8a4a807b000c96a4039892a35f201ac67100065b02014cf9321e600f40144031a252444479b80392232266c888402f81da03bc6664029a1ea43fc4cd90f2804b004441f401f8022306a00ec515057a0a94a884011801a009400e8031002202449cc801f2ca659041e48029156209cc52f82151a52472a014c9b91561007e012801d00221f740188ad9005200bc35e8d3d0d0e00d46128613068a099400f82af13ba0f240f64035803a00c40178ad91a7a0d74008939915ce35cc832402f803a065c01480250022007401883c907f600bc10b92e117a500be014801d00620ac400883fb07ae0f24012810101224e64107802f070a5a3404e82b517a63c543308a0b079a0534a7b8a6e805f0074018801127323244ae7832b1f8d00a600e803100224e6456c82bb07f600a4107802507ae0f2415e80910fba1a6c1c280350082040423a86b3074e00ba020c3fb15b202443ee8d3d28ee11bc612812d19ba0cd437d8997106a02f201ac01d006200441eb83c927322ac2014c011003a00c456c82bb07f60f5c1e487dd273208440148d3d037a3094558402995b2040400e8031004a004415d83c9057a02443ee869b08ea1acc01492070e1600be1b392ef18d618ec03e8d5a80531254b164025803a00c400880910fba4e6402c93d50d1a00a456c8989084a0f5c1fd8385156200bc24892ff24720af40128211257e1eec0de80e708de49549138835036e026c862402f884a0e14158802f02060b4c8ed8a9922823d442ad8d39012d00be3468a7d02d2)))) (q (q (ReplayFast.packedGroup 6 0x9c481540dd8d46427c814829b1e45035614690551e26405c824955f048d02d605780c115b2141426481dd0022415c82484270163222c3f1904b1b86414408084fd1e264154ae8904e815f2b6407482c303ca07840f381050376056c28281010706114423c80b5016202ba050c26b18c63092043c76700d900ae8299055208a4164394802b010e035482780a120a1021e2b480868143133c82287290d8211cc82b8dbf122a1f9c3b285e11d2e11d4647953105163db482596b70142413206ace69107d00ae82a904520b21ca42f080d5209e20fc8228aab043600f42e2904b1e2600ac6c640d5a0a6416426a883f01be140401e80dc816f11ec01040a18d8218e42b0950b114a241c3f688d50de2129429f9420810b000c318403f868a03ea01cc03f07ae0f8c1c38038807f039c016c08d0086505c01f878d0dea00b400880851f5e414c5ec81cf208d021600183870d3100fe02194450f1a1bcc37a82bb2c82493c6b988bf070a08243a594d507d60b82016c043274a1e34b6d84fd0a060314008877a8043000c050400b9256271420f40058b724cf2001c0050016000c046838506c2005c001869b1372411406a81110231002e001800b023a5a34307823f000a0e141338f4915820084204808480170044005802d13320484ad4846b007e19c405b883e8243048400890508243002c0168d5e823b00fc460411b8022175c1398b5682333dc401fc003011a002c008847513320464307823f007d046623a8999000600440028361234e0efc10a411781a20e0a08ac08d002d044eab296090f3a1cda085c79d0ba903ce3ea80f2820f0db449f410580862aa207fcad924dd03de008901481eb13b440d40e395b207f200ec2bd01ea0072053c93501c5006e338801a8087029c2f88ad90086590437d86710df23fec00880a1231a37a2053c01100862b64053883f1faa05c41e492aa814f2b6402180a7139a2b647fd80bb107d010e053867115b203dc00886770cf203fc5bd89cd1d22010a07fcad92089010e0e88043107d03de00880a70ce218c429d8ad907d1029e00881d301ee2b6405340f78cee03fc3388ad900220284334867903a61f7c07b8487020a0acc653410595b20a2c0bc93e081ef074c56c80f681ff2b64afb81d301ef2a6407b40fd88d61e3c05040fb861e0c44010953e81eb1ebc16b877281e71a0c0da4065a0724712006c00d00c903c6006833c81df00340a14043801a010a071c00d05f10386006830281bf003409740dd801a063a06cc00d03a902be00680ae81af003483340d5801a28fa020c0410c81034e0068eac81a301046b640cf808214c2066c041216d03260068a28818f003495440c580824692060c00d27bd02f6020891c816301043e040ab801a33aa052c00d23cd028e0208cbe8143003424e409f801a08e204dc00d156502560068acc81230034572408b801a2ad2039c00d15b501c60068adc80d3003457f4067801a2c6a031c00d15a101860068aa680b7003456f4059801a2c52026c00d163101260068aea808b003455e4041801a0162019c03319420cdc64e403f852e3f5201ec00d0d5d00e60089044806b00349ff403180060172017c0111e5d00b60018e588017000c1c28005800a000c52f400580164e640028b93000a002c9cc8d530022003457f8031000631dc03c802f1aad00a66d48185175d005e0088f2c8017000c008800d0016322c58a8c271b4208840488ba900f2005c4078821266e363c38e959d133a3c2c29d889d000200b40af400b8006002c615800d157a08bc0088a0b005e2d12005c00b002200a401a8bad007223848d7849517424f0c05c803d175e577cb4786e9065e511c44e93f503362e9a01ec67103e900e65d687cf001a25ccb62853b288e22749f28ba6806b002c0148003001a02441128011006a323c03c814d1e1600040af81390072203c41086750a76065201cc011248600e201ac029044a000c00886712b4a152c46f88e1104246bc017807920ca044c0ff8115017207d2017d5a511c246bc1bc40298ce20034518964107ae065c031400b801a00140be8aff000631dc0088b9300f2002c9218060801700145c98d53235e2384ad28d56800b000c008800d07de002c002835d005220bc6458b151752309c03c8017235e220c1e083f0805300141ae800b000600440068c8b162a2ea403c84951af203bc4f494171b45005e0089243092a35e2002c00b001a2c540058003002200146458ba906ee4b4a005c011002e12fc29d893f0016000c338800d00b200a4a0b802f0d1a1ee458f9445000e0764b6e402f8a761f64354856b0e9a18f48ef849502b900a600880171d9612fa00bc3ef00060f8a005c00d0fae00fc1f7800300220f8c49f84bf0afe14eca23889d092a4f946bb8b1303e6283a001c02907de262c338849b0022002c01a868d00062c74022896b110a02e400b9317162a48ac61340179286026c073846f036e016a001c00b006a00a401f849b002e2c6400180ef0071005e338800b007a1e9c3e1802907de262c24d8011002e08b41fc888110d6000c07581ff01de05a45248249068612546834003805219c4005803d0f860fbc4c58011045a0fe444288130006045c0399602802f2c543ae86e90fe20134ab083c51621002e00b849b00520fbc4c580690766011444288e30006) (q (ReplayFast.packedGroup 6 0x2c06a8c8b00c600a45ec89d713b64564aef801718dd00660318011001e002c1ea8085003202d40364019801e0f54042800b01aa323c5738c8b005202d40408034801f002c7a18bcb01ee2aec264802f1915002e00c8069070e003c5ab801900d20db408a941701aa002c0c5814d149e026a005c01916ae01a41b6800b0a96323a00cd41700322d5c5ef814d2c820f5c02188bf0a3a31cc0198d16803303545ab9417003e0f5c98a80cb070a025c5ea8095003205340498c710106162c7ee401f87ae0e24a0b9315070a0064049806f1f6a0eec5ec4019a49e081c98a87db00861e34a22865f0082007ca30870b05860064016401f802200cc01f829c802f4f541e4840b0019003e0468ba900b2322c03c8377002d003666a800d003e33640078cbc803f336402d8b690fae152cad2837b149e239ca0b88872d5a00e2006c00d0051003e006800f16ee016c006800f0f9e08bc00f8c590a96569446f803b06fe288c65a403b8a9600340078ffb17ee05341ba800a801f1f3c02183d70576505c14a800f167e188c5b796c511b621c401d809716c900ee1dd9340801f007c62c94171926016c117803b029a003c657403b932a2f9a007c54b0f9e010c49786df0a3900360078049001a01c4b4f8060801b01843e48053001a1efc045400d803e31640068ffb00c20dfc2a58073167230c2007c01f18b208bc007803b008e08d47fd83d506fe32cc18e8cef28be236c4388a73226a32e2023c0470ace07ec29d803b16ea3324055800f014633bc2bf8106808f00ec5ba8cc9008e0db4527403b803e3164018805f002200ec5b3854b131e0ada01dc05f0022263c374822f0f920f7ca8e8a4f127e036c01d887d0ec21c94025405f801e017c4ca801f18b23fec1bf8cae80bf08d400f8c591ff60dfc5b1810d226a2d92007c00f17d5012e34e8432801f007c62c8031001e4c1c65e400f8022163400792e92bbe2374917804b19720f245ba8089060233bc05d955080970f1c2c687bf27ba012a007c00f008d014e2c6857f011603e4048401f84d6007c5b48c5900f2016a025d5df16c9007e04680111e25003e3df80a0801741ec0028fb28007000c047804b001e002c08082890235002e2f7800f018a02cc001804b0bde002c00f83152446006416a400b95b2014c025801f0006012c54691d118ba11c43cc400380be11d42f78ad9057a0b0c02980af0016033405f839f0006029c9c5400b8bde02bc0298ad908ea0b0c15e83d10006029c005405f83120094025c08f00be02cc04392e70bde384c029809d019e01fc30580af15b2012c23a82c3057a030457d806701a202b4010406787060fec01080670301030656c82c3057a0f241528116810f2b6473e975123a1017e2f7800f018900f630f807c806b00a402e80350c4202d201ac6a7010e3eb2011c0c7191d002e04e82ae800b0044002805f007a00d4002805f004600ac021800a8047001402f85690526414c78980350a06560c8248ee9190a222c26987e3209e04e457a80231a7e412a02fc005018200cc56c905725ba41646008035001611d46b8846b1eda410c82682410d86104431c91bd23e60c1c23d860120964c0c80b400b9e26415c96e8c012092002c02f888b08de1f8c06f80212d5e412a060c03315b2415c96e80ef0f1a00a201ad055000b010c97390570312008423d803501ae030407081dd20963c4c829904920b2015c0fc80052b41035e82b818925b9030601a846f25ce415c0c4805fa0a6412482c904d09d608eca74403581b200d402f80c10c36206416140c3a5ba00a201dc10b04e900be02e802f00c2152c026402f818650fc1c3853b00d2505c04682f5014600bc0f9893f250a041c1b5803a805f505c0348017005e0dac1b6803a805f00bc00b83cf17ba4682061c06905ea14ec3eb96dd011a035ca0b8e3f18f2005c80480eb070203a4a0b91df1da605fc1e1802f079e030c91180e112ba3c52070c04301bd01a60708c77077201a2070c08d070e0f8c00b40df87da0082065c37118b5028e0d99389040e039405140418f1a4e9437a804081071f4c95c80ca81031da47d6406780021a5c08191330af6205434f4051925622543ff814d038e070c0418051010100a66d18a6900ce14ec014406780ce01746d4962f11ce221c46d9233045e004406f921d0226356430e862119220dfc6828cdb01da593c16740df9b520dcc1ae806700ba36a4b1788e11216236c91980111922038407682cf01be0952070ccdb1a0a262a06fc61d2c9d000e00180fc80bb000c02e40dd800603c206ac0031919029e00180a6819b000c42940c58006376205ac003035102ce00196b48163000cba640ab800602aa057c0032ce902860018b72808f000c67b403980062fca019c0af0166113caca80b3015e011c22780b509fa370c08080b100220284829846f018a033414680390065031630c824920a257ec2278047017211bc22480cd23be0314a6383830f624f546b98b47132603842a58c05181a075c82380eb07f606aa058c10115b202d42828b4d0022412411d80b1084502d60578092816702bc0498505016630cc0ee80b52b2e040427e84c90022414c82a8f6d209e412482184d90262222c20d88b5209a526c289844a8167040428284c9015e03040018c25051a323456c80b301aa037479290a121a6) (ReplayFast.packedGroup 5 0xa2c9e680e10562077a006c00f00861e34004801701de0d7400783d707660044021905700ba1d74002826b00323c4c828905520b2092403b87270d3a41240268d5708ea38d40064017801e0f5c1d980110eba0024002826b1072355c6d0873f1316005a007c011001e411c021905700521dac8294019801203bc146400f803200440074019801200cc18d80ef0525003e02180c320ad0026004800f020217b40089045005602a44a49046801f00241358025050e0a0c008804300063ebc82490590332405c82b8f13001e13c4a3880e9056205348178c2b0dd2312a007c01b013a02cc0018faf2092405c82c8c1b1e26478402a80ff23a2222c0138311107a00bc1264009802209ac7d790550086415c020800f003e3c4c146801920a2062c004904904de11d482784d120a63db45c5812b02ce0e4c82680572d6e412a004c5df1dd21054445800900ae225c82593032d6e11eca9b904c80330064ad49048803314ec7d7803700860d7482b85df1c7209ac774888b005a02e48298051006a0a7482382bb068a52dc3b583a5005200c46b99417003100d6206805d0d3a0d742ef80e9056211bc4da8c2b007a0192016c0431dd22254404888b0fc63ebc01b805d20ae1a742ef8e391eda2874087810920a62e2c07a94bf0ac6060c03a904d01325adc41b88e52095007e0078faf003e09bca498475209e13448298f6d08d600fa00fd05500820a0480b86010086003c82b85df1f5e09ac82482c708464f4444587e3003e414482a8281202e18040169595297a013c82580b7086d00b602182c3057a01ec1eb810506fe0f240148a33029a462200fc04320aa415c2ef8423111622d41358281202e18049e8840d047a017434e835d1c7214ec2ae807d09ea4714827855b0b7a144c0ce400f808241547d7826b20b2066460d801f051a069c47b904f005a412423a91930086003a016c04320ae177c8f0888b111a22d43f388f30a264f8482595310dd20e0c1eb8028803f0104135828120aa010c60d819920b2415c06480a5003e11d4069803525ba00b43dc8028803f405c300823d0086415c2ef8faf20920b1c20691e12aea222c37486e3107600a4625863507a240bc00f8038808320fc82282930056010c20b80c9207d00fe0b3904c807741247898a03202d007682a90512092047c825400f85860ff41fd83c9003a0dfc007400d80020b0c006828c80574af47d74017a1fe440c015814b21e5003600b800c807303740064035858a0e52018c0e3001900be1629166805b29f4006401f858a0aba00cc031008a03cc609401795b20af416981490c06027c2bd400f868a3094005c019001e))) (q (ReplayFast.packedGroup 2 0x10ca0b8009000a0004135806b002200344748a3d20a200ec6f18c1e801b003c021878d001e004400380b300120f4473e8170800f0024002800d0022001c00780332c82505c823905120aa41143968012800f00240068033279a09ac0088007052600cc0029499208a005400e4007801e003400380090066) (q (ReplayFast.packedGroup 1 0x2a001c08d000300240008005001e010c003809d000600cc058823f0bda0c6cb20828f0c16183c15d8021015a348c05e8b7b0429000e0038003001e) (ReplayFast.packedGroup 0 0x44000808520aa01740018f13000a188401140058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38114 : (runProg 6 (evenMask 217) (s38114,get4 s38114 0) p38114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h36 h76 h82 h86 h88 h90 h100 h102 h104 h110 h112 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R Z7133 u110 110),(R u1 Z3 1)⟩,⟨(R u15 Z737 15),Z4458,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1653 u88 88),Z5121,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2598 49),Z6023,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3616,(R (R Z7236 u18 18) u82 82),(R Z165 u36 36)⟩,⟨Z1004,Z4706,Z1004,Z1004⟩,⟨(R u104 Z2004 104),Z5267,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2814 63),Z6328,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3814,(R Z7510 u88 88),(R u79 Z344 79)⟩,⟨(R u26 Z1241 26),Z4852,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2177,Z5595,Z2177,Z2177⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6717 u88 88),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4064 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z4988 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2352,(R (R Z5768 u36 36) u100 100),Z2352,Z2352⟩,⟨Z3218,(R (R Z6914 u18 18) u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3434,(R (R Z7180 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R Z4506 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5150 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2665,(R (R Z6103 u18 18) u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z212 1),Z3663,(R (R Z7255 u18 18) u82 82),(R u1 Z212 1)⟩,⟨(R u86 Z1052 86),(R Z4738 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2087,Z5306,Z2087,Z2087⟩,⟨Z2870,(R Z6479 u110 110),Z2870,Z2870⟩⟩,⟨⟨(R u104 Z397 104),Z3858,(R Z7556 u88 88),(R u104 Z397 104)⟩,⟨(R u26 Z1295 26),(R Z4887 u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2212,(R Z5650 u124 124),Z2212,Z2212⟩,⟨Z3073,(R (R (R Z6760 u18 18) u82 82) u110 110),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4114 u76 76) u124 124),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1483,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R (R Z5784 u36 36) u100 100) u112 112) u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),Z6972,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R (R Z7201 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4558 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1811,(R Z5183 u112 112),Z1811,Z1811⟩,⟨(R u113 Z2727 113),(R (R Z6185 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3719,(R (R Z7281 u18 18) u82 82),(R Z269 u38 38)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4764 u112 112),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2131,Z5457,Z2131,Z2131⟩,⟨(R u49 Z2920 49),Z6584,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3884,Z7651,(R u65 Z450 65)⟩,⟨Z1364,(R Z4908 u76 76),Z1364,Z1364⟩,⟨Z2249,(R Z5700 u124 124),Z2249,Z2249⟩,⟨(R u63 Z3127 63),Z6813,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,Z4172,Z671,Z671⟩,⟨(R u26 Z1512 26),(R (R Z5049 u76 76) u124 124),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2525 113),Z5846,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z7049 u18 18) u82 82) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R (R Z7218 u18 18) u82 82),(R u65 Z116 65)⟩,⟨Z964,Z4632,Z964,Z964⟩,⟨(R u102 Z1901 102),Z5221,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z6220 u18 18) u82 82) u110 110),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3761,Z7365,(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1180 u88 88),Z4806,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2148,(R Z5490 u112 112),Z2148,Z2148⟩,⟨Z2966,Z6663,Z2966,Z2966⟩⟩,⟨⟨(R Z507 u76 76),Z4002,Z7747,(R Z507 u76 76)⟩,⟨(R u26 Z1396 26),(R Z4936 u76 76),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2300,(R Z5739 u112 112),Z2300,Z2300⟩,⟨Z3185,Z6889,Z3185,Z3185⟩⟩,⟨⟨Z703,(R Z4238 u112 112),Z703,Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5070,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z5868 u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R Z7094 u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3380,(R Z7159 u110 110),(R u1 Z8 1)⟩,⟨(R u79 Z744 79),Z4468,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1657 u88 88),Z5126,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2621 113),(R Z6047 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3620,(R (R Z7240 u18 18) u82 82),(R Z188 u76 76)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4714 u112 112) u124 124),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 Z2010 104),(R (R Z5272 u36 36) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2837 127),(R Z6363 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z354,Z3826,(R Z7519 u88 88),Z354⟩,⟨Z1274,(R Z4857 u124 124),Z1274,Z1274⟩,⟨(R Z2184 u110 110),(R (R Z5611 u36 36) u100 100),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u63 Z3025 63),(R (R Z6731 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z579,(R Z4078 u76 76),Z579,Z579⟩,⟨Z1447,(R Z4994 u76 76),Z1447,Z1447⟩,⟨Z2360,(R (R (R Z5772 u36 36) u100 100) u124 124),Z2360,Z2360⟩,⟨(R Z3226 u110 110),Z6920,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,(R (R Z7185 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),(R (R Z4514 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1755 102),(R (R Z5154 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2686,Z6131,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z226 65),Z3670,(R (R Z7260 u18 18) u82 82),(R u65 Z226 65)⟩,⟨(R u86 Z1059 86),(R Z4745 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2107,(R Z5310 u124 124),Z2107,Z2107⟩,⟨(R Z2883 u40 40),Z6535,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3864,(R (R Z7561 u88 88) u110 110),(R u1 Z414 1)⟩,⟨(R u26 Z1304 26),(R Z4892 u124 124),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2223,(R (R Z5664 u36 36) u100 100),Z2223,Z2223⟩,⟨Z3086,Z6767,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z634 15),Z4122,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),Z1494,Z1494⟩,⟨(R Z2476 u40 40),(R (R (R Z5788 u36 36) u100 100) u124 124),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3249 127),(R Z7027 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R (R (R Z7205 u18 18) u82 82) u88 88),(R u65 Z68 65)⟩,⟨Z917,(R (R Z4568 u36 36) u100 100),Z917,Z917⟩,⟨(R Z1815 u100 100),(R Z5187 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),(R (R Z6192 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3733,(R (R Z7285 u18 18) u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1150,Z4769,Z1150,Z1150⟩,⟨Z2136,(R Z5462 u124 124),Z2136,Z2136⟩,⟨(R u49 Z2932 49),Z6607,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z462 26),Z3903,(R Z7684 u110 110),(R u26 Z462 26)⟩,⟨Z1371,(R (R Z4917 u76 76) u112 112),Z1371,Z1371⟩,⟨Z2258,(R Z5705 u124 124),Z2258,Z2258⟩,⟨(R u127 Z3151 127),Z6826,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z686,(R Z4182 u124 124),Z686,Z686⟩,⟨(R u86 Z1528 86),(R (R Z5053 u76 76) u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2529 113),(R Z5850 u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3267 63),Z7057,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R (R (R Z7223 u18 18) u82 82) u110 110),(R u65 Z127 65)⟩,⟨Z969,Z4646,Z969,Z969⟩,⟨Z1923,Z5244,Z1923,Z1923⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z6228 u18 18) u82 82),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3765,Z7443,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1190,Z4810,Z1190,Z1190⟩,⟨Z2152,Z5496,Z2152,Z2152⟩,⟨(R u26 Z2978 26),(R Z6676 u110 110),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4018,(R Z7759 u110 110),(R (R Z511 u76 76) u90 90)⟩,⟨Z1404,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1404,Z1404⟩,⟨Z2318,(R Z5747 u112 112),Z2318,Z2318⟩,⟨Z3196,Z6899,Z3196,Z3196⟩⟩,⟨⟨Z718,(R (R Z4332 u36 36) u100 100),Z718,Z718⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5091,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R Z5872 u124 124),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,(R Z7114 u110 110),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3395,Z7165,(R u1 Z15 1)⟩,⟨(R u79 Z748 79),Z4482,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5137,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6072,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3637,(R (R Z7246 u18 18) u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1021 u88 88),(R Z4722 u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2022,(R (R Z5276 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u127 Z2847 127),Z6420,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z365,Z3832,(R (R Z7527 u88 88) u110 110),Z365⟩,⟨(R Z1283 u90 90),(R (R Z4862 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2188 u110 110),(R (R Z5616 u36 36) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u63 Z3037 63),(R (R Z6748 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z586,(R Z4092 u76 76),Z586,Z586⟩,⟨Z1469,(R (R Z5000 u76 76) u124 124),Z1469,Z1469⟩,⟨(R Z2369 u38 38),(R (R Z5776 u36 36) u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3232 63),Z6945,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R (R Z7189 u18 18) u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z768 15),Z4534,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1783,Z5171,Z1783,Z1783⟩,⟨(R (R Z2698 u100 100) u124 124),Z6159,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3686,(R (R Z7266 u18 18) u82 82),(R u65 Z237 65)⟩,⟨(R u86 Z1110 86),(R Z4750 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2112,(R Z5439 u112 112),Z2112,Z2112⟩,⟨(R u104 Z2888 104),Z6548,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3874,Z7569,(R u1 Z426 1)⟩,⟨(R u26 Z1311 26),(R Z4898 u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2236,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2236,Z2236⟩,⟨Z3093,(R Z6796 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),Z4144,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,(R (R Z5032 u76 76) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2509 49),(R Z5826 u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3539,(R (R (R Z7210 u18 18) u82 82) u88 88),(R u1 Z89 1)⟩,⟨Z941,(R (R Z4578 u36 36) u100 100),Z941,Z941⟩,⟨Z1886,Z5191,Z1886,Z1886⟩,⟨Z2750,(R (R Z6200 u18 18) u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u86 Z281 86),Z3743,(R (R (R Z7289 u18 18) u82 82) u110 110),(R u86 Z281 86)⟩,⟨Z1155,(R (R Z4774 u36 36) u100 100),Z1155,Z1155⟩,⟨Z2140,(R (R Z5467 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u113 Z2947 113),(R Z6615 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z3935 u36 36) u100 100),Z7692,(R u26 Z473 26)⟩,⟨Z1382,(R Z4922 u76 76),Z1382,Z1382⟩,⟨(R Z2266 u36 36),(R (R Z5712 u36 36) u100 100),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u127 Z3162 127),Z6858,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,Z4194,Z691,Z691⟩,⟨(R u86 Z1535 86),Z5058,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2533 113),(R Z5855 u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z7083 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z139,Z3589,(R (R Z7227 u18 18) u82 82),Z139⟩,⟨Z977,(R Z4678 u112 112),Z977,Z977⟩,⟨(R u102 Z1957 102),Z5251,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6263,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R Z7501 u88 88),(R u15 Z320 15)⟩,⟨Z1200,(R Z4834 u112 112),Z1200,Z1200⟩,⟨Z2156,(R Z5503 u112 112),Z2156,Z2156⟩,⟨Z2986,Z6688,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z524 15),(R Z4034 u112 112),Z7836,(R u15 Z524 15)⟩,⟨(R u26 Z1408 26),(R (R Z4962 u76 76) u112 112),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2341,Z5751,Z2341,Z2341⟩,⟨Z3200,(R (R Z6905 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R Z723 u110 110),(R Z4364 u124 124),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1627,(R Z5098 u112 112),Z1627,Z1627⟩,⟨(R u113 Z2572 113),(R (R Z5963 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,Z7118,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R (R Z7175 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),Z4496,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5144 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6084,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3644,(R (R Z7251 u18 18) u82 82),(R u1 Z199 1)⟩,⟨Z1038,(R Z4730 u124 124),Z1038,Z1038⟩,⟨(R u104 Z2066 104),(R Z5296 u124 124),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2855,Z6448,Z2855,Z2855⟩⟩,⟨⟨(R u104 Z383 104),Z3847,(R (R Z7535 u88 88) u110 110),(R u104 Z383 104)⟩,⟨(R u26 Z1289 26),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2198,(R Z5645 u124 124),Z2198,Z2198⟩,⟨(R u127 Z3061 127),(R (R Z6754 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z590,(R Z4104 u76 76),Z590,Z590⟩,⟨Z1479,(R (R Z5008 u76 76) u112 112),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5780 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6953 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R (R Z7194 u18 18) u82 82),(R u1 Z39 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4546 u124 124),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1789 u36 36),(R Z5176 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2706 49),(R (R (R Z6177 u18 18) u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z247,Z3701,(R (R Z7270 u18 18) u82 82),Z247⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4756,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2121,(R Z5452 u124 124),Z2121,Z2121⟩,⟨(R u104 Z2899 104),(R Z6556 u110 110),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3880,Z7640,(R u65 Z441 65)⟩,⟨Z1356,Z4902,Z1356,Z1356⟩,⟨Z2241,(R Z5691 u124 124),Z2241,Z2241⟩,⟨Z3097,(R Z6803 u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4152 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,(R (R Z5040 u76 76) u124 124),Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z5838,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),(R (R Z7044 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3546,(R (R (R Z7214 u18 18) u82 82) u88 88),(R u1 Z102 1)⟩,⟨Z951,(R (R (R Z4583 u36 36) u100 100) u124 124),Z951,Z951⟩,⟨(R Z1896 u38 38),(R (R Z5212 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z6212 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u86 Z285 86),Z3756,(R Z7308 u88 88),(R u86 Z285 86)⟩,⟨Z1174,Z4783,Z1174,Z1174⟩,⟨Z2144,(R (R (R Z5471 u36 36) u100 100) u124 124),Z2144,Z2144⟩,⟨(R u113 Z2956 113),Z6628,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z481,(R Z3974 u76 76),(R Z7729 u110 110),Z481⟩,⟨Z1392,(R Z4930 u76 76),Z1392,Z1392⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z5716 u36 36) u100 100),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3166 127),Z6877,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,(R (R Z4214 u36 36) u100 100),Z695,Z695⟩,⟨Z1542,(R (R Z5063 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u113 Z2538 113),(R Z5863 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),(R Z7089 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z158,Z3596,(R (R Z7232 u18 18) u82 82),Z158⟩,⟨Z987,(R Z4696 u112 112),Z987,Z987⟩,⟨(R (R u102 Z1975 102) u110 110),Z5261,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6287,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3799,(R Z7506 u88 88),(R u79 Z335 79)⟩,⟨(R Z1205 u22 22),(R Z4845 u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2170,Z5507,Z2170,Z2170⟩,⟨(R (R Z3013 u90 90) u124 124),Z6703,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4044 u124 124),(R Z7845 u110 110),(R u79 Z551 79)⟩,⟨Z1412,(R Z4979 u76 76),Z1412,Z1412⟩,⟨(R Z2345 u110 110),(R (R (R Z5764 u36 36) u100 100) u112 112),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3210,(R (R Z6909 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z731 15),Z4446,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1631,Z5115,Z1631,Z1631⟩,⟨Z2594,Z6008,Z2594,Z2594⟩,⟨Z3352,(R Z7124 u110 110),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,Z7136,(R u1 Z4 1)⟩,⟨(R u15 Z741 15),Z4460,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1654 u88 88),Z5122,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2608 49),Z6031,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3617,(R (R Z7237 u18 18) u82 82),(R Z167 u36 36)⟩,⟨Z1005,Z4708,Z1005,Z1005⟩,⟨(R u104 Z2006 104),(R (R Z5269 u36 36) u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2815 63),(R Z6336 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3816,(R Z7511 u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1242 26),Z4853,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2178,(R (R Z5598 u36 36) u100 100),Z2178,Z2178⟩,⟨Z3018,Z6719,Z3018,Z3018⟩⟩,⟨⟨Z567,(R Z4072 u76 76),Z567,Z567⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z4989 u76 76) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2354,(R (R Z5769 u36 36) u100 100),Z2354,Z2354⟩,⟨Z3221,(R (R Z6915 u18 18) u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3437,(R (R Z7182 u18 18) u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),(R Z4508 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5151 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2670 u36 36),(R (R Z6104 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3665,(R (R Z7256 u18 18) u82 82),(R u1 Z213 1)⟩,⟨(R u86 Z1053 86),(R Z4739 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2099,(R Z5307 u112 112),Z2099,Z2099⟩,⟨Z2872,(R Z6480 u110 110),Z2872,Z2872⟩⟩,⟨⟨(R Z400 u88 88),Z3860,(R (R Z7557 u88 88) u110 110),(R Z400 u88 88)⟩,⟨(R u26 Z1298 26),Z4888,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2217,Z5651,Z2217,Z2217⟩,⟨Z3074,(R (R Z6761 u18 18) u82 82),Z3074,Z3074⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4116 u76 76) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3245 63),(R Z6978 u110 110),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R (R (R Z7202 u18 18) u82 82) u88 88),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4560 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),Z5184,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2731 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3726,(R (R Z7282 u18 18) u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4765,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2133,Z5458,Z2133,Z2133⟩,⟨(R u49 Z2921 49),(R Z6587 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3885,Z7679,(R u65 Z452 65)⟩,⟨Z1366,(R Z4910 u76 76),Z1366,Z1366⟩,⟨Z2252,(R Z5702 u112 112),Z2252,Z2252⟩,⟨(R u63 Z3128 63),Z6818,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z678,(R Z4174 u112 112),Z678,Z678⟩,⟨(R u26 Z1513 26),(R Z5050 u76 76),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2526 113),(R Z5847 u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,(R (R Z7050 u18 18) u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R (R Z7219 u18 18) u82 82),(R u65 Z117 65)⟩,⟨Z965,(R Z4634 u112 112),Z965,Z965⟩,⟨(R u102 Z1905 102),Z5236,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2781,(R (R Z6223 u18 18) u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u86 Z290 86),Z3762,Z7387,(R u86 Z290 86)⟩,⟨Z1187,Z4807,Z1187,Z1187⟩,⟨Z2149,Z5491,Z2149,Z2149⟩,⟨(R u26 Z2969 26),Z6667,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4006,Z7754,(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),(R Z4953 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2303,Z5740,Z2303,Z2303⟩,⟨Z3188,Z6893,Z3188,Z3188⟩⟩,⟨⟨Z708,Z4242,Z708,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5071 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z5869 u112 112) u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z7107,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3392,Z7162,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),Z4470,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1659,(R (R Z5128 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2622 113),Z6056,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3632,(R (R Z7242 u18 18) u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4716 u112 112) u124 124),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u104 Z2013 104),(R (R (R Z5273 u36 36) u100 100) u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2840 127),(R (R Z6387 u88 88) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z356,Z3829,(R Z7521 u88 88),Z356⟩,⟨Z1277,Z4858,Z1277,Z1277⟩,⟨(R Z2185 u110 110),(R (R (R Z5613 u36 36) u100 100) u112 112),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u63 Z3030 63),(R Z6734 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z580,(R Z4080 u76 76),Z580,Z580⟩,⟨Z1452,(R Z4997 u76 76),Z1452,Z1452⟩,⟨Z2361,(R (R Z5773 u36 36) u100 100),Z2361,Z2361⟩,⟨(R Z3227 u110 110),Z6926,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,(R (R Z7186 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R (R Z4516 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1756 102),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6139,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,(R (R (R Z7261 u18 18) u82 82) u110 110),(R u65 Z227 65)⟩,⟨Z1063,(R (R Z4747 u76 76) u112 112),Z1063,Z1063⟩,⟨Z2108,Z5311,Z2108,Z2108⟩,⟨(R Z2884 u40 40),Z6539,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3866,(R (R Z7563 u88 88) u110 110),(R u1 Z415 1)⟩,⟨(R u26 Z1307 26),(R Z4894 u112 112),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2224,(R (R Z5667 u36 36) u100 100),Z2224,Z2224⟩,⟨Z3087,Z6787,Z3087,Z3087⟩⟩,⟨⟨Z643,Z4138,Z643,Z643⟩,⟨Z1495,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1495,Z1495⟩,⟨Z2477,Z5818,Z2477,Z2477⟩,⟨(R u127 Z3250 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R (R (R Z7206 u18 18) u82 82) u88 88),(R u65 Z70 65)⟩,⟨Z922,(R (R Z4572 u36 36) u100 100),Z922,Z922⟩,⟨Z1817,(R (R Z5188 u112 112) u124 124),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z275,Z3735,(R (R Z7286 u18 18) u82 82),Z275⟩,⟨Z1151,Z4771,Z1151,Z1151⟩,⟨Z2137,Z5463,Z2137,Z2137⟩,⟨(R u113 Z2940 113),Z6608,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z465 26),Z3907,Z7685,(R u26 Z465 26)⟩,⟨Z1375,(R Z4918 u76 76),Z1375,Z1375⟩,⟨Z2261,(R (R Z5709 u36 36) u100 100),Z2261,Z2261⟩,⟨(R u127 Z3152 127),Z6828,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,(R Z4184 u124 124),Z688,Z688⟩,⟨Z1529,(R (R Z5054 u76 76) u124 124),Z1529,Z1529⟩,⟨(R u113 Z2530 113),Z5851,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z7068 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R (R Z7224 u18 18) u82 82),(R u65 Z128 65)⟩,⟨Z970,Z4648,Z970,Z970⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5245 u124 124),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u86 Z2792 86),(R (R Z6231 u18 18) u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z300,Z3767,Z7478,Z300⟩,⟨Z1191,(R Z4811 u124 124),Z1191,Z1191⟩,⟨Z2153,(R Z5497 u124 124),Z2153,Z2153⟩,⟨(R u26 Z2981 26),Z6679,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z512,Z4022,Z7762,Z512⟩,⟨(R u26 Z1405 26),(R Z4958 u76 76),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2319,(R (R Z5748 u112 112) u124 124),Z2319,Z2319⟩,⟨Z3197,(R (R Z6901 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z719 u110 110),(R Z4354 u112 112),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5092 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),Z5902,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3323,Z7115,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3397,Z7166,(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z4484,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5138 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6079,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3639,(R (R Z7247 u18 18) u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4724 u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2029,(R Z5288 u112 112),Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z6428,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3842,(R Z7530 u88 88),(R Z375 u40 40)⟩,⟨(R Z1285 u90 90),(R (R Z4863 u36 36) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2189,(R Z5628 u112 112),Z2189,Z2189⟩,⟨Z3042,(R (R (R Z6750 u18 18) u82 82) u88 88),Z3042,Z3042⟩⟩,⟨⟨Z587,(R Z4096 u76 76),Z587,Z587⟩,⟨Z1470,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1470,Z1470⟩,⟨(R Z2370 u38 38),(R (R (R Z5777 u36 36) u100 100) u124 124),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3233 63),(R Z6947 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3462,(R (R Z7190 u18 18) u82 82),Z35⟩,⟨(R u79 Z786 79),(R Z4538 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1786 u36 36),Z5173,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6171 u18 18) u82 82),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z238 65),Z3688,(R (R Z7267 u18 18) u82 82),(R u65 Z238 65)⟩,⟨(R u86 Z1111 86),Z4751,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2113,(R Z5441 u124 124),Z2113,Z2113⟩,⟨(R u104 Z2891 104),Z6551,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R Z7584 u110 110),(R u65 Z434 65)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R (R Z4899 u112 112) u124 124),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2237,(R (R Z5671 u36 36) u100 100),Z2237,Z2237⟩,⟨Z3094,(R Z6798 u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z648 79),Z4146,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,(R (R Z5034 u76 76) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2510 49),(R Z5828 u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,(R (R (R (R Z7211 u18 18) u82 82) u88 88) u110 110),(R u1 Z90 1)⟩,⟨Z948,(R (R Z4580 u36 36) u100 100),Z948,Z948⟩,⟨(R Z1892 u38 38),(R Z5192 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2753,(R (R Z6203 u18 18) u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u102 Z282 102),Z3745,(R (R Z7290 u18 18) u82 82),(R u102 Z282 102)⟩,⟨Z1167,(R Z4780 u112 112),Z1167,Z1167⟩,⟨Z2141,(R (R Z5468 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u113 Z2952 113),(R Z6616 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u26 Z475 26),Z3943,Z7696,(R u26 Z475 26)⟩,⟨Z1388,(R Z4925 u76 76),Z1388,Z1388⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z5713 u36 36) u100 100) u112 112),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨(R u127 Z3163 127),Z6869,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,Z4206,Z692,Z692⟩,⟨Z1536,Z5060,Z1536,Z1536⟩,⟨(R u113 Z2534 113),(R Z5857 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R Z7084 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z141,Z3591,(R (R Z7228 u18 18) u82 82),Z141⟩,⟨Z978,(R Z4680 u112 112),Z978,Z978⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5254 u112 112),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 Z2796 102),Z6275,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R Z7502 u88 88),(R u79 Z328 79)⟩,⟨Z1201,(R Z4836 u124 124),Z1201,Z1201⟩,⟨Z2164,(R (R Z5504 u112 112) u124 124),Z2164,Z2164⟩,⟨Z2997,(R Z6691 u110 110),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z529 15),(R Z4036 u112 112),(R Z7839 u110 110),(R u15 Z529 15)⟩,⟨(R u26 Z1409 26),(R Z4963 u76 76),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2342 u110 110),(R Z5752 u124 124),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3201,(R (R Z6906 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z726 15),Z4424,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1628,Z5099,Z1628,Z1628⟩,⟨(R u113 Z2573 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,Z7120,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R (R Z7176 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R Z4500 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5145,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,(R Z6087 u110 110),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3645,(R (R Z7252 u18 18) u82 82),(R u1 Z200 1)⟩,⟨(R Z1046 u22 22),(R Z4733 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5297,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2859,Z6455,Z2859,Z2859⟩⟩,⟨⟨(R u104 Z386 104),Z3848,(R Z7545 u88 88),(R u104 Z386 104)⟩,⟨(R u26 Z1291 26),(R (R Z4867 u36 36) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2205,(R Z5647 u112 112),Z2205,Z2205⟩,⟨(R u127 Z3062 127),(R (R Z6756 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z591,(R (R Z4106 u76 76) u112 112),Z591,Z591⟩,⟨Z1480,(R Z5009 u76 76),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),(R Z6957 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,(R (R Z7197 u18 18) u82 82),(R u1 Z40 1)⟩,⟨Z811,(R Z4547 u124 124),Z811,Z811⟩,⟨Z1791,Z5177,Z1791,Z1791⟩,⟨(R u49 Z2707 49),(R (R (R Z6179 u18 18) u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z249,Z3703,(R (R Z7271 u18 18) u82 82),Z249⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4757,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2122,Z5453,Z2122,Z2122⟩,⟨(R u104 Z2902 104),Z6559,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7641,(R u65 Z446 65)⟩,⟨Z1361,(R Z4903 u124 124),Z1361,Z1361⟩,⟨Z2242,(R Z5694 u112 112),Z2242,Z2242⟩,⟨Z3124,(R Z6804 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z4158,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1506 26),(R (R Z5043 u76 76) u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2515 49),(R Z5839 u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),(R (R Z7045 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3547,(R (R Z7215 u18 18) u82 82),(R u1 Z103 1)⟩,⟨Z952,(R (R (R Z4584 u36 36) u100 100) u124 124),Z952,Z952⟩,⟨Z1897,(R Z5218 u112 112),Z1897,Z1897⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6215 u18 18) u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3758,(R Z7311 u88 88),(R u102 Z286 102)⟩,⟨(R Z1176 u88 88),Z4800,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2145,(R (R Z5472 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u113 Z2958 113),Z6656,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z492,Z3978,Z7733,Z492⟩,⟨Z1393,(R (R Z4933 u76 76) u112 112),Z1393,Z1393⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R Z5730 u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,⟨Z3175,Z6881,Z3175,Z3175⟩⟩,⟨⟨Z696,(R (R Z4215 u36 36) u100 100),Z696,Z696⟩,⟨(R u86 Z1546 86),Z5066,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2540 113),(R (R Z5864 u112 112) u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),(R Z7090 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z162,Z3613,(R (R Z7233 u18 18) u82 82),Z162⟩,⟨Z988,Z4698,Z988,Z988⟩,⟨Z1977,(R Z5264 u112 112),Z1977,Z1977⟩,⟨Z2806,Z6300,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z340 79),Z3810,(R Z7507 u88 88),(R u79 Z340 79)⟩,⟨(R Z1208 u22 22),(R Z4847 u124 124),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2171,(R Z5508 u124 124),Z2171,Z2171⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z6714 u18 18) u82 82),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4046,Z7846,(R u79 Z555 79)⟩,⟨Z1413,(R Z4980 u76 76),Z1413,Z1413⟩,⟨Z2347,(R (R Z5765 u36 36) u100 100),Z2347,Z2347⟩,⟨Z3212,(R (R Z6911 u18 18) u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z732 15),Z4452,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1644,(R (R Z5117 u36 36) u100 100),Z1644,Z1644⟩,⟨(R u49 Z2595 49),Z6011,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3353,Z7127,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z7147,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),(R Z4464 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1655,(R Z5123 u112 112),Z1655,Z1655⟩,⟨(R u49 Z2609 49),(R (R Z6035 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z173,Z3618,(R (R Z7238 u18 18) u82 82),Z173⟩,⟨Z1006,(R Z4710 u112 112),Z1006,Z1006⟩,⟨(R u104 Z2007 104),(R (R Z5270 u36 36) u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2826 63),Z6343,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,Z3817,(R Z7517 u88 88),Z349⟩,⟨Z1261,(R Z4855 u112 112),Z1261,Z1261⟩,⟨Z2182,(R Z5606 u124 124),Z2182,Z2182⟩,⟨(R u63 Z3019 63),Z6725,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z569,(R Z4074 u76 76),Z569,Z569⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z4991 u76 76),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2355,(R (R (R Z5770 u36 36) u100 100) u112 112),Z2355,Z2355⟩,⟨(R Z3224 u110 110),(R (R Z6916 u18 18) u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3445,(R (R Z7183 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),Z4510,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1736 u36 36),(R (R Z5152 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2671 u36 36),Z6107,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3666,(R (R Z7257 u18 18) u82 82),(R u65 Z221 65)⟩,⟨(R u86 Z1057 86),(R Z4740 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2104,(R (R Z5308 u112 112) u124 124),Z2104,Z2104⟩,⟨(R Z2880 u40 40),Z6512,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z406,Z3861,(R Z7558 u88 88),Z406⟩,⟨(R u26 Z1300 26),(R Z4890 u112 112),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2218,(R (R Z5653 u36 36) u100 100),Z2218,Z2218⟩,⟨Z3079,(R (R Z6762 u18 18) u82 82),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z622 15),(R Z4118 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z6979,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R (R (R Z7203 u18 18) u82 82) u88 88),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4562 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),(R Z5185 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2733 113),(R (R Z6187 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3729,(R (R (R Z7283 u18 18) u82 82) u110 110),(R (R Z271 u22 22) u38 38)⟩,⟨Z1129,(R Z4766 u124 124),Z1129,Z1129⟩,⟨Z2134,(R Z5460 u112 112),Z2134,Z2134⟩,⟨(R u49 Z2926 49),(R Z6588 u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z455,Z3886,Z7680,Z455⟩,⟨Z1369,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1369,Z1369⟩,⟨Z2254,(R (R Z5703 u112 112) u124 124),Z2254,Z2254⟩,⟨(R u63 Z3136 63),Z6824,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z680,(R Z4176 u112 112),Z680,Z680⟩,⟨Z1516,(R (R Z5051 u76 76) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2527 113),(R (R Z5848 u112 112) u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),(R (R Z7051 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,(R (R Z7221 u18 18) u82 82),(R u65 Z118 65)⟩,⟨Z966,(R Z4636 u112 112),Z966,Z966⟩,⟨(R u102 Z1906 102),(R (R Z5237 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u86 Z2783 86),(R (R Z6224 u18 18) u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u102 Z291 102),Z3763,(R Z7403 u88 88),(R u102 Z291 102)⟩,⟨Z1188,Z4808,Z1188,Z1188⟩,⟨Z2150,(R Z5492 u124 124),Z2150,Z2150⟩,⟨(R u26 Z2972 26),Z6672,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4010 u36 36) u100 100),(R Z7755 u110 110),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),(R Z4954 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2304,(R Z5741 u124 124),Z2304,Z2304⟩,⟨Z3194,Z6895,Z3194,Z3194⟩⟩,⟨⟨Z709,Z4250,Z709,Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5072,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R Z5870 u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3319,Z7108,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3393,(R Z7163 u110 110),(R u1 Z10 1)⟩,⟨(R u79 Z746 79),(R (R Z4474 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5134 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z6063,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3633,(R (R Z7243 u18 18) u82 82),(R Z190 u100 100)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4718 u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2015,(R (R Z5274 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u127 Z2841 127),Z6411,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z359,Z3830,(R Z7525 u88 88),Z359⟩,⟨Z1280,(R (R Z4860 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2186,(R (R Z5614 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u63 Z3031 63),Z6742,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z581,(R (R (R Z4082 u36 36) u76 76) u100 100),Z581,Z581⟩,⟨Z1465,(R (R Z4998 u76 76) u112 112),Z1465,Z1465⟩,⟨Z2364,(R (R Z5774 u36 36) u100 100),Z2364,Z2364⟩,⟨(R Z3228 u110 110),Z6931,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R (R Z7187 u18 18) u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),Z4522,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1762 u100 100),(R (R Z5156 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2695 u124 124),Z6147,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3682,(R (R Z7263 u18 18) u82 82),(R u65 Z232 65)⟩,⟨Z1065,(R Z4748 u76 76),Z1065,Z1065⟩,⟨Z2109,(R Z5312 u124 124),Z2109,Z2109⟩,⟨(R Z2885 u40 40),Z6540,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u1 Z421 1),Z3868,(R Z7564 u88 88),(R u1 Z421 1)⟩,⟨(R u26 (R Z1309 u18 18) 26),(R Z4896 u124 124),(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2229,(R (R (R Z5668 u36 36) u100 100) u112 112),Z2229,Z2229⟩,⟨Z3091,(R Z6794 u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z645 79),Z4140,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z1496,Z1496⟩,⟨(R Z2478 u40 40),(R Z5819 u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),(R (R Z7038 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3525,(R (R (R Z7207 u18 18) u82 82) u88 88),(R Z87 u82 82)⟩,⟨Z938,(R (R (R Z4574 u36 36) u100 100) u112 112),Z938,Z938⟩,⟨Z1871,(R Z5189 u112 112),Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3739,(R (R (R Z7287 u18 18) u82 82) u110 110),(R u86 Z276 86)⟩,⟨Z1153,Z4772,Z1153,Z1153⟩,⟨Z2138,(R (R Z5465 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u113 Z2943 113),Z6611,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u26 Z471 26),Z3931,Z7686,(R u26 Z471 26)⟩,⟨Z1376,(R (R Z4919 u76 76) u124 124),Z1376,Z1376⟩,⟨(R Z2263 u36 36),(R (R Z5710 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3153 127),Z6834,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,Z4186,Z689,Z689⟩,⟨Z1530,(R Z5055 u76 76),Z1530,Z1530⟩,⟨(R u113 Z2531 113),(R Z5852 u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),Z7071,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R (R Z7225 u18 18) u82 82),(R u65 Z129 65)⟩,⟨Z975,(R Z4660 u112 112),Z975,Z975⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5247,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u102 Z2793 102),(R (R Z6232 u18 18) u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3769,(R Z7489 u88 88),(R u15 Z308 15)⟩,⟨Z1192,Z4812,Z1192,Z1192⟩,⟨Z2154,(R Z5499 u112 112),Z2154,Z2154⟩,⟨(R u26 Z2983 26),Z6683,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4026,(R Z7765 u110 110),(R u15 Z518 15)⟩,⟨(R u26 Z1406 26),(R Z4959 u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2338,(R Z5749 u112 112),Z2338,Z2338⟩,⟨Z3198,(R (R (R Z6903 u18 18) u82 82) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z721 u110 110),(R Z4356 u112 112),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5094,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),Z5955,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,Z7116,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R Z7169 u110 110),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),Z4486,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5141,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6080,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3641,(R (R Z7248 u18 18) u82 82),Z194⟩,⟨Z1023,Z4726,Z1023,Z1023⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5292,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2850 127),(R Z6435 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z377 u40 40),Z3843,(R Z7533 u88 88),(R Z377 u40 40)⟩,⟨(R Z1286 u90 90),(R (R (R Z4864 u36 36) u100 100) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2191,(R Z5639 u112 112),Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R (R Z6751 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z588,(R Z4098 u76 76),Z588,Z588⟩,⟨Z1471,(R Z5005 u76 76),Z1471,Z1471⟩,⟨(R Z2373 u38 38),(R (R Z5778 u36 36) u100 100),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3234 63),(R Z6949 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R (R Z7191 u18 18) u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z787 79),Z4542,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1787 u36 36),(R Z5174 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,(R (R Z6172 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3697,(R (R (R Z7268 u18 18) u82 82) u110 110),(R u65 Z239 65)⟩,⟨(R u86 Z1112 86),Z4753,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2115,Z5442,Z2115,Z2115⟩,⟨Z2896,Z6552,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z437 65),Z3878,Z7587,(R u65 Z437 65)⟩,⟨Z1341,(R Z4900 u112 112),Z1341,Z1341⟩,⟨Z2238,(R Z5683 u112 112),Z2238,Z2238⟩,⟨Z3095,(R Z6801 u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4149 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1501 26),(R (R Z5038 u76 76) u112 112),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2511 49),(R (R Z5833 u112 112) u124 124),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),(R (R Z7042 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,(R (R (R Z7212 u18 18) u82 82) u88 88),(R u1 Z91 1)⟩,⟨Z949,(R (R (R Z4581 u36 36) u100 100) u124 124),Z949,Z949⟩,⟨(R Z1893 u38 38),Z5209,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2755,(R (R Z6204 u18 18) u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3746,(R (R Z7291 u18 18) u82 82),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1168,Z4781,Z1168,Z1168⟩,⟨Z2142,(R (R (R Z5469 u36 36) u100 100) u112 112),Z2142,Z2142⟩,⟨(R u113 Z2953 113),Z6623,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u26 Z476 26),(R Z3959 u112 112),Z7724,(R u26 Z476 26)⟩,⟨Z1389,(R Z4926 u76 76),Z1389,Z1389⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z5714 u36 36) u100 100),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3164 127),Z6873,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,Z4210,Z693,Z693⟩,⟨(R u86 Z1540 86),Z5061,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2535 113),(R Z5859 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),(R Z7085 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z146,Z3593,(R (R Z7229 u18 18) u82 82),Z146⟩,⟨Z979,Z4690,Z979,Z979⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5256 u124 124),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u86 Z2797 86),Z6276,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R Z7503 u88 88),(R u79 Z331 79)⟩,⟨Z1202,Z4837,Z1202,Z1202⟩,⟨Z2165,(R Z5505 u112 112),Z2165,Z2165⟩,⟨Z3008,(R Z6695 u110 110),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z531 15),Z4038,(R Z7843 u110 110),(R u15 Z531 15)⟩,⟨(R u26 Z1410 26),(R (R Z4964 u76 76) u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2343 u110 110),(R (R Z5761 u36 36) u100 100),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3203,(R (R Z6907 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z727 15),Z4426,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1629,(R Z5100 u124 124),Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z5991,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3328,Z7122,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R (R Z7177 u18 18) u82 82),(R u65 Z23 65)⟩,⟨Z758,Z4502,Z758,Z758⟩,⟨Z1712,(R Z5146 u124 124),Z1712,Z1712⟩,⟨Z2647,Z6091,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z3649,(R (R (R Z7253 u18 18) u82 82) u110 110),(R u1 Z201 1)⟩,⟨(R Z1048 u22 22),(R Z4734 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5303 u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z2860,Z6464,Z2860,Z2860⟩⟩,⟨⟨(R u104 Z392 104),Z3854,(R Z7552 u88 88),(R u104 Z392 104)⟩,⟨(R u26 Z1292 26),(R Z4885 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2209,(R (R Z5648 u112 112) u124 124),Z2209,Z2209⟩,⟨(R u127 Z3063 127),(R (R Z6758 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,(R (R Z4108 u76 76) u112 112),Z618,Z618⟩,⟨Z1481,(R (R Z5010 u76 76) u124 124),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5782 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6958 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R (R (R Z7198 u18 18) u82 82) u110 110),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4548 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,Z5178,Z1808,Z1808⟩,⟨(R u49 Z2717 49),(R (R Z6183 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z258,Z3706,(R (R Z7278 u18 18) u82 82),Z258⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z4758 u36 36) u100 100),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2125,(R (R Z5454 u36 36) u100 100),Z2125,Z2125⟩,⟨(R Z2907 u88 88),Z6563,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3882,Z7642,(R u65 Z447 65)⟩,⟨Z1362,(R Z4904 u76 76),Z1362,Z1362⟩,⟨Z2243,(R Z5696 u124 124),Z2243,Z2243⟩,⟨(R u63 Z3125 63),(R Z6805 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4166,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1507 26),(R Z5044 u76 76),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2518 49),(R Z5843 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R (R Z7047 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3553,(R (R Z7216 u18 18) u82 82),(R u1 Z104 1)⟩,⟨Z960,(R (R Z4586 u36 36) u100 100),Z960,Z960⟩,⟨(R u102 Z1899 102),Z5219,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6216 u18 18) u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z287 86),Z3759,Z7340,(R u86 Z287 86)⟩,⟨(R Z1177 u88 88),Z4802,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2146,(R Z5484 u112 112),Z2146,Z2146⟩,⟨Z2961,(R Z6659 u110 110),Z2961,Z2961⟩⟩,⟨⟨Z503,Z3982,Z7743,Z503⟩,⟨Z1394,(R Z4934 u76 76),Z1394,Z1394⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),Z5735,(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,⟨Z3177,(R (R Z6884 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z697,(R (R Z4216 u36 36) u100 100),Z697,Z697⟩,⟨(R Z1549 u90 90),Z5068,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2541,(R Z5865 u112 112),Z2541,Z2541⟩,⟨(R u127 Z3299 127),(R (R Z7091 u88 88) u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3614,(R (R (R Z7234 u18 18) u82 82) u110 110),(R Z163 u36 36)⟩,⟨Z989,(R Z4702 u124 124),Z989,Z989⟩,⟨(R Z2001 u40 40),Z5265,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2808 63),Z6312,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3811,(R (R Z7508 u88 88) u110 110),(R u79 Z341 79)⟩,⟨Z1235,Z4848,Z1235,Z1235⟩,⟨Z2172,(R (R Z5588 u36 36) u100 100),Z2172,Z2172⟩,⟨(R (R Z3015 u90 90) u124 124),Z6715,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4050 u76 76),Z7848,(R u79 Z556 79)⟩,⟨Z1414,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1414,Z1414⟩,⟨Z2349,(R (R (R Z5766 u36 36) u100 100) u124 124),Z2349,Z2349⟩,⟨Z3214,(R (R Z6912 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z734 15),(R Z4454 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1645,Z5119,Z1645,Z1645⟩,⟨(R u49 Z2596 49),(R Z6015 u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3357,Z7131,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3378,Z7158,(R u1 Z6 1)⟩,⟨(R u79 Z743 79),Z4466,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),Z5124,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2610 49),(R (R Z6036 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z179,Z3619,(R (R Z7239 u18 18) u82 82),Z179⟩,⟨Z1016,(R Z4712 u112 112),Z1016,Z1016⟩,⟨(R u104 Z2009 104),(R (R Z5271 u36 36) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2834 127),Z6344,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,Z3823,(R (R Z7518 u88 88) u110 110),Z353⟩,⟨Z1273,Z4856,Z1273,Z1273⟩,⟨(R Z2183 u110 110),(R (R Z5609 u36 36) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u63 Z3024 63),Z6726,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z574,(R Z4076 u76 76),Z574,Z574⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z4992 u36 36) u76 76) u100 100),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2358,(R (R Z5771 u36 36) u100 100),Z2358,Z2358⟩,⟨Z3225,(R Z6918 u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3451,(R (R (R Z7184 u18 18) u82 82) u110 110),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z4512,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5153 u36 36) u100 100) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2680,Z6119,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z225 65),Z3668,(R (R Z7259 u18 18) u82 82),(R u65 Z225 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2105,(R Z5309 u112 112),Z2105,Z2105⟩,⟨(R Z2882 u40 40),Z6527,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u1 Z411 1),Z3863,(R Z7560 u88 88),(R u1 Z411 1)⟩,⟨(R u26 Z1301 26),Z4891,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2219,(R Z5661 u124 124),Z2219,Z2219⟩,⟨Z3085,(R (R Z6763 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z630 15),(R Z4120 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1492,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1492,Z1492⟩,⟨(R Z2475 u40 40),(R (R Z5787 u36 36) u100 100),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3248 127),Z7026,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R (R (R Z7204 u18 18) u82 82) u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4564 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),Z5186,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),(R (R Z6188 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3732,(R (R Z7284 u18 18) u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨Z1130,Z4767,Z1130,Z1130⟩,⟨Z2135,Z5461,Z2135,Z2135⟩,⟨(R u49 Z2927 49),Z6595,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z3895,Z7681,Z459⟩,⟨Z1370,(R Z4916 u76 76),Z1370,Z1370⟩,⟨Z2255,(R Z5704 u112 112),Z2255,Z2255⟩,⟨(R u63 Z3140 63),(R Z6825 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z684,Z4178,Z684,Z684⟩,⟨(R u26 Z1519 26),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2528 113),(R Z5849 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R (R Z7052 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R (R Z7222 u18 18) u82 82),(R u65 Z126 65)⟩,⟨Z967,(R Z4644 u124 124),Z967,Z967⟩,⟨Z1911,(R Z5243 u112 112),Z1911,Z1911⟩,⟨(R u102 Z2787 102),(R (R Z6227 u18 18) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3764,(R Z7405 u88 88),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1189,(R Z4809 u112 112),Z1189,Z1189⟩,⟨Z2151,(R Z5495 u112 112),Z2151,Z2151⟩,⟨Z2977,(R Z6675 u110 110),Z2977,Z2977⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4012 u36 36) u100 100),Z7758,(R Z510 u90 90)⟩,⟨Z1400,(R Z4955 u76 76),Z1400,Z1400⟩,⟨Z2314,(R Z5745 u124 124),Z2314,Z2314⟩,⟨Z3195,Z6896,Z3195,Z3195⟩⟩,⟨⟨Z714,(R (R Z4330 u36 36) u100 100),Z714,Z714⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5089,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z5871 u112 112) u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,Z7113,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3394,Z7164,(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R (R Z4476 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5135,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z6067,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3635,(R (R (R Z7244 u18 18) u82 82) u110 110),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1020 u82 82),(R Z4720 u112 112),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2016,(R (R (R Z5275 u36 36) u100 100) u124 124),Z2016,Z2016⟩,⟨(R u127 Z2846 127),Z6412,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z364,Z3831,(R Z7526 u88 88),Z364⟩,⟨(R Z1282 u90 90),(R (R Z4861 u36 36) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2187 u110 110),(R (R (R Z5615 u36 36) u100 100) u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3036 63),Z6743,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z585,(R (R (R Z4084 u36 36) u76 76) u100 100),Z585,Z585⟩,⟨Z1468,(R Z4999 u76 76),Z1468,Z1468⟩,⟨Z2367,(R (R (R Z5775 u36 36) u100 100) u112 112),Z2367,Z2367⟩,⟨(R Z3229 u110 110),Z6940,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R (R (R Z7188 u18 18) u82 82) u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),Z4530,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,Z5166,Z1765,Z1765⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6155 u110 110),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R (R Z7264 u18 18) u82 82),(R u65 Z233 65)⟩,⟨Z1075,(R (R Z4749 u76 76) u124 124),Z1075,Z1075⟩,⟨Z2110,(R (R Z5433 u36 36) u100 100),Z2110,Z2110⟩,⟨Z2886,Z6547,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z424 1),Z3873,(R Z7565 u88 88),(R u1 Z424 1)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z4897,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2230,(R (R Z5669 u36 36) u100 100),Z2230,Z2230⟩,⟨Z3092,(R Z6795 u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z646 79),Z4142,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1497,Z1497⟩,⟨(R Z2479 u40 40),(R Z5824 u112 112),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3252 127),(R (R (R Z7039 u18 18) u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z88,Z3536,(R (R (R Z7209 u18 18) u82 82) u88 88),Z88⟩,⟨Z940,(R (R (R Z4576 u36 36) u100 100) u112 112),Z940,Z940⟩,⟨Z1885,(R Z5190 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2745 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3742,(R (R (R Z7288 u18 18) u82 82) u110 110),(R u102 Z277 102)⟩,⟨Z1154,Z4773,Z1154,Z1154⟩,⟨Z2139,(R (R Z5466 u36 36) u100 100),Z2139,Z2139⟩,⟨(R u113 Z2946 113),Z6612,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z472,(R (R Z3934 u36 36) u100 100),Z7687,Z472⟩,⟨Z1381,(R Z4920 u76 76),Z1381,Z1381⟩,⟨(R Z2264 u36 36),(R (R Z5711 u36 36) u100 100),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3154 127),Z6836,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z690,Z4188,Z690,Z690⟩,⟨(R u86 Z1534 86),(R (R Z5056 u76 76) u124 124),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2532 113),(R Z5853 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R Z7082 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,(R (R Z7226 u18 18) u82 82),(R u65 Z130 65)⟩,⟨Z976,(R Z4668 u124 124),Z976,Z976⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5248 u36 36) u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u86 Z2794 86),Z6255,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3771,(R Z7490 u88 88),(R u15 Z309 15)⟩,⟨Z1199,(R (R Z4828 u36 36) u100 100),Z1199,Z1199⟩,⟨Z2155,(R Z5501 u124 124),Z2155,Z2155⟩,⟨(R u26 Z2984 26),Z6684,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z519 15),Z4030,(R Z7833 u110 110),(R u15 Z519 15)⟩,⟨(R u26 Z1407 26),(R Z4961 u76 76),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2340,(R Z5750 u124 124),Z2340,Z2340⟩,⟨Z3199,(R (R Z6904 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R Z722 u110 110),(R Z4362 u124 124),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1606,Z5097,Z1606,Z1606⟩,⟨(R u113 Z2570 113),Z5959,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,Z7117,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R (R (R Z7174 u18 18) u82 82) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z4494,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5143,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6083,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,(R (R Z7249 u18 18) u82 82),(R u1 Z195 1)⟩,⟨Z1037,Z4728,Z1037,Z1037⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5294 u112 112),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2852 127),(R Z6436 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z378 u40 40),Z3845,(R Z7534 u88 88),(R Z378 u40 40)⟩,⟨Z1287,(R (R Z4865 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2197,(R Z5643 u112 112),Z2197,Z2197⟩,⟨(R u127 Z3057 127),(R (R Z6752 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z589,(R Z4100 u76 76),Z589,Z589⟩,⟨Z1478,(R Z5006 u76 76),Z1478,Z1478⟩,⟨Z2401,(R (R (R Z5779 u36 36) u100 100) u112 112),Z2401,Z2401⟩,⟨(R u63 Z3237 63),(R Z6950 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R (R Z7192 u18 18) u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z792 79),(R Z4545 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1788 u36 36),Z5175,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2705 49),(R (R Z6176 u18 18) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z244,Z3699,(R (R Z7269 u18 18) u82 82),Z244⟩,⟨(R u86 Z1122 86),Z4755,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2116,(R Z5450 u112 112),Z2116,Z2116⟩,⟨(R u104 Z2897 104),(R Z6555 u110 110),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R Z7639 u110 110),(R u65 Z440 65)⟩,⟨Z1355,(R Z4901 u124 124),Z1355,Z1355⟩,⟨Z2240,(R Z5689 u112 112),Z2240,Z2240⟩,⟨Z3096,(R (R Z6802 u88 88) u110 110),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4150 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,(R Z5039 u76 76),Z1503,Z1503⟩,⟨(R u49 Z2513 49),(R Z5834 u112 112),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3257 127),(R (R Z7043 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3543,(R (R (R Z7213 u18 18) u82 82) u88 88),(R u1 Z92 1)⟩,⟨Z950,(R (R (R Z4582 u36 36) u100 100) u124 124),Z950,Z950⟩,⟨(R Z1894 u38 38),Z5211,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,(R (R Z6211 u18 18) u82 82),Z2764,Z2764⟩⟩,⟨⟨Z284,Z3749,(R (R Z7292 u18 18) u82 82),Z284⟩,⟨Z1171,(R Z4782 u124 124),Z1171,Z1171⟩,⟨Z2143,(R (R Z5470 u36 36) u100 100),Z2143,Z2143⟩,⟨(R u113 Z2955 113),Z6624,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u26 Z478 26),Z3971,Z7726,(R u26 Z478 26)⟩,⟨Z1390,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1390,Z1390⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z5715 u36 36) u100 100) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨(R u127 Z3165 127),(R Z6874 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,(R (R Z4213 u36 36) u100 100),Z694,Z694⟩,⟨(R u86 Z1541 86),Z5062,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2537 113),(R Z5860 u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),(R Z7087 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z152,Z3595,(R (R Z7230 u18 18) u82 82),Z152⟩,⟨Z980,(R Z4694 u112 112),Z980,Z980⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5258 u36 36) u100 100),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6283,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,(R Z7504 u88 88),(R u79 Z334 79)⟩,⟨(R Z1203 u22 22),(R (R Z4839 u36 36) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2166,(R Z5506 u124 124),Z2166,Z2166⟩,⟨(R Z3012 u124 124),(R Z6700 u110 110),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4042 u124 124),(R Z7844 u110 110),(R u79 Z550 79)⟩,⟨Z1411,(R Z4965 u76 76),Z1411,Z1411⟩,⟨(R Z2344 u110 110),(R (R Z5763 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3208,(R (R Z6908 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4432 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1630,Z5101,Z1630,Z1630⟩,⟨(R Z2593 u82 82),Z5999,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3351,Z7123,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,(R (R Z7178 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z4504,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5149 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2652,Z6095,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z211 1),Z3661,(R (R Z7254 u18 18) u82 82),(R u1 Z211 1)⟩,⟨(R u86 Z1051 86),(R Z4736 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2083,(R Z5305 u124 124),Z2083,Z2083⟩,⟨Z2863,Z6472,Z2863,Z2863⟩⟩,⟨⟨(R u104 Z394 104),Z3856,(R (R Z7553 u88 88) u110 110),(R u104 Z394 104)⟩,⟨(R u26 Z1294 26),Z4886,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2211,(R Z5649 u112 112),Z2211,Z2211⟩,⟨(R Z3068 u124 124),(R (R Z6759 u18 18) u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4110 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1482,(R Z5011 u76 76),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),Z6971,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R (R Z7200 u18 18) u82 82),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4550,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R Z5179 u112 112),Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3716,(R (R (R Z7279 u18 18) u82 82) u110 110),(R Z268 u22 22)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4763,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2130,Z5456,Z2130,Z2130⟩,⟨Z2912,Z6572,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),Z3883,(R Z7648 u110 110),(R u65 Z449 65)⟩,⟨Z1363,(R Z4906 u76 76),Z1363,Z1363⟩,⟨Z2248,(R Z5698 u112 112),Z2248,Z2248⟩,⟨(R u63 Z3126 63),Z6806,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z669,Z4170,Z669,Z669⟩,⟨Z1510,(R (R Z5047 u76 76) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R Z5845 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R (R Z7048 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,(R (R Z7217 u18 18) u82 82),(R u65 Z115 65)⟩,⟨Z961,(R (R Z4588 u36 36) u100 100),Z961,Z961⟩,⟨(R u102 Z1900 102),(R Z5220 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z6219 u18 18) u82 82) u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3760,Z7352,(R u102 Z288 102)⟩,⟨(R Z1179 u88 88),(R (R Z4803 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2147,(R Z5486 u124 124),Z2147,Z2147⟩,⟨Z2965,(R Z6660 u110 110),Z2965,Z2965⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3998,(R Z7744 u110 110),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1395 26),(R (R Z4935 u76 76) u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2295,(R Z5736 u124 124),Z2295,Z2295⟩,⟨Z3182,(R Z6887 u88 88),Z3182,Z3182⟩⟩,⟨⟨Z702,Z4234,Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5069 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),Z5867,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7093 u88 88),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3615,(R (R Z7235 u18 18) u82 82),(R Z164 u36 36)⟩,⟨Z990,(R Z4704 u124 124),Z990,Z990⟩,⟨(R Z2002 u40 40),(R Z5266 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2811 63),Z6320,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3813,(R Z7509 u88 88),(R u79 Z343 79)⟩,⟨(R u26 Z1236 26),(R (R Z4849 u36 36) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2176,(R Z5594 u112 112),Z2176,Z2176⟩,⟨(R Z3016 u90 90),Z6716,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4054 u76 76),Z7852,(R u79 Z557 79)⟩,⟨Z1425,(R (R Z4987 u76 76) u112 112),Z1425,Z1425⟩,⟨Z2351,(R (R Z5767 u36 36) u100 100),Z2351,Z2351⟩,⟨Z3216,(R (R (R Z6913 u18 18) u82 82) u110 110),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z735 15),(R Z4456 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1648,Z5120,Z1648,Z1648⟩,⟨(R u49 Z2597 49),Z6019,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3359,Z7132,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38114 ok38114)
