import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2953117731) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 2953117724) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613965) (lf 1080981566367072342) (lf 1613965) (lf 1613965)) (node (lf 974959) (lf 884824) (lf 974959) (lf 974959))) (node (node (lf 110511187370119) (lf 113260637044800) (lf 110511187370119) (lf 110511187370119)) (node (lf 133603213615283) (lf 113254932512808) (lf 133603213615283) (lf 133603213615283)) (node (lf 778319) (lf 1004400584578973734) (lf 778319) (lf 778319)) (lf 3359007)) (node (node (lf 9731956877) (lf 79173158928400) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023593) (lf 109963645501484) (lf 66524816023593) (lf 66524816023593)) (node (lf 132506789404873) (lf 9395404812) (lf 132506789404873) (lf 132506789404873)) (lf 3457359)) (node (node (lf 1269787) (lf 1080947480969150488) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705568800) (lf 963880283634581558) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846332147) (lf 11409162282) (lf 16846332147) (lf 16846332147)) (lf 3539325))) (node (node (node (lf 1335431) (lf 6442999848) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 117653515894812) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750412305) (lf 122604942393356) (lf 53331750412305) (lf 53331750412305)) (node (lf 2105473) (lf 828755795293700138) (lf 2105473) (lf 2105473))) (node (node (lf 5033517067) (lf 117661167542358) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412501) (lf 100063611633704) (lf 64324987412501) (lf 64324987412501)) (node (lf 1925349) (lf 1099000916571226162) (lf 1925349) (lf 1925349)) (lf 3309867)) (node (node (lf 12013756563) (lf 79170877358096) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 13422510124) (lf 103916399583387) (lf 103916399583387)) (node (lf 16846250187) (lf 6936804511016068513804) (lf 16846250187) (lf 16846250187)) (lf 3391835)) (node (node (lf 221207) (lf 783709906099617816) (lf 221207) (lf 221207)) (node (lf 1646789) (lf 102262903865402) (lf 1646789) (lf 1646789)) (node (lf 13724936101522781798452) (lf 107764488110136) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 109962102702096))) (node (node (node (lf 13221568645) (lf 113262784528428) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 100063611633692) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2007251) (lf 11946156082) (lf 2007251) (lf 2007251)) (node (lf 3227907) (lf 891813887195267128) (lf 3227907) (lf 3227907))) (node (node (lf 24740957888517) (lf 13087015002) (lf 24740957888517) (lf 24740957888517)) (node (lf 93696104730989123407757334) (lf 13422559272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315726437) (lf 14966161488) (lf 7315726437) (lf 7315726437)) (lf 3424567)) (node (node (lf 3691192343) (lf 927851484065415184) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504349) (lf 8322285612) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449731119) (lf 13153894420) (lf 7449731119) (lf 7449731119)) (lf 3178857)) (node (node (lf 1564815) (lf 837753101896597528) (lf 1564815) (lf 1564815)) (node (lf 127008023060679) (lf 8322285632) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528306077785) (lf 12617351228) (lf 66528306077785) (lf 66528306077785)) (lf 109964250251288))) (node (node (node (lf 13355835527) (lf 100066497396790) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 13422559260) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553853078) (lf 778320) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293453) (lf 107759388000324) (lf 3293453) (lf 3293453))) (node (node (lf 11745239183) (lf 684626312492679184) (lf 11745239183) (lf 11745239183)) (node (lf 35737953558581) (lf 8322482216) (lf 35737953558581) (lf 35737953558581)) (node (lf 16040927463) (lf 107761266884616) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 48929945346057) (lf 109961363554328) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685099188) (lf 963880283500363828) (lf 12685099188) (lf 12685099188)) (node (lf 13577380161132323242088) (lf 103365233573926) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539313)) (node (node (lf 352291) (lf 7896134288639582126104) (lf 352291) (lf 352291)) (node (lf 1044945627757707400) (lf 13422755930) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846315707) (lf 134153707094086) (lf 16846315707) (lf 16846315707)) (lf 10939072540)))) (node (node (node (node (lf 548869) (lf 100066497314856) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 113254932480028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 61028331806795) (lf 1826879) (lf 61028331806795) (lf 61028331806795)) (node (lf 2105583) (lf 16375513196) (lf 2105583) (lf 2105583))) (node (node (lf 110511187435657) (lf 13086965824) (lf 110511187435657) (lf 110511187435657)) (node (lf 133603213598867) (lf 131948911886376) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332287299617) (lf 1099000915765919782) (lf 53332287299617) (lf 53332287299617)) (lf 3522847)) (node (node (lf 10805715085) (lf 79169132494864) (lf 10805715085) (lf 10805715085)) (node (lf 101717107974297) (lf 102262634922028) (lf 101717107974297) (lf 101717107974297)) (node (lf 1080992019110461640) (lf 101164465455116) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211601)) (node (node (lf 12550627475) (lf 810731499300421656) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 927841586850152502) (lf 614467) (lf 614467)) (node (lf 16577880243) (lf 134151828045866) (lf 16577880243) (lf 16577880243)) (lf 3473791))) (node (node (node (lf 1597579) (lf 10939760680) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622626) (lf 8053424156) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1513262256791076880) (lf 778260) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8658067521) (lf 7231970447087142141994) (lf 8658067521) (lf 8658067521))) (node (node (lf 11476770955) (lf 13423370364) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299797) (lf 102262903357480) (lf 64325524299797) (lf 64325524299797)) (node (lf 1925351) (lf 1004413780866187334) (lf 1925351) (lf 1925351)) (lf 3506477)) (node (node (lf 15944596496403) (lf 810727102059282448) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260109995) (lf 13422788652) (lf 138001260109995) (lf 138001260109995)) (node (lf 62129722712109) (lf 7231970430594467725324) (lf 62129722712109) (lf 62129722712109)) (lf 3318163)) (node (node (lf 1319067) (lf 7896017195049270280216) (lf 1319067) (lf 1319067)) (node (lf 1876165) (lf 13422559296) (lf 1876165) (lf 1876165)) (node (lf 2023543) (lf 115461069619256) (lf 2023543) (lf 2023543)) (lf 89619862355984))) (node (node (node (lf 1006706695) (lf 13087014956) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723149) (lf 102261024309276) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 12616982588) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 101162318168120) (lf 3293443) (lf 3293443))) (node (node (lf 9887652997286160605188) (lf 131954482479200) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 101717107859607) (lf 113256140750888) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693637) (lf 1098993770618060882) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 10268893331) (lf 109960827437072) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860061) (lf 109962840244270) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175194319) (lf 14093533204) (lf 16175194319) (lf 16175194319)) (lf 3178861)) (node (node (lf 4362346525) (lf 83568924033048) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 963883583377424462) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500640313) (lf 13153992772) (lf 66527500640313) (lf 66527500640313)) (lf 963877532842246168))) (node (node (node (lf 7305658333200028598407) (lf 927848737836482614) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1966254) (lf 117654187327516) (lf 1966254) (lf 1966254)) (node (lf 66526426882073) (lf 1564760) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178773) (lf 945866979670638666) (lf 3178773) (lf 3178773))) (node (node (lf 11745222791) (lf 684626314237509648) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558553) (lf 95665565057068) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040911047) (lf 115457848393736) (lf 16040911047) (lf 16040911047)) (lf 3260741)) (node (node (lf 48930482233353) (lf 83570937004056) (lf 48930482233353) (lf 48930482233353)) (node (lf 1548468) (lf 109963243388980) (lf 1548468) (lf 1548468)) (node (lf 13577380161132188991568) (lf 11140726822) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3252619)) (node (node (lf 1466531) (lf 963853889584152600) (lf 1466531) (lf 1466531)) (node (lf 50033081278475) (lf 13422788704) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727732019261) (lf 127556905664586) (lf 68727732019261) (lf 68727732019261)) (lf 102265520603164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13423108136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 8321826844) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 12818907144) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056431) (lf 846767995316830246) (lf 2056431) (lf 2056431))) (node (node (lf 900803498022609030) (lf 131954482479168) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8929061900174174208146) (lf 98960341893160) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 843877) (lf 1004418177033715754) (lf 843877) (lf 843877)) (lf 3326247)) (node (node (lf 1812111379) (lf 1080943082922639376) (lf 1812111379) (lf 1812111379)) (node (lf 12416614552) (lf 117653516058668) (lf 12416614552) (lf 12416614552)) (node (lf 1925227) (lf 111060070252556) (lf 1925227) (lf 1925227)) (lf 3162451)) (node (node (lf 33537051025429) (lf 109961363685400) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663171) (lf 927843783054721082) (lf 1663171) (lf 1663171)) (node (lf 9224480056519836713138) (lf 108863597101106) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939293760))) (node (node (node (lf 1089541) (lf 98966985670700) (lf 1089541) (lf 1089541)) (node (lf 102816082649227) (lf 95665565057052) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 14966161428) (lf 1728595) (lf 1728595)) (node (lf 8657969249) (lf 846777890921480248) (lf 8657969249) (lf 8657969249))) (node (node (lf 11476885643) (lf 113262784872526) (lf 11476885643) (lf 11476885643)) (node (lf 134702859493557) (lf 6040322088) (lf 134702859493557) (lf 134702859493557)) (node (lf 1990891) (lf 1099000917913403462) (lf 1990891) (lf 1990891)) (lf 3522863)) (node (node (lf 10182728842672787832836) (lf 819734301314039824) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029082) (lf 117653784674348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68726792429613) (lf 1044912086343942156) (lf 68726792429613) (lf 68726792429613)) (lf 3473761)) (node (node (lf 1826977) (lf 819738699360550936) (lf 1826977) (lf 1826977)) (node (lf 47834057990151) (lf 113257751363648) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577880279) (lf 134152767569976) (lf 16577880279) (lf 16577880279)) (lf 107212584583192))) (node (node (node (lf 4764852231) (lf 10939760684) (lf 4764852231) (lf 4764852231)) (node (lf 61026049777679) (lf 13422297116) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215151126) (lf 13153894463) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 1098979471933669432) (lf 3211529) (lf 3211529))) (node (node (lf 1171471) (lf 13087244384) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 117654187327528) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443547845) (lf 76974940848136) (lf 16443547845) (lf 16443547845)) (lf 3522875)) (node (node (lf 12282159251) (lf 79171280388112) (lf 12282159251) (lf 12282159251)) (node (lf 35738221912093) (lf 837768495059386420) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911055) (lf 16375513108) (lf 16040911055) (lf 16040911055)) (lf 3342701)) (node (node (lf 6509830169) (lf 83571205734424) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 113263120449614) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 113643749955258445145505848) (lf 13154222148) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 83569326710808))) (node (node (node (lf 22541666230281) (lf 107214598307894) (lf 22541666230281) (lf 22541666230281)) (node (lf 92487031319406406334308386) (lf 8322285596) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1549304248956297240) (lf 884799) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3326229) (lf 134148203937872) (lf 3326229) (lf 3326229))) (node (node (lf 1187857) (lf 684626316519211024) (lf 1187857) (lf 1187857)) (node (lf 66524279136281) (lf 963869282075574316) (lf 66524279136281) (lf 66524279136281)) (node (lf 15503777959) (lf 134149546344456) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 101715094462601) (lf 819738698689347608) (lf 101715094462601) (lf 101715094462601)) (node (lf 516143) (lf 1080962874132398132) (lf 516143) (lf 516143)) (node (lf 1990771) (lf 11140956198) (lf 1990771) (lf 1990771)) (lf 3506553)) (node (node (lf 56628003282983) (lf 83569326899224) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175328519691862294538) (lf 963883576398102606) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 14020102025499227619436) (lf 720976) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 117660831105052)))) (node (node (node (node (lf 1335429) (lf 10939482152) (lf 1335429) (lf 1335429)) (node (lf 1333122667058085896) (lf 102258474057756) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1071978770998050958) (lf 9396019212) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023615) (lf 91265371340838) (lf 2023615) (lf 2023615))) (node (node (lf 1812045835) (lf 13087244352) (lf 1812045835) (lf 1812045835)) (node (lf 31339638579221) (lf 100059853537320) (lf 31339638579221) (lf 31339638579221)) (node (lf 942183) (lf 1004413779524010034) (lf 942183) (lf 942183)) (lf 3506473)) (node (node (lf 5570256915) (lf 819734300642869264) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 8053588012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315742763) (lf 127552744914956) (lf 7315742763) (lf 7315742763)) (lf 3424599)) (node (node (lf 10478020867438799962124) (lf 83569326522392) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 178125514752004) (lf 102262903406650) (lf 178125514752004) (lf 178125514752004)) (node (lf 68727597867109) (lf 127555295051826) (lf 68727597867109) (lf 68727597867109)) (lf 89619861667856))) (node (node (node (lf 1409392645) (lf 13086752812) (lf 1409392645) (lf 1409392645)) (node (lf 837765199679471754) (lf 98962489376796) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134419) (lf 12819185706) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 7453367412465659838520) (lf 3162371) (lf 3162371))) (node (node (lf 1155085) (lf 117658683899990) (lf 1155085) (lf 1155085)) (node (lf 134153036562613) (lf 8322023464) (lf 134153036562613) (lf 134153036562613)) (node (lf 1990819) (lf 122609640030288) (lf 1990819) (lf 1990819)) (lf 3277107)) (node (node (lf 10182836931263069331460) (lf 109960826978320) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35738222026805) (lf 6443188268) (lf 35738222026805) (lf 35738222026805)) (node (lf 1957999) (lf 11408850964) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 1826971) (lf 819738703118647320) (lf 1826971) (lf 1826971)) (node (lf 12027736550504384708614) (lf 6443188288) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577650871) (lf 12617121852) (lf 16577650871) (lf 16577650871)) (lf 819744752580083736))) (node (node (node (lf 10134560903) (lf 95668451147822) (lf 10134560903) (lf 10134560903)) (node (lf 11745452175) (lf 8053587996) (lf 11745452175) (lf 11745452175)) (node (lf 135804116066455) (lf 14966898758) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522827) (lf 1098981670956761148) (lf 3522827) (lf 3522827))) (node (node (lf 5301723143) (lf 684626310882066448) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651925142) (lf 131948912312360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986815079) (lf 93467615510536) (lf 7986815079) (lf 7986815079)) (lf 3440961)) (node (node (lf 14429905047) (lf 83565836730392) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810925) (lf 1080962874132135988) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129856946281) (lf 7248478228) (lf 62129856946281) (lf 62129856946281)) (lf 3441009)) (node (node (lf 10805780625) (lf 109961364111384) (lf 10805780625) (lf 10805780625)) (node (lf 128106595131529) (lf 117661166927958) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389615707) (lf 115462009143366) (lf 8389615707) (lf 8389615707)) (lf 89620399194136))) (node (node (node (lf 9740061028098951421958) (lf 102265520652346) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 102816619602099) (lf 100059182366760) (lf 102816619602099) (lf 102816619602099)) (node (lf 1826911) (lf 16376127604) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 1098993765584666706) (lf 3375389) (lf 3375389))) (node (node (lf 10035389073414974177288) (lf 837748699420655632) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638497305) (lf 109963377033260) (lf 31339638497305) (lf 31339638497305)) (node (lf 66528037642281) (lf 828737105475076104) (lf 66528037642281) (lf 66528037642281)) (lf 3342663)) (node (node (lf 101165808427158) (lf 927825091356852248) (lf 101165808427158) (lf 101165808427158)) (node (lf 11806208975238779568160) (lf 927841584031465526) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255332435) (lf 103365502009386) (lf 8255332435) (lf 8255332435)) (lf 3375485)) (node (node (lf 56628540137479) (lf 83571205996568) (lf 56628540137479) (lf 56628540137479)) (node (lf 1053955576127045770) (lf 113257751461966) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 14020102025498824900668) (lf 14093582418) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 131952334995484))))) (node (node (node (node (node (lf 90117) (lf 10939105320) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 102258474024988) (lf 127005875364007) (lf 127005875364007)) (node (lf 13557596300) (lf 117656066654294) (lf 13557596300) (lf 13557596300)) (node (lf 115457138689183988937637950) (lf 16375513176) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84122371432581) (lf 113262784528448) (lf 84122371432581) (lf 84122371432581)) (node (lf 133602810945683) (lf 117653515894824) (lf 133602810945683) (lf 133602810945683)) (node (lf 1827031) (lf 1004413778718703654) (lf 1827031) (lf 1827031)) (lf 3408159)) (node (node (lf 9731956873) (lf 79167790317584) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023577) (lf 927843783054671916) (lf 66524816023577) (lf 66524816023577)) (node (lf 132506789388489) (lf 91268860657676) (lf 132506789388489) (lf 132506789388489)) (lf 3490127)) (node (node (lf 3959660571) (lf 83570937102360) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 109963377377334) (lf 1597507) (lf 1597507)) (node (lf 16443662547) (lf 11409227818) (lf 16443662547) (lf 16443662547)) (lf 3359103))) (node (node (node (lf 1597575) (lf 131952334995496) (lf 1597575) (lf 1597575)) (node (lf 25841543503883) (lf 6040158236) (lf 25841543503883) (lf 25841543503883)) (node (lf 62127843434513) (lf 1004418175020449804) (lf 62127843434513) (lf 62127843434513)) (node (lf 8658067577) (lf 8560118005998136262698) (lf 8658067577) (lf 8658067577))) (node (node (lf 80396297311661228071944203) (lf 13423370336) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 33538930286613) (lf 102258876825640) (lf 33538930286613) (lf 33538930286613)) (node (lf 1990885) (lf 1004413779926663224) (lf 1990885) (lf 1990885)) (lf 3326251)) (node (node (lf 14161240211) (lf 79171280011280) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 13422559276) (lf 138001394393259) (lf 138001394393259)) (node (lf 16846250155) (lf 828739303156154380) (lf 16846250155) (lf 16846250155)) (lf 3440987)) (node (node (lf 221199) (lf 810731500105793560) (lf 221199) (lf 221199)) (node (lf 15369576645) (lf 113263120072768) (lf 15369576645) (lf 15369576645)) (node (lf 16443662517) (lf 108863999754296) (lf 16443662517) (lf 16443662517)) (lf 89619862126608))) (node (node (node (lf 13221601413) (lf 117658683621420) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898317) (lf 102258876825628) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443400389) (lf 14966734898) (lf 16443400389) (lf 16443400389)) (node (lf 3252619) (lf 909828287046959160) (lf 3252619) (lf 3252619))) (node (node (lf 9887652990688889487364) (lf 131952334995546) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101717107957927) (lf 131954818023464) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852597349) (lf 134155384815696) (lf 7852597349) (lf 7852597349)) (lf 3473719)) (node (node (lf 5838675991) (lf 963880281084444688) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 131949449314348) (lf 68723570860085) (lf 68723570860085)) (node (lf 110620845065368920025317422) (lf 13288128532) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3211625)) (node (node (lf 8191210140627507527822) (lf 109961363849240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118210990497927) (lf 131949449314368) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528306077753) (lf 134153036005436) (lf 66528306077753) (lf 66528306077753)) (lf 927831143637172248))) (node (node (node (lf 11208417415) (lf 107214598045750) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 131954818023452) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 1826896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326221) (lf 1098986069003436100) (lf 3326221) (lf 3326221))) (node (node (lf 13892722831) (lf 900803498021683216) (lf 13892722831) (lf 13892722831)) (node (lf 31339772813353) (lf 95661806960684) (lf 31339772813353) (lf 31339772813353)) (node (lf 16577798375) (lf 108860778528776) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 31337759285257) (lf 963853888912588824) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685099188) (lf 109963243159604) (lf 12685099188) (lf 12685099188)) (node (lf 13577312605488510992464) (lf 107763280150566) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3178869)) (node (node (lf 417827) (lf 927825092565123096) (lf 417827) (lf 417827)) (node (lf 127556839325832) (lf 13422788698) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846250171) (lf 13556645962) (lf 16846250171) (lf 16846250171)) (lf 10939105308)))) (node (node (node (node (lf 90119) (lf 102265520603176) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 6442778652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523139599) (lf 122608834625599) (lf 44535523139599) (lf 44535523139599)) (node (lf 2105567) (lf 6789167522324991524902) (lf 2105567) (lf 2105567))) (node (node (lf 684626317392527492) (lf 10939531328) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6863008549520194945170) (lf 8053424168) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12987084341976450662432) (lf 1004400584847409194) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3162407)) (node (node (lf 10805715081) (lf 109960826781712) (lf 10805715081) (lf 10805715081)) (node (lf 12416630964) (lf 102262903357484) (lf 12416630964) (lf 12416630964)) (node (lf 128108541542600) (lf 103363488743436) (lf 128108541542600) (lf 128108541542600)) (lf 3244369)) (node (node (lf 12550627467) (lf 819738698689380376) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 8855401025763917086774) (lf 680003) (lf 680003)) (node (lf 16846315731) (lf 101167015591986) (lf 16846315731) (lf 16846315731)) (lf 3506559))) (node (node (node (lf 1335443) (lf 13087244328) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 8321859612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513271052884099088) (lf 1826836) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8658034801) (lf 1044928579018358826) (lf 8658034801) (lf 8658034801))) (node (node (lf 13624254603) (lf 963883580894396494) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447603) (lf 13422297128) (lf 103916265447603) (lf 103916265447603)) (node (lf 1990887) (lf 122608834707526) (lf 1990887) (lf 1990887)) (lf 3359023)) (node (node (lf 15944596496389) (lf 900818891184701456) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001260109979) (lf 113256140750892) (lf 138001260109979) (lf 138001260109979)) (node (lf 68726792478765) (lf 846753701665669132) (lf 68726792478765) (lf 68726792478765)) (lf 3375457)) (node (node (lf 1319063) (lf 810731502253277208) (lf 1319063) (lf 1319063)) (node (lf 1613957) (lf 131954818023488) (lf 1613957) (lf 1613957)) (node (lf 8121147479) (lf 12348751928) (lf 8121147479) (lf 8121147479)) (lf 107212048400400))) (node (node (node (lf 2617319431) (lf 131954482479148) (lf 2617319431) (lf 2617319431)) (node (lf 1351112876580225036) (lf 1080966172666970140) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 48934106587207) (lf 12819333180) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326211) (lf 1098979471933440056) (lf 3326211) (lf 3326211))) (node (node (lf 9731940491) (lf 10939727968) (lf 9731940491) (lf 9731940491)) (node (lf 135802102669479) (lf 1080977167783411752) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564549) (lf 1099000918718709842) (lf 7852564549) (lf 7852564549)) (lf 3440955)) (node (node (lf 10268893319) (lf 109960827469840) (lf 10268893319) (lf 10268893319)) (node (lf 35738221977645) (lf 963880283097710638) (lf 35738221977645) (lf 35738221977645)) (node (lf 16175194287) (lf 720916) (lf 16175194287) (lf 16175194287)) (lf 3195245)) (node (node (lf 6509830173) (lf 83569326686232) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 113263120171086) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 113643749955258445950943288) (lf 115461874925636) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 107212584992792))) (node (node (node (lf 1122313) (lf 963870386754863158) (lf 1122313) (lf 1122313)) (node (lf 16107552912) (lf 117655797940252) (lf 16107552912) (lf 16107552912)) (node (lf 66526963769369) (lf 1826904) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195157) (lf 1098989367538319434) (lf 3195157) (lf 3195157))) (node (node (lf 13892706439) (lf 684626314640162832) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 837768490630152236) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040911015) (lf 9127526408) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 48932092846089) (lf 83571205439512) (lf 48932092846089) (lf 48932092846089)) (node (lf 532543) (lf 963869282746941492) (lf 532543) (lf 532543)) (node (lf 16175194345) (lf 115459861659686) (lf 16175194345) (lf 16175194345)) (lf 3375481)) (node (node (lf 1368103) (lf 8855401009271242670104) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 131954818089072) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 70926889558125) (lf 13556875338) (lf 70926889558125) (lf 70926889558125)) (lf 10939269148)))) (node (node (node (node (lf 1106053) (lf 13423370280) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 95660598984732) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 14966390792) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056415) (lf 891803991590617126) (lf 2056415) (lf 2056415))) (node (node (lf 900803498022609028) (lf 10939727936) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8929061901273685835922) (lf 109963242799144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876645) (lf 122606955724842) (lf 876645) (lf 876645)) (lf 3375401)) (node (node (lf 3422724115) (lf 79172890591248) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 6040322092) (lf 1531963) (lf 1531963)) (node (lf 7449976939) (lf 9395896332) (lf 7449976939) (lf 7449976939)) (lf 3277139)) (node (node (lf 18143888187405) (lf 927825091356885016) (lf 18143888187405) (lf 18143888187405)) (node (lf 1728707) (lf 102261024358458) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 111062620389426) (lf 2007157) (lf 2007157)) (lf 10939482179))) (node (node (node (lf 872488965) (lf 100066497314860) (lf 872488965) (lf 872488965)) (node (lf 129205167055019) (lf 837768490630152220) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618214931) (lf 12819152934) (lf 50033618214931) (lf 50033618214931)) (node (lf 8657969217) (lf 8560136028093227171896) (lf 8657969217) (lf 8657969217))) (node (node (lf 13624369291) (lf 117660831137878) (lf 13624369291) (lf 13624369291)) (node (lf 103366442524850) (lf 6442975272) (lf 103366442524850) (lf 103366442524850)) (node (lf 1925315) (lf 1004418179181199434) (lf 1925315) (lf 1925315)) (lf 3162419)) (node (node (lf 10182836931263069331474) (lf 819734305072136208) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9224227824150619963546) (lf 117654187327532) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13429788193594314408036) (lf 1098955282677694476) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490145)) (node (node (lf 1269911) (lf 900819991233216536) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 113258019799104) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577880247) (lf 107764756545596) (lf 16577880247) (lf 16577880247)) (lf 89620398571544))) (node (node (node (lf 4764917767) (lf 95668450885678) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 113254932676636) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215052822) (lf 13154902084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260681) (lf 882808886426894396) (lf 3260681) (lf 3260681))) (node (node (lf 3154255887) (lf 131952335093872) (lf 3154255887) (lf 3154255887)) (node (lf 135801968320663) (lf 117655797940264) (lf 135801968320663) (lf 135801968320663)) (node (lf 134155989721284) (lf 9126969352) (lf 134155989721284) (lf 134155989721284)) (lf 3350935)) (node (node (lf 14429642899) (lf 79172891000848) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311917) (lf 109963242897460) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911023) (lf 882806686598234132) (lf 16040911023) (lf 16040911023)) (lf 3211631)) (node (node (lf 4362346513) (lf 927851484602286104) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147973) (lf 117661166682198) (lf 128106595147973) (lf 128106595147973)) (node (lf 113643749955257345633878072) (lf 134153572876356) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 107212585041944))) (node (node (node (lf 9739988966106397196292) (lf 100066497855542) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92487031301390908245950482) (lf 8322482204) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12765570287405265141786) (lf 1564780) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375385) (lf 127550597431376) (lf 3375385) (lf 3375385))) (node (node (lf 44531361898509) (lf 79167521783824) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953542185) (lf 98962489376812) (lf 35737953542185) (lf 35737953542185)) (node (lf 1908841) (lf 7231952413996934955016) (lf 1908841) (lf 1908841)) (lf 3227975)) (node (node (lf 101715631349897) (lf 837753097467265048) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564859) (lf 98964368785460) (lf 1564859) (lf 1564859)) (node (lf 7986913395) (lf 134151559610406) (lf 7986913395) (lf 7986913395)) (lf 3539321)) (node (node (lf 30239321546759) (lf 83570937511960) (lf 30239321546759) (lf 30239321546759)) (node (lf 15772278987) (lf 8855401038958056620110) (lf 15772278987) (lf 15772278987)) (node (lf 114852675792889672658419772) (lf 15570108496) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 10939482140)))) (node (node (node (node (lf 1597573) (lf 13086965800) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378440712) (lf 4295327772) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998018190) (lf 14966423564) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1958111) (lf 91266713583654) (lf 1958111) (lf 1958111))) (node (node (lf 2885787659) (lf 113263120769102) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864371) (lf 109963377033256) (lf 64325255864371) (lf 64325255864371)) (node (lf 942187) (lf 122607492530226) (lf 942187) (lf 942187)) (lf 3162411)) (node (node (lf 5570453523) (lf 837748699420786704) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 8322023468) (lf 103916399648939) (lf 103916399648939)) (node (lf 7181262891) (lf 9396125708) (lf 7181262891) (lf 7181262891)) (lf 3211609)) (node (node (lf 270363) (lf 1080947480969183256) (lf 270363) (lf 270363)) (node (lf 1459221259480481796) (lf 109963646042170) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727597867061) (lf 11946262578) (lf 68727597867061) (lf 68727597867061)) (lf 89619861700624))) (node (node (node (lf 4630618117) (lf 13423108140) (lf 4630618117) (lf 4630618117)) (node (lf 1053944579064422562) (lf 98964099989532) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16309182611) (lf 11409285162) (lf 16309182611) (lf 16309182611)) (node (lf 3187075) (lf 882806687403638840) (lf 3187075) (lf 3187075))) (node (node (lf 24740957888523) (lf 117660831383638) (lf 24740957888523) (lf 24740957888523)) (node (lf 1499191) (lf 113263120072744) (lf 1499191) (lf 1499191)) (node (lf 1597603) (lf 14965997648) (lf 1597603) (lf 1597603)) (lf 3309875)) (node (node (lf 1237015) (lf 79171280175120) (lf 1237015) (lf 1237015)) (node (lf 35738222026797) (lf 8053801004) (lf 35738222026797) (lf 35738222026797)) (node (lf 7584211047) (lf 11945787412) (lf 7584211047) (lf 7584211047)) (lf 3260771)) (node (node (lf 1237135) (lf 837753097870065688) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 8053801024) (lf 118211393167559) (lf 118211393167559)) (node (lf 1112522164304265398) (lf 115461338054716) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 837759151089598488))) (node (node (node (lf 11208302727) (lf 107214061436974) (lf 11208302727) (lf 11208302727)) (node (lf 16040452267) (lf 8322023452) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951430) (lf 13556768842) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178765) (lf 9003056046445689634876) (lf 3178765) (lf 3178765))) (node (node (lf 5301985295) (lf 684626311150501904) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 8053850152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274567) (lf 97865662087176) (lf 7047274567) (lf 7047274567)) (lf 3473729)) (node (node (lf 7896026202252887867526) (lf 819738698689249304) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570810909) (lf 98964100087860) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129856946257) (lf 93469628776486) (lf 62129856946257) (lf 62129856946257)) (lf 3457393)) (node (node (lf 10805772432) (lf 1080973871933161496) (lf 10805772432) (lf 10805772432)) (node (lf 127556839325892) (lf 117661166960726) (lf 127556839325892) (lf 127556839325892)) (node (lf 8389615675) (lf 13288276038) (lf 8389615675) (lf 8389615675)) (lf 83570937323544))) (node (node (node (lf 9740061028098951421956) (lf 102265520865338) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 100617462112403) (lf 102258474057768) (lf 100617462112403) (lf 100617462112403)) (node (lf 794719) (lf 16375513183) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 127550597431384) (lf 3391773) (lf 3391773))) (node (node (lf 10035389081661512728588) (lf 79169132396560) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524279119913) (lf 100062001020972) (lf 66524279119913) (lf 66524279119913)) (node (lf 13282196226605860044900) (lf 9002839845076273135624) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162443)) (node (node (lf 101165338640520) (lf 963853888912687128) (lf 101165338640520) (lf 101165338640520)) (node (lf 11806492703664705601592) (lf 100062001102902) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255332403) (lf 107763548586026) (lf 8255332403) (lf 8255332403)) (lf 3391869)) (node (node (lf 88859811084653856798556166) (lf 1080947481506611224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663173) (lf 117654187360342) (lf 1663173) (lf 1663173)) (node (lf 1056887) (lf 14093746258) (lf 1056887) (lf 1056887)) (lf 13087211548))))) (node (node (node (node (node (lf 155653) (lf 4496654376) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 4295295004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 131949449314400) (lf 1695823) (lf 1695823)) (node (lf 2105595) (lf 15570141288) (lf 2105595) (lf 2105595))) (node (node (lf 110510650499205) (lf 117658683621440) (lf 110510650499205) (lf 110510650499205)) (node (lf 102816619585683) (lf 6040158248) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827023) (lf 1004418176765280294) (lf 1827023) (lf 1827023)) (lf 3473695)) (node (node (lf 88520417976457) (lf 810727101253877776) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279021593) (lf 102261024309292) (lf 66524279021593) (lf 66524279021593)) (node (lf 1080992019110461640) (lf 93467883945996) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539279)) (node (node (lf 6107144219) (lf 83571205537816) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 1080973873946427446) (lf 565315) (lf 565315)) (node (lf 16443662515) (lf 127554758180906) (lf 16443662515) (lf 16443662515)) (lf 3383707))) (node (node (node (lf 1204363) (lf 10939727912) (lf 1204363) (lf 1204363)) (node (lf 58827026571307) (lf 6442811420) (lf 58827026571307) (lf 58827026571307)) (node (lf 62128917192721) (lf 1099000914021089292) (lf 62128917192721) (lf 62128917192721)) (node (lf 8658067569) (lf 828755797172748330) (lf 8658067569) (lf 8658067569))) (node (node (lf 9597722763) (lf 131954818441328) (lf 9597722763) (lf 9597722763)) (node (lf 64325524332597) (lf 109963645501480) (lf 64325524332597) (lf 64325524332597)) (node (lf 1876163) (lf 101161445752888) (lf 1876163) (lf 1876163)) (lf 3391789)) (node (node (lf 14161436819) (lf 79172890624016) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393243) (lf 131954818023468) (lf 138001394393243) (lf 138001394393243)) (node (lf 15772246187) (lf 8560117989505461846028) (lf 15772246187) (lf 15772246187)) (lf 3490139)) (node (node (lf 188431) (lf 900818891721572376) (lf 188431) (lf 188431)) (node (lf 15369576645) (lf 117661166649408) (lf 15369576645) (lf 15369576645)) (node (lf 16443547829) (lf 111063023042616) (lf 16443547829) (lf 16443547829)) (lf 107212048171024))) (node (node (node (lf 107761535877253) (lf 10939482156) (lf 107761535877253) (lf 107761535877253)) (node (lf 59927477723179) (lf 109963645501468) (lf 59927477723179) (lf 59927477723179)) (node (lf 2007237) (lf 12819300408) (lf 2007237) (lf 2007237)) (node (lf 3260675) (lf 101160975990840) (lf 3260675) (lf 3260675))) (node (node (lf 9887652997286160605194) (lf 13087211610) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 101717107957911) (lf 13422755880) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047258181) (lf 122609640079442) (lf 7047258181) (lf 7047258181)) (lf 3326265)) (node (node (lf 3691175943) (lf 109960827191312) (lf 3691175943) (lf 3691175943)) (node (lf 33539064438813) (lf 131949717749804) (lf 33539064438813) (lf 33539064438813)) (node (lf 16175194347) (lf 13556596756) (lf 16175194347) (lf 16175194347)) (lf 3260777)) (node (node (lf 2214830105) (lf 927825091357048856) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 131949717749824) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528305946681) (lf 108864805060676) (lf 66528305946681) (lf 66528305946681)) (lf 927848735823216664))) (node (node (node (lf 13355901063) (lf 109963377926198) (lf 13355901063) (lf 13355901063)) (node (lf 16174669969) (lf 13422755868) (lf 16174669969) (lf 16174669969)) (node (lf 66526963769431) (lf 14094426194) (lf 66526963769431) (lf 66526963769431)) (node (lf 3457297) (lf 909835983628353606) (lf 3457297) (lf 3457297))) (node (node (lf 11745222795) (lf 7600743184681767469072) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136309) (lf 109962840096812) (lf 66524279136309) (lf 66524279136309)) (node (lf 15638257863) (lf 111059801817096) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 48929945329673) (lf 83568923738136) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548474) (lf 1080973873812209716) (lf 1548474) (lf 1548474)) (node (lf 13577380161132323242064) (lf 108862791794726) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3277173)) (node (node (lf 1368227) (lf 927825094175735832) (lf 1368227) (lf 1368227)) (node (lf 127556839309448) (lf 131954818023520) (lf 127556839309448) (lf 127556839309448)) (node (lf 138004951548090) (lf 115462277578826) (lf 138004951548090) (lf 138004951548090)) (lf 95668450738204)))) (node (node (node (node (lf 155655) (lf 10939269160) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 131948911853596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806791) (lf 122604673466376) (lf 61028331806791) (lf 61028331806791)) (node (lf 2105535) (lf 828753596807315494) (lf 2105535) (lf 2105535))) (node (node (lf 900799099506311300) (lf 13087014976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061901273753084066) (lf 8321859624) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12987084341976450596896) (lf 828755794152849450) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3211559)) (node (node (lf 720655664502898824) (lf 927820693310341136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717040857240) (lf 13422297132) (lf 101717040857240) (lf 101717040857240)) (node (lf 131957033582792) (lf 107761535320076) (lf 131957033582792) (lf 131957033582792)) (lf 3293521)) (node (node (lf 102264984453258) (lf 837753097467297816) (lf 102264984453258) (lf 102264984453258)) (node (lf 1614019) (lf 100063611977782) (lf 1614019) (lf 1614019)) (node (lf 16846315699) (lf 103366038880306) (lf 16846315699) (lf 16846315699)) (lf 3539327))) (node (node (node (lf 1597587) (lf 95668450738220) (lf 1597587) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 95661806960668) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12396716473473078771728) (lf 122608700391444) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8658034785) (lf 7748479285549995622450) (lf 8658034785) (lf 8658034785))) (node (node (lf 11476787339) (lf 113262784675918) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025331) (lf 113254932676648) (lf 134702591025331) (lf 134702591025331)) (node (lf 1892547) (lf 1004418178912763974) (lf 1892547) (lf 1892547)) (lf 3408175)) (node (node (lf 29139004497941) (lf 810727103804112912) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010609527555859234970) (lf 113257751363628) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 62129722662957) (lf 9002857861673805905932) (lf 62129722662957) (lf 62129722662957)) (lf 3408225)) (node (node (lf 1319055) (lf 8855247886883911794712) (lf 1319055) (lf 1319055)) (node (lf 15369543813) (lf 13422755904) (lf 15369543813) (lf 15369543813)) (node (lf 8121147447) (lf 127555697705016) (lf 8121147447) (lf 8121147447)) (lf 107212584484888))) (node (node (node (lf 4764803079) (lf 8053424163) (lf 4764803079) (lf 4764803079)) (node (lf 1351139265865949196) (lf 102262634922012) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 48934106587159) (lf 12617244732) (lf 48934106587159) (lf 48934106587159)) (node (lf 3350935) (lf 1044936275599753272) (lf 3350935) (lf 3350935))) (node (node (lf 9731940485) (lf 13087211616) (lf 9731940485) (lf 9731940485)) (node (lf 135802102669463) (lf 113257751363624) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443580645) (lf 134155384815704) (lf 16443580645) (lf 16443580645)) (lf 3473723)) (node (node (lf 12282175639) (lf 963849491537641488) (lf 12282175639) (lf 12282175639)) (node (lf 35738221977629) (lf 900819993112264756) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040943823) (lf 15570108436) (lf 16040943823) (lf 16040943823)) (lf 3244397)) (node (node (lf 2214797329) (lf 1080947480969347096) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 113263120220238) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 113643749955258445950812216) (lf 13154058308) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 83569326448664))) (node (node (node (lf 22541666164743) (lf 100066497609782) (lf 22541666164743) (lf 22541666164743)) (node (lf 1966224) (lf 6443188252) (lf 1966224) (lf 1966224)) (node (lf 1549291054346977304) (lf 15570108511) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3277077) (lf 115455969345616) (lf 3277077) (lf 3277077))) (node (node (lf 13892968591) (lf 8855121781696298680336) (lf 13892968591) (lf 13892968591)) (node (lf 31339772715033) (lf 98960341893164) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577781959) (lf 127552476479496) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 84628054252200188107210772) (lf 83565836828696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516155) (lf 98962489688116) (lf 516155) (lf 516155)) (node (lf 17248952553) (lf 11140792358) (lf 17248952553) (lf 17248952553)) (lf 3424633)) (node (node (lf 30239724216359) (lf 963853891194765336) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 131954818121840) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 70926889492541) (lf 134153975529546) (lf 70926889492541) (lf 70926889492541)) (lf 13086752796)))) (node (node (node (node (lf 1138821) (lf 113260637044776) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 98959536521244) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998051014) (lf 1004410478170505224) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023663) (lf 909818390100131878) (lf 2023663) (lf 2023663))) (node (node (lf 1138699) (lf 13087211584) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 927840484519739432) (lf 1482805) (lf 1482805)) (node (lf 942181) (lf 1099000916034355242) (lf 942181) (lf 942181)) (lf 3424553)) (node (node (lf 5570207763) (lf 79173159026704) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 6442975276) (lf 33539064487979) (lf 33539064487979)) (node (lf 8255283307) (lf 115458116829196) (lf 8255283307) (lf 8255283307)) (lf 3342675)) (node (node (lf 33537050976269) (lf 963853888912719896) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 1080966172667019322) (lf 1613893) (lf 1613893)) (node (lf 68727597867123) (lf 11946033202) (lf 68727597867123) (lf 68727597867123)) (lf 13087014947))) (node (node (node (lf 1409359877) (lf 102265520603180) (lf 1409359877) (lf 1409359877)) (node (lf 129204361715851) (lf 98960341893148) (lf 129204361715851) (lf 129204361715851)) (node (lf 12470512451469747699730) (lf 14966636582) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8657838145) (lf 846777892263657528) (lf 8657838145) (lf 8657838145))) (node (node (lf 13624500363) (lf 117658683703382) (lf 13624500363) (lf 13624500363)) (node (lf 134152768102578) (lf 131948912050216) (lf 134152768102578) (lf 134152768102578)) (node (lf 1925283) (lf 122609103208522) (lf 1925283) (lf 1925283)) (lf 3195187)) (node (node (lf 10182836929063844724740) (lf 837748699823554576) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227823600260169882) (lf 117655797940268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13429734148749317144620) (lf 9003056020057410568204) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3514795)) (node (node (lf 1269903) (lf 7600878297068635340824) (lf 1269903) (lf 1269903)) (node (lf 12027664488512300269574) (lf 117654187327552) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781975) (lf 108864268189756) (lf 16577781975) (lf 16577781975)) (lf 107212584615960))) (node (node (node (lf 4765048839) (lf 107214061174830) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 6442975260) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116164807) (lf 13154115652) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293449) (lf 882808888305942588) (lf 3293449) (lf 3293449))) (node (node (lf 5301739535) (lf 13087244408) (lf 5301739535) (lf 5301739535)) (node (lf 7010591510958326464662) (lf 117656066375720) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892455) (lf 74774038609928) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 12282159239) (lf 79172891050000) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 927840484519837748) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040714415) (lf 101162317971476) (lf 16040714415) (lf 16040714415)) (lf 3285391)) (node (node (lf 6509830161) (lf 963880281621315608) (lf 6509830161) (lf 6509830161)) (node (lf 110514274869385) (lf 117661166731350) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056315) (lf 111063962566726) (lf 2056315) (lf 2056315)) (lf 1080971123154092056))) (node (node (node (lf 9740061023700435124228) (lf 100066497888310) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92487031319405306755432466) (lf 95660598984744) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12765696389844703002650) (lf 884831) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3424537) (lf 1099005860212703312) (lf 3424537) (lf 3424537))) (node (node (lf 44531361882121) (lf 79167790219280) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953542169) (lf 98964368425004) (lf 35737953542169) (lf 35737953542169)) (node (lf 66528037642343) (lf 828737103596027912) (lf 66528037642343) (lf 66528037642343)) (lf 3260743)) (node (node (lf 828750302635278472) (lf 83567179005976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564855) (lf 98964368982068) (lf 1564855) (lf 1564855)) (node (lf 7852679251) (lf 97867943788586) (lf 7852679251) (lf 7852679251)) (lf 3187075)) (node (node (lf 56628540153895) (lf 1080947480969609240) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893197963) (lf 963883578008715342) (lf 13893197963) (lf 13893197963)) (node (lf 14020102025499227619388) (lf 884816) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 10939531292)))) (node (node (node (node (lf 1138823) (lf 6442778659) (lf 1138823) (lf 1138823)) (node (lf 1333122668064743432) (lf 13422133276) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 8781650092016033906830) (lf 1004400582834143244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958079) (lf 6936804527508742930474) (lf 1958079) (lf 1958079))) (node (node (lf 5033271307) (lf 113263121031246) (lf 5033271307) (lf 5033271307)) (node (lf 33538661834773) (lf 927841584031383592) (lf 33538661834773) (lf 33538661834773)) (node (lf 106994141370981130044981282) (lf 1004418177570586674) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244331)) (node (node (lf 12013723795) (lf 79169132527632) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 113263120072748) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040943819) (lf 134149814779916) (lf 16040943819) (lf 16040943819)) (lf 3277145)) (node (node (lf 270351) (lf 83570937135128) (lf 270351) (lf 270351)) (node (lf 1459221259480481796) (lf 102262635184186) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 112434676557187077582389300) (lf 134152364916786) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 107212047745040))) (node (node (node (lf 4630683653) (lf 13423370284) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981793255562) (lf 98964368424988) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089988771729391762) (lf 14966669354) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3195139) (lf 8560172056890246201400) (lf 3195139) (lf 3195139))) (node (node (lf 15944059559941) (lf 117660831416406) (lf 15944059559941) (lf 15944059559941)) (node (lf 30239992635415) (lf 117661166649384) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929278100447367282850) (lf 127550328922192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326259)) (node (node (lf 1677910035) (lf 79172890787856) (lf 1677910035) (lf 1677910035)) (node (lf 35738222026781) (lf 131948912312364) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584211023) (lf 12348489748) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 1564823) (lf 837753100017549336) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 131948912312384) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528440295513) (lf 12617187388) (lf 66528440295513) (lf 66528440295513)) (lf 89620398735384))) (node (node (node (lf 13355786375) (lf 95668451377198) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 113263120072732) (lf 11745419407) (lf 11745419407)) (node (lf 999917328870719638) (lf 14966931530) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195149) (lf 107759387934788) (lf 3195149) (lf 3195149))) (node (node (lf 9731956875) (lf 6641512492847125954576) (lf 9731956875) (lf 9731956875)) (node (lf 9076653868811560468630) (lf 8322285608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274535) (lf 101164197019656) (lf 7047274535) (lf 7047274535)) (lf 3506497)) (node (node (lf 1253401) (lf 837753097467166744) (lf 1253401) (lf 1253401)) (node (lf 68723570745373) (lf 98964368523316) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129722695761) (lf 97867675353126) (lf 62129722695761) (lf 62129722695761)) (lf 3482023)) (node (node (lf 1335331) (lf 109961364307992) (lf 1335331) (lf 1335331)) (node (lf 110514207752328) (lf 13422559322) (lf 110514207752328) (lf 110514207752328)) (node (lf 8255332443) (lf 127556637229126) (lf 8255332443) (lf 8255332443)) (lf 107212585238552))) (node (node (node (lf 84122371432583) (lf 102265521111098) (lf 84122371432583) (lf 84122371432583)) (node (lf 133602945179827) (lf 4295327784) (lf 133602945179827) (lf 133602945179827)) (node (lf 778331) (lf 16376389748) (lf 778331) (lf 778331)) (node (lf 3490077) (lf 134148204101720) (lf 3490077) (lf 3490077))) (node (node (lf 10035389081661512728584) (lf 109960826683408) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 66524279119897) (lf 100063611633708) (lf 66524279119897) (lf 66524279119897)) (node (lf 13282160193960349040680) (lf 74774039166984) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195211)) (node (node (lf 828750302635278472) (lf 83568923836440) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 96718788228421268288241696) (lf 100063611715638) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7718199347) (lf 108863060230186) (lf 7718199347) (lf 7718199347)) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 1080947481775046680) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624713357) (lf 1080981565830070358) (lf 13624713357) (lf 13624713357)) (node (lf 1056879) (lf 134154512400466) (lf 1056879) (lf 1056879)) (lf 10939760668))))) (node (node (node (node (node (lf 286725) (lf 95668450738216) (lf 286725) (lf 286725)) (node (lf 1035927981531652258) (lf 13422100508) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535523139655) (lf 8322482272) (lf 44535523139655) (lf 44535523139655)) (node (lf 2105591) (lf 134155988795496) (lf 2105591) (lf 2105591))) (node (node (lf 110511187370117) (lf 117660831105088) (lf 110511187370117) (lf 110511187370117)) (node (lf 133603213631667) (lf 6442811432) (lf 133603213631667) (lf 133603213631667)) (node (lf 70925010280529) (lf 122606687289382) (lf 70925010280529) (lf 70925010280529)) (lf 3490079)) (node (node (lf 9731940489) (lf 819734300642836496) (lf 9731940489) (lf 9731940489)) (node (lf 94300641436780481776877592) (lf 1080966172666970156) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 131957033582820) (lf 97865930522636) (lf 131957033582820) (lf 131957033582820)) (lf 3178833)) (node (node (lf 6107389979) (lf 783709901133545496) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 109963377573942) (lf 581699) (lf 581699)) (node (lf 16577880275) (lf 11409391658) (lf 16577880275) (lf 16577880275)) (lf 3408255))) (node (node (node (lf 1335435) (lf 13087211560) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 131948911886364) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513271053890756686) (lf 1564692) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8658067553) (lf 9002839863767970807850) (lf 8658067553) (lf 8658067553))) (node (node (lf 10403029131) (lf 13423370360) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864341) (lf 102262634922024) (lf 64325255864341) (lf 64325255864341)) (node (lf 1876131) (lf 1004418177973239864) (lf 1876131) (lf 1876131)) (lf 3457325)) (node (node (lf 945853788618670227) (lf 79173159059472) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 102816351084699) (lf 13422755884) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126030764498567338) (lf 9002839847275296391180) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3539291)) (node (node (lf 86441664369572614215221262) (lf 7600869289869380583448) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490495621) (lf 13422510144) (lf 13490495621) (lf 13490495621)) (node (lf 134706416615604) (lf 12348686392) (lf 134706416615604) (lf 134706416615604)) (lf 107212048367632))) (node (node (node (lf 1105927) (lf 10939531308) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 927843783054671900) (lf 59926403964941) (lf 59926403964941)) (node (lf 16376283332) (lf 14966784056) (lf 16376283332) (lf 16376283332)) (node (lf 3285391) (lf 1044936275599687736) (lf 3285391) (lf 3285391))) (node (node (lf 9887652997285959254020) (lf 10939760730) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 135802102669491) (lf 13422788648) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852630117) (lf 122609640243282) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 5838921751) (lf 109960827240464) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860077) (lf 8322482220) (lf 68723570860077) (lf 68723570860077)) (node (lf 16175194343) (lf 655380) (lf 16175194343) (lf 16175194343)) (lf 3309929)) (node (node (lf 2214830097) (lf 963853888912883736) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 8322482240) (lf 118211393151111) (lf 118211393151111)) (node (lf 70926621024345) (lf 111063828348996) (lf 70926621024345) (lf 70926621024345)) (lf 963859940656201752))) (node (node (node (lf 13356032135) (lf 927841589735833654) (lf 13356032135) (lf 13356032135)) (node (lf 1425552) (lf 13422788636) (lf 1425552) (lf 1425552)) (node (lf 53332287348761) (lf 14966997074) (lf 53332287348761) (lf 53332287348761)) (node (lf 3490065) (lf 945864780647383110) (lf 3490065) (lf 3490065))) (node (node (lf 13892706443) (lf 7895891089861657165840) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558569) (lf 95663954444332) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638257831) (lf 9127460872) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 48932092846101) (lf 83569326391320) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685099188) (lf 109963243356212) (lf 12685099188) (lf 12685099188)) (node (lf 13577380161132323209296) (lf 111061815083046) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3309941)) (node (node (lf 1400995) (lf 927825094444171288) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 13422755936) (lf 1663051) (lf 1663051)) (node (lf 68727732084845) (lf 13556711498) (lf 68727732084845) (lf 68727732084845)) (lf 100066497314844)))) (node (node (node (node (lf 155659) (lf 13086752808) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 8053391388) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523106831) (lf 9127321608) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056439) (lf 828753598149492774) (lf 2056439) (lf 2056439))) (node (node (lf 900803497552822404) (lf 131952334995520) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8929043885775664726162) (lf 109962840096808) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 106390194929471083827036192) (lf 860288695306485802) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3309863)) (node (node (lf 1204243) (lf 79171279978512) (lf 1204243) (lf 1204243)) (node (lf 12416630936) (lf 113254932676652) (lf 12416630936) (lf 12416630936)) (node (lf 131957033566408) (lf 108861046964236) (lf 131957033566408) (lf 131957033566408)) (lf 3342673)) (node (node (lf 15944730714125) (lf 83567179038744) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 109963645550650) (lf 1630403) (lf 1630403)) (node (lf 16309182643) (lf 107764085456946) (lf 16309182643) (lf 16309182643)) (lf 10939293724))) (node (node (node (lf 7158066364012550996100) (lf 107214061027372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 109962840096796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1513271053890756624) (lf 14965932052) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8658034753) (lf 7231970454783723536440) (lf 8658034753) (lf 8658034753))) (node (node (lf 13624270987) (lf 113260637388878) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460787) (lf 117653516058664) (lf 134702859460787) (lf 134702859460787)) (node (lf 1892515) (lf 122608834773062) (lf 1892515) (lf 1892515)) (lf 3457327)) (node (node (lf 29139004465157) (lf 810727106085814288) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224227824150620029098) (lf 113258019799084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68727060930605) (lf 945832894810177548) (lf 68727060930605) (lf 68727060930605)) (lf 3440993)) (node (node (lf 1564833) (lf 810731504132325400) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 13422788672) (lf 1630279) (lf 1630279)) (node (lf 7986667575) (lf 12348915768) (lf 7986667575) (lf 7986667575)) (lf 89620398538776))) (node (node (node (lf 2617368583) (lf 10939727916) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 102262903357468) (lf 1433647) (lf 1433647)) (node (lf 103366625961301253300994070) (lf 14966816828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3178761) (lf 1044936275868319800) (lf 3178761) (lf 3178761))) (node (node (lf 79174300680324) (lf 10939760736) (lf 79174300680324) (lf 79174300680324)) (node (lf 100617327796375) (lf 113258019799080) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638241477) (lf 134155384815724) (lf 15638241477) (lf 15638241477)) (lf 3506491)) (node (node (lf 14429659287) (lf 963849493148254224) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311925) (lf 7600896326860307644468) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943791) (lf 884756) (lf 16040943791) (lf 16040943791)) (lf 3309933)) (node (node (lf 4362346521) (lf 83570937298968) (lf 4362346521) (lf 4362346521)) (node (lf 8486466154191170060422) (lf 113263120416846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 113643491687329514818043960) (lf 127556503011396) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 89620398997528))) (node (node (node (lf 22541129293829) (lf 100066497658934) (lf 22541129293829) (lf 22541129293829)) (node (lf 1466419) (lf 8053850140) (lf 1466419) (lf 1466419)) (node (lf 1549304248486510616) (lf 15571083368) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3293461) (lf 127550328864848) (lf 3293461) (lf 3293461))) (node (node (lf 7600842263877932630150) (lf 684626316250775568) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136297) (lf 109963242799148) (lf 66524279136297) (lf 66524279136297)) (node (lf 16577781927) (lf 9127690248) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 84628054252200188107210760) (lf 810731499300388888) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516151) (lf 98964100300852) (lf 516151) (lf 516151)) (node (lf 140753663541480) (lf 127554489745446) (lf 140753663541480) (lf 140753663541480)) (lf 3449251)) (node (node (lf 25841275035655) (lf 963853891463200792) (lf 25841275035655) (lf 25841275035655)) (node (lf 12175328513094792527882) (lf 13422788728) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727329366077) (lf 14093533264) (lf 68727329366077) (lf 68727329366077)) (lf 113260637044764)))) (node (node (node (node (lf 1204357) (lf 117660831105064) (lf 1204357) (lf 1204357)) (node (lf 1333122668064743462) (lf 100059182366748) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 999912930287337614) (lf 12818939916) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023647) (lf 909818391442309158) (lf 2023647) (lf 2023647))) (node (node (lf 1006739467) (lf 10939760704) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286643) (lf 98962489376808) (lf 33538930286643) (lf 33538930286643)) (node (lf 876647) (lf 1004411580500721714) (lf 876647) (lf 876647)) (lf 3457321)) (node (node (lf 5570224147) (lf 810727101253910544) (lf 5570224147) (lf 5570224147)) (node (lf 94905178124558541550665754) (lf 131948912050220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742795) (lf 9395961868) (lf 7315742795) (lf 7315742795)) (lf 3359063)) (node (node (lf 10478020867438799962132) (lf 83568923869208) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 178127595151426) (lf 102262634971194) (lf 178127595151426) (lf 178127595151426)) (node (lf 68727329415221) (lf 11946098738) (lf 68727329415221) (lf 68727329415221)) (lf 89619861569552))) (node (node (node (lf 4630585349) (lf 10939269164) (lf 4630585349) (lf 4630585349)) (node (lf 129205167022219) (lf 927840484519739420) (lf 129205167022219) (lf 129205167022219)) (node (lf 16309215443) (lf 11409023018) (lf 16309215443) (lf 16309215443)) (node (lf 2105584) (lf 9002857885863061717048) (lf 2105584) (lf 2105584))) (node (node (lf 7453250302387237781643) (lf 117660831187030) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134153036538034) (lf 8053588008) (lf 134153036538034) (lf 134153036538034)) (node (lf 1990851) (lf 1099000918181838922) (lf 1990851) (lf 1990851)) (lf 3227955)) (node (node (lf 10182836931262867980292) (lf 837748703850086416) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1548349) (lf 117656066375724) (lf 1548349) (lf 1548349)) (node (lf 13429788191944845590572) (lf 11140382740) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539297)) (node (node (lf 1564827) (lf 819738701508034584) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 117655797940288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781943) (lf 111063291478076) (lf 16577781943) (lf 16577781943)) (lf 810737553325326360))) (node (node (node (lf 9597689991) (lf 95668451098670) (lf 9597689991) (lf 9597689991)) (node (lf 11745452199) (lf 131948912050204) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 14966882372) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 1044938474623008828) (lf 3326217) (lf 3326217))) (node (node (lf 5301723147) (lf 684626310076760080) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925158) (lf 8053801000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7449944167) (lf 91268592222216) (lf 7449944167) (lf 7449944167)) (lf 3408193)) (node (node (lf 14429642887) (lf 83565568294936) (lf 14429642887) (lf 14429642887)) (node (lf 33538661785629) (lf 98962489475124) (lf 33538661785629) (lf 33538661785629)) (node (lf 1974385) (lf 111057922768916) (lf 1974385) (lf 1974385)) (lf 3375473)) (node (node (lf 6510092321) (lf 109961364062232) (lf 6510092321) (lf 6510092321)) (node (lf 128106595147913) (lf 1080981571735781462) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389615731) (lf 13288210502) (lf 8389615731) (lf 8389615731)) (lf 83570937061400))) (node (node (node (lf 9740061028098481635332) (lf 107214598537270) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92487031319406406267060242) (lf 98959536521256) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12765696389844702937114) (lf 1826924) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3490073) (lf 134148204101712) (lf 3490073) (lf 3490073))) (node (node (lf 10035172900632860393480) (lf 810727101253779472) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023605) (lf 100059853537324) (lf 66524816023605) (lf 66524816023605)) (node (lf 66527500738601) (lf 828737104132898824) (lf 66527500738601) (lf 66527500738601)) (lf 3293511)) (node (node (lf 87971199107208) (lf 109961363652632) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564847) (lf 109963377115190) (lf 1564847) (lf 1564847)) (node (lf 7852679219) (lf 101166478721066) (lf 7852679219) (lf 7852679219)) (lf 3219847)) (node (node (lf 56628540203047) (lf 83570937561112) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772246155) (lf 113256140849230) (lf 15772246155) (lf 15772246155)) (node (lf 14020102025499227553852) (lf 16375513168) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 13087014940)))) (node (node (node (node (lf 1204359) (lf 10939531304) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 113254932512796) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 860288693293219852) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445859000902036996286) (lf 7231952432688632627242) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2885804043) (lf 117661166649379) (lf 2885804043) (lf 2885804043)) (node (lf 64325524299827) (lf 100062001020968) (lf 64325524299827) (lf 64325524299827)) (node (lf 1892581) (lf 122607492759602) (lf 1892581) (lf 1892581)) (lf 3260715)) (node (node (lf 14161207443) (lf 109960826814480) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 117661166649388) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040943787) (lf 801717705391882252) (lf 16040943787) (lf 16040943787)) (lf 3359067)) (node (node (lf 516129) (lf 83571205570584) (lf 516129) (lf 516129)) (node (lf 1459221259480481796) (lf 102262903668794) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13724918087124272316468) (lf 103366441533496) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 89619861864464))) (node (node (node (lf 9463472261) (lf 113260637044780) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578863022218) (lf 100059853537308) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728709) (lf 12819251250) (lf 1728709) (lf 1728709)) (node (lf 3219847) (lf 882806689282687032) (lf 3219847) (lf 3219847))) (node (node (lf 24740957921293) (lf 10939531354) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 13422510120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876069) (lf 7248535632) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 1677910023) (lf 79173159223312) (lf 1677910023) (lf 1677910023)) (node (lf 68723839311931) (lf 8053850156) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584210991) (lf 12616957972) (lf 7584210991) (lf 7584210991)) (lf 3342691)) (node (node (lf 1826967) (lf 837753101628162072) (lf 1826967) (lf 1826967)) (node (lf 113812943986823) (lf 8053850176) (lf 113812943986823) (lf 113812943986823)) (node (lf 70926621122649) (lf 127555966140476) (lf 70926621122649) (lf 70926621122649)) (lf 107212584779800))) (node (node (node (lf 11208351879) (lf 819754099167117364) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 117661166649372) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 655423) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260685) (lf 1098986069003206724) (lf 3260685) (lf 3260685))) (node (node (lf 9731956871) (lf 6715299469142098378768) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 131949449314344) (lf 1515577) (lf 1515577)) (node (lf 6912794663) (lf 103363220307976) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 31337759301641) (lf 83567178907672) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685099188) (lf 927851486481334324) (lf 12685099188) (lf 12685099188)) (node (lf 70926084186193) (lf 101166210285606) (lf 70926084186193) (lf 70926084186193)) (lf 3506545)) (node (node (lf 319523) (lf 109961364340760) (lf 319523) (lf 319523)) (node (lf 1044945627757707400) (lf 131954818023514) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255135803) (lf 13288439878) (lf 8255135803) (lf 8255135803)) (lf 107212585271320))) (node (node (node (lf 110510650499207) (lf 102265521143866) (lf 110510650499207) (lf 110510650499207)) (node (lf 102816485367955) (lf 13422133288) (lf 102816485367955) (lf 102816485367955)) (node (lf 778327) (lf 1004396186532397094) (lf 778327) (lf 778327)) (node (lf 3522845) (lf 1099005860212736104) (lf 3522845) (lf 3522845))) (node (node (lf 10035389081661512712200) (lf 79171279880208) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 35737953443865) (lf 102258876825644) (lf 35737953443865) (lf 35737953443865)) (node (lf 13282196222757368004648) (lf 1098953083654602760) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3244363)) (node (node (lf 101165808427144) (lf 83569326489624) (lf 101165808427144) (lf 101165808427144)) (node (lf 11806492703664705601568) (lf 927851486615552054) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577896691) (lf 111062083518506) (lf 16577896691) (lf 16577896691)) (lf 3506557)) (node (node (lf 88859811120685952352403462) (lf 83571206193176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663117) (lf 117656066457686) (lf 1663117) (lf 1663117)) (node (lf 1007727) (lf 15570108504) (lf 1007727) (lf 1007727)) (lf 13087244316))))))
set_option maxRecDepth 524288 in
private def p28282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb21f8c38907e10fae1c483ea891711ec2454f5183ce3d527a6c1d71e993ca60f28f289e27120c7894f2783ce3c9a775c4f11dd53c160ea8f049da718d47694ef58b1e3bd275ac3851d693b3e1b68ece9d8f0e1c763426386ee098a20ec485083908e60f38238847b079c11e423b83ce08ea1fcc39107f1105e2428416882b121420a441b890a106a16bc37505ad0b6e1ba82da85bb0dd416e433586e60cd2197c373065d0cb61b9832c84170794105420783ca081a106c1e5041908fe0f3823e851707a4145428f83d20a3a21ec393087908160f28204879f0e3c1e744638906118a230c48308c1117e241845e85ab0dd416a42d986ea0b62149c1e905250a360f4828c852307a4148424183ce09021e8c38f07a10f361c783cc87930e3c1e443cb871e0f2a22dc48308b51176241845c9e3f0e3c7a84b7d83ce3c7a25dc4bb16f93ac62418eb09d9707a47654eb786ea3ada7b6c4cd0b4d3dae0b68f698e5e19d63b78674841313c410446838d06069a7b3c03d073d3d9609b8f639e160e7a7b0c11507393d7e26685071ebb12ac2d346b38d661dd43b1859e8d2b1dbc34a46c18ede1b023a0c74104e53d6e2cf839f1eb31bac3b34f5782260e727aac259015a08f27a9c66f0ecd3d4603384f107a103a607480e5005d3d3e25680231dc53d3623d863509153d2e20f8b2c93673d2c4d9897705d22a6a4d9c2ff13653d2e4e18b7705da2aaa7a4c14f1e693d1e0cb867f8dc219fa797c1d71e5d3d16044817c9e8708cc197448f88f6123a7a0c4e70a152a662a38545097926c61ba814d05a925c6397876d8ede1db2407c80f136225d4175897093630c0c1788a98901f0c14177830113611ec67a087b10606203a7a0c30506021efa79fc4e70a0d3cf612b823a9e7725a44df834513392a8677b86e2873b0e1401e81351e160e724dccaa113713ce61c9838d088d2c265848f3794b2293419d8a289e6b120c2da83c108c13cce4ee807112913cc6413889505fe1f72797c47b0c6a122c76b8e889e4f0e4429284bc96133c9c58c833d16112df6256802304150cc61b983308d471b4c3514aa196fa0bfc1748aa096fb2adc1768b7c937326e44c182e7139d3cb600d802301153cae00f808a9e53016c105427383c609ca793c34506a22e5a4d9c9b305ce270a3a3c7470cab1ca432a417d83b205f2792c2db029a05540474f2383ca139c1034f2181a60952199c37306653c7e29280b5047d3c76311859b0be93c6e0ef804b03fd154e2a9854f09793c66225846e845b078404d822c8c77091c31d4f1788d2119c5f34f159d3a196a789c14f08bd0e6e01d839a9e2306a40d981768c77132428c838503c2026c01d863a8dd71ca4375466f8e5219ba787c56d0ad6187a786c3050b3d3c2e37686718da619c2784c4a909561792746c4f11d190dfe313836b03ae0d4c1bf4f078c520df2782c47b0c6210942464f03870a0e6e264839a9e03131c2f785369dff15dc089813504e63bf677b86689df7059409a4ef9814208aa77bc7750d6539de0ec8e5f81c6043272ecda1041e358a6e9cdd1098e374a0bfc17f1cba132c73b417f898e132472f417b82f606ac0bf4ef5824a10f215fc36f057d3bce01b839b00e63bc632886e49da70dac7694eef806e0e6a776c38f00c203b41e8420983ca019c12f82089dd70b0c7464ee98daa1aae3c286aa838306bc0e0810c9dcf1cb433dc77d0cf53b960a7817c9dc707941044e8d83ca3a32770c4cd0a0d3b7e0d180fa9dbb061423b4edb8a7e159a20cc48501da106276cc47b03ae3b4c2468ed78dba1cce39a87329dab0dbc1738ed383ae0e02768c1d902ed3b3e2ef8187062d3b361b985e30a8a187a765c58f024a0a3a764c2a1022604da763c4df00aa0ee2328c7770ca13b1612780f104d519ce38b87850ce51d3601980f50185190e373855d0c861d3429a4397870a0e5a761c55d1d83145c29a439f870a0e7a75fc519048e14d275ec39b0a6e3aee3738eb98ed21d32082c105019d1a6e2f785a08c8f191c3b285a08c7708b434d863b0dc60e7a75bc5b902b20b6237dc6fb0eea1b8a75ac4cb007a0e7a759c115026d3ac62dc815908bd3abe0e581a709161a043c2872a8cdb1d543364ead8df61dd432d4eab828616ac0b785d10cee1cd43b84ea986de05042d682c10ba21afc3c2876a9d4702a4067409383ce3362048c09300260242003c007000a3a8a753c0a904ae08f23a0c6b30eea1d8a345c7410d1510662aa84189d4b12142aa841c9d2f35fc1228db6801300240018e969d4715dc1394e9b890a1062348c2451d35193632686908def1ca437b4ea18eea1bea377c63b0ddd1d063ba87409d3f146428b8d7e9d3b1dd434d46f18de21bf274dc007000614641154e99829e070a362c64d0d891c4e32387128e87002400084db076d18fe31f87428d73191c35c46f18c7e1bc274bc51707dd1a363bb868c9d2b13342678dd29d271dd4345469d8ed21a72748c7310ccb1d74332415782a6055c0174e8f82aa0544017414b829605240174e8d80ce082a745c6c70f0a1de2744c36b06fd3a1e05f80f6853705340be4297852e3a2414d8dc2852f3a1c15282971b390a6e14d8d8c9d13367c743cdb1053e362a742c60d0c16017c03181c287330e141cc4e839d063a140198d009d0b334c741c03500723342740c1d706f9) (ReplayFast.packedGroup 6 0xc5a817c5b705b93f760ea84211fb940b61ae82211f9940ae2c982b6a053107c4c9450f83060d242878fcc980711ac2338c02a04f3a3c017827b05b1355667c81651aa940965f5841f179d408e17881410b5a0b0273fd0231c9e171473f50238b821724728502193b2407e78b8bd49eeb13e47ba446382b2118a7b4c1d11ed140760e8816e93ab40745ec846b13a94076232846713b9406e2d585cc823f048c08f81c2a033073c1a7862905ea0df27f1c0eb0a923f8a5fcc93d08422ec24a9cbf90842254a5adc23d0a9a2d6a80bc55501da106a806d00d1685405619d82211f59404e2128be6a0230c648078e889f13075c110833b0bbe061c7c48319201f1b2436b500d967e10944924fe79fce0e7a805c1d71f113ea62ef8fa89fe72f9c4a48421179d143e7f981988a1b143424f850e9dbf071c333867d1dbd402606a81c708423b6c748ce9101f5401e01f80cea00b012c0fe50038a4608fa800c12d038a065a7ffc5d90bed3ff60a882d48e031c043984ffb82b211827fcc14f08c13cf624585af9e7a17d20d2c1a501f9051e0a385af1df53fde03580fc973b176c2ec8b9c9feb19fc0cc4ff38cfa1b3a3bfc5d90eca1dfc2fb4ff1829e3b227f7c03b073e3fb60618feb8cc61bb27f4c6490d413f9e27f8fd58c7e1b927dbcfb707012dd61b98fd496df3cf42454b6786a23f7a5adc5251d3528ee51d8b5b03922dd47cb86d70eaa1b74369862906aa2d9c1d08b6f030a17642fa84750b263f962188446889b1b4c0c285d9034e113423a4fe3877e106a7f0c7210e593f7e74481990cfa1b727eec0d501f504fe1008285005d04f609f813d04e61ae43224fcb83060d247e54fdb828205ba7ecc1c3059e098a7ebc5b10c3d3f562f083310b13162430f4fd38a82094a7e8c5e306653e5e1aa8f969f9f18541314edb8c4e12323bdc7310eb6199439586ab01a614fc76d877b042603f27d9c3551f653f360c18fcb8bb60c6274cc4831d313f263148fc79d123f162fb8fc38eaa1b5a7e0c3a107c93efe33186869f07075c7c14fbd9ef215927b4c48f1ed205ba7d7c6331f5d3eee748848e9f730df47dbc67702dd3ed674782da9f6707247d945fd8396109405f8f050bfa1cc40d1866501f53ece2128f829f63053416c42898bc2062414483349f5f3e443b085648cf31c7c33c467f8cfe1e027d6c1870bbe0c627d5c3a107b93ea60c384769f4f0e842014fa5835a06ec0bb4fa3829a0b6a7d0c4e71f3f016c7714edf9dbe06627cec54b0add3e6e2738ee29f33050c0b74f978c523a227cac4f1079d3e4e0da810c9f0f176423b477f8da61dfa73bc0891ced17f60e58f868ad30eec20d861508c1158e2b485fd0ac53e460e48f8f8c663a227c6c6670db93e2e744824d0d4e1b6a7c4c6351d113e1e7828ee703313e0e31a8f831d113e160448ed102f605341854f839dae12327c0c66501f93dfe266850a9efb1d6c2b347618dbe1d827bdc6390dc53de63af848e8cef19dc36e4f779e0e02327bac53d0acd3dce246875f8e661d7a7b8c54104a93dbe2738f289eb7176423a4f558aae09b27a1c48b0bee3cf63aa872c9e6305340bc4f258dd61a12790c64b0e553c1e02b805903853bfe32486849df7069c39d4ef98a92106a779c03f019e3bbe00e808a9dbb14bc6d74ed989963d6a76ac5490add3b261dd84609d7b17643b24eaf81aa03f2755c62709153aa6092858f05213a9e23d8eae9d0f0e1475e4e8186ea3c924dcc1e31dfd203e1c28ef28f6311a4755478d806a3bea3c5c2f11d511e261b58ed88f0f071c743478586ee3d0a3c1c7b11e611df60f28f3c8ef70dc47904777901e26e23bac36b1e0d1dbe1c28eee8ed3146c77c476588fa3b723aec6351da9041601f81048e6b00f4764472983ce3a9a1c0c36b0701094e1b8825284530784114422f83c208ba115c1e10455123623d848c87670e1c1d943b9870e0ee2160c36f058107f60ef81fc83f7077c0fd41ff83be07fa12ac37104a90fbe1c483ee84ef078c13b427583c609d2138c1e304e11c961b58e8086fb0dac1be437b86d60dea1bcc36b06f11b8601e8398886b0e2c21a43b5870e0ed21dbc387076d11ce23e847288ef11f423b46598dc21962051c6e101451b7e37086de8da31b8436846b18dc21ac20d3c735034d19f639a867c8e071cd438146d38e6a1c92333c7350ccd19de39a867680231b4c00846638da6198a32bc6d30cad1af636986bc8c931ca4324470d8e521c32330c7290cc11d6e3ae875a8e031d7438046af8eba1aba353c75d0d4d1a5e3ae86968e331dbc38c47558efa1dea390c77d0e411b263be86c88d4b1df435247398f0a1ce2325c7850c951c7e3c2871e8e2f1e1438b46c78f0a1b1a35fc7850d7d1d4e3aa87648e3b1d5438e470b8ed21c2a37fc7690dfd150e3bb85428e371ddc38d47098eee1c22344c7750d1118e63ba86388e231dd438846038f12180a39fc78d0c051cf63c386028e771e2c30147398f06180a2a1c7530a85127639d849c8d131ce424e46878e7e1272342c73d0939069e34381a68d031a140d346598d12069a325c681034d028e32c80a28023192c00846498c920042322c6450021190632080108c7b18f400846398c72004218bc36d062d0c661b6831888eb11f423a445188fe1142227c47f089d114e23f84528823120420843ed8712)) (q (ReplayFast.packedGroup 6 0x131401e839f0dd21c7437686710dc6014c86f43b3883e2c72029c7110dde0e1c870848308f23024633844b1e320ecc1dc846d17a6227c21a85bd01ae014c2ee85c6a1af437c6358c57098a00f41cf86e30e22310c089844118ce112c86b5113822a044c64e4f1798d6437c1d784f322260f6c78b5113a1be0ebc24184f322260f6c5ea5113890613cc2358bd9075e0f6a888c3db0119443e2c285a6a21b095c18d8f9f095208ea38bc7170ed5442e0ae9107807e441a884c2b10621441e02d89aaa20b0e8452e45c782623c642e381850396069c325873b0e5610342465103804a005c0674741822615dc3a09066a1bf120c24290dea20325ec2328982a08f045482350af9dee078c34482750a2242ba87fc03f020e023287ec43d088d43ee02090daa1f300f41cf86e31dee044c1399023073943de3738eb90a6543d6161830aa1c3120c24290e096d702a411e49ab820e022a4d4c9a916d626aa4d4c46508d626a2879c2c30519190e321839ea1e31bbc763506583c2130483250ef823615f434350ed88422cba875c5750b3d43a6376866320e5439e20390d89fbf0d047ef50e5a19e3162871c4c5073d438626e84db21bf30d478f8c58a1bb075c31a83811dae3d327f5cfeb073d10ce23284fa876310cc1d886389f77108406a81d51f7603f286dc05b011d3cae00b8f2a97af2f5420f8bd6a1b3015426f83b6a1af15f421a4bf588d62fd237fc6ff212d3f360e887238c5a122c368c9710ba115ee2bb867109960e141508735022616842cf81c5030a15ec13a827308ea0d240a087230e4e1b043688659204600447e6506b890611a48354f6b8286074423386271ed6122a86ac3050f61434e2648396a1a31b8c1cb50cf8906121486746478c8e1ba2867c05d07aa0f2a838d0710dd9433624290cb816a14941fc50c98b0a0a42863c49f1eb940968128be681b3007406740d781ae036431c50c58eda1742861c4831de9430618d835e9ea704d47a985a09fa7036c7e950bf839642f63af848ca1771c6c37250b9890a120c4a18bd508422f227becf7d070142de31884251e0a1d7e3af85669efb3df436d501f9f8617d2611c48308d6407a3a2c7530e892dae2348b6a983b308c60e8ef587263bd285ac2f1026942ce02e83ca8bf3189c2fc50b186aa0d244dd400789961d8c3b38ef70dd6001c1cf4fc78c5217647e35089899242222bdc57b0bb609d27cac0671f293bf60898577054204d477e82749f273f5427e494f83523e4a4a6c94d129d417e261905ea15f0c4c11f509189ce4242856c2571dc515e62bc857d062d42ae27283cc8cbf19b432f50a9896208fa853c31b16f9429630a856ea147095c850c23d213f12a4771509d812e069a84dc09d018542662ae8534a12f027428b83eea12b136c02683b6a1270aa434d81950ece19bc759422d8a32091c11650918586082a847c4dd20094236161828ea0e319c409a44638b72118a81cc3c907a201741f24fdf86921682664cc170b9931e60e4862f1fbd31960e48fde987f059403b4c27867e2bb260bc6df0ee514de29b8c17009e309c61f468784ea1af43434c538ee61b7c1c04c398c5e0e02613cc4b20aa30e418a8c2706e6314c52783531485314e1b9835106ba2e62613c37314322bfc5a8c3551615013e1b983648023077c04f804f0021193632686ec8a6f42346298c1716a20a546328c79055e309c6648c271896415461c8c730a32091401e8373073e1bb437386711d7204dc29b8355069240e2632cc7320b631948468b51052a314c6138373211e1a6c1b28c4a96a3416c1b9837505160a34087858516a20dcc1af4b5198f231946298c27189631cc01e8373055217bc34d8b5116ba1d9c19e9070a11f1d9c3758eb49d273a4c0fd508d98a61324639508b8a3214d2844c39f1d7614d2664c10f1991410e025907c8d3715d434d4c338c3a18346199042a10f01d4842c74709f91d0e37783b68de3101c00486f10e85420e26d84fca1031bc41f7507f822a04d2664c11506e60dd482d82930b0a332283ec037073e3bc403a507b82ba0e72342c6f70d0941e6178830315ed083611d820d047141de1bb8266a0eb12c42d350738136030a120c37306ee149405a8240a0cb14643444c33a0ca30ca838c66f026d41be28d83eea0db3d4c3c6506b88d62fea833c4c30542419a4aac4350deb1c4c37a494d88d211ac4a6494f929e23bc2338954a0d3237c17588e0a0cf15dc82f506586ea0ddc791420d89520074106506382d601da830c05d079d0fc6050851b07e11d3604e874ca0bf17042cf505d86922bfa821c3772085416e1b9837520b304942c782928e7f1ac439f50578d5e1a0282ac37306ee4132829cb1905d22bf2828c5770226414413986bb1dee19bc3b18f0d9e1a04d2828c2ed05de04d47a9859e946728d4519833f1479413e2e08a3aa09b02a411c504b89b601341dc50498afa046c21a504782ce04d2822c5770b3d410e2b78268835f06f40d78176a0830dd41bb903f80b6081235fc36d0bb61ce22c6c6bf0da916262c685888b07176c2fb42838506049c2c182b49fef13cc7fb83e0a07340e4521503d811240ee0a78176a0732e641ae8afe8b5f176431381cb1db60d6c2d750379de20e6279ec6271e79037606e80df005d40d6041807d005d40ce3c38f8d9f1a0e02818c1830bb6) (ReplayFast.packedGroup 6 0x48760d981bb016e052a90dc4211745486660b85ce83fb01540fe49358c4611ac24548fb91f223ec1a48934825b0bf4235812ca3e747cc7e54f359e6a12f21a1c3410686296a361c6af0d8539c62fd89d48cff0d6c33f48f9867e0d5447c4e4b9c8e17047254e6f9c8a39c42e18e6ea42f075c2475195a32a00ba8aac62d0b5611948aa51f984f247e41985069a42e41a418182f11261485e49e88ef05d224ca8f1c61523c615324a6c15d1299256e4af82eb12b547568ea89d8a32b187430d811d232948568648ea9088d3006317837c972729545c98349178127ae6008bfd13d627d25fec46b08d22ff24f5c46513d5484e27483d0a423161414751db81c6105a368c6d109152ef6316862f177945ce317917281bf037c03450438992410a8bac62f22e92e2e2d585ad171540860eb81cb03a2257a5e2cffb13a92e5606f815500d1295e5e28a5706922e524eac9d5204117ee8ed85fa86730ce41a6834f149d483e4e581c514a947de2c291f6a41b229c45184651141482e17b8b86a41311945a5520788ca2e92902c4c920f9480e05380a50385480602180cea3ff147c11e5159a29645628fec0b1038505d60a58174a3f70d747fa51f983660b628fbd1d9088d47d60da8334a3e73a2c2c150d7803a0f3233fc5d9030a19fa773cee721ad47c628f823aa3ab107c4e9516d828216b48b646d18b561b4281cd03907b5138627085089e3b0c248ea467f832e19fc78e51eb85ea28ea7eac2d905ae0554771412d8c4e04b47ea5019a3d60b72664c3032032166c66451ef886e117a8f6c43f1e2547ae0d98334a3d307940f482d6a3cf147c5b54fd5838a122c397872d0cea19ec7ea816ca3cb138428351e3877647322a6c5510a9947862c98446a3bf476c25e51dd86b6286a8edc393071e116a829d07920a547660f483930b1e12f23dac7b30f6a12f2424c847109212f28ebceb1061d475613e8fb0a3a70aa470151d18542365a8e7c58f088d17ee0ab84608ba710dc78945cf8ba617ec2e751cd886e116a8e5c4371d6103be07781c2a393072c47d51c7815a08f28e2c6732039470e2ec81850bea19fc0cb51c182863ee25b7cb6f0b0546fe8df830305ee26228dfc98f05fa2bb28dec355144946ee18d823aa37318b424751b784f23ada8dac15905b946ce0f6878a8bf30714311846b16de17e2773cee7091546ae6a691ab1c0d46c66fb8d47054236528d7c46715a546b602e8416a3570a846cc51a9814e06328b7d16f17c9469e1aa8724a34b06cc16e42bf82820afa31ec6510c79468e2d58452a10718c42474747809a1d1c84151a1864e070a8cfc46b175946762d682f10ba1466e1d291998b4a134a8cbc5a50752134a8cac1210385464e08a8434a323195403a518f82b20b6a8afd15f22b945c609091708eeb07241aa87748e431c8436b518d883e2a1a7fac1851fea3ffa8c5c31b056946262208eb09fab06840cb4c059faa0e5a600cc0513f6119c600518786360d92488c62f1f712436488890d230b107c4875183860a27328c0c06304153ee60e78fb8a2ff37846a182a11b2145f605380cea2f73aa416e517980ce3b8a8bbcef100f5456e031915a8d171a2c27e458d8c5e073c2c65175839e45ce1be8c170ba145c618e8290a2df11ac5f5516d8cea1b043b682bf02da0a842e6516b8882116a8b4c46b1679459e00a801d011d45962d681411df5458e02d805905b9458631681d108d6123a06cc01301b126564cc84651329457e2358469166545764ce8b3f08ce2cd237bc68f0dee3b1a8adc2c9041545660b884608b1b408c2c6837ca0e70bac4c54f15a25a3c548394ed7864208fa392cf4d1dae1c923a3c74700e939f62e18e7ca2af047c21e51558da2123a8a9ca8712da119c54140c98b5a1742062c0c9000603128a8cf251d69453e1eb805d21552c2e8a7834f06722c2a8a7caff06862c6a8a6c1431ed1452e02e83cca29315dc0898274a28f3e4c1cf514595720d745025143826e003c06351418226177289fc01d047943be1c590ee9fcf13147f3503383a640ca828c2a720a104fe0f4813e9d0f1324743469b85521a6a849c4c72125426626090989e630c2479849b9854226e2890c121224144f60e5848aa277041c8035139898a3d9a3a0c2a10e8144de01d839e9d87130476145fd86ba17f2896c2472259423e109908ea0630d248184f9783923e5a89ac1cb1db51e162f1878487370e141cd476983c21da2392c6350e4944ce0718ef8a26344c4899887f067a1ff2899c33f06aa1fa2898c879112e0d243f5512f898a1dba896c09b0a3208aa895c4cb073d44a61fa80e7082d3fee2dc8ffaa15b1384271861e8e03139c85642bf8b5a0afa208c48d0e0210425e5cbdd128a10845e5512780ca0f2a892c51d07f1448e27483cc80c301840e15121837206dc88fc5890521447624280e303851f260e7816c8f8f1f1c3e484bc91af07240e981cf11ad32562328c94917322e423388ca8a9b153425e4b67839618d45b347898c6a1e2288dc0d5084614f42085119815208fa88bc18521ad44560e58196a1af072c0cc4f1785d60ba44fb4c958c5a406a5e9c7370dbe3b4a44fccb7219a32522eec57704e5171e1508c4280a711140298c2a8b7b1c4421a43b988964122029cc5721be0ebc2798f1718d60f6c86b90c300a604546334053a186))) (q (q (ReplayFast.packedGroup 6 0x3a841f583fb18b51c4e13584cf18d910a61dd913284d709ac62a43ed8e261ba41cb43eb890211f41f6426b98f612fc8688c751d420fac97884a1097e120423d8c5b18523ad401e84290dda1b9433886630e12109c1ff8c1904d62cc4626819504920aa48a14b319d6a1bb4338803d166202fc12387351876429c6204b319d0e2cc428c8c3a84d7155c74e84a10a5e2cc461d912d049e09aa598c47d08fe02d411e83f916424b1c59852f181e212fc214c48108f610a42c08396a5df016c38052ed814a02ac74d43eb890211f428b83eaa5d701d432b870ea5d30f6428643ed813a0fb279ac38d07463cd2973c57d04e54b960198074a5c70f4c1fd91daa1ab073403890d4a23b115c88e52e180ce13c41e652df8b6a118296ec393087203a2801c32320054b6e25484a10a150a362c4828ca5b3162c2c3861ea5af139c1054e8b9d160c6296ac42f0b031c2c373457f8b0215fc30f52d3838e0d7405f8198a5a3074c967c3531d114b360e9833b1d113dc606d8f70a4770d5491d45658a7a108c2b240fd83a603f2965c5ab08d21742964c3bb1d923e360dd841a9d5b426c756909681fb3e3407e51a3828611a48d152c38c624b0a629c62d05ee314c64a52c78776405a962c6010acd4b0e0ea8425091d4b061818ed2a57f133c285407b80f6000403c52bd961a0c0459352bb89da187a95cc1e504c54ade7e782dca56b074c744473f89020dc42a0873f04a94ace0e98b06850712dc25c8283005d4ac65b48aef161a0d3c5944b69a5622d4c1a98b68a5630d2c1ac8bae907b20ec41e802ea2f7023402b805d083540461228dbe984f08fc1314aeb95d6309c57a4f8f8c2218142b746ad82b23fec758915f22f5094e0a6831082730cec11086330a7e04e4129819d0346404209cc6ad0d561b2436a831903363e3a029c05318dd04ce0ec8178800b04e40028132a17f18c485f4a03867e280a5d9ca5317220d245d9528f940a2ae41a48aa28d37131c34d50938072424a8f7c5b123dd2ef63158bbc857f0bc415f51cd8b6247328c7c03722553c762d98f1c8ba716c42e951798b72463a8afc4f122f13fde2ae8ff6889b11f422643b1870e0ec2343c1e30d0d3f661bb8fd8827b050409e50838aaa15241344b019602420a5c3d28f170e0bbc1808b76970f2e1c1738baca2bb37fc1088d6c932b45748af8994a55f14646bb52ada53e36ba955c03b1a1143a6316848a9d773aec1cb48b98a661c243a548b5a1d20e7a3ecc017003e023a3e3c7c711721f623e3c7c70f9e11a445a47c788d611943e352a9a53e370293dd27b1be94a9e68682471af54a9610d92a18d2a1b6294fd2a1253d4a8e1238d84a54309241228d04a53f4a04685529d8aba36fa94dc0190042023a94cc05d22454a5e0b881c295a32b6c568846912fd001e2658006a52b0eec7fd467782de19dc1bc529380b6497a878d0f10dc546368c68a88800f001c2d0527da4fa3802948ca8712da11ac545527fa4fe36ba93ac30113ed2e3693a82e706022e32275c4eb040d1d863b09238976b2ed45df4f738c623dcc2b2528f95562b141758a9aa51b2aac562830312ed440688091af88d646ba93fcd77048e34221d9cb2507662c8a923d27924fe491a945cb0d0f122c8a944c2ad05b94a1e53e8a8b05d629e2942ca7d12da0c0c54552839b5e33bc1078d70a503091c1248d78a4ff091c9375279a4f2334293ecd83048e345a93dcd13048e360293cc24719b146368c68a80a4d349a46774b9395762b0420f8ac2949329245c9522f86a22a223b0c761245d49de5598a0b06a22a1a91bd2371f1d49d65df82ef16f52a7e5598a9f05d62b6a8ead1d513b548de3b09236a0df02848375273944e107c50f5271861e35ba77fc0551dfd49be68c82131a0549b6265839ca4d737a41098d66a4d335c41098e04a4cf012c0268d64a4cb0c041778af6a4c70ae416182b69adf35bc6768cd7042233726b7d263042a083c6b752639abe084c6d6526189921314702525f89d63b8a92ec4eb04be3b8a92dc04d101d496616d8776a4af15d42d0525599be36fc1098d60a4670cf491950bd8c6242f2929cac51582119455e52519b4e493e673820f1ad1493618782ab2369492e9228ce6a4932b14560846b12ed491e6c282131ab549166f982131ad1490e17589b4a483352c0b18daaa47f06145b351778ede00dc8bb519583d2465291ec03d1db1483e2648dd2948b29145288b0d068a2e3a5cfcb9f241d414e829898e960318c43af4a45948a0d4419e8b00948b287419d8a44a467060c632507385e22de2520d05320e626724adc95b14813ef631881d11f7948663578fd2a41f40849074b078c5e48641c04a4b960e289c19d8a4a92b70c0c4ad4f17975a48cc4e14a739e2e29cc18189b6a477061488a5235975248d45d5489d880e227291cc63307012ed65da8469139548de3198564a46b107c5d1523388d62ea2918c75b0ac148be3198560a45b18cc2b0922b8ec23e3a583c351067a2c1a914c0cb019a3a3a0d5c1ab03760432913ca6108d62582912cb2308d62642911c38f071a0f725cfd021039e07244b34a49973e0cfc1aa8a48973f2e7c19e8a70a4430494223521f8bb2061423a4a4194820ba44b44ba1839e07244b44a739e2e2e32526ca73067e0d545264a7394e60cf45d051df8ba6477a49fc8fb127d) (ReplayFast.packedGroup 6 0xe4c01186b51b9a379c6fc8ddb1c06046c26586b30b3e0aec3b18f291ada137c34490af0a36360a35ac57d0aee39e2011c6b5004636aa35ac82f1a961e0c35a482f871a3734413c4c91c011e0e1c6803d1b991ad60ff8d4b02261a341588a3a8d1b0e346e68dbd0d1a345c0ca8f648d1b118c083907b1e5907fe14a88831c060a846a5402380460a646a54023804600b401484b3047a118c133810724f9008e413802304de0e3c1c9824f2676067c173878310d220bc6fc8ddb1fd6015426f86b50d1a07fa417c38f0722385470984071c311e0e16f89b10f05008e4178f4f2676008c231838d00360e3c3c19111011209948128df0905f3d3c99d84ad08c6129428588b10f0602243d3932b11991e761c68dcc8d67132c2bb86b31fd51bee20391370df6425a3afc4b7094a0e341c985a7088d00b625b84a5096612b41c78391005a13cc6f38ddb1be2101c420933b0fda20e4417879d10961d7c424402d805200b4011801b107a0e341c783da9113189c773481384f20b5c16a860f260912ee1c683910805118e9118463097633ac40984a5244612b428548139bfe204c443c2131ad9118e6759223071e0e4c23188a1110e0e34444888d06121efc3e088a7039e18bc2d583810db21db48f085cc911b488c6d5888990261294256838f072208546f38ddb1bfe14246f888391139221e1c9838d23c2380c441c4b7094a169a43bc1cf05fe48e20fec4df03f9218e43b846311791fb61c7839123b51efe44c87bf0fd921560ea8e9109191efe4468883112a188c431819f10aa0dc423d81cb0f7e122c399933d0e75220e0cf8855071e0e4429c8541082a220a3dfc46508d6221c9a087be90730e3c1c89338833f4d4444c93431122189499d88830a7a12043f6838d072222242ec88390a5e3ffc3bc840301723fd40cf873910c622529a8c8990fda0d7441c534384ca4d0a9a7c2cb04154d362cd8dc2a69711ac4585349871e0e4c0a0814310e24d1e23188b68b0714bc2c153459e5a488a3d6c4670f59218e1c783930b5a16ac4318463110d4d0e014838d00360e440678402a6830e3c1c9933f829e117299dc55526754cf62ec8888a6770e3c1c880ed08394ce62a484149d4b03b4752518ba01e3b3a52bd28514ad36768c582b89a770c1418089d0853f36746a8829f1a75367614e82a91b394cde5b1846b134916062c0842aa66b469c503533384f20c42998c4ed0b724182997c33f0b054cb605983f89523152494c48f388d60504178901c86b7469c47940efa40603ba17ec2fd152104b61ad812ca65710846f851a1859e468252bc96d150e29f45008a8b151a11ac8d34a4b9496295a83ac4a120e92b2e565842115b14ca68da81251d6149869308dd10982373a993cdff0b86380a73ece7d1cf545a68b4899aa64b0ddc07280b3038519ce0a1846702de19cc22751018872111a568d10115a14c8e2ec8fe0a6430f4425483f8a63f0e3c1e091cb09794c762358980a63715dc13a5147898a13748a349079b5a17046d8449392120bac483422b8076026c061865b0cc63a74376822b09260e7a98cc03d1ec947162328305028647148d153178a92484a98ac0e318754c4e28083daa37307548dc4f639ec60012988ca7f123e01c44c851b58b7246d2987c3bb1851418e0259062a5eb4bd478f5063841e418a986c0b50a4a08f27edc33d1f2128ce2a483c708350d0e1748fda867328cc19c8343148507e677b81df0aee044c344863903f21772985c4ab0946142a7ebc4831fad4c262c48292a13f0974771445988b20f42394c31d052506760718569077606ac1ee83fd23b503fe12b909f0e5103e607c819d01fd4b1631586d90db61db43ad92c50ba14c1e1b781410cb14c160d98330a60718a4980c18518c94bfe2d982db05ba09f41884fe1891a3f8423b52e7841e084c2e852c3840e0814254913ea3fb08e405691fca0a70c0476946098c22186c30490ad1dc11d7e29f8631258610943af4feb82364b9a520ca4120a503167f580c4a3070c048c152fd93f60bfc5e152fb85fe27fa97cc4a90942141a97bc4af094e141a282c4a90942141295cc1e725714bd67588e8ca5e73fec8af9178a5e309ec16a52c9899e13941e9850aa3c74a9c6e851438072065406344fd89ba13f2853c14d06ea187c8538fa2a1a305341ba85b922f2187c853c2dd06120cac8904fed83c2026c31c4fc5817e203a32fc65f02693bfe0ef8efe97ef120c24283d317ed3f0e0ae880e959310945644f8d880e112c5e44c7b9fda1dba600c2af1d6d2fde27283c884d709ac240847d08f62fda1f5c5f51f863002135cc7b04d611f423d844107d60eec5ee4c7b88f611fc23e8bfa98eb13948304c6d899a15ba60bcc170b95316e2a883c5083531561dd8ef8989b182430392c898830eec7f88615082922fe2a484e087d7117422d81bb0c2a106a135c47b08fa22fc2408bf708fe2fec4608c4104d631341f591e31f1a1172626c47d08f62f721becfc506f9310623e847b17ba11ec23e88bf09022fdc23f8bfb072609ac1f591e3083606ec96f8ec90c2a16c420a83f3097930ee2a48e9a9853038c20d4c1989c616c425e471384ae457a385c70b0de50fae240847d08fe11ec5fd83bb17ed09ae135871308020faa37ec7090df92cc602e83d5011d0fae240847b18ea30642ae84270e0e)) (q (ReplayFast.packedGroup 6 0x79c07b8027003220dc067927a8f3703dc06087e504ca1e8c3d482650f3e1e6c1a98f8281ef03043f280f704ca1e84132852b004e12d400c80cf0ebb0fe47d340f783ca079c06087e50a96098c0dd81ad01a214ac3ae8847111603dc3e1c7c3119d03de060852b0fca07942a581e704c603440d681bb0eba1f7c44581d3108e1b7433387f50f9e01c407b80b90fa91fd6060852b0fca07942a581e704c603440d681bb0eba05dc3efc7e500d603040f281e71116074c423854b04c603443ef87f50f0e199436d8e890c5e232a3e1c62925a11d76210883f1102226c3ae88af00d618d418090330fdd1d76440863503d207943ae91b505aa0b7445582df0b523b4c45786d908ca1db42e884f31f811d7644088670eba05dc3e1475d8eba1b6433a807111e622ba3f8c88b0f7a119c44240fd81aa03f23f6c3a107b50a666ca8da70532351a3f2c26d0fca030407092b90a721f7c3f687f103921fdc4618fc711a51fde0e480c101c24ae429c922d09f2232c29c8faf018214ac20f88ae8fe3030429587ef0fea1fe420f8f828fdb03042958881111e1fac445841f03963dca3f2c0c10fca1f7c05c87ec8fcb030401384b50a560fe425384af03ce100c22283a10fbe142441d927b24fa48d481287e5048e36142e08d888fdb1f9444788370a5e225a3f2c7e50ff2234c98188c28fcb18cc3f287fd2602231a3f2c52f0fc64c0c42244b3839e0bfc25947df866e1f0489847d583ce00a23e9c1d324711f2e0f481e503ce06cc0da92b68f8307a40f3832d065e06d430892b88f7f49bc668452b81da155495c421d83ce49f2060c8590fca21743ea836510ae0c4c1b4882d10a61f2c0c282950fbe07a40ee81e503ce3e5c3e98fc71e5e1b6436e86d70dbe091c060852b0a621a5433e86d30eaa1f046ba8d5b0f7e3d6c41382df21de3bf440384dd02ca08723efc85303ae21623eec1d7246d1f563e581e7105a4aa405c87e510ba1f4e3e588532606215a3e5c82d10a60d4c42e47c98c4a14bc2f945838c4a160a3e2c1e905691f063c081e906aa0ad42c9882710ad1efe91d88568f5b153c13147ab89f21e72142c28506691e9e31680c88f4b00f426590508f3b075c20f853d09651c5e965871723451e5612b82688f0726b429789ae8ebf3e5439dd3311f45196e020808c8c7b18a480f837a8b9b18d407e459989be3bfa29fc1cb0392071c49d44bb989a3b5225bc8d706f112ce3198f7c870718d41c144ad89be045477f44a58b3216548a844638b5a0bac2e6444d83363a2a03bc63d00ed0e4e0e79238871b1c44824438397a6485a0cfc4c52272136c792402d8c5a44f2014d27919dd008e17c83051475006e3af8383089a00a400d80231152118c01680890f561ffc05f80cf1a2d008e1c1815d052a113401184a50f06001433686e907321e72011c44d00460d7401640238046072c226802909660e341c984470b263cf42ec84b7047a067c462881b071f0c048d34023870611341c6839311a21fdc231802d088e0d7401180891145008e2268023005a1fdc014801b0f4a033c05f8d2b055e347a1c1c4ad0fee12b446884ad0fa623341c787a50706216c3f688ad01b6150439d4383871e1e9431181c526921e5422683832676067c456835506061e9c36c86dd0dae19d433e86d30eaa1f24094812b04ca232429f873b0346035c32d88c11d7a3ffc0cc852f21350e3e9a4844d071a0e3c25d873b0c0214fc4648839115a150442d819f06aa0c0c8ba891109e601ac1ef88a28f4f0c0c3ba473b9182188c0e29349111a0e3c1c9847d0bb206140d391650e7621c42d59346897703540698882895b3ce425688d50c5a1f7c0e88593089a122c397876d09760c1441544bb8c5a11341c783930b9a32542d68862895b113401684ad0f7d12de226802d08c600a489d927c895b0d4c79744a59a9611363e0920d089a12ec42580290036033a226c44d0f821fc425284670faa4d143f687a70a7a107c1c6838f0f5a0f6c27990be894b113446487d30f821fc425d80b9096e129425984ad0f5a071446887cb1092189429791fa889b1f043f8844d0f8a1f4c23488cc8f8b119423387dc8f4f22b49a587c4889b212c3e087f1097602e43d38841033e113423288d50ff620e480488b0889b1f043f8847f111a233442d85ab01a620e4456854111a21fdc46086230bb2071c226873a90831f043f881d3108220e445680d511a21fdc41e88c090831f043f8846511aa1fec41c88c51162108442047a78f821fc43d284650f4d205e1aa93028f830e3c25d8029071a1f0489d83dc8f834d0443487c08fe31efc45b863503ae3ce445d8593117a205c18087f106aa0fac2ec88b2912b06cc0bc4891a1760e62446c36b06e2067c42d453f8a7a14fc441c8ad2676216a434c8a308d6229a3d6c7ad0fed212e0449222907b0dac226883c90830d5431a81cb091a1cb479c87550b26209a41ec6dd1f2d20be314837a904f176431485f48f971f2c23388c08d6b403c81846b3817e31921c8c167073907fe785839880470e346e68e0109920e4c6fc811b03fe36ac1c880231a961e0c1cf86e30dda3bdc33890b51fd51a360dc861e872312dc252839083ff12dc25281ff07230a542d341ff872637e408d8d4b0f060e346e688830562209c346402383fe078c231802907060e34256838f0722) (ReplayFast.packedGroup 6 0x1b5433e86d30d56065c75e8f7103bb00e475640938fe6088c06081ed003204e419b81e903ca024c3e0883303ba20dc07b82d5109e04ec0d5806b0f35024e25c84a7096a12bc41980930f6910b61c2913700763dea171c4f91b59088e3f9801903ca07a406081ed106646d4421824f095e024c3d981dd1faa213c2d4846904ce04e400c884f066e07940838d6f09e61e8441b41dd803207940f480c103da20cc8da884301261ecc0a18139066e0b7c41b884f01ee073c3cd85ab042645ca049c1e903ca0c244d8401982720cdc06080190fe61f0404982df05620c240ee80b9020e0b8c0f6822310e62184317837b0dae1a9412542e382ba03040f281e705c608846ad42e383d207946ae8d371ae617d466b41dd8182024c3e087f3003207940f382e303da0772171c30905be04e419b80c1044621cc430862f06f61b543558fd310ce39dc432409383ca030404981ed1abe0b9c1778892812700640f481e513621f040f382231ab6024c0448864844704e419b88750fce21b4411886083bb340c0ee8d70843b132440741ef9a0607761238d5a80331fcc0f382e308ee08746c180c1003207bc0f681f105c6077405c87fd112e233c91f88c683bb03041278267020e02e4111813905620a5421681dd0f1e03dc43087e7102e21b20eec1e903ba366c7048d4f0226177435c8cef006a19123c7c0c10442089414a85310f221e3c6a5479182720ac4701478f83d2365c34cc1130aee1a1a216c78f0f22205c3c9401982720b8c15882df0182093c13380f1003209a42ab829509e607a40f281e7042e356c6ae8d711ad234dc6b986990d2608941108247022615dc26387330d56340c13a8f71020e1aec35b8cd70cde1c3475c878d085a14cc8108eaa85c703040f281e705c6357c6ad82210f761ef440382ff0f710b8e06081ed05c61edc3de87b90fce21d443682ff102e02e440f47b78182093c0f481e5095e079c40542e386ca04e2049c1e71aee083c04940198182093c1718267003207943db8107061e03dc3f8cdff110e33aa3dbc21d08ef03dc18742e38032030440d822108ee0794171915d0f761fc4173882685c703040f28dab1abe03dc0f6882680330c44060881b044200643dd82e30f720be442f42e385da0b8c3db48278f7221ac233886e8033006401081e51ade022c083881e9037079c4138311103635da413c139018207a40f281e71ab636146ba8d83103607b46bb82b11a721d046c448238392205c1238fc68cef073c33b47bb8182093c0f481e5095e079c16a8fd50366183c19a887d060a1eea40dc1e503ce208a23bc1e503d246d4060881b0eee36ac6af81ed08ee21ba411cd5b0422361240fc1e724fd206e0f281e90ff1205615890fc90170b547ea81b30c1e0cd2403c0c103ca07b41738d5e8f7b03040f288610f7a07b41768d5e8fff10142c047fba23a42aa3fcd1b5061d1a3668c8d85048e38120dbc1b70d191f3e0e587ce8f87128c3e147f7839622223d5c3010f551fd61a9882e8df7132437d46098c3a18223f9c36902710a160c4828488b313b422c47ef81d628ca394c1210e511fae0a892f08fd309ac65e47e584d632923efc26b18c115ee1358cbe81d3006c12780c101d111f623e857a8fab0dbc8b247cf8c4e2dba3e1c4ab23ed1ea6172916c827b078c09e47a1860645d23cfc62919911e6e18189108f2f071449a458d85d21632366c4a7095e142a357c1ab02ed17d601a8efc8b07132429940e381c63a6a23bc87308d61ee212ad00b1dd20952226c5db0c524cbc2268fc8827317d43cd87a90f42160c06087eb0fe61fa42ec8221202a061c09c86cf0d9a1b1c3fc86d30d5e1b5423b8fd30f2e0f9c98a87ee8b071e843d485f50182079c2c1887b044235e22c1c7a10f521e6c2fa80c10bb206143e18879044240b436786cd0d8e19f436986af0ef24b4c23b85830f3e0f9c44793151fa622023e1c1850f521e6c2fa81e70c5207243ea8c648f431ea43cd85f503ce1e843e187cf10da1f9c0e493030fab4a047e347cf83d2079c19687cf017203043e1879b0c5206043d481e518ca1f840f68d608f9f17d43e1879b0c5207a40f3832f0baa1ea494f8fc90bee07243c087e10dbe0b9c41747c38f4221843d481e51ac203040f6880c8f531e6c2fa835306ba1faa3cdc5f5112e1e6c1a887fc8f3717d406088290f5207b443a87a110fe08843cd47978c524ad47cb87968f83030412782668beb1f8c3e0913110a207a441b8835108e18a47cb85db03061b7436a86d70cfa1b1c3aa9115206217d41508593056e20c23e0c8510f821f8a358c6b10e4d1f063e08355106d1f0606087c10f5207b440147c18f4220ca3d4c1e51ac11e8e0e48fc88f4307a40f281e7065e0cb430791a48f37079c6bc4799a2ba36aa295c20f1ad903de25c81e9094e12d40f284af236a03dc18487c681ef07a40f291b50972129c25a84af13621f1a067c2111ae1030606080cf01ee1e84295879b08421e62295c52b04ca205420f88228f4303dc06780c1100620343d0880b06763e0a3d0c7c1066e3e0a3cdc52b102903de40f80cf818207940f387e50a96098c06880f70f36033c423888b03a61e8433286db0f851e860f380fb017249ea067c79b01ee07940f380c10fca152c13180d103aa033c31a8789091a493c398806b1f01033e06087e504ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c37686e31dee00f40298caf081a32b48618c970aee21d423e906b247910360c383951fc906fe535846b12c506c62358bb6830f31ac0c38c570146014c0df84830362121421a865107b219ac4ea925302f2194c85c82650de62f645b08bc917aa297c5a58ba5163e184c207840d06a216f412a46f3a1ca028a335c0a318ae4ba432846538146433c2258c588ca319440c38c570c36182c2428c6f0ade17041d090248ca310d40c38c5707f6028c867887d0c36182c24184851962333c65b844b080e2f241ec8c6f0ade15745f9443598ae10fc633418798ae21f46618cc11976131c0c3843f1971061e43e8c57198615d42008c210146433c655844b185e045401c81870869184e241830913a917c65b1846516c116f6232920903da2e0208cd0e7080e1bfc37940a39856304c635811901461104861888b18f9028e60980a318d605ac08c8c57006a014c633886f022a3d843298669092a21fc2de4119982600d463580a302d6014c21f8c67208e19a433586ef0e22194438d906302321f321cec0f5101d0e36576872515e50c5643a8c42837307442d58722814731ac0518c12830f04542ba80530e2a1c443388763026a167c1d08c228147311c427838d10ca120c051889313d9028e447886500a6184c0dc84850f9a21c463e8c2b18ae110415882ad02ca444c1c2887f10de27fc6278331188627944f989f70fae0e7402586690cd6189c5ce89bf062a132431c80d70ca2061c2f883e910e6028c3c0438d909e0e343e6c44518f90e36623884f10ce223c1c6846910ca11943e689f1090a278c3e885ab00a6184c0dc887118fa30ac62b844105620ab4889887f10de27e4627833118860e7402586690cd6188c4de8315098a18e406b8651030e172c1f4887301461dca1c6c86509060e344f4889382ca30aa1c6c46b0742223c029887118fa11041568c6710de310c1c68668911f014c0df8483036228ec0bb89a8909f213c623488d87ba1394283484f890606fc0d8817715a20c3c42d888d0b26111c44780531856319c621803502ca0b0c4378c350cd2213c3778c6f10c62fdc62c488f80a630ac633803502ca21bc334866f0e221d9c1dc905f18b22fdc637488da18610fc445cc431856315c0b288748947128c283488996c22d8c443c4651475221629789ea90eb132c43a488388422ab2329c05320c6194c32b866d0dda411c1cf84c91861220679f82dc90f324e447c894a8f73430c64545c7812a08f21dac4070d09014e029829506d1014e63b83b500a631bc2228c57098a30ac01e839f18c61b9c75c8c4f10b2157429983590a69014e1da8053052a20ac62143b598fa0ed462745bf80b642421dac2a918550466604857508f2437c43f804d1e3210d41da846d00e616fc08b811901aa10840ea8f2109190c368618ca085f3009411f405385f2311c615826f03c60c3463785c70882014c6358c670afa1bd443c8c13109e012c3dc86570dda44bc43ec44518ad21e62208c67071643848728c57007a13141cf86e30d12216463b430d84de0a542e3830d18d5185e47588e708ca23ba186c44518ae00f42208c670afa09bc0df81b10c2e121463b84c9073e1b8c3889193077221fc62c81eb229e0b740bb830c90e7012c439807285f331ac43c844105f221f443f84850422083c6378c671826112c8a78c5885f321f417982f905be06fc24181b102f2271a43fcc670896437a43ec2df037e31ac0d8817910f7120c568487998fa0a9c615487585423d5a439c0f518c521c6438803d006e3032438cc2d006a3052437cc6720fe30aa436c03d20e21b82435c4e507a11bd622588630dea412217ac2f505f20bcc4e142f592ee0bd455548699dea32b2433c1bf090606c40bb89d490cb06fc0d8817683ff00f47b14137807a07fc09b486388963b1a430cc3518ee316462b8c1b18ce31ac1cd844b21e1217e07a8c7a90bb11945ed485b8aea15dc428c85118cd216628b851918ba433461e48578906326477a8cb290a7120c64f8ef5198d21468618c42909f084c609484b9932326c2038c969093036c2a08254908f0074046484588ce3ef22e3cc2b0b8e31f2421cadd0b362b6a420c3ab23da023a41fd0b112ba0cfc4af483b8562300241cc33f0e4920de00a801d0162022c0b99296906b457c7fd4833979e11ac4e948319062279423289e09063119c5fa482f9792119c4e9482d87422fa2415c4cd221d094e12982dc904f11a48e045678c62159a0fec141028607f2401c0931005208e0a5817680c30194030481f8e6e1b7c960481b9b860a846c6480b81d600ba403c201256d1ff61a88f828fe706141aa8f5b0eea1c9c0b38f468eeb06147ad87210ee91f9e8af841925c11f1e0c281cb1fc11ef621191848003000400681348d0b1a141db47bb8126203237bc1b921a107f637b81fc8f7300d461f44e989d24aea00dc01b18311ede00d8fb48f6b006c8ca47b3803648a23d0c01b243905d600d81748a9b006c2a64793803640d206ec01b01b91e4600d90268aa7006c2a9413f803604fa3c7c01b15311a9600d8e8e8297006c0a541578036055a017c01b005d12f600d84bc8beb26a451d44a78b1610f223bc2a70ea619b478641978972129c25a84af0f8d024e060824f04ce006404980f102720cdc06087e310a2211441b81c91f2e205c7e381850dba) (ReplayFast.packedGroup 6 0xe42038eac8f732bd450a8aed15e60e3c53b47b1895e1a0c2678f5c8e47343c6ef82471af91c6e5b28b5f083e2d8a257c44507b214341ec865b0082023c391868302e21c6c25747a5964e2c7c2328b228f1717bc70144af89c612bc0ec81030846070c784878183161cd60c4802e8e370f641b983650e351c8e1ec865b00821a0c04784e309ce12ac0ec8e8102f206f40a48423056a0ae418f82928e372914625412b899e0f6445f804102551c5696f868282a3054409347119dda457a37fc375029a070a35ec369065d15e640f916088eb076407081c28437206c69f413d84364a84769412b985245ea094c01b0bf500462ef81cb08d643a4395871f0eca0e240c284750e5a19ec363872f0d820db43169117222a0c6418b8579200202740958129027a4124753871500221af48118fea8de73c9c20143c187824c4a341c4cf07b2142a335c0e904c5194e12b930c8c77018c02f81c28bef107c475458f824a163c8464051899600ec2bb838702263ad443a82a10c261b8c37481c51db2063c77b8753228209d42d081410bb6188c2fb91f30eaa3fb402886828c3f00dc42f461b85424502309c7351e1644aa2eec5491d3610648e345bf81da3be22dec5b902b21ab4994802f01ba062c0e1459f8c2a13b407183cc8acf159c2c4c58902d6059469e458999ba059c6694567a48233aa030c42101aa0754332875b1fee159a029c05300c113a602984e88aff014c41b428d80a60a322adc053264903be02980ee8a1f014c8d044ff80a647f2252c0532611126602990a6890b014c88f448380a6480a23ec05325b111e6029857e88ef014c7bb443580a642b2211c0531e1d10360298588823f014c08f43b980a63f621c8c05316e90c560298f06861b014c766427380a6187a0e1c053038507ce02992d922ad064e01f89aa830f10645ad4147880e0134975842a818f014c03083cc8147130c2cf874509fd014e6158187018e00f402983990dc63a741ff90cd0862121405184a5229e0e5461e886118ee306c896824f1f41014e0c380c7090a028c252914f007a014c1cc86e30dda1bbc3888671028e32d4654904710c60ee46518c830b7e32620a3c485014612948a7814718b2061c063803d07321b8c3888ea10dde318c22584070016464a0a3c187007a0e643718ea10dde129424280a3229e318c657840721ce41bc64392ef1925031e0638485014612948a78187007a318c02981f309923c0c37186ef1d4209cc0a38441195a32cc20390e70a2e002c1f78c850326003c7b78c9d0586184c1c88ca6828f09cc0c3803d03e63c0c37180c7196e332c0a3830c84e7061c01e81f31e061b9c75c86ed0cc61b8c74e84c9018e0f9c1ff8273113e309404d8ebf048e44b42ab8ec5018509ce2208c6683e7031c6678441198d051e0898c63018e121405184a5229e32c420380530dde3bdc75090e7001632240a382728017126c24c800a8327044c24280a3094a453c6568c6300a61bbc77b90e704e632140a3c2bb1edd031e06385930819031e0638853030e132c01e839f0dd21d4c37686710dc63bdc25284f3062a028c0358053090615dc43a81130f4a177439a8275247a16841b78fdf038a188c23e87b120d61f3c5fd40c7830e132c01e839f0dc63a8424280a3094a453c24180c7028e064c0f0851903e6108c1ff8c1c8847318c241885720de212c203886883e7061c265803d073e1ba43a986e31dee1bb425284f3062a0e14029857710ea044c2ee923d0b421a241b7862303ea11f4835878a8327031c0c384cb007a0e7c37487530dda19c43718ef700a6064c2bb887502261cd413a85a1038a143a005c3ef00160eda0c9c851028f061c265803d073e1ba43a986ed0ce21b8c38884a509e60c54051806b00a604542ba8eb324ae3d8423b9193247a07142f587b0818f1294063814703e610d42f58193084510d60c384cb007a0e7c374875300a6216c2d04423890a028c8a78c63030e30f486688570df631620f9c1df030e132c01e839f0dd21d4c37686710dc63bdc18a805308f215dc43a81130bba1cd415e82750b4207141b781f3031e3f2c216909d0d9d051e06381468327061c265803d073e1bb433886e30e221ba425284f3062a028c0358053022a15d47598f61232648f423b81930f61051e0c384cb007a0e7c3718ef70b26121405184a5229e318c029840d086a1bec2de8f6f0576450442b90cd0f723242063c187099600f41cf86e71d721bb433186e31dee1bbc74e8593090a028c252914f09e6318c1ca8053090611e428c809b0c763afc123912d1d0e0db42ed855b0abe031c061824f01a6064c0c790b708463e845f88147086a111c8a090d921863202252c187007a31bc87186e71d72129486683ff030e13146318c3d183631dc305c55d1d7d129662e861b0c1615bc0c3803d18de438c3738eb90dca18fc3768671098a43841c28053090619ac27d865321be077c63b88590a6612946358c7d17fa1104437466b98c631bc2ae8c768ca7318c0c3803d18de438c37686710dc61bbc87083950146014c8738407186a0edc000910b080519461588368862b0c5437081868c2733342208cc4862b0c543768671030e00f40298c7d088221bc0ae887b18d516f664190cd18fd0c560c38593090610346358c6715a2430c0ae8314886b302c0c385930dd2)) (q (ReplayFast.packedGroup 6 0x266e380091b8908ee5cd823b0e1f07643574009880e10ac383870f1d42195c0048072974b15dc6fb423b84ca4c345d28b9b1f4e08ea467c407212e1bf421548cda4ea272a11dc1ab261a079c96d823b047a007438092db119e0c4413c88cd05b9233e16d88cd9136133c201423783ce233c18888cd04f222ac307889b066208dc39a4ba5974a09945e9d30d1f4d2f3668482491b3d2e96132930d25b6471c5cd81ab021a07643bb830f0806133c28588e7173b27546d54b9b84ca4c3498a812f08052e6610a868c971f4a8c68c4239811e459c18a832104712e068f192610052496c3914b7ba4fa4bcc4ea48cf919a0dd44648321119d2dde97083c9224e40ba5bad1b525c23fea5b7c9d5178a4b848da48cd86ea08ec27f852311992d864b7897505ee260a19cca330671129e25384469697138c2dd4a99840200ba527c33b06a6293a4b5c83f12d528ce1a8835d068a2e624f4c23b047212a486b49e193c22ebc1a38b8e93c30d4c19d8b9a937b11e420682b686b30d2c1ab835914b501ee842807a935f115422349ad93be270c4b0881713ad26ae0dd81ad02f126a60588ed692bb16a47e649558a4e12f246ac36911aa0d924a6c3f30a4d250621c845c917f3e6c01788bf050924d67a0902e8ba318ac2e848a38996483c70445e1866a1784451491f899a11e42d3491188f211f422348f984f20d92479c2d505ae1a94307889b0156149a473c4e525bd22ae1b98273061a22aa0dec619037a118246bc5270035234e30788d2911f223c27f48d585560cd2464c5231191234e293889a91a345bc4ed427f819600bc1b2818904fd233e0e188cd859a09ca465c05307a12326191823a918f0fd474d48c59a62170c69948c380a60f3a460c63b040922fe307831f05b922f6307831f05b11af61b082870d7922ee16d82dd05560c4245bd25315562b1c99a8ac09167166c6d8488391062422458c3091f6122be0ed830f0592070a456cda71b46101c6d2427f84fe0cd2455c5e1097922a67eb85b50979229e6a591d11c050a0e0a5828291172dec4458bbe9147178c25e416382c633540b38cfc914339fc73e489f9a461704692489d86420d9244dc5b70b6612f244cc24f01820ddc11883210296070a30bc94d0c2d225e2908272912709cc19a840d0b75223e19081c285cb2ddc1728bac91170bc44e5487d90fa222c72d85c51cad222e2e185c91cb121fe01b84c50e8d21f671b8e330b8238c243dce270b82388a0cfc577033d21ce277934e82c705ac0b18d5890e34bb478f486f8b720564241879090d306240e14867899221962c0876e909721944258a5090cb0d4c1a88a6690b700dc025885a8dc305943708ef100f517c62f88d4690c3298c1a88baa90bf45141a883531421216e03a907d0c9e12447494859880e215e84a870b8e1610aa429c15b0385214697f830e909f36dc2038db490970d745d7484182e605c4241483782e620be0b881c2905b13147c99136903f012c26e9086854f0a9c6e1481b821204040e147cf80ae46b23e6cd1b098234623d8c483005d0ed61da891e8f170da48c382b48e2b0dcc191863708691a1699b8a3a8d0702cc0e146699ff21e922f8c2a71bed0ba65d882e917110ed61da8b1c895b142c188830f09c64a221dac42116450a3e28883f8845b032c01741dd87ee00ba097c3d9229e04bc023805b088a10fc20083fb00b21c540ee801f003a0634147822d076a12b46ab8e171cd61f4473244ad9bbe3e3434243b5a29e0f647348e6d1cce34bc2039105179a2c7405f882f00fa2502116c7cf103608b46b58def1a2a04646ec422d87120c4c08a83b51bc23594687909303be00e404e8db50c820c8434e822d1af90a3e7008d4b1bb6379c1da8df883bb19a40978445099e0f64270805b00ae007c18a810b012205cc341828f04da099c2b682630be20da46f881dd1c021e2c6de428f899e0f64097805b0cd20c54085809102e61a0c8a780590e2a11142708057003e09b4133856d04c617c4256840d051d12b61b48683052e12b451d45f1856a0ae4206831b052512b62f8850b261612b415a46859bea1f3c1da8dd68d073e8c271850a8cd3453c09780590e2a0f6483b8c6900fa2752270c56b09c1197e29083f889331bfc28584e3093112be158830a895b0a3c14982b906e60c7c21a444ba54a0e0209ec2e703da04f21b3d21b127107764a58bd1084220b2097c04107b2196c04786830f6212bc27184e709aa0574078914f087e10041fd88410f9e206c1c4812f03ba37843918d0f1bbe37646b28575098e00e48498517022a077c3448db50cd20d9c09a831b22fd07760ee83b51c023e346fa43b5822a0e2428b844b1f1a37dc68983b51ad1112e28b8115071235b468b8e03076b027401c8575098e16620eec3891bde37f46fd8d6b080e131c28b81df00aa1a145af859717a104be0ee812f076a37bc68a87cd1bf50ed61da8e0108962d821dac1150712145c2568d1d1a06344c2ba84c703be01541da44ad8072197c84d41dd871237846878ddf1bb235942ba84c70072426c28b81df1f7d04be1c4812f1bee344c6fa8def1ad215d4263809d0072145c256412f880e07748828bc9025e112c68a8ead1bf5206e6f38de51bda359c6ea87d1889604542ba895510c5077668b81dd1c011f3e6a38d451a9635247c68d428f9b) (ReplayFast.packedGroup 6 0xd445044079881601e20fdcab306a2282a03cc04b04d612240fd868f0caa01d4354807883f7012c80281fb057a415c7e940739ac6012c9868dc710be083c03984090dee0d4c1ae8a5280e716a4628826b09e601cc21787090e9614cc2f685e880e716a46288dcd04d613cc24385e90a6601cc0b28d408bd317bc2f4835306ba1ce452c876b0b9501ce3a7865500e61b3601a8d408d5300c48d78697878600ba0b0c0f720aa0994826930d262a2dac2918511043e02e4279855701e21324433876f0dca1b9c3848eb9085e14cc31384230b5212b40c083210d2e012c902880f041e07440b0835306ba2964125c46b1f990586135824b1b6e31246de86a9081605840d346979ace358420585e906a60d7439f8a2c846f0994986855701e204042b68109046e37146b186931b8d08de9338265261a479c2ab80f10992219c902880f02ba1a5c10788ad061e2e5406682368d2f35942038d668c070994986931516d6148c288904d20aa087c135855701e2338466b8c0f19ca132421185a90d26338c256832119be0e5c37286e70e123ae4215842f0a66102431385e906a60d74301921914591a4e87384070e1512b608484ac8d0303dc078810719ce2f546e44657820e0f7228dc109084612b640d805308b1018e031840101ed0c96065814b0f660c3a110cce319ce336466b8bfb19c9018e13292db0aae03c45ec82211f423d048af8f9b097e44cc00e80631ba233bc6ef8865080e0fe46f5415fa0fa103c4074063948609941108f9b00c6457c89980f7017214dc5ec815f1af6371440d824503020ffc6e3840717462f3c63c8a5c82bf2f64521826504423e6c0238f41097e3c8c0f584f30aae03c40af82df05960c9443392050ede085c37286930d2e1c2435586db085e3dc47698b48864b09947cd80631f4203dc05c853719b2206c2118245064a337a0afcbd90442290c1328f9b00c6011c8af91331e8212fc7918fa101ee02e429b855701e212b44339205043a1dbc37286e70e123ae4217881b0302057c604840f860a0bfc5d6415fa2be05745e281d1097e07ac05c833702be146429987f7145e2124528415f82ba09ac61b8d7d17e6092c207815f0d4e1a02256cce319ba0ffc672840717462aec1808bce844303dc5ec80f1044237446b8810719de012c25684e50a1612fc28d86cd0792195c6e08fc3061e0c448da827914891b360838cef0aae03c420288648caf139428584bf01e23f0c5f8451b9ae233bc025928320f912b607b82211ae2290c6c38bd91bbe12b41ff8dea895b146c5fd422181ee02e429b8bd9148609940838109095a35ec67082451b66195c272822117ee1b3237bc8b908551b36272850b1d2a36cc6b1804b01e22fc40ae8d41006a2dec03942219b4239745c38ac5151e2aac8bc83030442230c4bb8aa5063a26c232bc0f714862f642568d7b0a32358c8998dc50cae2fec6e34657a5b602ac1fc44ad821202e429b92db2616155c07884c9095a139428584cd0d9a219c01b876f080a1bb485583c9018e195c023807302ba1bdc1878311236a16e413c85e508451bde8bc8b871aee09146cf8729056a0da2366c4e50ada15ac08380b90a6e33641228cdf0d9a2f6c5fb810709ca142c2668cf102124c2c0638bf102ba1bdc3948cdb10ea334a366cbf7079112b626481070d9a155c0788bfd10ce1dbc933880f0dc6057477b8567061e0c445e28d83048a302c26687b30959302e5e28c0b07fe213a605c29505760aac7018d4b2282365a604cd77048a367a600cd5b048a35825fecce319b2335c28c8bfb07fe33925fdc0a1080e42048734bf787fe4c525fad1670d4a22ea5f9cbc51b552fc61e48311061e0aac5ba4bdb99ba45e45c34bd99486099407b80b9020e042429b8ce71b0237d46e48245099236e45ec8f411e463e6c26682bb0c7637dc3b786e31dee0d941b48313063a0a546ca857704e12f660838ce701e22f566b4804b043a37c40b28d46864b0c941b24b7b8c9e3bdc1b48365052a0aac18991491b1d296e77e8d94949f041c07b4a43a5b603dc1328b6a946714842f248bf803220423ffc14b02f110b60898613017610b211dca33149e290c1a38a5a832f00dc81b807281ef065c0d58ed10476065c142894f038206ac2b6856b04ca126428085030ffe0e8493e831101ee0f748af92ff097a22fc30785b9058e0cd45ec48bf84e6148420147ff84ca08ec0cb81ab24fa0a1424c92f315a207bc8af8faa83df49fc014820f03de4a0a24cd27d13aa2dec5e285b90622457c45d82dd04f22914954428583563b445cd4197895e065c04482651f42040c085856d0ad60a141ba84990dfe31b437b81f3088d0a1614284af825e4b240954285847649ec0cb808925b64c2c8f18403170e49fc1428c752266212c1fc92a9004a12bc87e428582e202243668103021615b42b5855701e2239c28584bf18da0a1430c853722b21ffc89b42859d3202cc3c98123088d065e11d8b9b04ca3e84081810b0ada15ac93e8bd50a02140c03f808507ae0f647fd819708060a141888bd9115609e430782cd11360cbc1fb88be97b30d949548a4914662c240dfc465037d0a161ba8bd907ee148401786a50fd60a147fe912103852f661ba84bd113610347ea4bd5a4fa0dd47d091670fb227542dc8159236a09cc0e1832b03192e6e3bb830f24fd))) (q (q (ReplayFast.packedGroup 6 0x18342bd8239044201041d085818bd2212c954457b8082040c0858495061e0e845e28e00892b079c03e8171038613fc05887348473126411081030216099489984951bbe1264081810b0442099430386050c1a155c11c83a10af649fc954816116d247e44f0457b827201040788e010af61ffc05886ff170e172a2bdd1671ce108e624c822100820994303823924fe05848f483a10206042c30385810dfe15ea11cc10b074208e22f6c979159a0c0c55645cb91820af211cc04104722e1c6d744998206042c110860d226609942ab84990bda4c342e584ad1a1e180e1248db4895b0104256888e8bdb155c132913304421264020929f074217a6081810b0c1a160418a81c302e2023a2e5c55704ca44cc11084990206042c30680f10a62172c1d0884b1a15172e2ab82650c1a44cc110810b02061264020851b0386223c1d085818c0e22fc2a08b9b0af7436c5fa454180fa14de3c083648a63091c248851b111e49ec4678d7e8a370104256c05902e20e84047420d870e37cc6f18d471b2a37dc26084db0a2e027401c857702261a642cc83131ad213fc164820c8933040c0858607092a0fbc3918da302c2343c020810b049236d41d08238892b0104986927f02c20e843038e8121b63e7c37f84a926590fbe07883ef1b4e3424244c8cf1b490fbe0788489253e12446898d110a2e101c349842b1a061c1c02d90a11d4202541f74491849236e44678db68913058402083a11d023e7c86d84ab1f621bfc7989170847318343038e81047244347d8422180c609942ab822100a10af67248e430d26383a028c57b01e249846e88e051a3637d46388ddf226e136c372863f0e1213ec21584071bd64c346c382431b820da415e8daf05620aac6a78e0900a2366a243c21510fd102e10a87468443018c132822108064c341ef81ab01e22e040ae849917350886132822108131c8c1dbd30d0805088689984030442018c132930d1a324a7c8f18d0503c214641db8d0906d20ac40cfcd1d070e0aac680819f1a0d0ede110806304ca4c3468c84db23c649842ab82bd06af301427d42218aae018c132860d0442091c9868103021603c49308d7b1b0a44dc26d86e30dca1bbc31f870909f610bc15e8d7706ae3e7c02d8205059212a41bfd32d03850d5e6ad8ec708ca49f215ec5c924f909d67e98ee906fd08de68c8de90df6373a110c403261a49ea0b0cb8701121dda07bc0f119ce338c6728693046d01ce2c08f0280c703dc1ff807300c605841eb8cef04ca457c6b8804b2592374407882750032018c0b083d700e609948af80f1259237442b5856d19de35c4025827525064c54281850104420af41e8806506ae37041db830f11a622ac11d435786ae0ede0ae819686af0c3c46988ba857b018c0b083d700e603dc132915f01e24b246e8810919de35c4025827525060f0c13bc0cb019a00bc9948823061d08860b092c900e603dc6e8931504ca018c1eb8cef006e04242b6856b020231cc281850101522dac82684b1062622ac06684ad03120c9c0178d9b07862d2c0f982bb044109d6677803704e908866fd811b0afa08841cc400b880e0aec639842b0e0e1bbc77b8ea1076e002c83784971b0e0fbc826850f001e0c4c13b8d9a84eb40dc03a426b880e10ac37e906e80e701cc0b0826522bd09566c082451b71088e18282ff14b1088655082768013087400441fb99be36cc427886682c3018c1d0816080e7018c1d0807283ef0534768407381ee01cc05c853703ee35ec1228db304420ffc0fd422181721eec00c826a83f7018c2b6856b0a0614040fd834a83ef018c11180f10aae03dc340807303ee15b42b580b90a6e140c26488670ede10143728709085e0af40558275048a0954110865f036e0d5c055836506d20c740c483f90962033413f83c316962054479427581e209d215ec68101e2155c26481f70ede1b94384842f10ce01cc13a824504aa0af41abcc011b7a012c407832582ca34fa12ac0c10f76006406d85412086095215ec0f101ee018c28085030d0201cc0fb85570ad615b413a84c90ede1b9c75c8e9f0a661b94384842f0dc63a8474e8867006e02e429b82bd00964814407820f064a0d2e4558364864b057430788d30a4e0c3c25e83691b5615c423c829508d63b646d842bd8c4e359c050840b07e217641b28313115608bc2d4873e84eb13246ad8d830096203c0b28d388447018c0fb806b07b907de07b81f7020e33820fbc0f707fe07da110c0ab0cbe146a0fbc4c901ee08dc05c853700e6018c28185011d3e041c2b5856d19b208841228cdf06ca07dc11187bb04d72094317881926021f820fbc313020e336467280a1262a0e140ef88ab0c1e12b4293831d097a336c2b8847d19d2046c1cb86e31d3a3bdc344822f03ee09da11bc10719ad07ee3078527122212f20b0c0f70cae018a03cc0cd064901ce34081e701ee41540548265209a4c34527931506262dac29184b10a22087c03185030a0213cc2ab80f10c0608dc0b08dcd18a2358c6e384230b5212b40c0832103120c9c6d98d8f00e612542488531098e01e4107827503f610ac3838d411dee0a741354275885e1c1c77b826b06960d5c52a41fb9b9a121c0fd8d411e2205944e8426b84e209d415d811b169611546e541fb86a23b4c36c86d50eda1aac2e58fd3146101e60fd8079155a) (ReplayFast.packedGroup 6 0x187430a83110616020c0b886ff092a0b74205929e81bf37cc68c8237048e4c346c2400ba266018c13285570c42181c3068147020e057c6ef800b19de037c1038e051bea361c1f184db070e02e40fd926907fa12446f5881b080e05d427b8bce840f02e47028daf042a0f8c0fdcaab15822b1c0eb83531f15037e07883df01be0e1c07892611c0a136c6e88d8710fe49a4248881b02eb07ec16f80b9066e102c1268d4f06d20d946cd86a7052a0ac418986db1c121a641bd82251691037e7028daf090e3742005c109020203c40f380a9261a2dac82684a919de01340ba820d0086143c40d8189005e037c1038df5001637aa106c21f07be09d49348491111e07ee4258dc082eb2dac254904d0152087c0f3822124d209d41ef8043041a05d46d7415f80c6051c083860d0c0a181c89982650aae057c0fd80f119c61a1c0218d7d1bba078412284c11b6a1aa41fe8d431baa00d41c480a10b8e35940f284911036102c1b483651b2209fc14a82b10626044c0238de10c8a1ae498d46a9808604246d180190dfa120c40d840b05b205d2343cce307be498445f8d7d1b8a09143b78db50dc63bdc343870b1a86206c205836906ca364414a82b10626044c98d8de08d0f1a1c6d1415f8aae018c13291330c0e18143068147020e07ec078838702be1aa43a383fd0ed63a7c38387291bd2351426084db0e16206c205836906ca364c14a82b106261a646f647078e16206c205836906ca0a5415883130e0d1dae67386bb8d7633623a3c3fd0e863a5c39482548e8733641228cde8e0f0e1c6f984c109b63a7c6a38df70d323652354c55700c609948998147020e181c30681fb02be1aa41ef80f10e0e212c0268db3043a05741878bc51b791cfe8088d848e0f03c42ab806304ca181c3068147020e44cc30281fb02be1aa493087070e520e1c385881b08160da41b2829505620c4c39f84db07fe3a7c6f68d930d32351239fc3ff1bd11c2e0d988d48e0f0e1c0788df31b0209546e484db10fe14649228d470922206c205836906ca365414a82b106261a646fb449183660b2424846a9870e33849308cd919da146412284db19be334c01e8f030dc61b9437390650c7e3ae427d85330b2a1944678415f83f603c4354815f0e161bf440d83a10e0d1ca6135840710ae3612383c0f10e0e36b41fe88ad10ad1c1e5c382d907fa102c4258dbf109e085455d46fd87c606cc08488bf0dfa1c1c55d83fd11591c2e6f98da70982136c10a807b02d637c20afc1fb0d520f7c45f804d01e2042493086fb0e16206c425815f1b42219c1ff88ac82bf2e1c16c815f081636ca385c0f107be06cc37e8da11b5a21fc383cd6f0f66230237ec7b3170d1bee6f98da7090e3722354c6a9048a3362354c0f10d52336467383fd0d7709ac67240198f76006441291e905d62022354c3df19be22fc66e8687970e1ecc40d82d908170c741b241fb8212040407881e701522dac254840b03f6377467184c10d0e223c6da86bb10951a1e8ad850f1aca00c42e341fba61a02a40f38109020203c4343804d0d5207ec021850f111e1bf442b86fb109d1bf66df86fb8742212a0fdd30d03ce03c41ef800902ba0c3c42581fb0f66223a354c10902021aa435dc3a107bd1aa65b584a9043e09d4922915b111e212c6dc468781e233b46728ce701ee136c20380ff0856011c3a187068a1f1a940a5830e88172dac254904d0152087c0f382211ade09d41ef8043041a05d46d1904d16d612a41108d6f261a03c407b8da71b4a1aa46d6427595762a3c5558ac104ea2b1a110c2070a1e3f520bac1750eed08360f38fd50a1e1eda0a3c60500c609942ab8221129e051c106840b1a36126446a8dc089ab130c3288e088817377c98680f11c0a37d467788591bd508360a38221129e018c13286050aae083446a929e841b253c30680f1261a08346878ddd19c6375430184c100660e2428b809d230e36440f185c71aca124415d840b0622442414a8de11a860d942bb914102260c4c35d86870c9213540238ee28b8f084c40f4491861e0764460420da61a253c0d5860d01e208342488d1119a2344c42c8d1889230aec1c3930d0c0e03c424884df0de2461c02680330982136c16e840b0622442414a836506261bec4678d931a8a37b40f1914102261a6435d85110b8e192237dd30d1bc6145c8c38d950622442414a8df71a8e0d9418986988def137c37880330cad1bc66f988cf1bd1137e67288cf19cd102e0ec86ff1d0a02b4850420da61a253c078830f061605740ec88c1041a492c14288cf0d26340a142d26b19c90836078820d0f9a340c6688d1909be01ea106c295261a03c4248918705623a0c10688cf19ca359c6f484c1103d051e11081ab00c60994303855701e2102c6d781471c0a1c8c0148b99050a0b6468d8499006637043a384bf09863824340c2af221d051e0788daf261a37d46ef8deb1c0a346c6778033042a051a205c22100c60994303855701e2102c391802924fe2e6434087cd1a32136c03d816b24f91a0612380331b0a195e2608746881706ac078930d0cae102c8c382d9170e3d143bb440b8d021f346898d0f1a22334468c86f108151aa637881468d03124430146579b4e3424244c4891b4508e611c85cba552346c24cc2431b0d08e688482ab1a9e38243a08d9a844308e424c822104ca)) (q (ReplayFast.packedGroup 6 0x248af90550062019402a888f061e02aa018c0310016018c1328b6b095204040548b5b20aa079c084810701ee00248af83d10142033c02a830e819f018c132800b20aa041c0f380a900622dac254810116b600241e880a10212223c8af9179015735bc3bb885f1b3d02860ab804307c900c6005806304ca2dac07b9055095204040548b5b043e0424083800922be0f340328055061e35bc13a400b80621c3c0318031001603dc132800922be020c044814700c600240448a910ade020c2c0800b83b21abc132930d262a0024044800b06e627a2018c03100c602ac187831105760284702823924f9028603180ab061e00c407b82650012457c05081ab1176033a050c265261a02ac187837501420022067c06304ca00248af80f700a208ec6e040ab8062018c132800922be046c8bc80ab1c0a49fc93e80cf15a102ae03180f704ca00248af811b05b606ac1ba80aa823700c43bb8dae81ef181c85240c7805e011e08f8446806300c402380c7253e06ac30a80f6818f09940188549001247fc00e8bd32245011e01885490c2a09940048a9100ba02241ea9213076e4a7c5cd8159018d00c6031856f0c0e00c40d58047253e03de76880c784ca00248af88bb1735011e0318265001215bc303860d00624c3498a8fc1043e06ac8af804713d209d40ec805124e100c6031856f0c0e0994004915f018e4a7c01883d5008203da018c0c7253e018c2b786050c0e0994004915f23c600c40448b9b117606cc0af40df84f20cd2018c0c7253e49ec031856f0c0e0994004915f0aae03c406f90b3080a01cc01880f78bd2051a06fc2650012457c06f927f22f2058206fc60704ca00248af858106d2020c92640c78012018c2b7860d04ca02ae98680a180160f54201405589fe014616d933305b9011e4a7810d018e12a47a8400b80120174081810b04ca4c3498a914b079612a411e80b11d32459a004c0091bbe018c0288009001615bc13291e70aae03c402383fd1b0e37d41358dea808f018c02881070012155c078926119de01347028df51ba244bc40786e30dca1bbc384904b085e119c700400980c6002c2b7826500a2479c08481070c3a44cc2ab80f10012338c6ee805503d6497c023801d0c7606046be82451b6a0d94189831d1b2244942008dd501420e2428c81e11bae13046e2803710ce44bc37186e71d3a3a8431c8eb9045e0fc408d85331ee21ac47ad405580c601440048ddd0982041c671855701e235942e380351a850026028840101e2155c0318051020e002c2b7826523ce02ac899805524be13ac00e80df003e011c07b83ff10b2136c26083871d2e371c74f80091afe44bc19b86e30dca1b9c37790650c7e1c2475c904b09f610bc299846503a2175c2ca8f3c81ef03c426d84c1070e37246c086fb006e0b0c1cf8d950dc61bbc832904b0ae215f4224843d1bdd037e0788ce7224a1aea055c55700c60994899800b0ade0144083805524be00748f38ced1be603c489280de80ab03c405584c100aa0ff407b819f0b8e00d46a388591a89067e6b488591acd015605584c101e2067c02a82130b8e21fc366405581e235a442c80551acd067e1ff80f681bf1ca46f440aba3ce37cc0788d8504d637a402ac0ab2249014602a8ddf00c6014402a894f001615bc30882650aae03c406f84eb24be00748ff8d1b09324aa40afc365066a09e41b440df870e49a406f8e0502be00a40268d1b1ae2361c01992e50b8e193c2618fed1c12110c6fd81151a9d057e98681fb1be9037e7028cef10fe374202ac05100c6002c2b782650aae03c406f872323fe007492f8ddd1a1e130467180551ac9037e2ab806304ca002c2b78051129e184407880df09d6497c00e91ff00524a7c5c78365066a0b0c93f8e831732195a06fc55700c6099402880f101be4c340148b8f248e3a0c32b40df81be340c68986931a21037e37b86f109be492c42c828480ab00cc2e3405181be377c06f8d1b0aae018c132800b0ade4a4c06f8051033e49ec07881fb09324aa470283870082040c08586151ae2361c0ef80550136057c103829505620aac26a8e091a9e366c2bb8039022619142cc86b9044e4c6a103c61506220c2c03e81710dfe0b7405987b482bf01040af41fb9ae21a4c6f5419f80c60994005856f01be014498691f103ce067c0318265001615bc30e80df0af601420cfc0412526151c30a855701e20af40b08fd51d020a1c1d1878e80a3018c06f82650aae01420bad2d5226d037e0318103001615bc30e810b01be05d4391826523fe02c40e191f11bae151402085470c2218542ab819f092a0c3c16284ad0661067e687930d01e2180c24491bb1faa05820bac26501be10220a3d27f1d02058206fc38700c60994005856f2526040c08585470a8a184430a855701e2037c0ba929f033e051c14a82b105562e3c26d81fb1a0a3474683857720ca1d8c82f927c83f718741fd8530833f010493f816100323f5474083a5097a09f435e41758206042c30e8615261a47fc1f780b10a36070a06fc06304ca002c2b7929324c2037c0ba814708064c3494f92a705620aac0fd81e1048e14640cf41fb9a0a356c6c48d391aea00ec0ef8055085905d60318265001615bc2a3861508064c3494f927f02c200647ea8369055e09f4269878e82bf49fc0b083a11d01051e94981030216) (ReplayFast.packedGroup 6 0x2c720fec9911646119c58f416187c6457c92a413d801209940fe8a7480f700242358a86803300641b44031986631141078c10803300c400c807b027a0024279856b02c205ec4b6416180122a2c53e862f06060dec36c86d50eda1aac0b08a7e83fb07ac8af8f7122662a020b0c009151629f4181862f25962a0c1328a75261e2a1c540846b1ee21e9c0f58160827b002409e8a7e82c345e453c413d84ca3e840358009151629f4317808907ae2a1c4b6830308d63ee470681fd1c8101ee00c803100120e1c09e84af00f504f60188009027a05840bd83c082c304f41c3803102f600240b0413d80320e1c96d80310012200c132810b020e040c7d08403027a1fac8bc8c7522661164244c6ff090f02cc3c94459a2ce0fe2229d26516320b9c57e413d80320e1c004826509e601ac09e438787420e1a216c4c91d7614d2204d283081e132429a874f0dd61dbc66e429b83b20a6a1c3c387006205ec00c8387006210241ee83c30ad64c3c00483c10a02140c2b68803188a0d94455860f08b216c422a842d08a6033429b881a88a7253c3798334885b0abc223440980120f04204440f9cba33ca1c3c019006200241328fa101120f041c39179081301946d543878032041c1eb808500fe022403585010a0613cc004880308060e1c1f8c147239a00bc1fb84bc870f002403283870371006600483f114fe0fc40188009003201ee0bd83ef161a2c9c5948b23071e287200cc07b0012200c085810300320f041f88009100601ec0858103003200c40b04019810600621f8c3a107ca01ec1ba80310012200c035810b0206022403f80850a6e070c09d815900ca0fc41e08daa87e329f4545879b12d90f061e08b1905fe26721e0c301060a263a140cae91ee22cb203dc0310012099403d83c102f6102414043c18012200c132810b020640fc02083a1078215041f887a51b564574943440987c60ebc8af8d6f150e29f45458a79201616b436c8719081225b40ec8ee502fa2a0c09d846508a51026175840788d636aa03dc031001201ec1f2817b0eee0fbc67b8e4d161a29fc5938af91322084c2c6407b80f6040c085800910060f04041854107e21e945c38daa87e301d474c43c180120a063bb816187de36aa03dc2650206041c08580091006022403f808502c201d47c78403261a01ec0e18dab132a0f040ab83f706ca0cd48cd828109790fbe9128b26827b2c3453f8ae5164604f457c43df8d863dc21e6caf3110e2bc21bfc37f08050f2e30c81af18d2453c33443b7819a208a018c03103b20024401836506e60e9403cc17700f206aa1d2c1d90206020c2a0882e8747166c2ec863c806300241878369055600c416f8265015601941c44387a1ba0e1c4cc814115f50e2658690dd16450706139847d146502ae41a91b480cb00244ca4031874200c4188830b011207da018c3890a02140c2b6856b01560024401826507ba01940ec903b035e07040bb810100621c2c1b2860f1155019613280ab07ba457c1c485010a0615b42b582b105560c3c8da83a3003e019497f90fc87470024187880307a24c541d183f311350e8e004880306950e261f280ab85be00240358089061e02ac27983d71ff626540dc90dd070e26640a18b328373265458a8b11163206e44c74387a1ba0e1a055c0f701120aac085830f020e09941ed915f236a22ec0d98403261a02aa1c3c67713310d5e20789c30602277209fc331046204fa15ec1b3016e1a92143c359146a0d4c51e41fb8b8207ea13fc279065909f61818353130909d61ba86a5005e070c09082dc848736f468b82431b0509ae1878293056509363138f42847b050433b41c1929e070472f88ca84732b544c2846715b901ee059807b005d08de18a8852845f07b47b8422786d20d94112c279116108863179232841b1ecc0d540df86d20d9445e80de840f20b468441fb898a0d5a0efc03d1a01028601180a105e60bec4e740a1814228ea0cfc0411661054e6c590491b51051e0a98940819f08446b140a1860a0c044d1407b83120d92031c1ed1091015654e82eb155900662a086fe8017255c4c28975102e25f2004c0630016041c132800922be028400c926910be370200cc0a100320574031800b020e0994004915f0aae03c402a8c010e861cfc260821309ba01ea055c07500a6033a018c0a916d6223c5ad84a90061028600c800b0212041c0bb80a100aa0064031800b020e00240d98065262e15bc30288d502f5028600c800b0212041c81d40758c1a18742b740558032002c0848101020e099400480a916d62d6c2548177006301940a783d08033018c00c830f0576002c08382650012457c078803124d233bc7028d710096423c347865500ea00d46a7403180320c3c15d803104ca00248af8557014202ac26080551802046e10984dd0d16423a02ac06300320c44187803101ee0994004915f00a9033e98b856f0c0a2352055c06300320c44187803101ee0994004915f00aa1cfa050c06300320c4418780310016041c07b82650012457c3a18055a49a22ec03293170ade1814385401980c6002c08382650012457c6b780191b5e1ddc8bc8ad11c010066031800b04ca00248af80f700aa00643bb87b305b50156031800b020e0994004915f0aae03c466e8dad0982357c2e380351a7900c6031800b0212040408380f704ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182a03dc35900f5180e27887108be300f430944638c5e118a2f4c4b10f8504ae095812e88eb0ddc23a45d7855a20aa2e3c0090f8116f63158f74889b0cfc226459986a21aca2cac1d10ce5031626280c48b1b16e4356458183ae314a2bfd1e90f2115f620c915e8af729a423489668a8f0c1449e4545802a3bba1e0c3c12509150628d84b121f90a6e00487c1053514d615a9059088d02b6056857e8a6317c46d3451b87f2100a27fc015108d12b617f89a4893312b424c44f7926a142a26fc3031409135618082ff13c912b646682ff060a2efa24ccab315b60c0c4bf449185ea2a4a1f5c62307d50b968f487b685c30b94170920a890f29cc445447b8242070a22cc459251e0d5419e8aa888b328445018a0486fb18a41be44299f720f7e4fc89670eea27c21b8c329056d0d362588523169609ca179c15708bd0a6e3c789548503467c4e142778b723fe2132d1bf133a47ac58c423d915209ca096caf5025a2bb2117cb0b15d506860be8998819312444c7407b80f603220bec98f133e469c4ac40db85362c52031c2fb03f62c6200cc50309790026004806314fa006454683551401018e004801901b6018c57680c9a3ba2c6a031c0db00122c6c00480db162a2c6431681a100c6006419b8265045e286c27981cb1d560d243978aff0eda03240a6830910263e840be422f8012036c0d0822f1619032658c845301922bda0d0c00901b62c5403181d916321194586903d1621036e06d801900120a6c0d0830121b9036e0318019001208f47c280da847b08f403181d900320cdc004880304ee1e940a788e70a163cc40bb84cf099a040c22382b70872416482d879303163a6213bc0630112002400c81d905360684232903b069908be0318265011208bc1f1423d8032002409e806301123f020fdc2f3060228ea0d0ca2906aa2d1a0c8c33d16a104b61aa8a1481b72ca41a78aee80c700240318b1b0012018c58a80db0ada15ac00c880314360d2457f8b0d131e13cc281850107822c64455846b12b901965838b0880c7018c00c80090279018e004801905360dc400483c100320a6c03281a1025a099411e806308b20c42096c00901b60f042b5930f03f6019603290dc81b7002406d8b0d01b609dc00483c1090e006206dc19100120f041408b19131e2c5450d8b1b08d609940048ae3003204b4016834901b62bb43978aff16221b048db83df20462bda1efc1eb03da45e457b4281832208f4140437180120f0486e428180120f040c88daa847b00241e08265132a4bcc2148063167e2b9c4cc8afb165607b41ef902280c73b4c36a86ab047a11ac0318986847b2ba457e81ed05010646004823d162a002411e898f16320c3c16f8a1b03222c442dc8159163609940048ae3131e2c6400c879706921cac57f86ab00a207ac8af8f71093106460048b1b01b7050c0e8847b04ca0024571837100321e5c7b5872f0e6e064438c86592346036c1d78499a2662c3a248c99f067e263211ec23d04ee006400482df090f437414dd1bd168108f614d830f06220064132800903421164243823d07c5121e132830f0012200c0858107020601fc0428ffb061e05641ba81c30b72457c0cf82750166100a22cc0ab04f229241bdc46b16110d365108355166d0a6e03282df21ba07ee032826500122cfc5738999166607ec31781cf0b560e0436c86d50e321db435591a325ce0ebc7b89133165508f6132822fa2be1fc20fdcb3f13322ccc31781cf02863eda0d0c99f06aa256209ecb2906aa287203dc34f069a28aa031c993045e262a00cc063001201ec09e8019150e36f454581d908ca40ec541407b80c600244b68a8b00f60dea09ec00900c60a6c004806312da2a2c0d0806b0012018c53e830300f618bc0fd8827047a1b545418a790d5604f48bc41a18012018c0d0829b811229fa0d0c06b00c6002453e82df12da073c1bc86d50d5604f43638a8b061e01ec317879b104e04ec0d08a830b7246d4028826f14f60c5c2ed8a8c80c70024031849108b2121c14d8452843b36cc10e8dc08923002422c8089257a121e03180191b3d1166031801900120f046cf43cb99be083c6b0437f9b3e36fc10a8cde818b00ec06240799b3e35841088dbe80c70dfc03c8063003207640048dbd20761e921bfc07904ee0dee00c8dbc84ef00241f741fb8c5e0dea03cc06300f23eaa0e0c60f11ad05861878ffb132901e60b080630032312c6de856b0ada4b240e081d90012200c03c41c184ca457c0048803061e265475883c30b72056402881c10806042413b416180c60064132816082471ee451d406380c6048c89981fb25b612bc081810702160064004845902e20f2c1bf412380c607ec272850b099a09948a7931500ba31d42578fa102160064004880308b2020c091830b06ea16f2091c2b7088e017463a905b0ff6048c243445987de36f20fdc01901120f5c22c406383f644cc00c800904ca12440318ffb092b1e946de449183f600640448459861e3fec0328dbc83f70174132915f02160064004880303f60c44185808901060dd46de85bd0f4907ee0fd82650206042c00c80091006312c6de83ef0f4a0c2474c8063262a02cc3c9812301ee3c4a0fdc089061e0f54132915f0032155c6de8db300ca02ac1568dc31ac236fc26e81fa870f06243c94063961a2b9457c8b2300c6) (ReplayFast.packedGroup 6 0x2b0431681d10b0243a455e872f0f521ac2361c0a11b56275422084ef1ade4c2c7b646b1a3122a6a357c00912550df63b085ff06f916065628a930b26160455544ef9d623a3422d845d09de4602306c0a11b55156e12782668a831394284452b8a5633aa148c11d052113a62a6841486630cc4197437786ee011c22390fd005e1abc2ad4331866208c439a434988b2292c36684f91e6e2e5c1a48bc680a30144134c37704cf13a413341bf9c06365c30d8d4a80cb36f47008df91a96380c8498d1680a30194048929b0012040c134850d061e0c440df81591ff647bc0cf80510832316c8cc8270837f0c441878065037e44241558091001209a408387d922ce18342a090610cbf12ac87e4541a02e1502306c091001209a408581030fb2459c94d8041005e436c3528315113a4ada0dfc06505be27540df438996fa10620dfc3891b7901460df933101220024134810322ce452c97084a900a2309a13ac65f080506fe841929882c32eb427c8baa819306fc1e740658d6209d4004830f06220ab436180c90d6209d400482670a960f6c2b6847902c201920dcce010c1a345a032c311055a0024133910907b6140428187c1097a1e142c9806482c30024779406587b613cc1878ffb05be1bcc2c88b9f02c236f403281b88d8712bc02080f722c6022a13ac6b1019209b436183a1061e1e548848139010a01fc0858103020e0f6c97c84cd113609d405a84028d9b116452584f914991b0e13681030d62442409c8311019209a436182630c120f6c26885a30aa51b0e06486b1061e09a41018ee10fd91ac618880c90d623fec18746bb807e441c33546b18d62099c35d86c30ad615b4281850107b20c3c3588f2b0f821b3437584a708460b1c1b282b68dd709e4455860f113608cc8fa87ac8d9b1f04165834b24c51b0e35882670d62151480386bb01ee152c18786b11e5615143e086c30082022c35280e900b601441318b7d1f4d1b0e06483da8d7b1af44e546bb84da1ac6064830f1ff6195c0858103001203241fd83db094619e602390fc8caf041c7d3460d849236f22e5cdf51a2609246dc4595974a36522c8d29f0b9515c62548f290f5913a60048268896f28e45b68b570eea2dca14fc2c5063a070a10dc29f0435097e94e8dc0837f3c2427440c981920c3c0cf805d04d209b412781070206042c04280c104be100c0df8263016a2df435286b0837f093c0608615037e09d40ac855a84bf0324134824f018209b4042810b0206041c188830f033e017412f82c909e2070c20180b3005e047c97a83f30a6e498c31b89bd0b4a12f20dfd08324250326064805d0012022c01f8311061e0f5c0cf81bf080603dc7c784b70ae215ee13c930500a115c65be927b1be218346dc44b7833e0174004808b007e0f5c20187c106220c3c93184f1231240e41f985a50b4612f20dfc3d70012032402e808b007e3cac1888295061e0aec0cf83af05be01ac88482ab0ade0d9431086070c0a0c4c201926107ce12dc8da8df121fa15c42c88431037d12de5cf9109066e099c16f825d04ae22bc93d8181088e10c425b878916264c8c58d456f80123e741334473938e11944e7444f830a11ca064c311061e03240cf80090a8a0174045803f23121f042d285a308064c84214c3bd04e30fcc25e417d884220c2064c3d70012099c2a5805d011600fc79585450aae0c44187819f05be01ac0be82b70d2609e41dd86730a3615bc288862104e22c24524823b019211ac86e8bb31f762472138d2a91b6610b46e0417d86222e7c02e8009033e111c21883d704ce152c045803f1e560a5418782bb075e0b7c035833705560d94189867921fa12ac2b8858712223bb481c8621083249841f3817d00a204ec0df844f085224ec58a8a55017e09c2227d0dd09161cbc33a8719203a113c4e341bf932a185c13880bf0cae06fc2bd42719a1a0e5c3718ef704e2341a0bec26706220a5418782bb05be01ac4578257030212dc35d927d02fa43742ca8b108d7749844ca861723c60e5c3718ef704e206fc05f8d06837f06fc32b467986220aac19b84310012099c2a5830f05be0eec8da867304ba22bc201856f03020f9c31084b70d7649f486e891d0b33108458744b7896e24ec58a8bc114aa2ee496986791f0d12de25b86dd0da611cc59c89510b3229b235dc6bb0d7a11ac5fc46bd91c210844e246bb896e1b74369847312a611ac47489970b3225921c4c84b07111ace30a88d28d6321a401742eda0f20bb457e447b805e047608e847a8d5f115c1ed46ad904a1ebc181880c8d5729fc59384f916491aa651d8a9309f22d9228ec9c5139a107c4e544ad8a3a225a248c19f02550bd624882f5095a2d4a17ed0b320c2154407140a181422d8417e830323d50bf617e8ab68d4f0d741a88b5c8bef23b42fb88e4827b04f458641bd837a08f234cc4a9094212c4379463d8d32260431e8ab48d33460c97e4693a39e43f232cc65913d51a3e2db85b911360fcc1e8468ba5f62f1a343c2b911f20ad21b8c52320060dc411f41df8076077a33bc61111a919ce8658402894712ac2514659883e20c232bca6b14de16544b4465588824bd2327c90d159624343de8ac88c8b153420d463d86062b7a1abc357251918ee13c83310c1e0142311c89b05c9184e98f8ffa8c1b29241bd80c88c1745a45a143598982)) (q (ReplayFast.packedGroup 6 0x26dc46f84211369059e22b8166861b10640be8498856745e43bb416782ce058c2b5856d04d20024011830d0566275466e839d04e6100429a91791ff60ffc3f3453585720ad418f8534873b27543e0801b099e0e721e5cd9d22310e7692486b1088e10c44eb896113be1dd478b42b3861a058c2b5856d04d200243e082b300450c360b381630ada09a401192db073a0c341d086870a690e7696d84b1094212a42b5856d0c1e0ffc14d83a107ba1c4c4d792db074212c4011834d0fd643f20b3c1631b4e160493f856b0ada09a40048557004609941e59249073a09cc19188c920061df45be8419003a42ac0b3439d93aa492493f87c1003616e425f84cf0c26103c6848cdd1abe1ac4025839c879715ac2b6826900121f04159c5030a0212f420682b484cb49fc96d85251f4d059e6849251250633746d28da301ea233a0b1c265004617dc1e5816302ce35bc2b386c306fe0acc13c8f3b08ca1c2c4b1835d13dd1b0e1e58265004617dc41d867f9f822752132c77704c919663a18cee8c27095c96143cb8046058c13285f70c26133479f92f925060f2c107911910261dda309c4cd0a0e138c79f82af05ae1dda107cc01041e1d0a306c89b05ad17de22b82648b5f1ddc136826704020b3c08487b088af008c3438776884f1c0412b913e8817224423743cba5060f2c1248cd1041e340a006c00d10d90386133826d01c2098a132c1630b12102c1328457088a16bc1f084271b5916be6b7837f1b5e1c4c1228d768b2f13142648e4e8afb2234286426584ca115e20582b90045109e4ed84f913b9102e2058589084e11146d783e513b614bc4ef4427881616242cb840b02c635bc1d089d5087e13ba205c0230b5e102c97c91190afa3672205c5af0c1a102c26691e50bed102e0b1860d0a1a109c2d7816704d2008c15a826704da17dc2aa83dd24a2102c32c8457088d183679f84cd0a1a109c2ffc02307ba17f63438e8c8bef099c136810104c516be2c4816300460a5493f87952506342466e8d3d1abe012c2d7840f09923f140ff45af82c6342466e80930b12059c267850d25f2128c9648f5124a2191432c80f51e6a06ac2fb459787ca241c4ee4581979a36ba22bc457103515f626687150a0d11b608e829280a7063402941678932059c0b1856713ea0b8c4fb416782ce0996266850d0a0e139421383dc82cf159c4fa89f713f214bc0b385c51c11059e2b389f513f214bc21384a300460994374871d08da11240b3416984ae05a2234cc0708d22ffa213c3a10a19101e1a9837c874f14bc5f4426599f239448c78e3e841315f478f4167a1fa488415a416382c63f04924416382c6059c10489830b8a1c445689249130a099497b92f9099a184c3bb4265874214bc3188cff1cc6255c4be81cb0bfa0d7437091c28413059c0b187111dba26120b3c1630e2211ac132816b02ce0824570426582c611ac37e871082c725fc56c8add0a5e058c6aa42098a5e33520b4d2f31e45051e2108b2c8047183405080228063227c69340238b023f040b48567004616040f8820903e200c41328da708420e9c2fa8147134d0e9e018855719ba03d42b6856b1a1236bc1ff84011b4a368428b90d309921b9c75c85330b36247c6d84265801223742b6856b123e22cc47842098a0200242ab88eb19ba01bc2b58da711d6337407a8d0904120f4c1fe8415115a278a104cdaf1b4e23ac66e80f51a120f746d08f030dd21b9438e8709084e1014104844908d9082606c83d083e3002456888d912fe051c4bc84211b4d05a62b38023001216044c189f711de05a41f283e31ade33746d3915f041203d4210825d1a1227941fe8e9a82d328ec2b389830046002447787d70fb627dc2c0803119ba369c07a806f0ada15ac2108d091b5e279420083ff07ba368420c8da51e0613244d0915f0a2e1b8c6af891f13fe07c46d885970d11051e00487c11fc615241dd841b028e0f7407383a7005d008e01182651b5616047e08023132a05a44cd8989133225b42c084070b5e3cfc26684cf0a62107c1ee83bb132516be4ca86f11331101e0118169133626244cc88db084a265c4cf899d1332166c2d7895882d31c8c011826502d2182c6d54169804609946d5802302d228ec2358af282d3008c4ca858104ca101c0b4846b0bfe11ac7af819d1e9614c22ffc02304ca2494806807119e905a60118265167e3d7c5a0859b19f605940b48b390cfe2892203ca8b080e2a1a011c0a10d86008c3c18dae804717fc0118dab0bfe1b0c51d846b00461bec6aa46c38bfe1b0c394802305f627ea394c5ff0d8636ac4f5856713f627f42cd8db11ebe35bc385c44109dd1b0e050870b1b5616242c08edd0d8611944f783a11b4e107c1ee83bb13cd1c2e6d585891dba27fa2ffc0a10e1517e629781d10c5a1e5c1ae85f9049a1cc42e185ff24611c2e3858daa8dfb1bf4570470b8e161c8e7e085808e171c8c050870a8e4728ec54b846b12dd1c4698e8ade8e173d7c388870b15be3b74570470b88d626044c2859b0e151c4656c884315ba1c2e2978e508e0f096c8ff46fd8a5e355237dcb710a5e2dca37bcd83048a36f2378c19d20524942366cb9900511b0e4fa8edd13f11a1607082668b031604342860c8b0318342c082f50b1227746d8859b13bd1ac6799807108d6251a2c0c6c315261b0c9248ac512ee) (ReplayFast.packedGroup 6 0x18c17b435d89aa2ec418283e085f3148c19482f90949036e530842114b903261ae80da80a7032400e801f00a5015602a8acc8b1317142e48d3486bb16245e0835d14a916261a9835114e10e5e1cb8a7e85ef29f454582f714ed01a60a5806887db226c7d14391885a394a170c2e114762d341758b5282a70e440a94339863a0b5209ec84b027905ae1f6816a845f0ce4117456797a2252c2108be88a8f0ca41bf4535944a23d42108a1e871b08bc1c644bf897e2a1a1adc909121e0d6c48a452b817e256c51f895f05e2296228dc51921110d9e1b38ba8857b06ec15e44bf88422a02249c0b50a3511f66948e29048e395222bc3ff0535114e0e388ea886f30246d7440f899243dc781440993de27e423289fe87db0fb417f854687db238418088ee87c313544e243d1886e111a0f6c1ed15562a4c17b8ac487970fcc74d437b94920dec1e4c83f12d6274419e89c0873b114c9434397921602fc503437f8a4617921a6cac30a5e2b1a0b1d2e102c50d2e0f88590861b053c7fd92df04150bb610082668567242c55d8421158109ae2498912845b0f0c034402382f6008a0f6c1fb175a0bec5a9406383f6018c576406f846a098a011c06f03da01bc0118fc107dd083e4cc90291335051e59f8147124907be80b82668047008c03781ed878236aa0dfc41b01d63e6a09ac0cd0459008e03783ef074201bc1e081bf00de04d42869291132a4be401183dd09ca0eec283851b097e133404a85fd24a2103c684861f19b906fe09a850d00de182c94892f900460f742728507097e13341e581bf099a17fa0dfc99522f2494420783970dc6357c6bb8e9d1d420ffc6d2876920de07b420f8afa826b01bc1e0813500de0fbc1ee899507764a442ab8023037e3e9c86581ee826b01bc1e0802300de15b42b5899525220fbc281850107ba0eec09a8557037e07be2fe9283255e10220dfc06f07de0f744ca83bb0a02140c94885571006008c2d184bd0a22195420441358012155c40181f1015245e49288135097a144420482ed073a26720b4c4cf1e7d058e8bc83c9224e13b416d406f82d2058c0378dab0c7a38046f8855d1bfd05a60b18169099e141c2718f3f25924bdc25192f900de06fc93e8df11ea219146d5852b0c9e06ac92c41bf82c605a426791e51e7e4bdc97c806f008636ac07080a90c461dda0b4c16300de05a493e81f11b5614ac13680f119d637340f78e0082d3058c03780231b5605a40788ceb1b9a380401b8f030dc63bdc0df852b03df410c6b641bf8a1a0f742728507099a4bdc6348e8d057606fc066827b0b5d05a60b1826c82cf15540f7416380de059c0f8927d02d2083c0b3802304ce097400487c100de31a46d5877703b608041f2804322fa21bc0e181630d49099637b8e00841f008c0b3806f03e236ac3bb85010a0615b4133825d0a9600243e08c691c02360c1228dbd03b6083c021917d03860b4c1a5420f84ce1ddc28085030ada152c00487c118d20a541ee8dcd0992159c6a58f611bf211f425e826b10761a1a0f7c0ed04c505ae46c8913060624220b3c16702d301bc1ab8daa82cf0e841f2806f004636ac29580090ad6059c96481691be206e419b8267093216fc797888282d31f0402182670eee1fac0748263015200bc352806882cf1404281856b0ada008c0378dab00121f041ee82670eee45e43758eed04c62df420c83d101b2100a0a9cfd1097901be03781530cfd058e00e83e3262e21c20a9c06f02c6054c0b381ef02d605a20f7c25725e6184a0b3c06f1ade05a40a9c06f02c6059c0f792f304ae05ac0a941ef82c601bc0b38e8d07c24924309816b8d9a49fa0b1c40102c505a61d0924882c7008c0b18687004620ec8db806f07ca49244f0837e82c705a4037816300123a341f083ff04ce1ddc75285891b4e274c4ec842111c505a603781679ade054e1f29248826b00243e084b10b6222ac11f406f82ce13340b180090f82008c14a82690ada15ac23c815315a2275430b8501097a05a413281ef03e21644014927b055e05ac03780f51a3634046838113026a19b43748f030742478a0f7c9d50a022b440f78f271f4d05a60b384cd02c600243e0856d04d215ac23c815313aa140425e8169041e3eac135c7c100ce3c7c8af84190d1e12b2107ce8d1f5507c612b826682d3059c266816300121f042b682690ad611e40a989d50a0212f4568802324a24a0c0b4877703e2083c15782d503761eb413341f18012185c793830d04cd05a60a98ad102c64a0c0b384cd00121f042b682690ad611e44ea8501004605a40f88c09055e0b5c1ff88d283e3275479383a107ba03641e8841904cd05a694184cd00121f042b6856b08f2275428084bd0c2e0a541a68cdd181201c41578d3d1b160e84089886d081d054e0a9816302ce133400487c103e1054e0a981630ada059c134856b08f2133400487c10046140425e826504d605a42c8883b0eed09ae0a98167099a058c00487c10ada09a42b584790a0212f4159826482a7058c0b384cd00121f040a981f1a5b6142c00d84e522d5054e0b3815323121dda0a9c1670e16099c0b384cd02c600243e0856d04d215ac23c8501097a008c8bc826b0742054c2c481f082a74a0c60482af0892054a135c00904663a8c1b2801704d5054e941840f02a613241f641538882054a1cec30505de))) (q (q (ReplayFast.packedGroup 6 0x4e4041804f03b20adc22385e924420a4c77a905b01ba061c74c407d8e1e020c0b881d900fa0c241ba810304ce070c3e5812a80fb1c3c041807d02e20b7c027830b0562111c218822103e503be077925284a7002428642358996191a095c35f064206240c5831d15324ada027c235020e002411a80890256020c03e804f088a07641fd81790376053c2a8825305721f1415a91870f41094e0a6814f0292094c0f4828b0f420c6c152871b0e45094e12988890a6246ac81285c9120d094e6f89025264e36aa11ac04f0045044613481c2821b156c06040ef82c21e2407740658d0a0432027c065009e08d40ec8139022108761248d1880cb00240ec804f02ee3c440328235008619dc065821d029508d6027870e80cb07640f3870f008602a4411404f809e08d422282b7061204e40048089087e05c40ec83fb0752100431b80ab05fa040c133826908ea04740c38793094a02c430a85910cd2019211ac089087e17f4027813903b20c2c08381030dfe061c1178445001218dc133849503721644444825b2242086a027c235009e0e92095c4cf025508d604486f68443024c3f0880d10321dd4414421d83ca03820f9c53708ea099a0eec0890106076421c80dd0f263a64244818b1d52163420c8b748257150409541af9b2a0a746dc418783160e1a055cf13267e02ac32741118086032c41140efa4a62f9427c8be6815716d48a5805d07e6167a03ac6a9111237fa023c1c508a5002e00583110616011c94a85b91ff601d413383690f823d2428f83d10f1e0f0c22391010862002c16f80ef0ada0f5c45581dd1d5208bc05c821b147612dc0558db90ed610845aa8221169d03be7a4851f07a244042238f8f07ca021c0b992dd005e0ddc11a829a815724a4497892d0eea23da023c00b06d21a4c00580750436099c2a5830b06ea0b7c3e080470a0215b448884bd0f0a02ac88190fc815718a42c883cd0719011e1858375062203dc1f283db04a6021c0b98f1f0c06011c3c140758a06134a005c00b088e0c243e080750a02140c05582ab06ca03bc04080870a6e1784751843b1f4d03be1b283730a06140422387c11f4a3c441ee85e1064603bc06c83ff0152061c4358455084503be7d38673008a0442055c00b0612111c03a85030a021f04055910101de0f5c04080871ff20fc4017840301520702077c00b0612111c03a85030a021f04055851f1e2206bc1ee8455056e41647e88329084502b62b684ac81571a4c15b40758f820f941ed807504ce0f840b98081010e152c0569007005e3e9c21c811f08264c82005c71500a20f7418785030a021f0400582ab06ca03bc8e580ab07864c7c88081dd0bc608cc22b40ef80160d940ed844705561c5402883dd061e0dd428187c101de440c06c83ff21fa21ac104842d09621772077c5030a0201147d387b301dd04467f1843a81df17840da856d0ad607ca005c715061e0dd402883dd0a06140414a855705be1f042239263056e10c491082c504f24764288869303b64a541e181dd0172120c0c681c301de0dec11d8db904b219646b08265043a0444192800a822334fc6e180711b661af443684cb07be04445b381fe843b012c69f816504390dee52b83c91b9a0dec6d941dd808a07747d347158e2a0f923dbc48b0e4a1cac38f8b1316363af450d47b58eea2ce2216c6b305ba06ec0aa8c3b10d50f262168dc1079233ba21dcf27016a10ec01747b39e4e02d4865843b1fc600ba179c02508720bca353cb4121da249a143c6a7050d1ec64828a9508422a5a056c025015a19aa3b5ca371472108447b45998b322c522c5d243138906f611e858b03791c8e3a3876114750f261e480710e451bce1088df2842b369c67382151be518a625886f285d31dac174451f847a477a072c629259d01be072806e84c3147c13044b98f82002445240618a7a0182199c37311250a0e25c828283f30a840fc41c18c2a070209fc13f066519a633483ee84fb0c0413e448983b21222379c4a90de51ebe0e787f28f5b072441e47a7874227523cdcb8d153d1e4616f88a08f0715543bec3bf0d991dae1819072877f0efc33f47078e0e09ca153c2bd05b106de2aa80ed036d098613091c6854b1dac15282a71a7d0a9615282a31aa11dae6cf8db1055234f2303c087010200ba11ec60704791d866d38df7054a36e23a3ce6f1c9617142e48e748e8722341f2473f83aa472239ac30105de24c2394cdbd23a6352a391c93f11f624dc19e89008e2b148c18745519d36105c2a883ce8e23016c32d40eb8832457c075470b8a9a3a6a37ecd470072344a37dceb113a91a4e91086928def024c40846f1836a106c996458b8b16116a375c2c7063e09ca33fc67f08351b36017867f118d001633880048037006c7fc448189020354983872680d301a401746c380e24712075c417082a03ac92f432b94c2119452f41b7865606dc0e1429d853a351a358cbed17d2107c5e846a592162b0c2128ac08d1f0f147fd467f81ce202a336c9d50fe1094e129830a8c9f08f422f432b83860cac14846238d4a0b7230fd2c50725186668580f51b7117fe44d888088b30f2422c807110f117f6758830a8bef33c470382131ae516c601d8d12847b183c30a8619047916be80b8e8d02cd148e184805089ab36e46fb82a91a8d0f867b78e8d07b50bde180896880c7) (ReplayFast.packedGroup 6 0x16c87f408d811a013c047400d801a065a0e6c8410a89041601f917d09fe041423b41a58bf60bcc34b41a3874215241dd83db082a4734281850104e106660d180f30331053e48385c90b8a381a094c07b10f903f694e855d0439002e004800a81a3013c1364061834a2564027826d025228040e68a1b00c206944ac804f11ea289431a85cd01fa034450f8a29144a053c50e8c55144107360e68a1a80c328940308a2104a6053c5144253834a2564027835111e9053e232825280c306944ac8061144e2894094806b02f60b7c3c48a1a80c328a450e81a512b201ac1b985b9142e40ec31581a512b2053c02788f5035a286c51282eb0fa61b7436d870300c215a450f40618eb606944ac804f11ea446c2b283af074201821b9ca1d034a25640a7806b009e23d47648ff9143e0ebc88d87050dbe05ec16f87d314350d460948425144d094e50d8a01070607361808a288253002409441a5943a28940e68a2904a628840d2812900124c3c93941a5945228041828a250c5a0dcc0e8848f0e5e1db40d28a2709f217443008b00834b2894514862d06e6074424787310cca2804182800911ea01c40d28f6884a728041828a250c5a0dcc0e8835122aa453427c807104a50d465008305144a18b40e681290012289c27c841f06a10dce512846b145104a60e68a1d025214d21a8c717143e0ebc614424b8606187a0e6ca1d14520734125804f0a6a289450f837311e9092e30a8ff1049507364ac8a29144a11ac0e68a270a920d4450f41cd86ea23d4212837303990dd60e88009144e28a4500846b06ea420c50f43758c62107c7bc85bc849728842028549144e28941ba842511ea013c4ac8a29140216ac27c830504950dd65138a290b5611940e688f5009e25648b0872f14021db427c83050ba107361bb81cd143e15545098549144e18ac1ba916086ef28944ac8a1f0aaa284c2a48a270c5618540ea8a1d1fe2288423291b906eb1dec500437383aa03541ba846b06e625621bad1b90e6e1b7c50d905314010dce31685390c2a11945108ff9075e10421afc3e71f4d0d4600488f50c5a3eec0388a00825328941d08129144e18c421288f5009e30a49878959075e28840e8846709161cbc38c91a314510a2616f8328825328940048a1d0a6a0d444ac8549001223d40ea828909e628a41af83d7225210541f383f30252288a144c3db077628045148a21001223d40ea846521d21cdc36f9053143504a62a4800911ea07543f184f30a02140c51484bd06be021c1eb867f0252106c2df8a21238e119414490e914320a7614e872a86bf18b41ee802307760b7c51084650da10d460048535143a2894500835114424b1c1dd92951452284c1ed8a170c5a11ac27991b286a3280400488f506a20f6c2798a290c5a43521a8ca01001223d41d786c314510ca6035802284a7289c00488f4804f009c1eb825284571644577415ba3d20b5c2c284bc82670dd43bb40c7a0061c1a013c04f0922041c20180c70652009c115807f219609a402784910216040c083800909464be499683f903860254012815b087a43f47af85230b220c944ca8df11b9a04cc8c681df07320c143718df91bb62cd4596884d07622cea013c0c7065201fc0138269009e12440858103001208ac97c932d07f2070c012815b00124be4251804f21fa13348848f5f055e3cfc3064027896a009c1fc4329809e0024194422b9ff6031c8658267009e124408380f1049e01443bb927f045636820f9c009009e182c0f981328653459c28283f8845735dc1158d08864f13bc7e7845a864b49fc190c9951b55031e0818009083644a412986090206106c042810b00fe1874027849100124bdc063431d809e014217ec6b51f2d0a7638f8fa88537131c35b86b91dee3ae424e87630a6613d42ce42938122008a146c273058e0a32148c949017e2992145c2a122910a1e1e2851e84cb07c43f84221a44e2992107ca7d151625b42bc8a8683ef2c3c20f8b1683e711ac7a541dd97ae2f2203eca4b00fa29220eccb630e4a2d4a0c3cba906a229820bbca65175a2f8440b8bee82e30b1402981c282930eb4022407d883e01f40a48a470676294a0a4c34506a22e42099c04f0012083a096c40d0a8e09ca095d05d163502ee05d81f881df115427685870b75020e0418bbe81bb2f8427c8bde8197281c53284f914c502c61c485ae8157228c6e9408983ca019c01740839762107c5e1407d961e287c19e8b0280a702c419390a90521013e029810703ee014c083804e80f701ec03e404f83b205dc029804f0272032c066814a809f014c083802300a6041c02980830152029c012804f03b240ec1b482b1094e2352041c053009e076481d81771e22052418582b1094e23540f383b680fb0a1c09640758d0e0da2029c70f011201d4029804f03b20024081826904ce1bfc74c81c3049e05240608793080602d41fa8b8700fa49fc1d9407d8a1a39140778e4680eb014c0d9813280a71c3c029800901121432029c07d02721c3c041830900ea0c241ba870f011205c402781d90012040c13381c3030e11042fe863720ea014c2019017265901d61ba81390112013c004844703ba3bd410d8074810709a4185870f00fa020c09c80090c6e16942d1870f011205c402781d90206099c0e18553030e1104055805308062df42b886f08107)) (q (ReplayFast.packedGroup 6 0x2dc00881070216040c03f8085004e362c6848da701e2368c0418d5f1b5a15742608359012a36aa041cd5f01e236b46228dab1aee020c0f380b5005e047c37a8da8812b13743a4874f0e961bbc386863f1d8e10cc21740038022041c68481070022000c93f8011004e02540088daf0022368401d80f11b4e01cc20290cb0431000e0088189016e01fc04280c50006004401380959b4e062c6d640038216040c01381070132030c04a809d0006165c1cf86e71d7203c46d28dad1b4e36bc84c8073080a0a3a062c0111b41030e078827d1c7638fc71e829d018a030c32e86630e121d442158ec32132101471c851109250266078809904fa38ec71f8e1f1c7a0d643a786610186031601c8d5281331f9400480f10006025404e8099012e026c6478e211c46382c6468d7f1c3e389426284dd073e03142ae8643105a1b940ba80730a22145428980930c7e072c202932d005e13ec0e18ffd0c5a04ec0ab8b8b1df50626008804f020e042c081807f010a009c07881e90312067c32b81e524fe090404a802f023a307c04d8c8e853b38ec71f855d1c7909f62cb8fee848349846848fef1b410866083840283cb07a412080b508f5066e1528a3a831715746d74189804e1fb205bc0090f2a02dc027810700fe042c8208011020602140138133255a06240cf87ec8313100c0c48eb7064106260f2811d059e1a0c017413387420f8205bc027016e3a343f640b786d2002431b8267040600243ca810700fe042c92e904103ca040c04280270a6e070c1dc82bd05a612b48cd84bd0b460ad2051c20b095611b2041cdaf1a12368c6d2855d119d0046051801103120c140c581330012020a051c13300220624182804f00fe021408581031776041c05180b70446002431e84990bbe18c41af87c6831700440c483050266021403f81030216041c05180b724ba4c3c0758bb7009e0f9c18280090c7a088c24c81c50c62119c5dd829d091506260998011009e041c05180090c7a009c4e784f904ce0f043ca8189258e271c24c84651c5634c41238e7a8313028c0278009002218f409989cf03d601ac1ae837709f216f43ac8695043104ce027801106020bfc4b480110602013c17f808500fe040c08582df02661ddc004863d0142041c05180b7031227b423f863306da3f6c36e86d50da6062c2bf85a90b6e27cc7cf85df0e7214f44f2819b0831062e004804f0c7a021403f81030216041c05180b71fb61b7436986d5067a004418082ff05be04cc3bb837b031227b431989f30d8e11fc1b687770bbe3b3c7d6826f043e062c15e819b87ce1d920c5c77702660b7c0e182d9016616a407587390a7a0d720c4c04f1d6e056413781c3030227cc4b485df067a3f6c807831680230024027863d002225d4042807f0206042c08380a3016e0f0419d897d0bbe0622008c04f0782062c042807f0206042c08380a3016e00441a28a048023062c027807f010a042c0818a0515622adc08380a3016e066c22480110931066e027818b140a2adc004863d15a212642fc8ab883170c0c02780090c7a062c1e0852f15c1062e027808500fe028c1e0810b02060c0c08380b715c2073c19d85db1f9102de02780b703162a9c551830312e5062e027837b0142002431e877702660b7c13c878103860b4c1e08795054e0cd419683e70baa0cdc0c4818b156e2ae4558819b1409062e1818ba115c214bc7e4418992ea26144ab852f0f4502de027837b01421ddc099827d04f202dc017811f0312054205bc04f01421ddc13c80090c7a062c1e08795016e0cb41f38337067e0d1c1808ba113fe27cc2978fc6868f273c4e8895f1392066e315819a867f0bfc1828223178e2eec312819b8a5e1dfa051c04f06f602843bb82df00fe02143f5802f0286028c0cd827d84fa0bfc1828b9684fb26fc18089ba8337028c04282df009e1ddc05087eb06f645e4004863d004e0db40cd862b09f20c141808d3b0fd2271c2ed85ab04fa1ce43ab85610a5e0f0213ec5390a7a1df41ae419b8146013c34580a30336013c13383c1068e002431e852f010a0b7c3bb80a10fd60dec3c1835d093214f420f87dc83370024027863d04ce0f0429780a305be1ddc8bc80a10fd60dec04289cf176e1e0c1ae853d0932020c42240a3809e1ddc050808505be1fac03f837b005e050c0cd8ae101462a9a0a1c38904cd028e0278983156e073c16f877722f22b4c23f80090c7a189405082950bb60cfc74486d90daa1b5c38c8755078214bc3e48143014648b429c853d01c20dac56640a38c4a028c29d84d90d7d050e569804f1306050c2ba857315a211420cdc08505be013c3bb80a10fd601fc1bd802f03362ae416f804f0eee45e455785ab08fe0284004863d04ce0f04297838707122a8c1a3827c87130d4411882790c2a184480c4387801214e429e80e1155a0dae05a80e284fb176c31586bf0eae1de42b085c30be5066e004804f0c7a18ac04282df0eee02843f5807f06f600bc8bc8303130a25ec2d58267078209f4297819b01c20d4410f844d12e5066e8bc897b08fe0dac30a853905ae09bc13c89730bb61afc39e86d50d9203940cd831686f7024c3564377809e002428e43759292250c232894686e70ed46f84351804a0054118866a85d7013c1884271832a0182129c5231e51087627283d30a11065e013826c811f) (ReplayFast.packedGroup 6 0xe66232901b12e2025a17cc4b116960be2172c3f50805092673f87911b55077e1cc8d2c839b152c33541c7849209c20dac2e50afd06260838ef2816f077c1d84053820e0732015c1b500a500860158188803f007c0104017802e02da0ccc1c703310c7e083810480a706a4029418ba0d2062c24342d584f20b520ffc369063e0d9203fc07f042202fc0ff431f863e0ad21ddd061004503ce56d8ab707762b845078ad70012244c40b83551f063cbc21080f3158a2b343d681a315a50eee56f8ae1156e283c1aa8adb1f66244c0278f2f1f064924568841f033a2b32128c25101150ee64d58ef884ab09546fa40198a0200621dbc56b06590bb62d88dc880670bb467080331a190ed603d8369025d0ece61481568763343401c8d40875f2fa486e8bae839316a407b84f3039101261508048875b2c5c004891c874b18bc3158b168337457c275841a825f11140cd831d074a04bc1d08db91b8636f41d68ff281470b0c05143ad8b8236fa0cdc3a5025e11140cd43a5874a0f540f743a587f601043e7808c83370ae40cd40a3810205cc102825d04d20e4c051419b90fa066a1cdc3f309d10e662c982b8867f017419f408b811602321c9c081010e1e021c7d01317d50e360ca853f14a90e260cf8022870f0a3c2854247848e353a1acc9491296251c49c838f11f904a615282b9025228ea135c26b0e6a0d621bdc04f061d0dde133824f0182143a1afc3a106be133c021850d0a16099c00484e722063a8c335436d89c60a2a1b5c4cf1e810d7e26784e086b3244c49e82e712650bb601d803719a1062e210818a85cb004c00e82ed05c90d1e0d48894868b3c4c8eb434385561fe219fc05708390cf68aa8b10806b249448c8035124506f625881bc8677160421b82f18152401a160c2e324f90afe257802281b7036c47e425b849e03042a9424584b647c20d8cbb508e6119c0d840498fbe012201ec7df007906463ef930682db1f7c3254141a40e2ea2025c91d1246246c490918b201500d646d85ad05e20504316846b03a22474122833b0cea1b043b687a9032205b415f82c108c64674973804b006a15dc26185a123221d9a19dc91d0db24b02122c5ad05e211ac3cf89170e4a3d3419b872f0d821db412243399246013c4cc4331876a00241d9432d899a0a4425e4321809e26ca116cfa508350806100822c839318bc60b81c88633166448e428d86360a3218bc52b20d1091e68082471a710c561828da684230844684407f80fe373a182c6f31ad1084668c82111a0509a61348836814709a405140ad84d202b217fc2690cf1073613481cc818f09a4063428d84d20a320b8c26902e10a7e134829e80a709a4029412d84d204b217ec2690dd506de13481b682ef09a40bb411d84d2047217cc269095908de134823685e709a448842e984d222ba171c26910350b661348484855309a4241429184d211e2147c26908690a2e134842284e709a4206425184d20c5211dc26904e504ae11d812a8323073c1a1412b80c20644095416182c22aaa122c2bf08c609bc81542358076146a082c26902090876020828e842710a43854083a02e4c3404141bf8a92405c0df41f980ce1c020e2c037042506ce267821c834f34746e182491c11063e0d9833883170ba42c589e482ab041c6d08da71a12063c01d80f11b5e062c039840502a9063e0138dac830709146e840d78012013c4c04049898e15dc01a82351d6a48f42f585e70dc61bb437286710091025e23290e8807b00f41c2857702260a441cd926d263217ac2f386e30dd207140c78ef70ea6186c145904502823f2c2d686cb0d9e1b2436081a70e7a0b0404b851303f1027e01e8234809317c443a81c51dee0a2c0c1861b0aee044c0f1803d070a1e3406b83190a321a2402482a909ae1f52024c049013e18e206bc5ad06de050408981e3007a0e1436586cf0d921b043b681a70e7a43e48ce80d709ae156428982510a8508f60b280350479084e109914685a70e8400542a9a60e1dcc8ce41c9839230e2045c00301150a9e18e826c846b08d4895429da592002a148c4c70b423d641cd428f80ba0f5404642459af609146d9427d9a8e00d467340dd81ba2afa081c0410205098e3a284fa84c3194c3464241855e432211ec1130aee3d4a10cc115055241b434d41e989923b020d1c5c70345062600b82f2804300840c441778c0a05da0f2c0031f5507760018fc0833b000c0ce41c380be427a023c1cb008d067e013809080df153c037419583ae2e7c027873e82a704e40a9418980260efa0bbc61105f105d609c833082df25b4027890282c72d8c5af871b08421aba0abc04f00a205560aa800302ae058c7fd41578006009c0358009204a013c8ea92350eee2ef40e783810db219d40ab814102de45bc171924882af2a6c5c28b830f562dfa0aac003001248d4004800302aa013c8ea82ff17250556001804f001248d403591d5039e07744ea8f990cea1b641c98ed317c904ee09d862d0c5e2ea209dcbe70c6a2eb208fcb1516820bf4582400f8072450c0ca800f026102b605692f88207016c04640cf80820232062c29102ed030e0aa82d4816f0bcc30786150a4e08f204ec4df141d02663598fb0812b09b4133854b04c5021612c826681071054130841680ff033c6d040118046000e18e80111b5e013c001819f0312)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd42218dee8137026c6f781251d523b2c074829e81371f4404d8df6814701346a38041043a13540d784d100a2161412d8dd71ad20a540ae8173014603a490881710cd5028e6dc8df5049e043c092811d1bde09644318d8104aa1be428c86710d461a441148341026101366a38041049e030402d808b009e01346dc81af054602f46d3404d849e0304020805b0116023405184d1009e01343408298814714c405191b080a7014c89d40bd817a028c388409b89a21a02026c051049e030412e871104d20e4c16c40019b92072c1338dc900da00040088ce71bea351c13e824f08620e2c08a92c91bae01340d1809b05560d7c0f18d951a2603446c081f11ad21bd46f841a39bee339c0d18db88137026c6ca80111bee0c2c18882bb02ba26e204dc0111bee43d4185809b0a9615b40d9c2fd06c1026e6b481b31be21f446eb400199ce09f4127924b04ae00042008d8103c237d46a38d13225a026c35081c71bde0e2c08a8649009a375c77584452361071e14a858f088646c2000d24b04ae36040f08df51a8e09f412781c703ce07e4689912d01361a84000806d887e37ba000c66f19ce0e2c08a864900da00020fccd811bea37cc26083fd1bc61da474e87491eaa3b020f3c25704aa49ec021826d22fa3e3c46a41c7a496095c0e3840124f5071e004924b04ae36046fa8df30982093c07384f90802013c0f08ce71bea344c896809b0d3e1a740e387531b7210fc6f7838b022a43ac3208df700da0ac44c4419b84e60aac18d819b0519075e10a80111bed072e15f82148347351c6f782191be1065e6a3823d1b29060e6fb84d5209d05f622182b6829728ec22185c11bed049e6e482bb0e82110c6fb40ef83ce3d4411f820500a1034604d8fe9225900f6150803c810b02e493d85cb19ce0144042889d04d100be2e982870a9a0f2a00ec44108bd005600e801501150046008802f002e1334004856d0ad61f0414880d1003203bc01183d70736049c292814a82a3062493f414b9e56099c35d8441029636ac93f899508ba06ec193414b8eee0f040b584991ff649f40be927a824f00242a29007080503be00b82be81a3002401780170525004600b80d1002209b2068c02f002e0e22025cb8905ce2ec2017c04f002e00bc025810502f5012e266804b005e1394285404b802e008c00b802f099a138404c804f09fe12bc025850c813326ac20d404b899a142c2718275051500be00b817b010e0f5c1ec80811356013c3e0815d099a03442ab856d0ad6140477c8291065a144407792d70e020c34093802f07ee02640d1826f0d0222ac7b6812b1dea0a5469f8d9f0296018408f804b00ee05441c88df482a30c6421083011659052e0c1886d022a36ea093c56b009e1f042b6832d0522005c1a3812705a211040a84127809e1f0400b84cd013209ec2d340ef8ad6013c2b68291099a03bc7938ea3080503be00b89ab009e0252068c017032e05ea00bc01701de0342034c04f0f8201a40a5812681df03bc15881d7088a11041568295002e057409e8dc1039634fa0ebc441002e03bc15682b1052a013c3e085a3088a00641338785025634fc0ae8dc1039736cc264886d1ec2044c71640ef8bae005c185814d009e1f0426684f70a0241d40e540ad83a6075c491402d81de08ea00bc01725f20be200bd10906220ab400b802d0a02099c09c87850395005e188802d221204e4266833f09ce094c79f8009061e0b2c1d085a307ba00640fc81c3015a0ba41048fa7002e46a219fc2f9005a0e8425483111dc2014425884a9055a00b48848139099a00241ee8267061e46d477680fb012a21ac34c80131d450be6188802d221204e426680510742168c00c8742805b133428584e309ca110422d89d50a1a0be416f859309e600241b98213018a00b41ac42f9899a142c27281ee805b173c959877117522944399802c85a314842b6828b05a20be217bc5f51b550b66158836283c7078c6ca427f827a4954109ca07157e2aac5638397102d08161c98268839715b41db419b85b243cc01290030129048609082b680bf081402f819a83930e3c4a441c192be0bdc4ab41a383821acc5a540d784da2ad45068ad901ae48bc79740d781ae11ac079419194ce2fa4235862d227a1cdc36f92c1175d05be029900682db4c348ff833e828b04ac13f807a822f013c00488d081f7084c32240e781ce2d0c5a28061162e3e5c36e87330f2e2cf2073c0d11335034e2c981c8817b3cac2a2804100b600ba04bcf970e423af203bca8500c22a1c0e58a8d00ee2a0c05e8ebd0e3e1cac04b80f2817b01845468a7f017a03c403b8a83150e189c0e583e701a6109425f8a891876039c07d8023200e3e9a07dc2df05a6164c1cc80f281a70f9c05e8a870c4e072c24687310cca045c07d900901a62a0420c8a74822f0f9c05c8fa714fd02f603b8a83150e072c0b78467079a3aaa03bca87039601dc4818a7f00122a2454383a100060f940ce84f31502463429e90bc80ef01dc06980d514ea2a049638a7e80ef2a1c53f8077226a3c1425f81a3151101de0c28a8703962004402872b0e621cdc38f8665243e3af421883e71d6229e41b7819102da25b408b814518822a0425f83e920123abc05e8076879b1cdc36f8f9714f90f2697c85fe878726540d283ee877f4b6c7a08b8707da0d5a1d8c5c901e5) (ReplayFast.packedGroup 6 0x95c000839500120a9c2be924a801f0024073804f01ae18f400080a90346172c6d3802700220cdc18882ab001d02a600480e701ae013c31e8007820e099c00084a1009e02b4008808f084e44649288df506220dec14a82bb04f202a46dc8df71b2a16542f780068153041c92880a9001226a417182cd0c6e031a047c04f04aa369c6fb831106f60aac6a382bb011e3ad2056c001072a013c10a924b09a6095c8848254813f2cb4235899280ab0154025c04b05de0c045bc40858b2e3d9a026c013009a0024082404d809a49fa03fc1cd04cd013600481f1010a01fc0268005010603dc159821101b602fc6d58ff906e902162c0927f00221e2a03fc21d0806002493f858103e2087469e804d02ba0f9c0a583690f16084c14a801124c201fa036c43f080501360048090809311846d5927f03f900160268df300da1004024800504fa004426a85571b9237d46fb8db91a8e17bc04f849b081d0016036808500090126036800500a60122047c6e31dee186c6ca4049809201b41af8dc8809300142b580110ada012415581b30615012619b800f9bea37dc6738d4700923652002c04d1be600146d380111bee37c42e280f2800b001407f8022800b003c0568011019214c4273808f24f637dc6d380010012057406c820b0576351c75a86ed0dd21b14002871d001e00446fb8df10b8a11c43fe83068193023c01180ff001226ac04a408f8012008c178806c801f00240568011001e01b405c80c9011e1d8415c8916811f01b405c80c9011e002416f87891239032606a808f03aa3b6c3988665001e03247ee80f900d6044416f808f0f120134133928b161e4b1c19e8b18822336e40eb85ef1be9035600780ad011e004458d878905be0ae4031400f811e0cdc7c1855704ce2c6c1d6800f0c4e02e41ff88550832035458740ff831201b2064c0c91b9202b4133835f001d03260568267001e00244818a7d017203cc31780c9072a074c1c086dd0cce03e41948011001629fa064c0ad14fa03cc3178267001e02e4004890300220b7c031828901f2199436d92b5066e0ae2056c04d1be5023e133808f162a2a1c1808b3e811f2c5400780b90012032449180ad06f21b7476f806080b70ffc20c404d80da351c6fa804d0aae016c2008dc907fe3d9c6f186e70a2e3ae42c1808519ce05f46fb85ef009236e46ca82ab06d10216004816e80b7016c2008dc880b7021401f84f31b4e37d40268f8f0012155c1ca83ff1ece378c37286e70c7e3ae408881e9011e016c07f825522fa057c1f04085880237246d3839509e60212088c4f3022105f66fa804d0aae07146b4826704ae3604845865104a904466b4830509f902161f2801280db099c007c06d0742003c008806d010a002c011408580da003c008817f05da37241eb839f0dc63a7480b824f1a2619cc6fa912d1b01003e036817d1a2604440358085074249846e4805102ba1bf41cf86ed0ce2198c6a3800f1b721944005417d9b4e03dc0be83c100c60e741128227025636e20becdf3034603cc2e48df082233f04036c06d0026369a036c17d25b600240df8001072a100c0cd819f061e060c93d85cb00da15b412c80b5018e076c1668110833705740be856d037e00041ca840305be05f49458d13000200ec008854b001249ec2e58df704b22df40cd8d470626296a0dfc009072e344a0bec17d14fe172c56083371f062aaa0d7c5cb14fd05f607b8009034605f410a8091035e089c1ce8da6835f351c68982711b7105f60be81a39a2649ec0f88315248a02120c1c02302fb0b7c945409d8382088c04e409986ae013c009826c805703b40b3802b0dfd004e0f683570aae12e45c382df0132004c0be83bf04ce127c0048367202e0eec8bc85b9034505f6004809900260d5c5c381ed1e3a155c25c82df01ee3e8c133820306ce10641f99197097902665c3835703da0b7c04c814d001207c47d182d501ee4b6c11f84ff0045026604c82df24f60c7c0114099a57a29fa009cb8705be0d5c02781ed030605f47f985490132004c8bd80228133013c7f98549035e02647ca83cf09da3e8a0d7cf1d009e1f048bc85b901d60fcc13b83c5097a068e2d28171057105f61ab804f03062e1c0f6817d02760b7c1808ac10566068c0d7917901d60f9c55f8aa51f521c9c36f92cd14fd06be0d7875f004506be0d18aa5202e2a3c55f8f8914fd068e0a68225236e0b5407b8f95037d060e0e483010d4905f64858301129105c601184f1044e3ca20a5c8fd1272252c04b894480bf405c02f41318752147a096c04104a1049e1ca817f099213140088e72824b00ec45a411581420bda074d22b0ac50346543852f15b902f61d38b22815717940968323056d028e2048c0308d1026e31983a516310236055801124c101b64d4927a809b13046fa40019b920004026804100b60e84046404d9b92099c000804d095e08746eb83151ad237c404d806d1b2a1bd46f7817d095e37cc10e8dd71be235a46ca86f5029637ba036cdf1043a12bc6eb8d4700da37c46f9818309a2443a036c2ad1bee1f44036409b9b9208746eb8d47008201440b980a31b2a0aac04d40a39b9212bc6f9821d1bae37d426084db1a8e1bd46f78127054e155c18582b11bee17041319066809b12bc10e8dd71a8e010414a804d062a35a46f880a300a205cc04d8d952362)) (q (ReplayFast.packedGroup 6 0x24188830f07920aac01b400d800600ec01e8059000e0f740498017009e0c4401b8045088e10c4006807700ce21cc20183e70182009c700400d807600f4001804f062200dc14a8059000e0f745cf84f301e201cc38980a9048e00348f140738076013c18882df001238041a180a30362101c4f54059807600f400b804f0012030c02c831109460a5401b82ab018e0d0c0194059807600f416f800700b213cc02782670342022c4c7405981860164054803b007a005c027800906220c3c2518295006e0aac8da80338ce643f4202810f00662214051403380060234019800101e2345c6e68d4b070a0e7c03981371ada365c70186e30a5202ea02cc0c300ee00dc03d80591a7d01de01d803d002e000c133808d0066013c1b28369052a0aac0638231068626546e68e03070a0e7c3718d6d1b2e01dc6a540c78076000c4a780090cee0382061c00700060f740278b9f007600f400b82df000200243898eeb018602a407380610abe031c4538123088e00dc218833708060f9c3db8b150f6a2d02063c00700060f7401d8713018602a403388730006024c01d803d002e01142238431004f0184000802708060fd40f98b1516821ebc59c40a98006253c0d580a8818703c420183e7018216448f18369052a003412340c1809e267c4c78061012e265a01ec1dd000f0024003803c817b099c12780c10202000c066820d05c614dc44e880680b305946de40078002001c02c841f000200243588009000200ec91a804f05be297441991a680b300040038059066102a612381650581016600380bd0012000491a86b106a6013c8ea81cf0151001e0278b9f000e2ea402c8be9017a02a67e38bdc80b3061c59140078c6202a401d804f00120164003833704ce10641f3837b018e030c06581611f221b7406e87330da6113c89e84310df5030e004803b0a1a001c16f804f04c20d0c06188b6818f00ec16f804f161a0fbc86e40c3801200ec2868003009e0d0c33640ad812e2c82054c0a90c6202b4061804f173e122c396867b161a02e45288ba71096445a061c04f050102b601d82df015202b486e804f07dd02b601d82df015202b486e804f044102b601d82df0172013c91f89d721ba11ac5f040a981722ea45308bdd102e2fa2048c35d0bd9023e001809080fb14342b6830b2616067c0b991b5036e099a03bcef70226186c2bb81f5215d019600880f6809306e43cc80768027004c4a5402f91120762009c1d300260e0436e86d317de155c25c800917c62fa402483af0f1221742b387ef14ce01f42a4822d1f4a00bc61d83a900c901f6004865b21fe100c032c3e7089e10c478980d3088d01265f7819113bd00f61368bab17ca2c9443081171e5d00de003803a804f013c1e14007800e0dea007c0090002013c8c69153033a29fa003c027000606ac4a78001009e002431d8007007a00dc1228b7d001e038c8c6403d800600040048591048a2df4071807d24aa035c07e8dc0800f000c02781ab004e21444a7863b0012001c2c88b7d08064be409c84cf097a239c3d381b8800f0024001804f0356009c4a7863b006e2df42018007099e141a01bc0610012039c0018065035a06ac13382df0002059c95b826f023e107c0f981f7160620e459740278006253c0008009004e3a34389859101ce00dc0089262806f051412f402783e2099c80b80010b220794198400f8006253c02781ab061e18ec004925508060d2400187bf19da00040019269050a145c3a686630ea23c0422285f6800f139400181ab0002013c20192df0f4e38046ed8de71ada046468b40018076009c00b8df7000e344c6fa8c5f001e000409382df04ce093c01b821f0092172c6a3803d1b2a0aac8604037801e00040038d130006339c01b8df501e249ec78a8d80804f003c00080070012344c001812701e2492c3ca81a3024a3602003c00f000e0122007c027001e37d4024852f1571009e01d82df001e013c0478df501e601241c185790a5a492401380a8811f023c027897e81530e846e4408f8076003c001804f01e60c3c188804919ce37d415d82950a5e14a42968821103a49dc6dc82b1055637dc6a38d950b2a065c30d829b0495001e01d82df000e023a02cc2eb0075009e0789177004d01266f88267009e0f0402c8049131e0fbc045c00901ce013c078899506724b1c3ce809e8093013c0018023061e0aec02c808b04ce0f0400480e7013602a40248b1481530004093824f0012039c25988770a761b6434a80010006339c10b876f0c9a3c6a045c04f041d016600486ab09e6000c02783e5072a000410740499632263c27c846b22c20744580872f0c02431201dc02300070c74001809902aa00ec00180988077041c1ca806b0092087401d901702ad012600080268077013c020808b00b2087400a800302ae0ecc0b686150091009e01d8ce700060c74083810b0082009c02787d921f6022c53f812d0b96369c19080c3031e03cc1208746807700ec6738003063a0c846d3403b8152339c0018107035e0cdc291800314fe00241a6800f00062aac0278977039e37240838d13007648dc074853b1fce0c0c6d340a98152013c050831119e902a6001831d009e0bd46d3400f801e0024073804f01ae18f4047c001009e02a46d3831104aa0ac404740a984ce095c0548001072a055492840a984ce) (ReplayFast.packedGroup 6 0x4d340b1403f86160b849588d9e807700241a54035807600d201ece2f0012155c70e8d21046a38d2013c557009242246d74009807a0c7c01e818900f200f403780050a02140c027801f007e15ac008856d004e0d1c15282b902a60024063822f03f6367a03cc06f009e00f40008501007e15ac008856d2276009c053807583fe01d4199836480df00f403780f7031244ec052803f004e0254113813280df00f40c4803d009e00fc013801f135610041ed812900a7195404a404f80a600f601e8023009e016e00b82d2809f004c00280b9009e016c133404f81a201ec06d40138276004c5d7403d804601bc0418079007a0f940458267059200341548f8f03e20b0c197825d01760634027408b83e23e3c07b800501720cdc13381090ade235431083ff030230ec0688c6501b501be011803d07ca01e416f831100de0d0c4ea87f1116d01be01180790622020c15d803d24c23e3c07b83e50af6155c5228dbf24aa49240374083804601e4187404396ea2dda01ec043004e008c03c80cd007a0294027809480f33f040028fa500f101ee40b802880f302e41ff8c3b005203ec068881701b501ce045849908420242037ccdf02363842035c0c90bc61a644a6405f9b5e4aac1038497211101266d080478046369c024804680b30f140824049888a36ac257814e808f008c02383fb1b49011e10e83e7001e4ce41d080e8807702bc1344009801e2d5c5a98005001210842128b55003e2d62018ce8d00bd006e0b180e901a200a41d180fa800700ec0ca800301c5006601885891189000600d8503003e001415f802307ae15b42b58ffb01ae006407880231b56005489d800508061a641f3815101fe018400080470092266459c8afb165606142408ebc8093108404f401b8a060afc011808107ae0c347fc801b00ca099c03791010069007e02c8079003e05ec0248079003e01641f283e31f4a30ec1fe80f7000a111416f806b03721ca4091807706123a32035c2df044e3a3403b404980f2007c02c8049002e3e9414e8ef8809305ec02c401f80b201cc00f83d70771007e02c807304ce16fc1a380ed01ee15240358087003e01240b8836506d20d4404140499b56099c0dc8049073a095c0a28dbc80e701640438549003e099c076826901ba01cc0958dbc80f307bc2a4809b00d601e402c8173003e021c06080250aae0f541eb80b708063e3c005841307e6099c328811d01de05d42c8812b1b8236cc28d8d7880f3152400f8059010e030401289ab1df201ac1eb89ab01060da403d8dc11b3e36fc1d88063021601e204dc05902f60e8408783e481070d1c141919b01a501de3f88d17021a026a02cc11101ce03dc2a4808307ca01646d5806b078236ac93e81b903e21e2c1b482af05ae035468b406ba5da44ea02cc0830a92016497682e480b3039c5cf84bb132a028c0d880e50dba199c33e835300b2044404183e5001a0f6c1de806b01ee001489d840308260fcc03b80c3013a49fc06c81f113521e2c1b482370b4a056a061c1990f0d020e08880e7097603dc2a4811300820f541da80c30176020c0128325036a29043d3927c8227008c088c0e700a23f02086c0f519d5039e08682bf0a92007c01181930ada0bcc073410f8022002a086c01104ce0a742df40e78a06006407383f32592100a085d0a3253d000e0e98002821306ec12e88ba806b04343034001800200d2009c0010025041e000814a820b043409840db8002036a080c001028d03fe00086a681fb04340d240c58002031207dc0010acd03e6000827e81e300040c540e980023fca00cc10d0031039e086839a81c700041c640e180020c6206ec10d07250366000833a81af04340de40d580020c5a069c10d01f503460008366812b000404a40cd80024802065c10d0c4503260868286808f000402340c780021ec200dc10d0035030e086867e8183043436640bd8002116205dc001220502a60008396813700041ad4093800209aa046c0010565022e000816a80ef00047954073821a14da033c10d057901660008616809f0004174403d800245f201dc0010a7d00de00093108067043428f402980022f2a013c0011d45003e000826c801b00040ed4009800224a2003c10d0979000e47f8001800200ec001804f00120c44187800702720424080803d002e14341af84a3041a099c1718121026a080417f40078076013c187831100020aac05e40018076000c027800901e2253c01e800d01ae2e7c007885f04ce009c000852f006600a42c880c711aa091c0b485d523c61b8412640018002002406b8007083e00ec16f804f15722b3c86e92c7047100ce007803b007a002400680d70a5e0004013841f10be013c5cf84f305be00cc1be8aac8067000c01e800d00121e540038267049e013c07892c725c62b447308cfd10b6386a013c03b007a0034007885f009e2e7c00480d709e60b7c0688ab306fa2b72007c03b001a0b7c53e8a87151a003c8d38060801b019c01b83650076000c0338037007a024c02c84cf008a013c006803300520aac5cf801709e6253c16f8009066a031c073860f03d6026c2238ceb089610c4013898e806700ec033803705560a54049804f173e00f400b84f3001207c425180590686133c03b803300e5019e0068369000601ec66f400d807a024c00684cf00b300ec00181ab009e))) (q (q (ReplayFast.packedGroup 5 0xb400485910076001c0068177003a03e2001c02f1f1e001419b8007061e000c16f8f1111aa00c401080fb01a2023407480290bb20fac2e082648043099c010800c80630d941338007061e006c0178f8f1e22235411982310c26001418982ab056205740068d991bfe00c401b808d00b2494a01bc0091d0617dc77e8d4c8063006c003830f1f4a3c44155800d0012405c86583ab00da01a2017c01b0562099c2a58007061e003496d930b06d64afc2b684e3051e02ac7d28094805b099c002800d066200861fd8418801b00b4133854b000e0c3c00d82df0012001420183e7020e04f4009800d00620fd41f985af202e03b40588021232e01ac01780771b7a26a4134402f827a1e9406281410fea1b7433e8667065602fc93780c2805b2aac0548a7f140e2b0491f8abe805722641b24021800e006c00b856d06e200b4223400d8052034404b80da800f00ac00d83090a46002400382ab04f60b0c16382c504f202f400683ab00fe2df4036845f13aa36f2006c009080601145be807e800f00ac002801b06120b7c00480071ff6003420183e7116e041c03880f51359003600681f1000e006c1848bc50056002493e8036801b0eac1d4800d01960ddc27b80f6801b0eac1d4801b0612001c5e280050a4644a40a1808d0fe24c2c2b684f7070e06ec00680b501290036004837f00cd001e0218007001a0eac96480f705ba032c0dd83f51875003600d83090086001c291800908060fd4209800d236a002402280cb0b66019417f40078036148c00482c905961f9c7ca84f123de0fd41f98021000e0524044402b8036148c675801b0612148c0048bc513aa16e40ac8eb1004247bc036802b16de152434783f3078e03040a480068057006c29182ab04f2291466f401d86da4afa00dc3690036013c01f801d005e03dc0a682dd1f46099c015817301f100be188917901422e7200ec01d00f2001401783fb01d6086c0b1402f800a01bc02784d30012100c07b803f07e601ec958802e80f70a5c7d88eb7022900be16f831100f63fec10d802e80f703247ca401d809e03dc01f90c70386006c2a4841b1f2a056400e401b800a03a40b1808d05f603ec068834f003501e60278005007e002416182cf00f201ec0748163011a0bec2c0833080f703dc2a490c70386106c00e83ba80f3002403c807b0e2608aa03dc079000a07bc0b14079807e0b0c152404f8012013c2728f7f00f21c4c2c88aef04363bac1524079809e139401f8079011e41848a593310e76053403e4079809e4b24004840307ce4ac466f8619020d01be0b1800901d203ec198859b034d013e00880050026099c958901701d2) (ReplayFast.packedGroup 4 0x11f42058242802b000c00080090806057400f90cb0aae012469e8dab0b2e021437486e70e3a3ae400a8017089211bc124801b0031005600080030012100c1ed801f2196014a008c0030012001c201801f21960004002807307ca014400a875d016e49fc28880268017000c0038005003e0044079800b003a01cc000814f1b5500760018009000e100c00880011f82021c04083db002600941fb80171e92134c019401b9d7e21ea00bc0010006007c32f90388027000c00080f7003e03f49904011800e000c0008009080603dc00f85570882432c0088eb11e260d143bb804924fe017c6d640118006007c003800107ca0f6c004844125ea100c865805d264202bc04a400d8006001400f8b8d012610840254001801a000c1d0801100060024201801f219600040098017003605340bc81a901be1a4c15a859100c5006e0018005003e1e6c049842100a9005e00180090806007c865800100261404002927f00c2038407f83550ada15ac1a380750079004e0018005003e002400883a100163e9c039800121960c92006c05b0005001e1d080038132000c023800908060f9c00180130046013403080ad1619000e003830f001a099c001810302e6033c0208057012a00ac001800d027a04ba001c02d0036000c01d801d056e005c07c401d8006)) (q (ReplayFast.packedGroup 1 0x7c865801102ba3f04043808107b6004c01280b3015e00d400a800d029a3ec416d92f51e3e457c2208449044e04fc0a2921503be21f469f80390202) (ReplayFast.packedGroup 0 0xf001600240018007080600047c780f7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28282 : (runProg 6 (evenMask 217) (s28282,get4 s28282 0) p28282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [17, 20] [30] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h74 h82 h84 h86 h88 h96 h102 h104 h106 h108 h110 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4189 u84 84) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,(R (R (R Z5057 u78 78) u84 84) u86 86),Z960,Z960⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z5860 u124 124),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u63 Z3241 63),(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z176,(R Z4522 u96 96),Z176,Z176⟩,⟨Z1268,(R (R Z5200 u84 84) u86 86),Z1268,Z1268⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6244,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3460⟩,⟨⟨(R u88 Z382 88),(R (R Z4767 u78 78) u126 126),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1412,(R (R Z5353 u36 36) u86 86),Z1412,Z1412⟩,⟨Z2679,(R (R (R Z6884 u18 18) u74 74) u82 82),Z2679,Z2679⟩,Z3684⟩,⟨⟨Z618,(R Z4934 u84 84),Z618,Z618⟩,⟨(R Z1631 u24 24),(R Z5611 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2943 113),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4239 u84 84) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R (R Z5082 u78 78) u86 86),Z1025,Z1025⟩,⟨Z2039,(R Z6076 u104 104),Z2039,Z2039⟩,⟨Z3264,(R Z7427 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z213 1),(R Z4568 u36 36),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1298,(R (R Z5245 u84 84) u124 124),Z1298,Z1298⟩,⟨(R u113 Z2526 113),Z6448,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3524⟩,⟨⟨(R u65 Z449 65),(R (R Z4794 u86 86) u109 109),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,(R (R (R Z5377 u36 36) u86 86) u109 109),Z1481,Z1481⟩,⟨(R u113 Z2743 113),Z6971,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3735⟩,⟨⟨(R u15 Z731 15),(R Z4964 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5707 u124 124) u126 126),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2990 u42 42),(R (R Z7228 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z4010 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4284 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1075,(R (R Z5125 u78 78) u124 124),Z1075,Z1075⟩,⟨(R u110 (R u106 Z2168 106) 110),(R (R Z6183 u18 18) u82 82),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3321,(R Z7655 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z264,(R (R Z4696 u109 109) u112 112),Z264,Z264⟩,⟨Z1366,(R (R (R Z5273 u36 36) u84 84) u112 112),Z1366,Z1366⟩,⟨(R u49 Z2542 49),(R (R Z6648 u104 104) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3575⟩,⟨⟨(R u15 Z518 15),(R Z4860 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1506,(R (R (R Z5414 u86 86) u112 112) u126 126),Z1506,Z1506⟩,⟨(R u63 Z2826 63),(R (R (R Z7043 u18 18) u74 74) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3793⟩,⟨⟨(R u79 Z754 79),(R Z5001 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1799,(R (R (R Z5749 u96 96) u112 112) u126 126),Z1799,Z1799⟩,⟨Z3085,(R (R (R Z7246 u18 18) u82 82) u118 118),Z3085,Z3085⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4426 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,(R (R (R Z5153 u36 36) u78 78) u112 112),Z1171,Z1171⟩,⟨(R Z2240 u108 108),(R (R (R Z6207 u18 18) u82 82) u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3378,(R (R Z7761 u108 108) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z334 79),(R Z4740 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1395,(R (R (R Z5312 u84 84) u124 124) u126 126),Z1395,Z1395⟩,⟨(R u113 Z2621 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3620⟩,⟨⟨Z574,(R (R Z4911 u36 36) u78 78),Z574,Z574⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5545 u36 36),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R Z2881 u24 24),(R (R Z7177 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3832⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5030,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1868 u108 108),(R (R (R Z5781 u36 36) u109 109) u124 124),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4122 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4202 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R Z5065 u78 78) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1980,(R (R Z5886 u18 18) u82 82),Z1980,Z1980⟩,⟨(R u127 Z3250 127),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z185,(R (R Z4536 u96 96) u109 109),Z185,Z185⟩,⟨Z1280,(R (R Z5205 u84 84) u86 86),Z1280,Z1280⟩,⟨Z2472,Z6292,Z2472,Z2472⟩,Z3467⟩,⟨⟨(R u88 Z393 88),(R (R Z4773 u84 84) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1423,(R (R Z5361 u86 86) u124 124),Z1423,Z1423⟩,⟨(R Z2696 u84 84),(R (R Z6905 u18 18) u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3690⟩,⟨⟨(R u79 Z656 79),(R Z4938 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5630 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2953 113),(R (R Z7201 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4250 u84 84) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1045,(R (R (R Z5086 u78 78) u86 86) u124 124),Z1045,Z1045⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z6103 u18 18) u74 74) u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3268 63),Z7434,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4588 u36 36) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R (R Z5257 u84 84) u126 126),Z1307,Z1307⟩,⟨(R u113 Z2530 113),Z6572,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3533⟩,⟨⟨Z460,(R Z4815 u96 96),Z460,Z460⟩,⟨Z1491,(R (R (R Z5381 u36 36) u86 86) u126 126),Z1491,Z1491⟩,⟨Z2757,Z6982,Z2757,Z2757⟩,Z3756⟩,⟨⟨(R u79 Z742 79),Z4973,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R (R Z5713 u36 36) u96 96) u112 112),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z3018,(R (R Z7232 u18 18) u82 82),Z3018,Z3018⟩,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4300 u86 86) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,(R (R Z5134 u78 78) u112 112),Z1096,Z1096⟩,⟨Z2189,(R (R Z6189 u18 18) u82 82),Z2189,Z2189⟩,⟨Z3325,(R (R Z7671 u104 104) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z273 u38 38),(R Z4712 u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1375,(R (R Z5288 u84 84) u112 112),Z1375,Z1375⟩,⟨(R u49 Z2547 49),Z6670,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3591⟩,⟨⟨(R u79 Z539 79),(R (R Z4866 u36 36) u124 124),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1510,(R (R Z5454 u36 36) u96 96),Z1510,Z1510⟩,⟨(R u127 Z2840 127),(R (R (R Z7047 u18 18) u74 74) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3810⟩,⟨⟨(R u15 Z761 15),(R (R Z5007 u96 96) u109 109),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1812,(R Z5762 u36 36),Z1812,Z1812⟩,⟨Z3091,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3091,Z3091⟩,Z4100⟩⟩,⟨⟨⟨Z139,Z4440,Z139,Z139⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5179 u78 78) u112 112),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2252,(R (R (R Z6214 u18 18) u82 82) u108 108),Z2252,Z2252⟩,⟨Z3412,(R Z7806 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z343 79),(R Z4746 u109 109),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1400,(R (R Z5325 u86 86) u124 124),Z1400,Z1400⟩,⟨(R u113 Z2632 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3637⟩,⟨⟨Z583,(R (R Z4919 u78 78) u124 124),Z583,Z583⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),(R (R Z5550 u36 36) u126 126),(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R Z2885 u24 24),(R (R (R Z7181 u18 18) u82 82) u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5043 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,(R (R (R Z5785 u36 36) u112 112) u126 126),Z1886,Z1886⟩,⟨Z3186,(R (R Z7269 u18 18) u82 82),Z3186,Z3186⟩,(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4214 u36 36) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,(R (R (R Z5072 u78 78) u84 84) u126 126),Z979,Z979⟩,⟨Z2002,(R (R Z5962 u18 18) u82 82),Z2002,Z2002⟩,⟨(R u127 Z3254 127),(R Z7348 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4544 u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1286,(R (R Z5224 u84 84) u96 96),Z1286,Z1286⟩,⟨(R u49 Z2509 49),Z6328,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3506⟩,⟨⟨(R u1 Z411 1),(R Z4781 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R Z5367 u86 86) u96 96),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨Z2700,(R (R Z6909 u18 18) u82 82),Z2700,Z2700⟩,Z3697⟩,⟨⟨Z677,(R (R Z4942 u36 36) u86 86),Z677,Z677⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5655 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2961,(R (R Z7218 u18 18) u82 82),Z2961,Z2961⟩,(R Z3931 u96 96)⟩⟩,⟨⟨⟨Z35,(R Z4258 u86 86),Z35,Z35⟩,⟨Z1063,(R (R Z5100 u78 78) u124 124),Z1063,Z1063⟩,⟨Z2083,(R (R Z6164 u74 74) u118 118),Z2083,Z2083⟩,⟨(R u63 Z3272 63),(R Z7638 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4644 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1327,(R (R (R Z5263 u84 84) u96 96) u109 109),Z1327,Z1327⟩,⟨(R u113 Z2534 113),Z6600,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3543⟩,⟨⟨(R Z481 u42 42),(R Z4827 u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1496,(R (R Z5403 u86 86) u109 109),Z1496,Z1496⟩,⟨Z2771,(R Z7028 u108 108),Z2771,Z2771⟩,Z3761⟩,⟨⟨(R u79 Z746 79),(R Z4980 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1783,(R (R Z5730 u96 96) u124 124),Z1783,Z1783⟩,⟨(R u127 Z3056 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4056 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4310 u86 86) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R (R (R Z5138 u36 36) u78 78) u96 96),Z1148,Z1148⟩,⟨Z2212,(R (R Z6193 u18 18) u82 82),Z2212,Z2212⟩,⟨Z3352,(R Z7687 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z300,(R (R Z4720 u112 112) u126 126),Z300,Z300⟩,⟨Z1382,(R (R Z5299 u84 84) u112 112),Z1382,Z1382⟩,⟨(R u113 Z2575 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3596⟩,⟨⟨(R u79 Z550 79),(R (R Z4894 u109 109) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1514,(R Z5531 u126 126),Z1514,Z1514⟩,⟨(R u127 Z2849 127),(R (R (R Z7052 u18 18) u74 74) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3817⟩,⟨⟨(R u15 Z765 15),(R (R Z5011 u96 96) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,(R (R Z5767 u36 36) u126 126),Z1817,Z1817⟩,⟨Z3096,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3096,Z3096⟩,(R Z4107 u112 112)⟩⟩,⟨⟨⟨Z158,(R Z4456 u112 112),Z158,Z158⟩,⟨Z1257,(R (R (R Z5189 u78 78) u112 112) u126 126),Z1257,Z1257⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R (R Z6225 u18 18) u82 82) u118 118),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3420,(R (R Z7826 u104 104) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z353,(R Z4750 u126 126),Z353,Z353⟩,⟨Z1404,(R Z5334 u86 86),Z1404,Z1404⟩,⟨(R u113 Z2636 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3644⟩,⟨⟨Z599,(R Z4924 u84 84),Z599,Z599⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5581 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2912,(R (R (R Z7186 u18 18) u82 82) u118 118),Z2912,Z2912⟩,Z3863⟩,⟨⟨Z924,(R (R Z5047 u109 109) u112 112),Z924,Z924⟩,⟨(R Z1896 u38 38),(R Z5824 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z3198 u46 46),(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),(R Z3198 u46 46),(R Z3198 u46 46)⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4234 u84 84) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z993 u18 18) u24 24),(R (R Z5076 u78 78) u86 86),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R Z2027 u104 104),(R (R Z6035 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3259 127),(R (R Z7378 u104 104) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4552 u96 96) u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1291,(R (R Z5236 u84 84) u96 96),Z1291,Z1291⟩,⟨(R u49 Z2515 49),Z6420,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3514⟩,⟨⟨(R u1 Z424 1),(R Z4786 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1471,(R (R (R Z5371 u86 86) u96 96) u124 124),Z1471,Z1471⟩,⟨(R u49 Z2707 49),(R (R Z6914 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3719⟩,⟨⟨(R Z695 u46 46),(R (R Z4948 u86 86) u112 112),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5662 u96 96) u126 126),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2976,(R (R Z7224 u18 18) u82 82),Z2976,Z2976⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4272 u86 86) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u86 86),(R (R Z5111 u78 78) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2113 106),(R (R Z6174 u18 18) u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3317,Z7644,Z3317,Z3317⟩⟩,⟨⟨Z247,(R Z4686 u124 124),Z247,Z247⟩,⟨(R (R Z1340 u74 74) u82 82),(R (R (R Z5267 u84 84) u96 96) u126 126),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R u113 Z2538 113),(R Z6632 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3559⟩,⟨⟨(R Z485 u42 42),(R (R Z4849 u36 36) u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1501,(R (R (R Z5408 u86 86) u109 109) u112 112),Z1501,Z1501⟩,⟨Z2806,(R (R (R Z7038 u18 18) u74 74) u82 82),Z2806,Z2806⟩,Z3765⟩,⟨⟨(R u79 Z750 79),(R Z4989 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z5743 u96 96) u109 109) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z3063 127),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4354 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),(R (R (R Z5146 u78 78) u96 96) u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2235,(R (R Z6200 u18 18) u82 82),Z2235,Z2235⟩,⟨Z3370,(R Z7726 u108 108),Z3370,Z3370⟩⟩,⟨⟨(R u15 Z318 15),(R Z4734 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1390,(R (R Z5307 u84 84) u112 112),Z1390,Z1390⟩,⟨(R u49 Z2596 49),(R (R Z6749 u18 18) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3616⟩,⟨⟨(R u79 Z557 79),(R (R Z4905 u78 78) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1518,(R Z5539 u96 96),Z1518,Z1518⟩,⟨Z2860,(R (R (R Z7165 u74 74) u108 108) u118 118),Z2860,Z2860⟩,Z3828⟩,⟨⟨(R u79 Z789 79),(R (R Z5017 u36 36) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1860,(R (R Z5777 u36 36) u124 124),Z1860,Z1860⟩,⟨(R u63 Z3127 63),(R (R Z7259 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4470 u96 96),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1262,(R (R Z5195 u84 84) u86 86),Z1262,Z1262⟩,⟨Z2401,(R (R Z6230 u18 18) u82 82),Z2401,Z2401⟩,⟨Z3451,(R Z7836 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z376 u24 24),(R Z4756 u78 78),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1408,(R (R Z5342 u36 36) u86 86),Z1408,Z1408⟩,⟨Z2665,(R Z6827 u118 118),Z2665,Z2665⟩,Z3651⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4929 u84 84),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1627 u24 24),(R Z5600 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2929 49),(R (R Z7191 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3873⟩,⟨⟨Z937,(R (R Z5053 u112 112) u126 126),Z937,Z937⟩,⟨(R Z1923 u109 109),(R (R Z5830 u109 109) u124 124),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R Z3203 u46 46),(R (R (R Z7278 u18 18) u82 82) u108 108),(R Z3203 u46 46),(R Z3203 u46 46)⟩,(R Z4178 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4190 u84 84) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R (R Z5061 u78 78) u84 84),Z961,Z961⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R Z5862 u124 124) u126 126),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u63 Z3247 63),(R (R (R Z7286 u18 18) u82 82) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z178,(R Z4524 u96 96),Z178,Z178⟩,⟨Z1271,(R (R Z5202 u84 84) u86 86),Z1271,Z1271⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6264,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3462⟩,⟨⟨(R u88 Z385 88),(R (R Z4768 u84 84) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1413,(R Z5355 u86 86),Z1413,Z1413⟩,⟨Z2685,(R (R Z6901 u18 18) u82 82),Z2685,Z2685⟩,Z3686⟩,⟨⟨(R u15 Z621 15),(R (R Z4935 u84 84) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,(R (R Z5613 u36 36) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2946 113),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4242 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1026,(R (R (R Z5083 u78 78) u86 86) u109 109),Z1026,Z1026⟩,⟨Z2040,Z6080,Z2040,Z2040⟩,⟨(R u63 Z3265 63),Z7431,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z218,(R (R Z4576 u36 36) u112 112),Z218,Z218⟩,⟨Z1300,(R (R Z5247 u84 84) u96 96),Z1300,Z1300⟩,⟨(R u113 Z2527 113),Z6464,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3525⟩,⟨⟨(R u65 Z450 65),(R (R Z4795 u86 86) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,(R (R (R Z5378 u36 36) u86 86) u112 112),Z1482,Z1482⟩,⟨(R u113 Z2744 113),(R Z6977 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3737⟩,⟨⟨(R u15 Z732 15),(R Z4968 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1750 102),(R (R Z5709 u36 36) u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u106 Z3001 106),(R (R Z7229 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4290 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1084,(R (R Z5127 u78 78) u96 96),Z1084,Z1084⟩,⟨(R u106 Z2170 106),(R (R Z6184 u18 18) u82 82),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3322,(R Z7665 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R Z270 u38 38),(R Z4698 u109 109),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1369,(R (R Z5274 u36 36) u84 84),Z1369,Z1369⟩,⟨(R u49 Z2543 49),(R Z6652 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3577⟩,⟨⟨(R u15 Z519 15),(R Z4862 u36 36),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1507,(R (R Z5415 u86 86) u124 124),Z1507,Z1507⟩,⟨Z2829,(R (R (R Z7044 u18 18) u74 74) u82 82),Z2829,Z2829⟩,Z3794⟩,⟨⟨(R u79 Z757 79),(R (R Z5002 u36 36) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1800,(R (R Z5750 u96 96) u124 124),Z1800,Z1800⟩,⟨Z3086,(R (R Z7247 u18 18) u82 82),Z3086,Z3086⟩,Z4090⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4428 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,(R (R Z5154 u36 36) u78 78),Z1181,Z1181⟩,⟨Z2241,(R (R (R Z6208 u18 18) u82 82) u104 104),Z2241,Z2241⟩,⟨Z3380,(R Z7768 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z335 79),(R Z4741 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1396,(R (R Z5316 u86 86) u96 96),Z1396,Z1396⟩,⟨(R u113 Z2622 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3632⟩,⟨⟨Z579,(R Z4915 u78 78),Z579,Z579⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R Z5547 u36 36) u112 112),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R Z2882 u24 24),(R (R Z7178 u18 18) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5032 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R Z5782 u36 36) u109 109) u126 126),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u127 Z3165 127),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4126 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4206 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5069 u78 78) u84 84) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1981,Z5918,Z1981,Z1981⟩,⟨(R u127 Z3251 127),Z7295,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4538 u96 96) u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1282,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1282,Z1282⟩,⟨(R Z2477 u46 46),Z6300,(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3498⟩,⟨⟨(R u88 Z396 88),(R (R Z4774 u36 36) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5362 u86 86) u126 126),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R Z6906 u18 18) u82 82),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3691⟩,⟨⟨(R u79 Z658 79),(R Z4939 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5640,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2955 113),(R (R Z7215 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4252 u84 84) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R (R (R Z5087 u78 78) u86 86) u126 126),Z1046,Z1046⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z6104 u18 18) u74 74) u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3269 63),(R Z7480 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4626,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1315,Z1315⟩,⟨(R u113 Z2531 113),(R Z6576 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3536⟩,⟨⟨Z470,(R Z4816 u36 36),Z470,Z470⟩,⟨Z1492,(R (R Z5393 u86 86) u112 112),Z1492,Z1492⟩,⟨Z2762,(R Z6987 u108 108),Z2762,Z2762⟩,Z3758⟩,⟨⟨(R u79 Z743 79),(R Z4975 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5714 u36 36) u96 96),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u63 Z3024 63),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4304 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5135 u78 78),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2191,(R (R Z6190 u18 18) u82 82),Z2191,Z2191⟩,⟨Z3327,(R Z7672 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4714 u112 112) u124 124),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1376,(R Z5289 u84 84),Z1376,Z1376⟩,⟨(R u49 Z2549 49),Z6672,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3593⟩,⟨⟨(R u79 Z543 79),(R (R Z4867 u36 36) u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1511,(R Z5467 u36 36),Z1511,Z1511⟩,⟨(R u127 Z2841 127),(R (R (R (R Z7048 u18 18) u74 74) u82 82) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3811⟩,⟨⟨(R u15 Z762 15),(R (R Z5008 u96 96) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1813,(R (R Z5763 u36 36) u109 109),Z1813,Z1813⟩,⟨Z3093,(R (R Z7251 u18 18) u82 82),Z3093,Z3093⟩,(R Z4104 u109 109)⟩⟩,⟨⟨⟨Z141,Z4446,Z141,Z141⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5181 u78 78) u124 124),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2261,(R (R (R Z6216 u18 18) u82 82) u108 108),Z2261,Z2261⟩,⟨Z3413,(R Z7817 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z344 79),(R Z4747 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1401,(R Z5328 u86 86),Z1401,Z1401⟩,⟨(R u113 Z2633 113),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3639⟩,⟨⟨Z585,(R (R Z4920 u78 78) u126 126),Z585,Z585⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5573 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u88 Z2892 88),(R (R Z7182 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3858⟩,⟨⟨Z917,Z5044,Z917,Z917⟩,⟨(R Z1892 u38 38),(R (R Z5786 u36 36) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3188,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3188,Z3188⟩,(R (R Z4146 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4216 u36 36) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R (R Z5073 u78 78) u86 86),Z980,Z980⟩,⟨Z2016,(R (R Z5964 u18 18) u82 82),Z2016,Z2016⟩,⟨(R u127 Z3255 127),(R Z7365 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4546 u96 96) u124 124),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1287,(R (R Z5225 u36 36) u84 84),Z1287,Z1287⟩,⟨(R u49 Z2510 49),(R Z6332 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3508⟩,⟨⟨(R u1 Z414 1),(R (R Z4782 u84 84) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R (R (R Z5368 u86 86) u96 96) u109 109),Z1447,Z1447⟩,⟨(R u49 Z2701 49),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3703⟩,⟨⟨Z682,(R Z4944 u86 86),Z682,Z682⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5659 u96 96) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2965,(R (R Z7219 u18 18) u82 82),Z2965,Z2965⟩,(R Z3955 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4262 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1064,(R Z5103 u78 78),Z1064,Z1064⟩,⟨Z2096,(R (R Z6170 u18 18) u82 82),Z2096,Z2096⟩,⟨(R u63 Z3273 63),Z7640,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4676 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R (R Z5264 u84 84) u96 96) u112 112),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R u113 Z2535 113),Z6608,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3553⟩,⟨⟨(R Z482 u42 42),(R Z4836 u124 124),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1497,(R (R Z5404 u86 86) u112 112),Z1497,Z1497⟩,⟨(R Z2774 u38 38),(R Z7030 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3762⟩,⟨⟨(R u79 Z747 79),(R Z4981 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),(R (R Z5731 u96 96) u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z3057 127),(R (R Z7238 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4058 u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4326 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1153 u24 24),(R (R Z5140 u78 78) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2214,(R (R Z6194 u18 18) u82 82),Z2214,Z2214⟩,⟨Z3355,(R Z7690 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z308 15),(R Z4726 u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1387,(R (R Z5301 u84 84) u124 124),Z1387,Z1387⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R Z6731 u18 18) u74 74) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3613⟩,⟨⟨(R u79 Z551 79),(R (R Z4896 u109 109) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1515,(R (R Z5532 u36 36) u96 96),Z1515,Z1515⟩,⟨(R u127 Z2850 127),(R Z7108 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3820⟩,⟨⟨(R u15 Z766 15),(R Z5013 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1847,(R (R Z5774 u36 36) u109 109),Z1847,Z1847⟩,⟨Z3097,(R (R Z7256 u18 18) u82 82),Z3097,Z3097⟩,(R Z4108 u112 112)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4462 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1259,(R (R (R Z5192 u78 78) u124 124) u126 126),Z1259,Z1259⟩,⟨(R Z2317 u46 46),(R (R (R Z6226 u18 18) u82 82) u118 118),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3432,(R (R Z7830 u104 104) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z357,(R (R Z4751 u78 78) u84 84),Z357,Z357⟩,⟨Z1405,(R (R Z5336 u86 86) u112 112),Z1405,Z1405⟩,⟨Z2647,Z6819,Z2647,Z2647⟩,Z3645⟩,⟨⟨Z608,(R Z4925 u84 84),Z608,Z608⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5583 u112 112) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2914 49),(R (R Z7187 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3864⟩,⟨⟨Z925,(R (R Z5049 u109 109) u124 124),Z925,Z925⟩,⟨(R u102 Z1900 102),Z5825,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z3199,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3199,Z3199⟩,(R (R Z4170 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4236 u84 84) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z995 u24 24),(R (R (R Z5077 u78 78) u86 86) u96 96),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2028 u104 104),(R (R Z6036 u18 18) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3260 127),(R (R Z7390 u108 108) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4558 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1292,(R (R Z5237 u36 36) u84 84),Z1292,Z1292⟩,⟨(R u49 Z2518 49),(R Z6424 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3517⟩,⟨⟨(R u1 Z426 1),(R Z4787 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,(R (R (R Z5372 u86 86) u96 96) u126 126),Z1478,Z1478⟩,⟨(R u49 Z2719 49),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3726⟩,⟨⟨(R u15 Z726 15),(R Z4949 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5671 u36 36) u126 126),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2978,(R (R (R Z7225 u18 18) u82 82) u118 118),Z2978,Z2978⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4274 u36 36) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1071 u86 86),(R (R Z5113 u78 78) u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2119 106),(R (R Z6175 u18 18) u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3318,(R Z7645 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z255,(R Z4688 u124 124),Z255,Z255⟩,⟨Z1341,(R (R Z5269 u36 36) u84 84),Z1341,Z1341⟩,⟨(R u113 Z2539 113),(R (R Z6636 u104 104) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3560⟩,⟨⟨Z512,(R (R Z4855 u96 96) u112 112),Z512,Z512⟩,⟨Z1502,(R (R (R Z5410 u86 86) u109 109) u124 124),Z1502,Z1502⟩,⟨(R u63 Z2811 63),(R (R (R Z7040 u18 18) u74 74) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3771⟩,⟨⟨(R u79 Z751 79),(R Z4991 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,(R (R (R Z5745 u96 96) u109 109) u124 124),Z1796,Z1796⟩,⟨(R Z3068 u124 124),(R (R Z7242 u18 18) u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4356 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z5147 u78 78) u96 96) u126 126),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2236 u108 108),(R (R Z6203 u18 18) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3372,Z7731,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z320 15),(R Z4735 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1392,(R (R (R Z5308 u84 84) u112 112) u124 124),Z1392,Z1392⟩,⟨(R u49 Z2597 49),(R (R Z6751 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3617⟩,⟨⟨Z562,(R Z4908 u78 78),Z562,Z562⟩,⟨Z1519,(R (R Z5540 u96 96) u124 124),Z1519,Z1519⟩,⟨Z2862,(R (R Z7173 u18 18) u82 82),Z2862,Z2862⟩,Z3829⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5018 u36 36),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5778 u36 36) u126 126),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4494 u109 109),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1264,(R (R Z5196 u84 84) u86 86),Z1264,Z1264⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6231 u18 18) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3452,(R (R Z7846 u108 108) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4757 u78 78) u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1409,(R (R Z5348 u86 86) u112 112),Z1409,Z1409⟩,⟨(R Z2668 u36 36),Z6828,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3661⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4931 u84 84),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1628 u24 24),(R (R Z5604 u96 96) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2930 49),(R (R Z7192 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3874⟩,⟨⟨Z940,(R Z5054 u124 124),Z940,Z940⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z5853 u109 109) u112 112),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u63 Z3233 63),(R (R (R Z7281 u18 18) u82 82) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4184 u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4191 u84 84) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5062 u78 78) u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R (R Z5869 u112 112) u124 124),Z1977,Z1977⟩,⟨(R u127 Z3248 127),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z180,(R Z4530 u96 96),Z180,Z180⟩,⟨Z1273,(R (R (R Z5203 u84 84) u86 86) u109 109),Z1273,Z1273⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6272,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3464⟩,⟨⟨Z390,(R Z4770 u84 84),Z390,Z390⟩,⟨Z1414,(R (R Z5359 u86 86) u112 112),Z1414,Z1414⟩,⟨(R Z2694 u124 124),(R (R Z6902 u18 18) u82 82),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3688⟩,⟨⟨(R u15 Z622 15),(R (R Z4936 u84 84) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5614 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2947 113),(R (R Z7199 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4246 u84 84) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,(R (R (R Z5084 u78 78) u86 86) u112 112),Z1027,Z1027⟩,⟨Z2050,Z6100,Z2050,Z2050⟩,⟨(R u63 Z3266 63),(R Z7432 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4578 u36 36),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1301,(R (R Z5248 u36 36) u84 84),Z1301,Z1301⟩,⟨(R u113 Z2528 113),(R Z6467 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3528⟩,⟨⟨(R u65 Z452 65),(R (R Z4797 u86 86) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1483,(R (R Z5379 u36 36) u86 86),Z1483,Z1483⟩,⟨(R u113 Z2745 113),Z6979,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3739⟩,⟨⟨(R u15 Z735 15),(R Z4969 u36 36),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1752 106),(R (R Z5711 u36 36) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u106 Z3011 106),(R (R Z7230 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R Z4294 u86 86) u109 109),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1085,(R (R Z5128 u36 36) u78 78),Z1085,Z1085⟩,⟨(R u110 (R u106 Z2179 106) 110),(R (R Z6186 u18 18) u82 82),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3323,(R (R Z7668 u104 104) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4704 u109 109) u124 124),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1370,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1370,Z1370⟩,⟨(R u49 Z2544 49),(R Z6656 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3587⟩,⟨⟨(R u15 Z529 15),(R (R Z4863 u36 36) u109 109),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1508,(R (R Z5416 u86 86) u126 126),Z1508,Z1508⟩,⟨(R u127 Z2834 127),(R (R (R Z7045 u18 18) u74 74) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3797⟩,⟨⟨(R u15 Z759 15),(R Z5004 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,(R (R Z5751 u96 96) u126 126),Z1808,Z1808⟩,⟨Z3087,(R (R Z7248 u18 18) u82 82),Z3087,Z3087⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4430 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1218 88),(R (R (R Z5155 u36 36) u78 78) u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2248,(R (R Z6210 u18 18) u82 82),Z2248,Z2248⟩,⟨Z3395,(R Z7774 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z340 79),Z4743,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1398,(R (R Z5317 u36 36) u86 86),Z1398,Z1398⟩,⟨(R u113 Z2623 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3633⟩,⟨⟨Z580,(R (R Z4916 u78 78) u109 109),Z580,Z580⟩,⟨(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),(R Z5548 u36 36),(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R Z2883 u24 24),(R (R Z7179 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5034 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5783 u36 36) u112 112),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R Z3175 u109 109) u126 126),(R (R Z7266 u18 18) u82 82),(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩,(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4210 u84 84) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R (R Z5070 u78 78) u84 84),Z969,Z969⟩,⟨Z1983,(R Z5960 u74 74),Z1983,Z1983⟩,⟨(R u127 Z3252 127),(R Z7338 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4540 u96 96) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1283,(R (R (R Z5207 u84 84) u86 86) u126 126),Z1283,Z1283⟩,⟨(R Z2478 u46 46),Z6301,(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3500⟩,⟨⟨(R Z401 u104 104),(R Z4776 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1444 u84 84) u124 124),(R (R (R Z5363 u36 36) u86 86) u96 96),(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z6907 u18 18) u82 82),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3694⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R Z4940 u86 86),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5648 u112 112) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2956 113),(R (R Z7216 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4254 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1048,(R (R Z5091 u78 78) u96 96),Z1048,Z1048⟩,⟨(R Z2054 u38 38),(R Z6132 u74 74),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z3270 63),Z7582,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4636 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1318,(R (R Z5260 u84 84) u96 96),Z1318,Z1318⟩,⟨(R u113 Z2532 113),Z6580,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3538⟩,⟨⟨Z471,(R Z4821 u109 109),Z471,Z471⟩,⟨Z1494,(R (R Z5395 u86 86) u124 124),Z1494,Z1494⟩,⟨Z2766,Z6991,Z2766,Z2766⟩,Z3759⟩,⟨⟨(R u79 Z744 79),Z4976,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1758 106),(R (R (R Z5715 u36 36) u96 96) u124 124),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z3025 63),(R (R Z7235 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4305 u86 86) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5136 u78 78) u124 124),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2193,(R (R Z6191 u18 18) u82 82),Z2193,Z2193⟩,⟨Z3328,(R Z7679 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4716 u112 112) u124 124),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1377,(R (R Z5290 u84 84) u124 124),Z1377,Z1377⟩,⟨(R u113 Z2569 113),(R Z6688 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3594⟩,⟨⟨(R u79 Z544 79),(R Z4890 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1512,(R Z5511 u36 36),Z1512,Z1512⟩,⟨(R u127 Z2846 127),(R (R (R Z7050 u18 18) u74 74) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩,⟨⟨(R u15 Z763 15),(R Z5009 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1814,(R (R Z5764 u36 36) u112 112),Z1814,Z1814⟩,⟨Z3094,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3094,Z3094⟩,(R Z4105 u112 112)⟩⟩,⟨⟨⟨Z149,(R Z4450 u109 109),Z149,Z149⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z5183 u78 78) u109 109) u112 112),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z6223 u18 18) u82 82),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3417,(R (R Z7821 u104 104) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z346 79),Z4748,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1402,(R (R Z5329 u86 86) u96 96),Z1402,Z1402⟩,⟨(R u113 Z2634 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩,⟨⟨Z588,(R (R Z4921 u84 84) u86 86),Z588,Z588⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5577 u109 109) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u88 Z2903 88),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3860⟩,⟨⟨Z922,(R Z5045 u124 124),Z922,Z922⟩,⟨(R Z1893 u38 38),(R (R Z5787 u36 36) u126 126),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3192,(R (R Z7271 u18 18) u82 82),Z3192,Z3192⟩,(R (R Z4148 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4222 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,(R (R Z5074 u78 78) u86 86),Z990,Z990⟩,⟨(R Z2024 u104 104),Z5992,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3257 127),(R Z7372 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z194,(R (R Z4548 u96 96) u124 124),Z194,Z194⟩,⟨Z1288,(R Z5227 u84 84),Z1288,Z1288⟩,⟨(R u49 Z2511 49),Z6348,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3510⟩,⟨⟨(R u1 Z415 1),(R (R Z4783 u84 84) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,(R (R (R Z5369 u86 86) u96 96) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2705 49),(R (R Z6911 u18 18) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3706⟩,⟨⟨Z688,(R Z4946 u86 86),Z688,Z688⟩,⟨Z1712,(R Z5660 u96 96),Z1712,Z1712⟩,⟨Z2966,(R (R (R Z7220 u18 18) u82 82) u104 104),Z2966,Z2966⟩,(R Z3958 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4266 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1065,(R (R Z5104 u78 78) u96 96),Z1065,Z1065⟩,⟨(R Z2107 u42 42),(R (R Z6172 u18 18) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3274 63),(R Z7641 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4678 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z5265 u84 84) u96 96),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u113 Z2536 113),(R Z6612 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3555⟩,⟨⟨(R Z483 u42 42),(R Z4838 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1499,(R (R Z5406 u86 86) u124 124),Z1499,Z1499⟩,⟨(R Z2776 u38 38),Z7035,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3763⟩,⟨⟨(R u79 Z748 79),Z4983,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),(R (R Z5739 u96 96) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z3061 127),(R (R Z7239 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4060 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4328 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5144 u78 78) u96 96) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2229,(R (R Z6195 u18 18) u82 82),Z2229,Z2229⟩,⟨Z3357,(R Z7695 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4732 u124 124) u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1388,(R (R Z5302 u84 84) u126 126),Z1388,Z1388⟩,⟨Z2594,(R (R Z6746 u74 74) u118 118),Z2594,Z2594⟩,Z3614⟩,⟨⟨(R u79 Z555 79),(R (R Z4899 u112 112) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,(R Z5534 u96 96),Z1516,Z1516⟩,⟨(R u127 Z2852 127),(R (R Z7116 u74 74) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3823⟩,⟨⟨(R u15 Z767 15),(R Z5015 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1848,(R (R Z5775 u36 36) u112 112),Z1848,Z1848⟩,⟨Z3124,(R (R Z7257 u18 18) u82 82),Z3124,Z3124⟩,Z4112⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4466 u126 126),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1260,(R (R Z5193 u84 84) u86 86),Z1260,Z1260⟩,⟨(R Z2318 u46 46),(R (R (R Z6227 u18 18) u82 82) u118 118),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3434,(R Z7831 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z366,(R (R Z4752 u78 78) u86 86),Z366,Z366⟩,⟨Z1406,(R (R Z5339 u86 86) u126 126),Z1406,Z1406⟩,⟨Z2652,(R Z6822 u104 104),Z2652,Z2652⟩,Z3647⟩,⟨⟨(R Z612 u74 74),(R (R Z4926 u84 84) u96 96),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5586 u124 124) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2920 49),(R (R Z7189 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3866⟩,⟨⟨Z926,(R Z5051 u112 112),Z926,Z926⟩,⟨(R u102 Z1901 102),(R Z5826 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z3200 u46 46),(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),(R Z3200 u46 46),(R Z3200 u46 46)⟩,(R (R Z4174 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4237 u84 84) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R (R Z5078 u36 36) u78 78) u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2029,Z6052,Z2029,Z2029⟩,⟨(R u127 Z3261 127),Z7423,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4560 u36 36),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1294,(R Z5239 u84 84),Z1294,Z1294⟩,⟨(R u49 Z2524 49),Z6428,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3521⟩,⟨⟨(R u65 Z446 65),(R (R Z4788 u86 86) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,(R (R Z5374 u36 36) u86 86),Z1479,Z1479⟩,⟨(R u113 Z2738 113),(R (R Z6916 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3729⟩,⟨⟨(R u15 Z728 15),(R (R Z4950 u86 86) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5700 u109 109) u124 124),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2987,(R (R Z7226 u18 18) u82 82),Z2987,Z2987⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4276 u36 36) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u86 86),(R (R Z5114 u78 78) u126 126),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2135 u109 109),(R (R Z6176 u18 18) u82 82),(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨Z3319,Z7649,Z3319,Z3319⟩⟩,⟨⟨Z258,(R Z4692 u126 126),Z258,Z258⟩,⟨Z1355,(R (R Z5271 u36 36) u84 84),Z1355,Z1355⟩,⟨(R u113 Z2540 113),(R Z6643 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3561⟩,⟨⟨(R u15 Z513 15),(R (R Z4857 u96 96) u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1503,(R (R Z5412 u86 86) u112 112),Z1503,Z1503⟩,⟨(R u63 Z2814 63),(R (R (R Z7041 u18 18) u74 74) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨(R u79 Z752 79),(R Z4998 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,(R (R Z5747 u96 96) u112 112),Z1797,Z1797⟩,⟨Z3079,(R (R (R Z7243 u18 18) u82 82) u108 108),Z3079,Z3079⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4366 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1161 88),(R (R Z5149 u36 36) u78 78),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2237 u108 108),(R (R Z6204 u18 18) u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3373,(R (R Z7752 u104 104) u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z328 79),Z4737,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1393,(R (R (R Z5309 u84 84) u112 112) u126 126),Z1393,Z1393⟩,⟨(R u49 Z2598 49),(R (R Z6752 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3618⟩,⟨⟨Z565,(R Z4909 u78 78),Z565,Z565⟩,⟨Z1520,(R (R Z5541 u96 96) u126 126),Z1520,Z1520⟩,⟨Z2871,(R (R Z7175 u18 18) u82 82),Z2871,Z2871⟩,Z3830⟩,⟨⟨Z811,(R (R Z5019 u36 36) u124 124),Z811,Z811⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R (R Z5779 u36 36) u109 109) u112 112),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u63 Z3136 63),(R (R Z7262 u18 18) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨Z172,(R Z4506 u124 124),Z172,Z172⟩,⟨Z1265,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1265,Z1265⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6232 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3456,(R (R Z7848 u108 108) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4758 u36 36) u78 78),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1410,(R (R Z5350 u86 86) u124 124),Z1410,Z1410⟩,⟨(R Z2670 u36 36),(R (R Z6876 u108 108) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3663⟩,⟨⟨(R Z616 u108 108),(R (R Z4932 u84 84) u109 109),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1629,(R (R Z5606 u96 96) u124 124),Z1629,Z1629⟩,⟨(R u49 Z2932 49),(R (R Z7193 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩,⟨⟨Z941,(R Z5055 u126 126),Z941,Z941⟩,⟨(R u102 Z1957 102),(R Z5857 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z3234 63),(R (R Z7282 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R Z4186 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4194 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z965 u84 84),(R (R (R Z5063 u36 36) u78 78) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1978,(R (R (R Z5871 u112 112) u124 124) u126 126),Z1978,Z1978⟩,⟨(R u127 Z3249 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z182,(R Z4532 u96 96),Z182,Z182⟩,⟨Z1274,(R (R (R Z5204 u84 84) u86 86) u112 112),Z1274,Z1274⟩,⟨Z2471,(R Z6276 u108 108),Z2471,Z2471⟩,Z3465⟩,⟨⟨(R u88 Z391 88),(R Z4771 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1417,(R Z5360 u86 86),Z1417,Z1417⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6904 u18 18) u82 82),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3689⟩,⟨⟨(R u15 Z634 15),(R Z4937 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5615 u36 36) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2952 113),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4248 u84 84) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R (R Z5085 u78 78) u86 86),Z1032,Z1032⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z6102 u18 18) u74 74) u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3267 63),Z7433,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4584 u36 36) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1304,(R (R Z5256 u84 84) u124 124),Z1304,Z1304⟩,⟨(R u113 Z2529 113),Z6472,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3531⟩,⟨⟨(R Z455 u74 74),(R (R Z4798 u86 86) u126 126),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1490,(R (R (R Z5380 u36 36) u86 86) u124 124),Z1490,Z1490⟩,⟨(R Z2750 u118 118),Z6981,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3741⟩,⟨⟨(R u15 Z741 15),Z4971,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1753 106),(R (R (R Z5712 u36 36) u96 96) u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z3013 u124 124) u126 126),(R (R (R Z7231 u18 18) u82 82) u104 104),(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z4298 u86 86) u112 112),Z88,Z88⟩,⟨Z1086,(R Z5130 u78 78),Z1086,Z1086⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R Z6188 u18 18) u82 82),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3324,(R Z7670 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4706 u109 109) u126 126),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1371,(R (R (R Z5276 u36 36) u84 84) u126 126),Z1371,Z1371⟩,⟨(R u49 Z2546 49),(R Z6668 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3589⟩,⟨⟨(R u15 Z531 15),(R (R Z4864 u36 36) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1509,(R (R (R Z5417 u86 86) u124 124) u126 126),Z1509,Z1509⟩,⟨(R u127 Z2837 127),(R (R (R (R Z7046 u18 18) u74 74) u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3799⟩,⟨⟨(R u15 Z760 15),(R Z5006 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,(R (R (R Z5752 u96 96) u124 124) u126 126),Z1809,Z1809⟩,⟨Z3088,(R (R Z7249 u18 18) u82 82),Z3088,Z3088⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4438,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R (R Z5156 u36 36) u78 78) u126 126),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2249,(R (R Z6212 u18 18) u82 82),Z2249,Z2249⟩,⟨Z3397,(R Z7785 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z341 79),Z4745,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1399,(R (R Z5323 u86 86) u112 112),Z1399,Z1399⟩,⟨(R u113 Z2624 113),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3635⟩,⟨⟨Z581,(R (R Z4917 u78 78) u112 112),Z581,Z581⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R Z5549 u36 36) u124 124),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨(R Z2884 u24 24),(R (R Z7180 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5035 u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R (R (R Z5784 u36 36) u112 112) u124 124),Z1871,Z1871⟩,⟨Z3182,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3182,Z3182⟩,(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4212 u84 84) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z978,(R (R (R Z5071 u78 78) u84 84) u124 124),Z978,Z978⟩,⟨Z1984,(R (R Z5961 u18 18) u82 82),Z1984,Z1984⟩,⟨(R u127 Z3253 127),(R Z7341 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4542 u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1285,(R (R Z5212 u36 36) u84 84),Z1285,Z1285⟩,⟨Z2479,Z6302,Z2479,Z2479⟩,Z3505⟩,⟨⟨Z406,(R (R Z4780 u84 84) u112 112),Z406,Z406⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5365 u86 86) u96 96),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6908 u18 18) u82 82),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3696⟩,⟨⟨Z676,(R (R Z4941 u86 86) u96 96),Z676,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5653 u36 36) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2958 113),(R (R Z7217 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3903 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4256 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1049,(R (R Z5092 u36 36) u78 78),Z1049,Z1049⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z6144 u74 74) u104 104),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3271 63),Z7633,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4642 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1321,(R (R Z5262 u84 84) u96 96),Z1321,Z1321⟩,⟨(R u113 Z2533 113),(R Z6584 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3540⟩,⟨⟨Z476,(R Z4825 u126 126),Z476,Z476⟩,⟨Z1495,(R (R Z5396 u86 86) u126 126),Z1495,Z1495⟩,⟨Z2768,(R Z7025 u118 118),Z2768,Z2768⟩,Z3760⟩,⟨⟨(R u79 Z745 79),(R Z4978 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,(R (R (R Z5716 u36 36) u96 96) u126 126),Z1765,Z1765⟩,⟨(R u63 Z3037 63),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4054 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4306 u86 86) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1129,(R (R Z5137 u78 78) u126 126),Z1129,Z1129⟩,⟨Z2211,(R (R Z6192 u18 18) u82 82),Z2211,Z2211⟩,⟨Z3351,(R Z7685 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4718 u112 112) u126 126),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1381,(R (R Z5291 u84 84) u126 126),Z1381,Z1381⟩,⟨(R u113 Z2570 113),(R Z6712 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3595⟩,⟨⟨(R u79 Z545 79),(R Z4892 u124 124),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1513,Z5524,Z1513,Z1513⟩,⟨(R u127 Z2847 127),(R (R (R (R Z7051 u18 18) u74 74) u82 82) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3816⟩,⟨⟨(R u15 Z764 15),(R (R Z5010 u96 96) u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1815,(R (R Z5766 u36 36) u124 124),Z1815,Z1815⟩,⟨Z3095,(R (R Z7254 u18 18) u82 82),Z3095,Z3095⟩,(R Z4106 u112 112)⟩⟩,⟨⟨⟨Z153,(R Z4454 u112 112),Z153,Z153⟩,⟨Z1235,(R (R (R Z5188 u78 78) u112 112) u124 124),Z1235,Z1235⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z6224 u18 18) u82 82),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3418,(R (R Z7824 u104 104) u108 108),Z3418,Z3418⟩⟩,⟨⟨Z349,(R Z4749 u124 124),Z349,Z349⟩,⟨Z1403,(R (R Z5330 u36 36) u86 86),Z1403,Z1403⟩,⟨(R u113 Z2635 113),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨Z590,(R Z4923 u84 84),Z590,Z590⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5579 u109 109) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7185 u18 18) u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3861⟩,⟨⟨Z923,(R Z5046 u126 126),Z923,Z923⟩,⟨(R Z1894 u38 38),(R (R (R Z5788 u36 36) u124 124) u126 126),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3195,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3195,Z3195⟩,(R Z4158 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4232 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5075 u78 78) u86 86),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z2025 u104 104),(R (R Z6034 u18 18) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3258 127),(R Z7375 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4550 u96 96) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1289,(R (R Z5231 u84 84) u112 112),Z1289,Z1289⟩,⟨(R u49 Z2514 49),Z6416,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3512⟩,⟨⟨(R u1 Z421 1),(R Z4785 u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1470,(R (R Z5370 u86 86) u96 96),Z1470,Z1470⟩,⟨(R u49 Z2706 49),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3716⟩,⟨⟨(R Z694 u46 46),(R (R Z4947 u86 86) u109 109),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5661 u96 96) u124 124),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2972,(R (R (R Z7222 u18 18) u82 82) u108 108),Z2972,Z2972⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4270 u86 86) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1069,(R Z5107 u78 78),Z1069,Z1069⟩,⟨(R u106 Z2112 106),(R (R Z6173 u18 18) u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),Z7642,(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126)⟩⟩,⟨⟨Z244,(R Z4680 u112 112),Z244,Z244⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R (R Z5266 u84 84) u96 96) u124 124),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R u113 Z2537 113),Z6628,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3557⟩,⟨⟨(R Z484 u42 42),(R Z4848 u126 126),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1500,(R (R Z5407 u86 86) u126 126),Z1500,Z1500⟩,⟨(R Z2778 u38 38),(R (R (R Z7037 u18 18) u74 74) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3764⟩,⟨⟨(R u79 Z749 79),(R Z4987 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),(R (R Z5741 u96 96) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z3062 127),(R (R Z7240 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4066⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4350 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),(R (R Z5145 u78 78) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2230,(R (R Z6196 u18 18) u82 82),Z2230,Z2230⟩,⟨Z3359,(R Z7724 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z315 15),(R Z4733 u78 78),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1389,(R (R (R Z5305 u84 84) u109 109) u124 124),Z1389,Z1389⟩,⟨(R u49 Z2595 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3615⟩,⟨⟨(R u79 Z556 79),(R (R Z4904 u78 78) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1517,(R (R Z5538 u96 96) u112 112),Z1517,Z1517⟩,⟨Z2859,(R (R Z7150 u74 74) u118 118),Z2859,Z2859⟩,Z3826⟩,⟨⟨(R u15 Z768 15),(R (R Z5016 u36 36) u109 109),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1854,(R Z5776 u36 36),Z1854,Z1854⟩,⟨(R u63 Z3125 63),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4113 u124 124)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4468 u126 126),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1261,(R (R Z5194 u84 84) u86 86),Z1261,Z1261⟩,⟨(R Z2319 u46 46),(R (R (R Z6228 u18 18) u82 82) u118 118),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3437,(R (R Z7832 u104 104) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R Z374 u24 24),(R Z4754 u78 78),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1407,(R (R Z5341 u86 86) u96 96),Z1407,Z1407⟩,⟨Z2662,(R Z6824 u108 108),Z2662,Z2662⟩,Z3649⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4927 u36 36) u84 84),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5598 u36 36) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2921 49),(R (R Z7190 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3868⟩,⟨⟨Z935,(R (R Z5052 u112 112) u124 124),Z935,Z935⟩,⟨(R u102 Z1907 102),(R (R Z5828 u109 109) u112 112),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z3201 u46 46),(R (R (R Z7277 u18 18) u82 82) u104 104),(R Z3201 u46 46),(R Z3201 u46 46)⟩,(R (R Z4176 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4238 u84 84) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5080 u78 78) u86 86),Z1023,Z1023⟩,⟨Z2038,Z6054,Z2038,Z2038⟩,⟨(R u127 Z3263 127),Z7424,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4565 u36 36),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1295,(R (R Z5243 u84 84) u112 112),Z1295,Z1295⟩,⟨(R u113 Z2525 113),(R Z6444 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3522⟩,⟨⟨(R u65 Z447 65),(R (R Z4789 u36 36) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,(R (R Z5376 u36 36) u86 86),Z1480,Z1480⟩,⟨(R u113 Z2739 113),(R Z6966 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3733⟩,⟨⟨(R u15 Z729 15),(R (R Z4951 u86 86) u126 126),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5704 u112 112) u126 126),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2989 u42 42),(R (R Z7227 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4282 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u86 86),(R (R Z5116 u78 78) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R Z6182 u18 18) u82 82),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3320,(R Z7650 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z261,(R (R Z4694 u109 109) u112 112),Z261,Z261⟩,⟨Z1364,(R (R (R Z5272 u36 36) u84 84) u109 109),Z1364,Z1364⟩,⟨Z2541,(R (R Z6647 u104 104) u118 118),Z2541,Z2541⟩,Z3572⟩,⟨⟨(R u15 Z517 15),(R (R Z4858 u96 96) u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1504,(R (R (R Z5413 u86 86) u112 112) u124 124),Z1504,Z1504⟩,⟨(R u63 Z2815 63),(R (R (R Z7042 u18 18) u74 74) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩,⟨⟨(R u79 Z753 79),(R Z5000 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1798,(R (R (R Z5748 u96 96) u112 112) u124 124),Z1798,Z1798⟩,⟨Z3083,(R (R Z7245 u18 18) u82 82),Z3083,Z3083⟩,(R Z4080 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4370,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),(R (R Z5151 u36 36) u78 78),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2238 u108 108),(R (R (R Z6205 u18 18) u82 82) u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3376,(R Z7753 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z331 79),Z4738,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1394,(R (R Z5310 u84 84) u124 124),Z1394,Z1394⟩,⟨(R u49 Z2610 49),(R (R Z6753 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3619⟩,⟨⟨Z573,(R (R Z4910 u78 78) u96 96),Z573,Z573⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5543 u36 36),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2873,(R (R Z7176 u18 18) u82 82),Z2873,Z2873⟩,Z3831⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5020 u36 36) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1867 u104 104),(R (R Z5780 u36 36) u109 109),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z3140 63),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4120 u126 126)⟩⟩,⟨⟨⟨Z174,(R Z4510 u126 126),Z174,Z174⟩,⟨Z1267,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1267,Z1267⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6236,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3458,(R Z7852 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4764 u78 78) u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1411,(R (R Z5352 u86 86) u96 96),Z1411,Z1411⟩,⟨(R Z2671 u36 36),(R Z6883 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3665⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4933 u84 84) u112 112),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1630 u24 24),(R Z5609 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2940 113),(R (R Z7194 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3878⟩,⟨⟨Z943,(R (R Z5056 u124 124) u126 126),Z943,Z943⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z5859 u112 112) u126 126),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u63 Z3238 63),(R (R (R Z7284 u18 18) u82 82) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z4188 u78 78) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28282 ok28282)
