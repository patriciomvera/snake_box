import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s22986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150404794865009737744) (lf 57349) (lf 57349)) (node (lf 3020251149) (lf 1135017065582231616) (lf 3020251149) (lf 3020251149)) (node (lf 134154513055892) (lf 945864779774967878) (lf 134154513055892) (lf 134154513055892)) (node (lf 1958079) (lf 9002812839971183280166) (lf 1958079) (lf 1958079))) (node (node (lf 7453250302387237781643) (lf 927825091357048856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651925142) (lf 12818645087) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 882782497342062600) (lf 1990885) (lf 1990885)) (node (lf 3260743) (lf 111056849141834) (lf 3260743) (lf 3260743))) (node (node (lf 10268893319) (lf 8855401011470265925660) (lf 10268893319) (lf 10268893319)) (node (lf 1728707) (lf 860278798225293332) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 6272631652368769122316) (lf 68727060930605) (lf 68727060930605)) (lf 819738699561877528)) (node (node (lf 1564815) (lf 102258876825652) (lf 1564815) (lf 1564815)) (node (lf 6241738821) (lf 1098983323579875366) (lf 6241738821) (lf 6241738821)) (node (lf 16577880279) (lf 8707664924895688933396) (lf 16577880279) (lf 16577880279)) (lf 131954482479168))) (node (node (node (lf 1335435) (lf 8265069165716397735952) (lf 1335435) (lf 1335435)) (node (lf 16107552912) (lf 1117024657037197376) (lf 16107552912) (lf 16107552912)) (node (lf 53332287348761) (lf 122609103241290) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 93465468436522) (lf 3195139) (lf 3195139))) (node (node (lf 9731956871) (lf 8855401009271242670104) (lf 9731956871) (lf 9731956871)) (node (lf 16711622839) (lf 108858027065352) (lf 16711622839) (lf 16711622839)) (node (lf 7047258181) (lf 765702099425329160) (lf 7047258181) (lf 7047258181)) (lf 3342681)) (node (node (lf 101715094462613) (lf 131948911951916) (lf 101715094462613) (lf 101715094462613)) (node (lf 118211393151111) (lf 1062972117538930708) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 765688909446594572) (lf 16040943823) (lf 16040943823)) (lf 89620667170844)) (node (node (lf 1008894837687255184) (lf 1008919572671742004) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1695823) (lf 860288695843356722) (lf 1695823) (lf 1695823)) (node (lf 141303956283577) (lf 81370840498196) (lf 141303956283577) (lf 141303956283577)) (lf 1008923975214694486))) (node (node (node (lf 11074117765) (lf 8855139800492854706200) (lf 11074117765) (lf 11074117765)) (node (lf 8929061901273685835922) (lf 9298239987019668127816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126021967331803290) (lf 1062972121699680338) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3490079) (lf 9003074055346641010738) (lf 3490079) (lf 3490079))) (node (node (lf 5570224147) (lf 963856087935975452) (lf 5570224147) (lf 5570224147)) (node (lf 4362559517) (lf 860268902083624972) (lf 4362559517) (lf 4362559517)) (node (lf 7986815079) (lf 891813885987192840) (lf 7986815079) (lf 7986815079)) (lf 3285391)) (node (node (lf 14698111115) (lf 136347495432236) (lf 14698111115) (lf 14698111115)) (node (lf 57729259986953) (lf 945860936114782244) (lf 57729259986953) (lf 57729259986953)) (node (lf 7718199347) (lf 909804096448970764) (lf 7718199347) (lf 7718199347)) (lf 123158389325868)) (node (node (lf 1368103) (lf 900819985864589366) (lf 1368103) (lf 1368103)) (node (lf 6510206993) (lf 1004418177973239864) (lf 6510206993) (lf 6510206993)) (node (lf 16846250171) (lf 8707628904894762926116) (lf 16846250171) (lf 16846250171)) (lf 6715299469142098378768))) (node (node (node (lf 9740205143286557491204) (lf 963853888912785432) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64325255864341) (lf 9150566962934502342742) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827031) (lf 129757338239068) (lf 1827031) (lf 1827031)) (node (lf 3326259) (lf 9003074058645175894072) (lf 3326259) (lf 3326259))) (node (node (lf 10182836931263069331474) (lf 8855274910680699322396) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8389042205) (lf 909804096918732812) (lf 8389042205) (lf 8389042205)) (node (lf 7315742795) (lf 129749620555784) (lf 7315742795) (lf 7315742795)) (lf 3219847)) (node (node (lf 87971467526284) (lf 1080987063388209196) (lf 87971467526284) (lf 87971467526284)) (node (lf 1663051) (lf 860285396503117862) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250566708) (lf 738671708655091732) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 138546787147828)) (node (node (lf 32438747504683) (lf 1135009369000771642) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470404365078690807826) (lf 1004413780731969604) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 974943) (lf 8707745998485074772004) (lf 974943) (lf 974943)) (lf 900799095143497744)))) (node (node (node (node (lf 155655) (lf 1008885487811166224) (lf 155655) (lf 155655)) (node (lf 7315234853) (lf 1080977167783411776) (lf 7315234853) (lf 7315234853)) (node (lf 103367511432038939215151126) (lf 122608834773062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658034785) (lf 9002893904764476096550) (lf 8658034785) (lf 8658034785))) (node (node (lf 3020136461) (lf 1116976278525181976) (lf 3020136461) (lf 3020136461)) (node (lf 35737953558581) (lf 122604941836296) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990887) (lf 76972793364488) (lf 1990887) (lf 1990887)) (node (lf 3277139) (lf 1062960569982353482) (lf 3277139) (lf 3277139))) (node (node (lf 14429642899) (lf 8855446047466539712540) (lf 14429642899) (lf 14429642899)) (node (lf 13490495621) (lf 882810540257738772) (lf 13490495621) (lf 13490495621)) (node (lf 139104396091621) (lf 738667310877016076) (lf 139104396091621) (lf 139104396091621)) (lf 900827138058944536)) (node (node (lf 6509830173) (lf 1080966172666970164) (lf 6509830173) (lf 6509830173)) (node (lf 6241738765) (lf 1004403883382341674) (lf 6241738765) (lf 6241738765)) (node (lf 16577650871) (lf 7453313349478921994260) (lf 16577650871) (lf 16577650871)) (lf 963880284506996808))) (node (node (node (lf 1089541) (lf 8855401004873196158992) (lf 1089541) (lf 1089541)) (node (lf 32439284424723) (lf 9150512912042392404040) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526963769417) (lf 1062960569982378058) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 7231952437086679138354) (lf 3178761) (lf 3178761))) (node (node (lf 11745222791) (lf 9150566928849641881624) (lf 11745222791) (lf 11745222791)) (node (lf 3959840811) (lf 122609103093768) (lf 3959840811) (lf 3959840811)) (node (lf 7315693605) (lf 90166127788040) (lf 7315693605) (lf 7315693605)) (lf 3440993)) (node (node (lf 828750302635278484) (lf 900819985864507436) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8486430125394151096454) (lf 1004393987374891044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040714415) (lf 7231952416195958210572) (lf 16040714415) (lf 16040714415)) (lf 1008895937198424092)) (node (node (lf 417827) (lf 1008923970718318644) (lf 417827) (lf 417827)) (node (lf 131405532717199) (lf 1004413779524010034) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905708437688) (lf 1098959680724238356) (lf 136905708437688) (lf 136905708437688)) (lf 1117010368419266646))) (node (node (node (lf 13221798021) (lf 900803493190008856) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864371) (lf 9150548944137946316878) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241869853) (lf 6376095832) (lf 6241869853) (lf 6241869853)) (node (lf 3260709) (lf 8707746009480191049784) (lf 3260709) (lf 3260709))) (node (node (lf 10403094675) (lf 1134992876326191132) (lf 10403094675) (lf 10403094675)) (node (lf 8389091381) (lf 738667311078342668) (lf 8389091381) (lf 8389091381)) (node (lf 16040911015) (lf 1062950674377408520) (lf 16040911015) (lf 16040911015)) (lf 3195253)) (node (node (lf 1946329101) (lf 1008916274136809516) (lf 1946329101) (lf 1946329101)) (node (lf 57730333745221) (lf 122606553071652) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443662515) (lf 76972793987084) (lf 16443662515) (lf 16443662515)) (lf 900815593925050414)) (node (node (lf 10847144907794593103878) (lf 1116992771199598646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 598033) (lf 122607895281720) (lf 598033) (lf 598033)) (node (lf 8389566573) (lf 801730899531415588) (lf 8389566573) (lf 8389566573)) (lf 8264825971336519286800))) (node (node (node (lf 2885787659) (lf 6863008534118911098904) (lf 2885787659) (lf 2885787659)) (node (lf 64324987297813) (lf 9298167937122211463254) (lf 64324987297813) (lf 64324987297813)) (node (lf 106390194929471084095537184) (lf 129755190755432) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3350935) (lf 909834883042984004) (lf 3350935) (lf 3350935))) (node (node (lf 86321931657363) (lf 1080949679992602652) (lf 86321931657363) (lf 86321931657363)) (node (lf 516143) (lf 76972190007308) (lf 516143) (lf 516143)) (node (lf 16846266603) (lf 129749620686856) (lf 16846266603) (lf 16846266603)) (lf 3441023)) (node (node (lf 1319067) (lf 1135039055815114796) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 882810541465698342) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980582645) (lf 6567788569145960087572) (lf 16980582645) (lf 16980582645)) (lf 102265520652346)) (node (node (lf 90068884478223274941366282) (lf 8265069188806141919290) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 122608700555332) (lf 14430134419) (lf 14430134419)) (node (lf 2105591) (lf 909817291662245924) (lf 2105591) (lf 2105591)) (lf 1116971880478507024)))) (node (node (node (node (lf 1204357) (lf 7600959357463881646096) (lf 1204357) (lf 1204357)) (node (lf 11745452199) (lf 1080981565829988416) (lf 11745452199) (lf 11745452199)) (node (lf 135804116066455) (lf 1062958376529264710) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050873) (lf 828755795830571050) (lf 17249050873) (lf 17249050873))) (node (node (lf 702640716170477700) (lf 8265042148516679974936) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524816023607) (lf 105014500835336) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925315) (lf 801722100888010760) (lf 1925315) (lf 1925315)) (node (lf 3424599) (lf 1099008059235991640) (lf 3424599) (lf 3424599))) (node (node (lf 7896026202252887867526) (lf 819750793317302316) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 98531217785703672605851654) (lf 1004413777510744084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 138554573168874) (lf 6789149493632830849036) (lf 138554573168874) (lf 138554573168874)) (lf 981891931351760920)) (node (node (lf 4362346513) (lf 123151745286196) (lf 4362346513) (lf 4362346513)) (node (lf 565261) (lf 1004413778987139114) (lf 565261) (lf 565261)) (node (lf 66528306077785) (lf 9002839851673342902292) (lf 66528306077785) (lf 66528306077785)) (lf 1117002666804314147))) (node (node (node (lf 4630585349) (lf 8855419019271705673744) (lf 4630585349) (lf 4630585349)) (node (lf 92487031319406406334308386) (lf 8265123239698251857992) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12691900407449987498056) (lf 115461539430482) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326217) (lf 882803390479368242) (lf 3326217) (lf 3326217))) (node (node (lf 1187857) (lf 9150666008041444212760) (lf 1187857) (lf 1187857)) (node (lf 138001260044443) (lf 6376095752) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443613413) (lf 882798990016725000) (lf 16443613413) (lf 16443613413)) (lf 3195235)) (node (node (lf 6107389979) (lf 900822184887795756) (lf 6107389979) (lf 6107389979)) (node (lf 4899528773) (lf 882810541331480612) (lf 4899528773) (lf 4899528773)) (node (lf 13577380161132323242088) (lf 828739304229896204) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 10939170860)) (node (node (lf 1466531) (lf 1135026961187029044) (lf 1466531) (lf 1466531)) (node (lf 1071978770998018190) (lf 105015306682418) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255135803) (lf 6272640672762163413028) (lf 8255135803) (lf 8255135803)) (lf 1117012567442522202))) (node (node (node (lf 4764803079) (lf 1116976278525018136) (lf 4764803079) (lf 4764803079)) (node (lf 29140480991253) (lf 9150566958536455831630) (lf 29140480991253) (lf 29140480991253)) (node (lf 12839492374438441861148) (lf 129755190755416) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3211559) (lf 909828285973217336) (lf 3211559) (lf 3211559))) (node (node (lf 14161207443) (lf 981870486713958428) (lf 14161207443) (lf 14161207443)) (node (lf 4362510381) (lf 860285394758287372) (lf 4362510381) (lf 4362510381)) (node (lf 1108016365720617126) (lf 107759119400968) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3252619)) (node (node (lf 85837127537679366701088780) (lf 1008919572671741996) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5973286921) (lf 105014367158308) (lf 5973286921) (lf 5973286921)) (node (lf 16846315699) (lf 1062926485121892364) (lf 16846315699) (lf 16846315699)) (lf 1080959579020197934)) (node (node (lf 12282290311) (lf 8855401025763917086774) (lf 12282290311) (lf 12282290311)) (node (lf 7584096329) (lf 1062950674377728056) (lf 7584096329) (lf 7584096329)) (node (lf 141304224719085) (lf 828752497295687716) (lf 141304224719085) (lf 141304224719085)) (lf 702640709660016656))) (node (node (node (lf 10403029131) (lf 7896026202248525037592) (lf 10403029131) (lf 10403029131)) (node (lf 101717107957927) (lf 9150593986731289870426) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 134148204068959) (lf 843877) (lf 843877)) (node (lf 3522881) (lf 1062957271447437380) (lf 3522881) (lf 3522881))) (node (node (lf 10537345173) (lf 8855337961075482624028) (lf 10537345173) (lf 10537345173)) (node (lf 11806492703664705568800) (lf 105012756545548) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 6124985642184786214924) (lf 16040943787) (lf 16040943787)) (lf 89619861864464)) (node (node (lf 1826977) (lf 837765192497971246) (lf 1826977) (lf 1826977)) (node (lf 981897982089117834) (lf 1004418176765280294) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 8707610881700160389140) (lf 2023543) (lf 2023543)) (lf 1116994973108994106)) (node (node (lf 837765199679471754) (lf 9150666026733141884986) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 107759119622212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056439) (lf 1098968476817227812) (lf 2056439) (lf 2056439)) (lf 900799095143563280)))) (node (node (node (node (lf 1204359) (lf 8855337954478412857360) (lf 1204359) (lf 1204359)) (node (lf 1433745) (lf 1135026961187029056) (lf 1433745) (lf 1433745)) (node (lf 1108007568553853078) (lf 1004418179181199434) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249018081) (lf 9002839863767970807850) (lf 17249018081) (lf 17249018081))) (node (node (lf 85771571798148) (lf 8265069170114444247064) (lf 85771571798148) (lf 85771571798148)) (node (lf 66524279119897) (lf 105015708942344) (lf 66524279119897) (lf 66524279119897)) (node (lf 8929278100447367282850) (lf 81370034634760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211609)) (node (node (lf 48932092846101) (lf 109955995041836) (lf 48932092846101) (lf 48932092846101)) (node (lf 113812943986823) (lf 122605479362580) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449731119) (lf 7231889365801174908940) (lf 7449731119) (lf 7449731119)) (lf 1116999920173121560)) (node (node (lf 15100813469) (lf 1008916274136809524) (lf 15100813469) (lf 15100813469)) (node (lf 7315628101) (lf 1062954526829281322) (lf 7315628101) (lf 7315628101)) (node (lf 113643749955258445950943288) (lf 891794097059708948) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1008919577168183374))) (node (node (node (lf 2483200005) (lf 9150666003643397701648) (lf 2483200005) (lf 2483200005)) (node (lf 837769598262853778) (lf 8855446071655795523656) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407855819) (lf 122609640112210) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326229) (lf 1098976173398622258) (lf 3326229) (lf 3326229))) (node (node (lf 87970662170764) (lf 837755296490553372) (lf 87970662170764) (lf 87970662170764)) (node (lf 1126004372998013082) (lf 129755190755336) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443547813) (lf 882803388063301640) (lf 16443547813) (lf 16443547813)) (lf 3211625)) (node (node (lf 14698127515) (lf 113254932676652) (lf 14698127515) (lf 14698127515)) (node (lf 7047028807) (lf 1004411579561197604) (lf 7047028807) (lf 7047028807)) (node (lf 1990771) (lf 882782498684698636) (lf 1990771) (lf 1990771)) (lf 10939269164)) (node (node (lf 10773348923200854310916) (lf 1117024657037197364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 925775) (lf 1098983324385181746) (lf 925775) (lf 925775)) (node (lf 16980598971) (lf 7231889378995314442276) (lf 16980598971) (lf 16980598971)) (lf 1135030264486920288))) (node (node (node (lf 13355901063) (lf 837753097467363352) (lf 13355901063) (lf 13355901063)) (node (lf 3825639445) (lf 9298167932724164952142) (lf 3825639445) (lf 3825639445)) (node (lf 778327) (lf 12818645084) (lf 778327) (lf 778327)) (node (lf 3244331) (lf 101162049798200) (lf 3244331) (lf 3244331))) (node (node (lf 7748434236364146507923) (lf 1134992876326256668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140525) (lf 882782499154460684) (lf 8389140525) (lf 8389140525)) (node (lf 13282196222757368004680) (lf 108858631045128) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473785)) (node (node (lf 720662262378037388) (lf 1080981565829988396) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13490503876) (lf 1098983323445657636) (lf 13490503876) (lf 13490503876)) (node (lf 68727597867061) (lf 6125057704176870785044) (lf 68727597867061) (lf 68727597867061)) (lf 117660831105076)) (node (node (lf 12416508069) (lf 9298276005921082507318) (lf 12416508069) (lf 12416508069)) (node (lf 12396716473472877395984) (lf 891820484734795844) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 140754468946156) (lf 7305793448880598712356) (lf 140754468946156) (lf 140754468946156)) (lf 7895909104260166680592))) (node (node (node (lf 13624270987) (lf 7379535382582227583000) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418983) (lf 9298240000213807661152) (lf 135801968418983) (lf 135801968418983)) (node (lf 843811) (lf 666609712007053320) (lf 843811) (lf 843811)) (node (lf 3260741) (lf 1098986069003403332) (lf 3260741) (lf 3260741))) (node (node (lf 1237015) (lf 8265069172313467502620) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 1098983321835044876) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 666609716838957068) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1080953530431176720)) (node (node (lf 1826971) (lf 900819985864507444) (lf 1826971) (lf 1826971)) (node (lf 614469) (lf 105014501376038) (lf 614469) (lf 614469)) (node (lf 16712130803) (lf 9002776801278559600660) (lf 16712130803) (lf 16712130803)) (lf 119859854393408)) (node (node (lf 8633913991695749628042) (lf 981894675969933376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443285653) (lf 1098986069003329604) (lf 16443285653) (lf 16443285653)) (node (lf 2023663) (lf 1062939679261524004) (lf 2023663) (lf 2023663)) (lf 1080943082922737680))))) (node (node (node (node (node (lf 90117) (lf 9150422809263519252496) (lf 90117) (lf 90117)) (node (lf 7315234859) (lf 963883575726948416) (lf 7315234859) (lf 7315234859)) (node (lf 134154513055892) (lf 1004418178912763974) (lf 134154513055892) (lf 134154513055892)) (node (lf 9445859000902036996286) (lf 828753596807315494) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1155085) (lf 963853888912883736) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651826838) (lf 129755190755423) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 891789696731021320) (lf 1876163) (lf 1876163)) (node (lf 3244369) (lf 111057654448202) (lf 3244369) (lf 3244369))) (node (node (lf 12282175639) (lf 8265123215508996046876) (lf 12282175639) (lf 12282175639)) (node (lf 1613893) (lf 1004393986301149204) (lf 1613893) (lf 1613893)) (node (lf 7584194605) (lf 7231862344203410636812) (lf 7584194605) (lf 7584194605)) (lf 878301993096364056)) (node (node (lf 1826959) (lf 900822184887795764) (lf 1826959) (lf 1826959)) (node (lf 7315480645) (lf 1099000915765919782) (lf 7315480645) (lf 7315480645)) (node (lf 16577880247) (lf 9002812830075578630164) (lf 16577880247) (lf 16577880247)) (lf 136350381572160))) (node (node (node (lf 1597579) (lf 8855364976076177129488) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 8043708267617806041160) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 111063493050442) (lf 66526426882121) (lf 66526426882121)) (node (lf 3219847) (lf 1062942977796309034) (lf 3219847) (lf 3219847))) (node (node (lf 13892722831) (lf 9150548914451132366872) (lf 13892722831) (lf 13892722831)) (node (lf 16711622809) (lf 122608834625544) (lf 16711622809) (lf 16711622809)) (node (lf 7047258149) (lf 882795691481792520) (lf 7047258149) (lf 7047258149)) (lf 3244381)) (node (node (lf 101715631349909) (lf 138546787024940) (lf 101715631349909) (lf 101715631349909)) (node (lf 127007486173319) (lf 1098983322371915796) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943791) (lf 8707628891700623392780) (lf 16040943791) (lf 16040943791)) (lf 107212853215260)) (node (node (lf 303139) (lf 1080977167783411764) (lf 303139) (lf 303139)) (node (lf 5302214727) (lf 882810542271004722) (lf 5302214727) (lf 5302214727)) (node (lf 140754200477940) (lf 1062930883168370708) (lf 140754200477940) (lf 140754200477940)) (lf 1008923977362178134))) (node (node (node (lf 13221601413) (lf 83566373732376) (lf 13221601413) (lf 13221601413)) (node (lf 3825639475) (lf 9298276015816687157320) (lf 3825639475) (lf 3825639475)) (node (lf 9224371956382669815962) (lf 1098993765584724050) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522847) (lf 7453367412465659838520) (lf 3522847) (lf 3522847))) (node (node (lf 5570256915) (lf 1008892084880769052) (lf 5570256915) (lf 5570256915)) (node (lf 8389140539) (lf 666609717040283660) (lf 8389140539) (lf 8389140539)) (node (lf 7047274567) (lf 909828284765110280) (lf 7047274567) (lf 7047274567)) (lf 3457393)) (node (node (lf 14698373275) (lf 138546787123244) (lf 14698373275) (lf 14698373275)) (node (lf 5973286981) (lf 1004418176631062564) (lf 5973286981) (lf 5973286981)) (node (lf 16577896691) (lf 909804096717406220) (lf 16577896691) (lf 16577896691)) (lf 131952334995500)) (node (node (lf 30239724199943) (lf 927841584031465526) (lf 30239724199943) (lf 30239724199943)) (node (lf 7583948817) (lf 105015709204536) (lf 7583948817) (lf 7583948817)) (node (lf 16846119099) (lf 9002776810074652622884) (lf 16846119099) (lf 16846119099)) (lf 684626312492679184))) (node (node (node (lf 9740205143287027277830) (lf 1008889885857579032) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3557072917) (lf 9298140915524447191126) (lf 3557072917) (lf 3557072917)) (node (lf 1827023) (lf 134153237332060) (lf 1827023) (lf 1827023)) (node (lf 3424567) (lf 891820484265033796) (lf 3424567) (lf 3424567))) (node (node (lf 10182836929063844724740) (lf 9297996768450533867548) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8388976669) (lf 1004413776973873164) (lf 8388976669) (lf 8388976669)) (node (lf 7315742763) (lf 134148203937800) (lf 7315742763) (lf 7315742763)) (lf 3416479)) (node (node (lf 778273) (lf 1117015860944044076) (lf 778273) (lf 778273)) (node (lf 6107553867) (lf 1004400584578973734) (lf 6107553867) (lf 6107553867)) (node (lf 139104933028083) (lf 738671709728833556) (lf 139104933028083) (lf 139104933028083)) (lf 138551552344116)) (node (node (lf 25841543503883) (lf 8265042167208377647162) (lf 25841543503883) (lf 25841543503883)) (node (lf 12470512453668770955282) (lf 1004418178778546244) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 909407) (lf 9002893903664964468772) (lf 909407) (lf 909407)) (lf 927820693310373904)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080943082922835984) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 1117005965339246656) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038939215052822) (lf 108858027245638) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658034753) (lf 1098969576328855590) (lf 8658034753) (lf 8658034753))) (node (node (lf 86321394720907) (lf 7600959361861928157208) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339772813337) (lf 105013292728328) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892547) (lf 1062926485121237000) (lf 1892547) (lf 1892547)) (node (lf 3293523) (lf 1062960569982451786) (lf 3293523) (lf 3293523))) (node (node (lf 12282159239) (lf 9298167905236374257692) (lf 12282159239) (lf 12282159239)) (node (lf 1026930679425286276) (lf 882786897200971796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1135039063399416036) (lf 738667311682322444) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 927848735823216664)) (node (node (lf 2214797329) (lf 1135009369000722484) (lf 2214797329) (lf 2214797329)) (node (lf 7315480589) (lf 882810541734133802) (lf 7315480589) (lf 7315480589)) (node (lf 9150697582724241866934) (lf 828743701471100948) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1008916278633300040))) (node (node (node (lf 872488965) (lf 9150548910053085855760) (lf 872488965) (lf 872488965)) (node (lf 63225878470707) (lf 8265105225299742343240) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332287234073) (lf 1062972121162809418) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 828760193877082162) (lf 3211529) (lf 3211529))) (node (node (lf 13892706439) (lf 8855446045267516456984) (lf 13892706439) (lf 13892706439)) (node (lf 8254873643) (lf 6376062984) (lf 8254873643) (lf 8254873643)) (node (lf 7852564549) (lf 90166933094408) (lf 7852564549) (lf 7852564549)) (lf 3490145)) (node (node (lf 101165338640532) (lf 1080963973643681836) (lf 101165338640532) (lf 101165338640532)) (node (lf 8486466154191170060422) (lf 860280998322323492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 7453313345080875483148) (lf 1974385) (lf 1974385)) (lf 1008913529384468508)) (node (node (lf 1351843) (lf 1080981565829988404) (lf 1351843) (lf 1351843)) (node (lf 1071978770998051014) (lf 105015306551346) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140754200477880) (lf 1062930883168501780) (lf 140754200477880) (lf 140754200477880)) (lf 1135024766928781398))) (node (node (node (lf 882795696851353733) (lf 963853888912719896) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3557187621) (lf 9298122896727891165262) (lf 3557187621) (lf 3557187621)) (node (lf 8389402717) (lf 14966030424) (lf 8389402717) (lf 8389402717)) (node (lf 3309861) (lf 9002893914660080746552) (lf 3309861) (lf 3309861))) (node (node (lf 12013707411) (lf 837755296490618908) (lf 12013707411) (lf 12013707411)) (node (lf 3959791645) (lf 1004392886252634124) (lf 3959791645) (lf 3959791645)) (node (lf 16577781959) (lf 891820483057057800) (lf 16577781959) (lf 16577781959)) (lf 3277173)) (node (node (lf 51129237020685) (lf 1080973869248479276) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166948361) (lf 105014367060004) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577880275) (lf 1062926485121859596) (lf 16577880275) (lf 16577880275)) (lf 927837191689322542)) (node (node (lf 10847144912192639614982) (lf 8265042165009354391606) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 925793) (lf 105015709335608) (lf 925793) (lf 925793)) (node (lf 8389566557) (lf 801730899799851044) (lf 8389566557) (lf 8389566557)) (lf 8855121781696298680336))) (node (node (node (lf 5033271307) (lf 819738699360550936) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 9150666042126304673878) (lf 1499191) (lf 1499191)) (node (lf 17181712606) (lf 129749620686943) (lf 17181712606) (lf 17181712606)) (node (lf 3375425) (lf 8707773037675025088580) (lf 3375425) (lf 3375425))) (node (node (lf 10268876947) (lf 1134992876326354972) (lf 10268876947) (lf 10268876947)) (node (lf 1564859) (lf 122604942458892) (lf 1564859) (lf 1564859)) (node (lf 15906726091) (lf 134148204068872) (lf 15906726091) (lf 15906726091)) (lf 3539327)) (node (node (lf 1319063) (lf 1135002771930906670) (lf 1319063) (lf 1319063)) (node (lf 129206509461643) (lf 1004410480183771174) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712114405) (lf 7231871355800711905300) (lf 16712114405) (lf 16712114405)) (lf 1008908582051905594)) (node (node (lf 90068884532266470469812234) (lf 9298122885732774887482) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16309248211) (lf 107758515617860) (lf 16309248211) (lf 16309248211)) (node (lf 2105583) (lf 90166128214052) (lf 2105583) (lf 2105583)) (lf 1134986279256424464)))) (node (node (node (node (lf 1335429) (lf 7896107262643771342864) (lf 1335429) (lf 1335429)) (node (lf 11745452175) (lf 1117010363385823296) (lf 11745452175) (lf 11745452175)) (node (lf 1108007568553951430) (lf 1062972120894373958) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249050865) (lf 828755796099006506) (lf 17249050865) (lf 17249050865))) (node (node (lf 79174300680324) (lf 8855337958876459368472) (lf 79174300680324) (lf 79174300680324)) (node (lf 66524279136281) (lf 122606686879752) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925283) (lf 828743699054886920) (lf 1925283) (lf 1925283)) (node (lf 3490135) (lf 129749620686940) (lf 3490135) (lf 3490135))) (node (node (lf 1253401) (lf 100059182432300) (lf 1253401) (lf 1253401)) (node (lf 98531217821732469624815622) (lf 105013293285396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 138554371817700) (lf 7231871351402665394188) (lf 138554371817700) (lf 138554371817700)) (lf 1008895936929988632)) (node (node (lf 6510092321) (lf 131948912050228) (lf 6510092321) (lf 6510092321)) (node (lf 893021) (lf 105014769680426) (lf 893021) (lf 893021)) (node (lf 66528306077753) (lf 7305793440084505690132) (lf 66528306077753) (lf 66528306077753)) (lf 1117002671837872200))) (node (node (node (lf 1409392645) (lf 8855446040869469945872) (lf 1409392645) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 8855419050058031251528) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12691792317210438467608) (lf 115455096979538) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195157) (lf 9002893911361545863218) (lf 3195157) (lf 3195157))) (node (node (lf 1140957193) (lf 9298239960631389061144) (lf 1140957193) (lf 1140957193)) (node (lf 855786745484361882) (lf 14966030344) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906676933) (lf 93464662720520) (lf 15906676933) (lf 15906676933)) (lf 3309923)) (node (node (lf 10537361555) (lf 1008908577555300396) (lf 10537361555) (lf 10537361555)) (node (lf 57729259987013) (lf 882795693293994020) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194349) (lf 8707691942095406694412) (lf 16175194349) (lf 16175194349)) (lf 4496719916)) (node (node (lf 1351717) (lf 1080987063388209204) (lf 1351717) (lf 1351717)) (node (lf 8781650092016033906830) (lf 1062954527366152242) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599027) (lf 747687704002871332) (lf 16980599027) (lf 16980599027)) (lf 1080987066810892384))) (node (node (node (lf 11208351879) (lf 1134990677302935576) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412517) (lf 9298140911126400680014) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826911) (lf 129749620613208) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 8707773031077955321912) (lf 3260711) (lf 3260711))) (node (node (lf 12013756563) (lf 1008892084880834588) (lf 12013756563) (lf 12013756563)) (node (lf 4362510365) (lf 801717705861644300) (lf 4362510365) (lf 4362510365)) (node (lf 66528037642313) (lf 1062957271447273480) (lf 66528037642313) (lf 66528037642313)) (lf 3375481)) (node (node (lf 86322065875085) (lf 1080977167783411756) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047028745) (lf 1062954526426628132) (lf 7047028745) (lf 7047028745)) (node (lf 16309182643) (lf 1062926485121990668) (lf 16309182643) (lf 16309182643)) (lf 1116999921649516590)) (node (node (lf 15503646887) (lf 8855446061760190873654) (lf 15503646887) (lf 15503646887)) (node (lf 6510157841) (lf 1062972119954849848) (lf 6510157841) (lf 6510157841)) (node (lf 1153060609606975724) (lf 828752498369429540) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 702640710196887568))) (node (node (node (lf 11476770955) (lf 8264961083723387158552) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957911) (lf 9298167939321234718810) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 1099008064269221996) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 1098986069003272260) (lf 3547567) (lf 3547567))) (node (node (lf 10268876933) (lf 9298059818845317169180) (lf 10268876933) (lf 10268876933)) (node (lf 565315) (lf 122604942589964) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 6567707499954620760076) (lf 16846250187) (lf 16846250187)) (lf 107212047908880)) (node (node (lf 1269911) (lf 8265042160611307880494) (lf 1269911) (lf 1269911)) (node (lf 1053955576127045770) (lf 105014501244966) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147479) (lf 9002758786880050085908) (lf 8121147479) (lf 8121147479)) (lf 1116999922454822970)) (node (node (lf 1053944579064422562) (lf 9298276008120105762874) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443400389) (lf 1062957277017636932) (lf 16443400389) (lf 16443400389)) (node (lf 2056431) (lf 90166933553188) (lf 2056431) (lf 2056431)) (lf 927820693310439440)))) (node (node (node (node (lf 1335431) (lf 9150485859658302554128) (lf 1335431) (lf 1335431)) (node (lf 1974447) (lf 1080987063388209216) (lf 1974447) (lf 1974447)) (node (lf 9076798001593970114710) (lf 111057050468426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248952545) (lf 882798992432857130) (lf 17248952545) (lf 17248952545))) (node (node (lf 3154255887) (lf 8855364980474223640600) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023577) (lf 107764957872136) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876069) (lf 81370839941128) (lf 1876069) (lf 1876069)) (lf 3227993)) (node (node (lf 48932092846089) (lf 113254932578348) (lf 48932092846089) (lf 48932092846089)) (node (lf 127008023060679) (lf 105013293416468) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194347) (lf 7453250294686092181516) (lf 16175194347) (lf 16175194347)) (lf 89620667007004)) (node (node (lf 10805780625) (lf 1080973869248479284) (lf 10805780625) (lf 10805780625)) (node (lf 6241689613) (lf 1062972119015325738) (lf 6241689613) (lf 6241689613)) (node (lf 113643749955258445950812216) (lf 9002902902068126203924) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1008919579315667022))) (node (node (node (lf 4630683653) (lf 9298239956233342550032) (lf 4630683653) (lf 4630683653)) (node (lf 1089973376620322978) (lf 9150593976835685220424) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1126021967331868874) (lf 115461539561554) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3424537) (lf 1062947375842820146) (lf 3424537) (lf 3424537))) (node (node (lf 1204243) (lf 85766202294300) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 129749620613128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369543845) (lf 97863514603528) (lf 15369543845) (lf 15369543845)) (lf 3260777)) (node (node (lf 12550627475) (lf 117653516058668) (lf 12550627475) (lf 12550627475)) (node (lf 4899528713) (lf 909832139095752740) (lf 4899528713) (lf 4899528713)) (node (lf 7852679251) (lf 882782498953134092) (lf 7852679251) (lf 7852679251)) (lf 109962102112300)) (node (node (lf 10773348927598900822020) (lf 1135043453861691444) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 647185) (lf 882810542673657912) (lf 647185) (lf 647185)) (node (lf 16846315739) (lf 765702102512386084) (lf 16846315739) (lf 16846315739)) (lf 5756068777307456864272))) (node (node (node (lf 13356032135) (lf 83567179104280) (lf 13356032135) (lf 13356032135)) (node (lf 7852204085) (lf 9150666037728258162766) (lf 7852204085) (lf 7852204085)) (node (lf 778319) (lf 6980100188) (lf 778319) (lf 778319)) (node (lf 3162419) (lf 1062950674377670712) (lf 3162419) (lf 3162419))) (node (node (lf 1220629) (lf 837755296893321244) (lf 1220629) (lf 1220629)) (node (lf 8389140509) (lf 1004410478438940684) (lf 8389140509) (lf 8389140509)) (node (lf 13282196226605860044872) (lf 1062958370958917640) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3506553)) (node (node (lf 87971467575444) (lf 1117010363385823276) (lf 87971467575444) (lf 87971467575444)) (node (lf 13490503876) (lf 1099000915631702052) (lf 13490503876) (lf 13490503876)) (node (lf 13724936103172250681444) (lf 6272631656766815633428) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 123158389325876)) (node (node (lf 1515687) (lf 900822184887844922) (lf 1515687) (lf 1515687)) (node (lf 1728595) (lf 1004411581708681284) (lf 1728595) (lf 1728595)) (node (lf 139105000128748) (lf 7453367401470543560740) (lf 139105000128748) (lf 139105000128748)) (lf 9297861653864642740240))) (node (node (node (lf 11476885643) (lf 8264979098121896673304) (lf 11476885643) (lf 11476885643)) (node (lf 135801968320663) (lf 9298276029010826690656) (lf 135801968320663) (lf 135801968320663)) (node (lf 106994141370981130044981282) (lf 738667307118723080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293509) (lf 108858631192646) (lf 3293509) (lf 3293509))) (node (node (lf 5838675991) (lf 8855364982673246896156) (lf 5838675991) (lf 5838675991)) (node (lf 1614019) (lf 1098955282677751820) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 666609717644263436) (lf 1941613) (lf 1941613)) (lf 783715955561054232)) (node (node (lf 1237135) (lf 1008906378532012084) (lf 1237135) (lf 1237135)) (node (lf 761931) (lf 1062954526560845862) (lf 761931) (lf 761931)) (node (lf 16712130791) (lf 7231925398996240449556) (lf 16712130791) (lf 16712130791)) (lf 123156241842240)) (node (node (lf 3020251173) (lf 1008916274136809536) (lf 3020251173) (lf 3020251173)) (node (lf 16376283332) (lf 909835989198389318) (lf 16376283332) (lf 16376283332)) (node (lf 2023647) (lf 1098968476817358884) (lf 2023647) (lf 2023647)) (lf 1116971880478572560))))) (node (node (node (node (node (lf 155653) (lf 900799095143661584) (lf 155653) (lf 155653)) (node (lf 59926403964941) (lf 981897974504865856) (lf 59926403964941) (lf 59926403964941)) (node (lf 16376168596) (lf 108864469663814) (lf 16376168596) (lf 16376168596)) (node (lf 2105473) (lf 882796792335859750) (lf 2105473) (lf 2105473))) (node (node (lf 1946296333) (lf 1008889885857677336) (lf 1946296333) (lf 1946296333)) (node (lf 9076653868811560468630) (lf 105012755791880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 76971719622664) (lf 1876131) (lf 1876131)) (node (lf 3293521) (lf 1062960569982320714) (lf 3293521) (lf 3293521))) (node (node (lf 14429659287) (lf 8855419025868775440412) (lf 14429659287) (lf 14429659287)) (node (lf 11953940559313576148996) (lf 860285395295158292) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389500973) (lf 7453223273088327909388) (lf 8389500973) (lf 8389500973)) (lf 837753098071392280)) (node (node (lf 8191210140627507527822) (lf 927843783054671924) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5033730061) (lf 860285396771553322) (lf 5033730061) (lf 5033730061)) (node (lf 16577781975) (lf 7231952420594004721684) (lf 16577781975) (lf 16577781975)) (lf 138549404860480))) (node (node (node (lf 1597587) (lf 9150512881256066826256) (lf 1597587) (lf 1597587)) (node (lf 32439284441139) (lf 8265069196502723313736) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106505241) (lf 122609103339594) (lf 48934106505241) (lf 48934106505241)) (node (lf 3285391) (lf 1062942977796407338) (lf 3285391) (lf 3285391))) (node (node (lf 11745222795) (lf 9298122867041077215256) (lf 11745222795) (lf 11745222795)) (node (lf 136351858475160) (lf 111063492804616) (lf 136351858475160) (lf 136351858475160)) (node (lf 7852630117) (lf 891802890870751240) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 828750302635278484) (lf 837769590141796396) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8486466157489772093634) (lf 1098959680724262932) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911055) (lf 9002776796880513089548) (lf 16040911055) (lf 16040911055)) (lf 900827138327379996)) (node (node (lf 319523) (lf 1117005965339246644) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 891817741525762098) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153058410315284664) (lf 1098959680724205588) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1080981569252753494))) (node (node (node (lf 11074183301) (lf 819738698689380376) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579237) (lf 8265105228598277226574) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321755) (lf 1099000918718709842) (lf 6510321755) (lf 6510321755)) (node (lf 3178789) (lf 882806687940509752) (lf 3178789) (lf 3178789))) (node (node (lf 5570453523) (lf 1080949679992438812) (lf 5570453523) (lf 5570453523)) (node (lf 3959857197) (lf 1004384090159480844) (lf 3959857197) (lf 3959857197)) (node (lf 7047274535) (lf 101160975794184) (lf 7047274535) (lf 7047274535)) (lf 3482023)) (node (node (lf 8043618171440365453450) (lf 927851479636181036) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7047028805) (lf 105014367027236) (lf 7047028805) (lf 7047028805)) (node (lf 16846332147) (lf 8707773006888699510796) (lf 16846332147) (lf 16846332147)) (lf 136350381572140)) (node (node (lf 56628540203047) (lf 1008906378532094006) (lf 56628540203047) (lf 56628540203047)) (node (lf 794697) (lf 101161445818424) (lf 794697) (lf 794697)) (node (lf 2072701) (lf 6789203550022498926628) (lf 2072701) (lf 2072701)) (lf 7379382255796850196496))) (node (node (node (lf 9740205143287027277828) (lf 1080947480969248792) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7852171301) (lf 8855446079352376918102) (lf 7852171301) (lf 7852171301)) (node (lf 1843297) (lf 134148203995228) (lf 1843297) (lf 1843297)) (node (lf 3506487) (lf 891820485338775620) (lf 3506487) (lf 3506487))) (node (node (lf 10182836931262867980292) (lf 900805692213428252) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 532543) (lf 945832893937762316) (lf 532543) (lf 532543)) (node (lf 7181262891) (lf 129749620588552) (lf 7181262891) (lf 7181262891)) (lf 3359103)) (node (node (lf 221207) (lf 1135030259721961516) (lf 221207) (lf 221207)) (node (lf 58829979639883) (lf 860288695038050342) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712114419) (lf 8707601874500905631764) (lf 16712114419) (lf 16712114419)) (lf 837769590745808950)) (node (node (lf 32438747488267) (lf 8855337977568157040698) (lf 32438747488267) (lf 32438747488267)) (node (lf 14698602707) (lf 107764958036036) (lf 14698602707) (lf 14698602707)) (node (lf 115457138689183988937637950) (lf 891802893152731172) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1008885487811002384)))) (node (node (node (node (lf 1106053) (lf 1116971880478670864) (lf 1106053) (lf 1106053)) (node (lf 7315234829) (lf 981902372551442496) (lf 7315234829) (lf 7315234829)) (node (lf 135804116164807) (lf 122608834805830) (lf 135804116164807) (lf 135804116164807)) (node (lf 8657969217) (lf 9003074048749571244070) (lf 8657969217) (lf 8657969217))) (node (node (lf 86321394720901) (lf 7896107267041817853976) (lf 86321394720901) (lf 86321394720901)) (node (lf 66524279136309) (lf 105014366601224) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892515) (lf 1098955282677071880) (lf 1892515) (lf 1892515)) (node (lf 3342675) (lf 129749620588632) (lf 3342675) (lf 3342675))) (node (node (lf 14429642887) (lf 9150666010240467468316) (lf 14429642887) (lf 14429642887)) (node (lf 1630279) (lf 1004411578487455764) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 8707601870102859120652) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 963859940656201752)) (node (node (lf 4362346521) (lf 109955995140148) (lf 4362346521) (lf 4362346521)) (node (lf 761925) (lf 891817740988891178) (lf 761925) (lf 761925)) (node (lf 2039929) (lf 828743702276407316) (lf 2039929) (lf 2039929)) (lf 1008916280780783688))) (node (node (node (lf 1409359877) (lf 9298122862643030704144) (lf 1409359877) (lf 1409359877)) (node (lf 63225878437907) (lf 8855401035659521736776) (lf 63225878437907) (lf 63225878437907)) (node (lf 66526963769369) (lf 1098989367538212938) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 9002839868166017318962) (lf 3260681) (lf 3260681))) (node (node (lf 13892968591) (lf 9150593950447406153752) (lf 13892968591) (lf 13892968591)) (node (lf 102816351084699) (lf 14965997576) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 1062939679260966920) (lf 7852564517) (lf 7852564517)) (lf 3514795)) (node (node (lf 101165808427158) (lf 1116992771199516716) (lf 101165808427158) (lf 101165808427158)) (node (lf 8486466157489704943750) (lf 1004396186398179364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211049) (lf 828739303156154380) (lf 7584211049) (lf 7584211049)) (lf 1134996726765027356)) (node (node (lf 1368227) (lf 1008926169741606964) (lf 1368227) (lf 1368227)) (node (lf 999912930287337614) (lf 105015306584114) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140754200461496) (lf 1098959680724336660) (lf 140754200461496) (lf 140754200461496)) (lf 1008926174237950042))) (node (node (node (lf 1105927) (lf 1008889885857513496) (lf 1105927) (lf 1105927)) (node (lf 3557187605) (lf 8265123242996786741326) (lf 3557187605) (lf 3557187605)) (node (lf 6510321693) (lf 12818645080) (lf 6510321693) (lf 6510321693)) (node (lf 3326245) (lf 891813888269008952) (lf 3326245) (lf 3326245))) (node (node (lf 14161191059) (lf 85766202359836) (lf 14161191059) (lf 14161191059)) (node (lf 8389091373) (lf 1004393985764278284) (lf 8389091373) (lf 8389091373)) (node (lf 16577781927) (lf 107758045659144) (lf 16577781927) (lf 16577781927)) (lf 3309941)) (node (node (lf 6241361941) (lf 1117002666804314156) (lf 6241361941) (lf 6241361941)) (node (lf 57729259970569) (lf 90166329573412) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577880243) (lf 1098955282677694476) (lf 16577880243) (lf 16577880243)) (lf 963865988708352046)) (node (node (lf 12282355879) (lf 9150485880549023481910) (lf 12282355879) (lf 12282355879)) (node (lf 794641) (lf 101162049855544) (lf 794641) (lf 794641)) (node (lf 8389501021) (lf 801730900605157412) (lf 8389501021) (lf 8389501021)) (lf 9150269686876188377104))) (node (node (node (lf 5033517067) (lf 7379517368183718068248) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 9298276023513268551766) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101313184) (lf 129757338239080) (lf 15101313184) (lf 15101313184)) (node (lf 3440961) (lf 107758314258500) (lf 3440961) (lf 3440961))) (node (node (lf 10537312403) (lf 7600959364060951412764) (lf 10537312403) (lf 10537312403)) (node (lf 1564855) (lf 76972190040076) (lf 1564855) (lf 1564855)) (node (lf 15906726059) (lf 1099008059235991560) (lf 15906726059) (lf 15906726059)) (lf 89619861700624)) (node (node (lf 1319055) (lf 6863008546213539004462) (lf 1319055) (lf 1319055)) (node (lf 129207314768011) (lf 1004411579695415334) (lf 129207314768011) (lf 129207314768011)) (node (lf 16980549861) (lf 747678908178284564) (lf 16980549861) (lf 16980549861)) (lf 1008913531397734458)) (node (node (lf 102816082649227) (lf 9150593969139103825978) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698569875) (lf 122608700588100) (lf 14698569875) (lf 14698569875)) (node (lf 2105567) (lf 90166933520420) (lf 2105567) (lf 2105567)) (lf 819734300642934800)))) (node (node (node (node (lf 1597573) (lf 8043681215233716191248) (lf 1597573) (lf 1597573)) (node (lf 16040452267) (lf 1008926169741606976) (lf 16040452267) (lf 16040452267)) (node (lf 999917328870719638) (lf 1098987173548294214) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249050849) (lf 828755796904312874) (lf 17249050849) (lf 17249050849))) (node (node (lf 85771571798154) (lf 9150485864056349065240) (lf 85771571798154) (lf 85771571798154)) (node (lf 35737953542169) (lf 105014769303560) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990851) (lf 882786895388639240) (lf 1990851) (lf 1990851)) (node (lf 3539287) (lf 134148204068956) (lf 3539287) (lf 3539287))) (node (node (lf 31337759285257) (lf 102258474123308) (lf 31337759285257) (lf 31337759285257)) (node (lf 118211393167559) (lf 105013293318164) (lf 118211393167559) (lf 118211393167559)) (node (lf 138554573168868) (lf 8707610877302113878028) (lf 138554573168868) (lf 138554573168868)) (lf 1008913529116033048)) (node (node (lf 10805813401) (lf 136347495432244) (lf 10805813401) (lf 10805813401)) (node (lf 761869) (lf 122606955757610) (lf 761869) (lf 761869)) (node (lf 66528305946681) (lf 882786897804951572) (lf 66528305946681) (lf 66528305946681)) (lf 963883583041880142))) (node (node (node (lf 2483134469) (lf 9150593946049359642640) (lf 2483134469) (lf 2483134469)) (node (lf 92487031319405306755432466) (lf 9150566955237920948296) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278219) (lf 122609640079442) (lf 51133398278219) (lf 51133398278219)) (node (lf 3277077) (lf 9002902918560800620594) (lf 3277077) (lf 3277077))) (node (node (lf 9731956877) (lf 9298275989428408090648) (lf 9731956877) (lf 9731956877)) (node (lf 1126004372998078634) (lf 12818645000) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906676901) (lf 93465468026888) (lf 15906676901) (lf 15906676901)) (lf 3342691)) (node (node (lf 10537361547) (lf 1135009369000722476) (lf 10537361547) (lf 10537361547)) (node (lf 40136939708425) (lf 1004410480049553444) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248952557) (lf 9002839847275296391180) (lf 17248952557) (lf 17248952557)) (lf 100060054863916)) (node (node (lf 10773132750418740527108) (lf 1117015860944044084) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 647241) (lf 1062947375842844722) (lf 647241) (lf 647241)) (node (lf 16980599019) (lf 8707610890496253411364) (lf 16980599019) (lf 16980599019)) (lf 1117015863829921888))) (node (node (node (lf 13355835527) (lf 6862972505321892069400) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412501) (lf 8855446074954330406990) (lf 64324987412501) (lf 64324987412501)) (node (lf 794719) (lf 134153237332056) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 945857082723811384) (lf 3309863) (lf 3309863))) (node (node (lf 14161240211) (lf 1080949679992504348) (lf 14161240211) (lf 14161240211)) (node (lf 8389140533) (lf 860288693293219852) (lf 8389140533) (lf 8389140533)) (node (lf 108807751488355205487820872) (lf 1098986069003108360) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424633)) (node (node (lf 88521223348365) (lf 1135020364117164076) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745161) (lf 1062939679261450276) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224480056519836713138) (lf 1098955282677825548) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 102265520603188)) (node (node (lf 8486322024707295297670) (lf 9150593966940080570422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583899665) (lf 1098983324787834936) (lf 7583899665) (lf 7583899665)) (node (lf 1153060609606975724) (lf 8707691955289546227748) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 702640711002193936))) (node (node (node (lf 13624254603) (lf 8855256894083166552088) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669491) (lf 9150666044325327929434) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 1099008059235991647) (lf 942183) (lf 942183)) (node (lf 3178821) (lf 1062957271447470148) (lf 3178821) (lf 3178821))) (node (node (lf 10537312389) (lf 7896134290838605381660) (lf 10537312389) (lf 10537312389)) (node (lf 581699) (lf 1062926485121916940) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 6789068428839538032652) (lf 16846250155) (lf 16846250155)) (lf 927831143100301328)) (node (node (lf 1269903) (lf 9150485876150976970798) (lf 1269903) (lf 1269903)) (node (lf 1053962173196812426) (lf 122606687289382) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147447) (lf 6789167512429386874900) (lf 8121147447) (lf 8121147447)) (lf 1135009371618508858)) (node (node (lf 1053937981793255562) (lf 927851479636181056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14161584277) (lf 1062957271447494724) (lf 14161584277) (lf 14161584277)) (node (lf 2056415) (lf 1062939679261425700) (lf 2056415) (lf 2056415)) (lf 963849490866274320)))) (node (node (node (node (lf 1597575) (lf 9298059812248247402512) (lf 1597575) (lf 1597575)) (node (lf 16174669969) (lf 1117015860944044096) (lf 16174669969) (lf 16174669969)) (node (lf 53332287348809) (lf 122609103208522) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 8707746001783609655338) (lf 3162371) (lf 3162371))) (node (node (lf 5301985295) (lf 9150512885654113337368) (lf 5301985295) (lf 5301985295)) (node (lf 11511056563710617616408) (lf 107758515421192) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 7315726437) (lf 1062930883167813640) (lf 7315726437) (lf 7315726437)) (lf 3277145)) (node (node (lf 84628054252200188107210772) (lf 117653515960364) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 118210990497927) (lf 81370840555540) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194343) (lf 765688908372852748) (lf 16175194343) (lf 16175194343)) (lf 89620667072540)) (node (node (lf 15100813465) (lf 1117002666804314164) (lf 15100813465) (lf 15100813465)) (node (lf 7315431437) (lf 1098983323848310826) (lf 7315431437) (lf 7315431437)) (node (lf 113643749955258445145505848) (lf 9002920916466635718676) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1080977171206242382))) (node (node (node (lf 4630814725) (lf 702645107706527768) (lf 4630814725) (lf 4630814725)) (node (lf 1089971177395601554) (lf 9298167929425630068808) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 999919527894007962) (lf 115455701016658) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490073) (lf 1098976173398655026) (lf 3490073) (lf 3490073))) (node (node (lf 3422724115) (lf 900805692213264412) (lf 3422724115) (lf 3422724115)) (node (lf 4362559541) (lf 134153237331976) (lf 4362559541) (lf 4362559541)) (node (lf 1892455) (lf 1098976173398310920) (lf 1892455) (lf 1892455)) (lf 3309929)) (node (node (lf 14698111123) (lf 123151745286188) (lf 14698111123) (lf 14698111123)) (node (lf 57730333745223) (lf 909817291058266148) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852679219) (lf 882782499758440460) (lf 7852679219) (lf 7852679219)) (lf 109964249595948)) (node (node (lf 88255274414894044026257412) (lf 837769590544482358) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6510207049) (lf 1004411580903374904) (lf 6510207049) (lf 6510207049)) (node (lf 16846315707) (lf 765702102780821540) (lf 16846315707) (lf 16846315707)) (lf 684626311150501904))) (node (node (node (lf 891803995751956615) (lf 900803493190074392) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 31339638464533) (lf 9298239990318203011150) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843423) (lf 14966128732) (lf 1843423) (lf 1843423)) (node (lf 3227955) (lf 1062950674377703480) (lf 3227955) (lf 3227955))) (node (node (lf 29139004497941) (lf 7379535384781250838556) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557138461) (lf 891789698409218060) (lf 3557138461) (lf 3557138461)) (node (lf 13282196226605860028488) (lf 111056580591624) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3539321)) (node (node (lf 87971467575436) (lf 1080983764853276716) (lf 87971467575436) (lf 87971467575436)) (node (lf 1646790) (lf 860280998456541222) (lf 1646790) (lf 1646790)) (node (lf 13724918087124272316468) (lf 6567779561946705330196) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 136350381572148)) (node (node (lf 1515685) (lf 1008908577555349562) (lf 1515685) (lf 1515685)) (node (lf 50033618214931) (lf 909834889686761540) (lf 50033618214931) (lf 50033618214931)) (node (lf 140754468897004) (lf 882795693092667428) (lf 140754468897004) (lf 140754468897004)) (lf 79168327221264))) (node (node (node (lf 13624369291) (lf 9297996766251510611992) (lf 13624369291) (lf 13624369291)) (node (lf 7010591510958326464662) (lf 122606687084582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 765688905285599240) (lf 1892581) (lf 1892581)) (node (lf 3342661) (lf 1062958370959097926) (lf 3342661) (lf 3342661))) (node (node (lf 5838921751) (lf 8043744272225569259548) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 1099000914021089292) (lf 1630403) (lf 1630403)) (node (lf 8389501035) (lf 9002677717688710758412) (lf 8389501035) (lf 8389501035)) (lf 878297595049787416)) (node (node (lf 1564823) (lf 1116992771199516724) (lf 1564823) (lf 1564823)) (node (lf 893003) (lf 1062940778773078054) (lf 893003) (lf 893003)) (node (lf 16712130775) (lf 801722103438393364) (lf 16712130775) (lf 16712130775)) (lf 123158389325888)) (node (node (lf 24741897609229) (lf 1080973869248479296) (lf 24741897609229) (lf 24741897609229)) (node (lf 14094467220) (lf 1004413780866187334) (lf 14094467220) (lf 14094467220)) (node (lf 2023615) (lf 9003074047650059616292) (lf 2023615) (lf 2023615)) (lf 1134986279256490000))))) (node (node (node (node (node (lf 286725) (lf 927820693310537744) (lf 286725) (lf 286725)) (node (lf 3020201997) (lf 1008919572671742016) (lf 3020201997) (lf 3020201997)) (node (lf 48934106587207) (lf 108858027212870) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658067577) (lf 8707745999584586399782) (lf 8658067577) (lf 8658067577))) (node (node (lf 3020038157) (lf 1080947480969347096) (lf 3020038157) (lf 3020038157)) (node (lf 1515577) (lf 76972189384712) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 76971988058120) (lf 1925351) (lf 1925351)) (node (lf 3162451) (lf 111057654480970) (lf 3162451) (lf 3162451))) (node (node (lf 12282159251) (lf 9298140883638609985564) (lf 12282159251) (lf 12282159251)) (node (lf 15369576645) (lf 860288693830090772) (lf 15369576645) (lf 15369576645)) (node (lf 139104396091627) (lf 738667310608580620) (lf 139104396091627) (lf 139104396091627)) (lf 878304192119652376)) (node (node (lf 1318945) (lf 1008908577555300404) (lf 1318945) (lf 1318945)) (node (lf 7315628107) (lf 860288695306485802) (lf 7315628107) (lf 7315628107)) (node (lf 16577781943) (lf 7305739396888977145876) (lf 16577781943) (lf 16577781943)) (lf 138551552344128))) (node (node (node (lf 7158066364012550996100) (lf 8265105194513416765456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32439150206995) (lf 8855365006862502707272) (lf 32439150206995) (lf 32439150206995)) (node (lf 66526426882073) (lf 1062960575552520266) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293443) (lf 9003074050948594499626) (lf 3293443) (lf 3293443))) (node (node (lf 13892706443) (lf 8265123213309972791320) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 111057050353672) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 90165859352584) (lf 7315693637) (lf 7315693637)) (lf 3408225)) (node (node (lf 87971199107220) (lf 100059853537324) (lf 87971199107220) (lf 87971199107220)) (node (lf 7896134315035445444742) (lf 860278799299035172) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911023) (lf 9002812825677532119052) (lf 16040911023) (lf 16040911023)) (lf 963877533110681628)) (node (node (lf 352291) (lf 1135020364117164084) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 1004411580500721714) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153058410315284664) (lf 1062930883168403476) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1117010366271782998))) (node (node (node (lf 13221666949) (lf 83567179038744) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579221) (lf 8855401038958056620110) (lf 31339638579221) (lf 31339638579221)) (node (lf 8389369947) (lf 12818546776) (lf 8389369947) (lf 8389369947)) (node (lf 3195173) (lf 882806688208945208) (lf 3195173) (lf 3195173))) (node (node (lf 10134659219) (lf 1116978477548273692) (lf 10134659219) (lf 10134659219)) (node (lf 3959857181) (lf 860277698176778252) (lf 3959857181) (lf 3959857181)) (node (lf 16040911047) (lf 101162049536008) (lf 16040911047) (lf 16040911047)) (lf 3178869)) (node (node (lf 1286173) (lf 963880277192015916) (lf 1286173) (lf 1286173)) (node (lf 4899512329) (lf 90166329540644) (lf 4899512329) (lf 4899512329)) (node (lf 16443662547) (lf 76971988680716) (lf 16443662547) (lf 16443662547)) (lf 138549404860460)) (node (node (lf 10847144912193109418018) (lf 1080963973643763766) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 925769) (lf 105015709237304) (lf 925769) (lf 925769)) (node (lf 68727329366109) (lf 7231925407792333471780) (lf 68727329366109) (lf 68727329366109)) (lf 7895891089861657165840))) (node (node (node (lf 1138699) (lf 1116976278525083672) (lf 1138699) (lf 1138699)) (node (lf 7852171285) (lf 9150593984532266614870) (lf 7852171285) (lf 7852171285)) (node (lf 6510321753) (lf 134155384815708) (lf 6510321753) (lf 6510321753)) (node (lf 3277113) (lf 909834882774548548) (lf 3277113) (lf 3277113))) (node (node (lf 10182836931263069331460) (lf 1008892084880932892) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 516151) (lf 105012756414476) (lf 516151) (lf 516151)) (node (lf 16040960235) (lf 134148203970568) (lf 16040960235) (lf 16040960235)) (lf 3383707)) (node (node (lf 86441664369572614215221262) (lf 1117024657037197356) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 1004403883113906214) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980549875) (lf 9002749779680795328532) (lf 16980549875) (lf 16980549875)) (lf 1116999922186387510)) (node (node (lf 90067113590792198824411146) (lf 9150485882748046737466) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16309215443) (lf 107758515585092) (lf 16309215443) (lf 16309215443)) (node (lf 2105595) (lf 909817290856939556) (lf 2105595) (lf 2105595)) (lf 1080943082922672144)))) (node (node (node (node (lf 1138821) (lf 1134986279256588304) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1008923970718318656) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 108864469794886) (lf 118211661586583) (lf 118211661586583)) (node (lf 8657838145) (lf 9002812842170206535722) (lf 8657838145) (lf 8657838145))) (node (node (lf 702640716170477700) (lf 8043681219631762702360) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737953558553) (lf 122606552645640) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990891) (lf 738671705165299720) (lf 1990891) (lf 1990891)) (node (lf 3359063) (lf 129749620686936) (lf 3359063) (lf 3359063))) (node (node (lf 14429905047) (lf 95661001654316) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768226848834) (lf 909808494965243924) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131957302051044) (lf 9002749775282748817420) (lf 131957302051044) (lf 131957302051044)) (lf 963877532842246168)) (node (node (lf 6509830169) (lf 113254932676660) (lf 6509830169) (lf 6509830169)) (node (lf 892997) (lf 1004411579963850794) (lf 892997) (lf 892997)) (node (lf 70926621122665) (lf 8707691946493453205524) (lf 70926621122665) (lf 70926621122665)) (lf 1080973872671359048))) (node (node (node (lf 2483101701) (lf 8265123208911926280208) (lf 2483101701) (lf 2483101701)) (node (lf 92484965266054652776169490) (lf 9150548940839411433544) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526426767385) (lf 1099000918181838922) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293449) (lf 882803389405626418) (lf 3293449) (lf 3293449))) (node (node (lf 7600842263877932630150) (lf 9298167903037351002136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001260109995) (lf 12818546696) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 1098968476816801800) (lf 6778560549) (lf 6778560549)) (lf 3162467)) (node (node (lf 101165808427156) (lf 102258876825644) (lf 101165808427156) (lf 101165808427156)) (node (lf 1646665) (lf 860285396368900132) (lf 1646665) (lf 1646665)) (node (lf 7584194665) (lf 828739303424589836) (lf 7584194665) (lf 7584194665)) (lf 95668450738220)) (node (node (lf 1400995) (lf 1080983764853276724) (lf 1400995) (lf 1400995)) (node (lf 1071978770998050958) (lf 122607492628530) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2056315) (lf 9003074038853966594068) (lf 2056315) (lf 2056315)) (lf 1008926176385433690))) (node (node (node (lf 2617319431) (lf 1080947480969183256) (lf 2617319431) (lf 2617319431)) (node (lf 7852171315) (lf 8855419053356566134862) (lf 7852171315) (lf 7852171315)) (node (lf 8389369885) (lf 6980100184) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 909828285704781880) (lf 3162407) (lf 3162407))) (node (node (lf 12013723795) (lf 900805692213329948) (lf 12013723795) (lf 12013723795)) (node (lf 8389091357) (lf 860280996711710732) (lf 8389091357) (lf 8389091357)) (node (lf 15503777959) (lf 107758314094600) (lf 15503777959) (lf 15503777959)) (lf 3342709)) (node (node (lf 6241361933) (lf 1135017065582231596) (lf 6241361933) (lf 6241361933)) (node (lf 7047159881) (lf 122606553104420) (lf 7047159881) (lf 7047159881)) (node (lf 16846315731) (lf 76972794019852) (lf 16846315731) (lf 16846315731)) (lf 1008901984982138926)) (node (node (lf 11745419399) (lf 9150512902146787754038) (lf 11745419399) (lf 11745419399)) (node (lf 925713) (lf 1062954527768805432) (lf 925713) (lf 925713)) (node (lf 139105067245805) (lf 9002812838871671652388) (lf 139105067245805) (lf 139105067245805)) (lf 9297843639466133225488))) (node (node (node (lf 9597722763) (lf 7600878297068635340824) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 8855446081551400173658) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140752589668512) (lf 134153237332072) (lf 140752589668512) (lf 140752589668512)) (node (lf 3506497) (lf 107759119564868) (lf 3506497) (lf 3506497))) (node (node (lf 86321931657349) (lf 8265042150715703230492) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564847) (lf 122604942491660) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 6051198665889813790732) (lf 16040943819) (lf 16040943819)) (lf 783715955024183312)) (node (node (lf 1564833) (lf 819750793988456494) (lf 1564833) (lf 1564833)) (node (lf 1053962173398212802) (lf 1004413778718703654) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135043461982863588) (lf 747678908983590932) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1080966176089964602)) (node (node (lf 129205167055019) (lf 9298167921729048674362) (lf 129205167055019) (lf 129205167055019)) (node (lf 16309182611) (lf 107764958167108) (lf 16309182611) (lf 16309182611)) (node (lf 2105535) (lf 1062939679261392932) (lf 2105535) (lf 2105535)) (lf 79169132593168)))) (node (node (node (node (lf 1138823) (lf 8265042144118633463824) (lf 1138823) (lf 1138823)) (node (lf 8781505959233624260750) (lf 1117012562409111616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951382) (lf 1099000917913403462) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018097) (lf 8707691958588081111082) (lf 17249018097) (lf 17249018097))) (node (node (lf 85771370446980) (lf 7896134288639582126104) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524816023605) (lf 105015306240008) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990819) (lf 891794094777597960) (lf 1990819) (lf 1990819)) (node (lf 3178841) (lf 1099008059235991656) (lf 3178841) (lf 3178841))) (node (node (lf 48929945329673) (lf 4295393324) (lf 48929945329673) (lf 48929945329673)) (node (lf 127007486189767) (lf 81370236551188) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584210991) (lf 9002758782482003574796) (lf 7584210991) (lf 7584210991)) (lf 1116982327987077144)) (node (node (lf 10805813393) (lf 138546787123252) (lf 10805813393) (lf 10805813393)) (node (lf 892941) (lf 105014769811498) (lf 892941) (lf 892941)) (node (lf 66527500640313) (lf 9002893894868871446548) (lf 66527500640313) (lf 66527500640313)) (lf 981897979403911246))) (node (node (node (lf 4630618117) (lf 9298167898639304491024) (lf 4630618117) (lf 4630618117)) (node (lf 133603213598867) (lf 9298140907827865796680) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626206978131) (lf 115455097012306) (lf 67626206978131) (lf 67626206978131)) (node (lf 3293461) (lf 9002920932959310135346) (lf 3293461) (lf 3293461))) (node (node (lf 10805715085) (lf 85765396987932) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998078618) (lf 6980100104) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547845) (lf 1062942977795899400) (lf 16443547845) (lf 16443547845)) (lf 3178857)) (node (node (lf 12550643867) (lf 109955995140140) (lf 12550643867) (lf 12550643867)) (node (lf 5973286983) (lf 891817740586237988) (lf 5973286983) (lf 5973286983)) (node (lf 140753663541484) (lf 7453367388276404027404) (lf 140753663541484) (lf 140753663541484)) (lf 102265520603180)) (node (node (lf 10773348927599370608674) (lf 1135030259721961524) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 794703) (lf 1062972119552196658) (lf 794703) (lf 794703)) (node (lf 16980599003) (lf 6789167521225479897124) (lf 16980599003) (lf 16980599003)) (lf 1117015865977405536))) (node (node (node (lf 11208417415) (lf 819738698689445912) (lf 11208417415) (lf 11208417415)) (node (lf 3825639461) (lf 9150593980134220103758) (lf 3825639461) (lf 3825639461)) (node (lf 778331) (lf 134148203995224) (lf 778331) (lf 778331)) (node (lf 3162411) (lf 101161244491832) (lf 3162411) (lf 3162411))) (node (node (lf 14161436819) (lf 1116978477548339228) (lf 14161436819) (lf 14161436819)) (node (lf 4362444829) (lf 882810539720867852) (lf 4362444829) (lf 4362444829)) (node (lf 13282160193960349040712) (lf 108857557303304) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3449251)) (node (node (lf 720662262378037388) (lf 1008923970718318636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13490503876) (lf 1062972118612672548) (lf 13490503876) (lf 13490503876)) (node (lf 2007157) (lf 9003074034455920082956) (lf 2007157) (lf 2007157)) (lf 109964249595956)) (node (node (lf 1368229) (lf 9150666024534118629430) (lf 1368229) (lf 1368229)) (node (lf 7584096273) (lf 891820491177246788) (lf 7584096273) (lf 7584096273)) (node (lf 140754468946164) (lf 9002839860469435924516) (lf 140754468946164) (lf 140754468946164)) (lf 7379400270195359711248))) (node (node (node (lf 11476787339) (lf 9150404799263056248856) (lf 11476787339) (lf 11476787339)) (node (lf 100617327796375) (lf 9150666047623862812768) (lf 100617327796375) (lf 100617327796375)) (node (lf 843843) (lf 1099008066416705644) (lf 843843) (lf 843843)) (node (lf 3195205) (lf 1062957271447568452) (lf 3195205) (lf 3195205))) (node (node (lf 702645114753925252) (lf 8043708243428550230044) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 614467) (lf 1062972117002059788) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 666609716570521612) (lf 15772246187) (lf 15772246187)) (lf 1008895936393117712)) (node (node (lf 1564827) (lf 100059853537332) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 122606687322150) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986667575) (lf 8707628896098669903892) (lf 7986667575) (lf 7986667575)) (lf 113262784528448)) (node (node (lf 1053944578863022218) (lf 963880277192015936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443400341) (lf 1098986074036666436) (lf 16443400341) (lf 16443400341)) (node (lf 2056383) (lf 1098968476817260580) (lf 2056383) (lf 2056383)) (lf 1008885487811067920)))) (node (node (node (node (lf 1204363) (lf 7896134284241535614992) (lf 1204363) (lf 1204363)) (node (lf 1974417) (lf 1135030259721961536) (lf 1974417) (lf 1974417)) (node (lf 66526963769431) (lf 111057050501194) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 1062942977796276266) (lf 3187075) (lf 3187075))) (node (node (lf 9731956875) (lf 8265105198911463276568) (lf 9731956875) (lf 9731956875)) (node (lf 12416639129) (lf 108864469516296) (lf 12416639129) (lf 12416639129)) (node (lf 7852597349) (lf 1098959680723648520) (lf 7852597349) (lf 7852597349)) (lf 3293529)) (node (node (lf 84628054252200188107210760) (lf 123151745187884) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127008023109831) (lf 1062930883168428052) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 765688908641288204) (lf 16175194319) (lf 16175194319)) (lf 837759151358033948)) (node (node (lf 15100813457) (lf 1135017065582231604) (lf 15100813457) (lf 15100813457)) (node (lf 7315628045) (lf 1099000916034355242) (lf 7315628045) (lf 7315628045)) (node (lf 136905775554745) (lf 81370035191828) (lf 136905775554745) (lf 136905775554745)) (lf 1117005970372755534))) (node (node (node (lf 10000375941) (lf 8264843990133075312664) (lf 10000375941) (lf 10000375941)) (node (lf 1089973376418857106) (lf 9150666034429723279432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1126021967331868826) (lf 1062964968028889170) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3391773) (lf 1098976173398753330) (lf 3391773) (lf 3391773))) (node (node (lf 5570207763) (lf 927827290380140572) (lf 5570207763) (lf 5570207763)) (node (lf 4362559533) (lf 134148203995144) (lf 4362559533) (lf 4362559533)) (node (lf 7449944167) (lf 882806686598234120) (lf 7449944167) (lf 7449944167)) (lf 3342697)) (node (node (lf 12550627467) (lf 131948912050220) (lf 12550627467) (lf 12550627467)) (node (lf 48933166964745) (lf 1004413778584485924) (lf 48933166964745) (lf 48933166964745)) (node (lf 8255332435) (lf 8707745985290935238668) (lf 8255332435) (lf 8255332435)) (lf 123156241842220)) (node (node (lf 125355399856260) (lf 9150422830154240180278) (lf 125355399856260) (lf 125355399856260)) (node (lf 7584096335) (lf 1004413779926663224) (lf 7584096335) (lf 7584096335)) (node (lf 16846250203) (lf 765702103586127908) (lf 16846250203) (lf 16846250203)) (lf 684626311687372816))) (node (node (node (lf 9740205138888510980100) (lf 927825091356950552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864357) (lf 8265123247394833252438) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827035) (lf 129749620613212) (lf 1827035) (lf 1827035)) (node (lf 3277107) (lf 1062950674377801784) (lf 3277107) (lf 3277107))) (node (node (lf 10182728842672787832836) (lf 8264979100320919928860) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8389042221) (lf 1004411577950584844) (lf 8389042221) (lf 8389042221)) (node (lf 1925227) (lf 6980042760) (lf 1925227) (lf 1925227)) (lf 3187075)) (node (node (lf 86321998758028) (lf 1135026961187029036) (lf 86321998758028) (lf 86321998758028)) (node (lf 1646788) (lf 1004396186532397094) (lf 1646788) (lf 1646788)) (node (lf 13724936101522781798452) (lf 6789140490831622602772) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 136352529055796)) (node (node (lf 12349391012) (lf 1080966172667019322) (lf 12349391012) (lf 12349391012)) (node (lf 12470512453668972421186) (lf 909834883244310596) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1056863) (lf 882795693897973796) (lf 1056863) (lf 1056863)) (lf 79169132527632))) (node (node (node (lf 13624500363) (lf 900803493190172696) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925158) (lf 107764958093380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 828739301008310280) (lf 1925349) (lf 1925349)) (node (lf 3162439) (lf 1062958370959196230) (lf 3162439) (lf 3162439))) (node (node (lf 10268893331) (lf 8265105201110486532124) (lf 10268893331) (lf 10268893331)) (node (lf 1663171) (lf 860277698713649172) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 6125057699778824273932) (lf 8389533805) (lf 8389533805)) (lf 107212584681496)) (node (node (lf 1826967) (lf 1135007169977434164) (lf 1826967) (lf 1826967)) (node (lf 614413) (lf 1062972118746890278) (lf 614413) (lf 614413)) (node (lf 16712130743) (lf 801722104512135188) (lf 16712130743) (lf 16712130743)) (lf 131952334995520)) (node (node (lf 59926403964965) (lf 1117002666804314176) (lf 59926403964965) (lf 59926403964965)) (node (lf 16376283284) (lf 945864786217418822) (lf 16376283284) (lf 16376283284)) (node (lf 1958111) (lf 8707628905994274553894) (lf 1958111) (lf 1958111)) (lf 819734301314039824))))))
set_option maxRecDepth 524288 in
private def p22986 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19cc31346698ce619c20b3c6ad02cd18f6356863c8c9b19a432646318cd218c2330c6690cc1002e352800a8d3f1a9434f46858d4a1a12345c6a50d151b0636286c28d231b5c34846b18dce1ac2347c6e70d1d1ad636086ca8d3b1b0434e46678d82199a351c6d10d451a0e36886828d331b8434c46af8dbe1aba30ec6df0c391a1e36f86868bcb1bac2f246b38dd21792358c6e50bc911ee358847a8d5f1abc23d46438d6a11ea320c6b308f5059e32081668c4f190c0b3400b8c4e002a310c6210015187630e800a88131164204440b88b2102a1f1c2f907c511a622a84689e8b06bc7a24f3f83263cfa79ec2eb1e793b1622f8ec488df11742374f2188c23c82799c1af1e653cc61758f309def183c77b4f1b89ca3c6a783c2ff1e0d3c2617f8f089e1b154c7864eff85fe3bfa7a4c1991d853c0617f8f009de30bec7784ec785f63b1a77ec45f1df9085e17782168767118c1d941f1835e07c20fac1af03e907ce0d781f286170bec185443b88be10ea1bbc2ff06ed0dc617f837086df0bfc1b74877836221da1d6c46307590eae23183aa8763118c1d8427f85da09fa141c2ed05050a16176828485770bac15d42b585d60ad2159c2eb056507560d681d483ef06bc0fb4239836208e211ec1b104790fc618083f086570bf4195441b88c2106a20cc4610831105e230841684fb0bb413e428185da0a02120c1b1048108ee0d8823a847f06c411f41f9835e07e2196c2fd06590ca617e8328864b0bf4192432785fa0c9a1b9c2ff06e50dd617f837488271184209441588c21052221c45f088510fe22f843e887b117c21e444188be1102753c2ff1d4d11b622e846c88d711742354f4185fa3d02293c1af0a4d3b2e2308eca82c306c40b04ecd85da3b3231dc6d70c753d1e07881268d271ab434946638dae198a366c55d060a19ec3664f45842601dc0fa4f438a0e142424c4f4180b6133c19640a9836216e42d98240814b02a40528026860b0bcc1824f3f88aa183c2344f3d8b720ad279dc51d0a36126279cc6a90dab1b5c36a4c99993205340a78c78993332640a48c869e6f0bcc01d80e31e2e0c1279ac4610b0a0c6c20c4f3385fe13dc24c42b785d60ada769c16902e60492266ced3032a05cc0ad44c9899a13243014233835208ca798c5b9056d3bce3098ef29e5f130c0288f2d89b23cae0308f298d7a18be352862e85730bac15c4f2785d616e415c452789ee01fc0fb45238a4e148c24c4e7b834e01a40f5446f8c3611ba731ce7b1cde0d047314e7b869a0cd473d4f25885e28aa6a2c4270842109451d497792ee046c08b8cf492ef34b408a8cf690d721ac4bb8d3b070635424bbc86b12ee0e0469f497d869a12841824977870e21ae6a28d43073234da433c39507220dfc734485790d6215c4338977053625f2433c28f0526265242bc86b10ce215c148885a9e4717c42f385aa9e43041420b4f1f87120e1473a4f1d82d205cc0934f1b834e01b40f541bf835606fa33dc6a50cf53c660b48173025918de3528636837f01040df4f178cfa18e633486389e2b0e641cd8c8a9dcb12940178ee49e27026430886029e230bf423184610659196e36f865a9e1f066c097c0a3017104ae095816b025d3c3606b83f084df0b9c1374f0b8c5619da77bc2e51ded3c2603a83709e0f04e409a83709e0b118428a802702660612371c16f030202e231fc6e30c7d3c0e082812c813316d42d98498812b025400780989e0301d41b943af88c602b41d74eff80ea0dd277ec5bb07d610fa77dc4eb0a1d3be633786ab8d5a1aaa77bc19305e13bd601f80c7004d3bce28d86029de3011c1854eef8ad2175a0b0c55301ae08f20afc15f02d20582776c4a303753bae0dc8ee980be3b9e323862b8dc218aa772c1a304ca08240de4ee3871e396a770c11300c13b7e1be8e4e9dbb19d418245ad8b72180a2d4c5ad0bd216a276dced71c8a12cc72bce5b0726395a76cc0b101253b5e1c68e569dab068c13281fb03793b4e0ca81289da317242af4ecf833604b2312c6250d96157a766c589021e0a02765c589021e105a072c0e51d93192431ac6c10c693b1e021830a9d8b16dc21f4ec388ba11ba760c2ff09ee01fc1b94ebf80e608440fa408f81ee007c06380b7011d031e06480c703091046208858a800f13140038eb589b2193e75a864e875f14a41d74ebd88c614a41d945dd840636f22edc5db0bce177275dc059004d3aae0d88eaa9d73118c1d7467f89723aca30fc61f0cfd001e0038001098a072275bc67f1d6b1b7c35b46578dbe195a344c6250d111ae626183108c47188c35c465f8c4a197a328c6e10ca1197636f864e8cb3197436886589d6706ac0df4eb1898a136228ac109021a009a288c51508fe1442757c10b020e009a756c10101fe009a4e4c5b7027210fa43bc0cb047921ae43b89c905320a3443549c990ee2724145888890ef0a5c144829510ed3aae065854904793aa60b5817302b939467548e47070a3942754c3890736390a753c13502720dd2752c16d02ea0572751c271054906e60d181b89d433a8412d824304ae373a750cea1049e09946e24ea19bae092c7164e9f94720f3440c4e9d878a0f241da88209d370f1c1e583b914493a660298057030933be14f8103025500ce0198e99005600bc6774e998066323c01a8c78806700b4019803918f5) (q (ReplayFast.packedGroup 6 0x2d9629e8b649fe312b46374fef8016192a7f3c1810c023f341d885ef02de3f9c02183090dc63b0c7d7cfaf1d3a28941dd88169fdb17dc0bb83f3087d3f9e185835d1f9b0bb41778bd5899e016c0ea4bc397862f5462a859318992f562cb859518dd2f0e5e18bcb0b222f525c0c4eb1dfd2da600b8090861f130c1874b658b2215725b0c2eb05da035c2a98240964f13ac2854003800600140f586590469271e5108293138d2c0617582ef1fc52a464a0828f1259216e17582ef1ee5216625d81be89f713ec5808b6116d22c9c0be82eb02de0774548812516ca045442d8859057e210a5b0c2eb05da099c1268b8116c22dee2a4823a96bb12d40df44fb9f9a0bb41758f8916c22da4593804505de3acc23f84b503e62dec5ae84fb170217dc17585ef0baa093c2e482a913153f365b48b271f97011433f4b699f9a2d841258b6896f33ae41964b7386960c125b4cb7909463f2c5b4803d0d5a192c33d830506922dca7e5cb791fce2c047e580390d5a192c31b80e316e6045c5484feb82ae05247f4c8cd11960b0c46c4fe796f217bc2fe83f917022dcc2d18fe58b221d727f1c07303e13f860718ec90d593f7e2c682a49fbb038c76481ba9fb700f47924fd982fa05bc0964fd78bde17f42d54fd592f22174147898c9fa717bc2fe85a69f9b0bac176823b04723e242a480bb16022e041348039095a06ec32586490c6e1ad40718fcd02261634152885716c93f460de855d1f9f1ad43244fcd85d60bb411d85390a9215745c04fcb85d60bb405d80bd04722d82204c427081115362a8854c9f9300e40da4fc7896e3b1a7e2c16d1d713f0e0b984429d77041409340d1830a034475d4fc18286170c21f4fbf813e02840134fbd8c323d227ddc58705093ede30c8ec2881303ec2b984089e4b12bc1824a6d885a10845364ef580e606bc77a4d459a8a397c2ca8e969a8b16442cb8e60913f351445688910846227a6a2cd451e4a299a67bc963129210bc42648a391463eda0a7c14d029e33da451c42b11453ee6087841a823f063c08f4fb79f6e28bc216888c9f6f107c2108894914710a420e88a29cd315cc2cd40d590d61b2c734839d1d11034606a80d10309241e225844d088a241a429c85309fe213a7d8c50311653eae1f28412904b3eac41288349f570f347d84f8f85d604dc0c249f18156147c7c749ed826e0ae2401cf6d10063eac40189ed12ce3edc05182191f3228840458f9d1f160afc4f849ed84320f2c7b68fb901463e6404589ed1f163e760fa85211f393ee67b68fb914af0ee452b4fb987963ede7b688031f6b29dc1db8a5a934b14a405683b081fb03f44d24fb39f123a82514c07312f927b650e8963057e27b24bec4ed03e9200e10f8a291f66200c412c3b71049200e7d9880d0436184c28f85370a3e1fa4283897d057e200a7d9c3cd14533db410d8835143a28a47d8c3bb14ad28a67b689630c26147c29b8507057e27b44bec5b9026e3c9c7a2897d03e90ef65148825077a206a514c3d3078228a27d7c3b7079a0f144084fab9f5620d41e588389f5b04dc7984fab879a0f3c53b4fa9851220027a2c1751e8a0ae27d3c0eb01e6009a7d2c3e5082d3e8e02781ca9f4305ec142427d820e09f27c4c0cb04713d9e087841893730f942f8843e936b0c0417f843c934b15dc137499d8bce17ac46bc4410ff705d475c475f82ea110223dc62308f51d7646b87fb1ee226d43af875d1372065c7b389a50146147c1d883c5133a0c647cc808b011a3e227ccc197025d3d9e46b87fb1ee20edc4da49b991ae3d9c3fdc9b911ae0f3c3fd8197079611b44da4f8185d63e0246bc8d71f3226d47cfc19f08d93e6646b83cb1f313e7627b8eb89377067c23748d78ff6235c1e783cd137226d44cac61308d5235e4ca88d705b626ea7cdc61b08d53e6610f89b89f2f040c0944f95833e3dd27c9c21f0a213e4625a8eb29f1f0c641d84f659eca0c12782c08d1e093e360998135004d3e2e09b8f269f13009c7c3c13301da056a7c2c5e90be217627c1c5810c053e062de82b70a9b15343014f7f808a3aca7bec4d91ef7188c32345c18b820ae27bcc43f0be2105a7bbc61d0c8a06f27bac6151d853dce27681f29ecf3d9c4da8f718c363d227b7c0ef01d2009a7b6c6151e913dae078812a9ed318542354f67879a1fea7b2c64d0cf93d8e0bd81249ec33abc1414f5f890208f27aec03f01213d6e68e820b1c3d3d662b385d29eaf05b40bd81269eab040c1414f53862e12627a8c1ff19c93d3e09c84409e9b133c1954f4b82ea02e27a3c19908d93cbe0ca80f102b13c7e0a185c308813bce03a80969ddf16dc2204eed833e3b0a31ec63d0cdd3bae34486789dbb05ec0964ed5833a3b0a75fc67b0c8125f603f8eb88dd7147c1d846e9832a3d1a373c51f0a6d1b9618a84188dc3035c2a9823e8dbf12ac76e408f807e023a36bc3411e5d1b460178eea8d970e2c78f46c5806225f22dac5b51de51ae617a86b88d8712b476a46ad83463bb2352c57b0b4519ce3088eee8ce306bc75f422f835208ba0dac1a303690bc617282f083d7069c0f541e9834e07a2187c2f5061d0c4e17a8312839706940e541c7834a071a0e4c1a5039106ee0d181ba836f068c0db41e7834e079a0dec1a3037908d60d48234846306a4118431185ea0c421efc2f907bd0f8617c83e08c4f) (ReplayFast.packedGroup 6 0x6ec325867b060a31361a1834518992c16257803d160a098c0dd864b0cf63fec1824be596962e9456b8ba31612094401c8be5037612a45f98b41171607ec7e44be597462c2405e82510072192c31b80e317ca045c54d50038cb61912800c26d179d07160d481a505d60bbc0e281c30c86187426f806703f13ffe1758915122e0b0445b4ffd822e01827fdcbab06922ec27fcc4eb0a253f7e16189168dbb19a436e4fcf8c163f362cd86dd0cd20bc27b2c60b05e12d2e598838d16953b4632e81c89877004400f8092982b005c0494c118022007c0484c0f8022007c04b4b7b85d60bb45bd4c058a763b425ffc2eb05da3e225fdc481091e144a5ebc04f00c12e9617582ed1f122e125c6c5930ab92e165b082eb05da08ec2a4840296830bac17784ed17f51e461a984c300a21e4259bc2ef04412cbe02f8f2909ad2cae2cb84d8806f00dc018802b15ad00de54d803715092c5626184d6960f270414989fe80d301a40358b8b0c5a2f7254fc25f037513ee01883051e16017a0d4c4fb03ae06a2517c0bd160d1b5e149829b124d07962438512835307940d486d70946128459846d797de12bc5a844fd88fa121c28741a989f607940d444e389ae14ac28842f58b96157a115c4eb1e0106a60d4822b09c613f436b8b3102fa05bc17a81268daf06a4271822b166213f47e68b3716a20ccc17a8a8d15fe2d141ad811710b913f65a88b59145e1d742c88b4489c706a41158fcd09c6303c5eb82f3007a1b5c54f44e389c63ff401e81bb0c9619ec27e8304945f17bc2fe81db0b4920d62c9875c8daf06ec325867b0d8913f619a8ab489c72fbc54d84c305da00bc1a080510376192c323862f0c46018426c81130b1a215c1528bba8627123c2b7422b9ff208ac598824b174508ae7fc822b165e0c4c1278b588707044c7ef431384563fe459782f5049a2bfa17acb451f9a2cdc546805100622d4419984c305ea19d41fb861f1682101c189422b8706092c11542f59f9a0c141a58e6284573fe47e68c1517620bd401e822b03710bd642d81fb170908ae1998f6483531b5c1158ff905ea06a45a88253176106a67fc8fcd07062cdc5a98b2f0a7a06a21c1cff904a6097c0ed8ba085eb2cc41298ba284571b5c7e6822b17ae2fbc59884c315360d0401781bb0c8e188c26c859303b62eea115c6d71f9a08ac29e8a2f05ea2cdc6088b151f9a30441c18c05154a138c3168b8c85eb28bc27e8b5305ea2ae227eca2f0a7a3ff40d4ca8d098606a41798383167618b459584e3106a1902115c6d71f9a08ac6078b51007a3f3c0dd422b85e63f341158b37174a30440d1803d16c22ffc29d81bb0c8a192c324867b0d6a1b142af8c3b09fa1aba115c3331ff608ac5a98ebf807a3fd2115cb610666130c17982eb05da0bbc7fe8b410a7608ac0ea84870912090400f80cb03f22bfc595803b034e138c75f830484570ccc17982eb05da0bbc026801700320904546848f0d8a07e433a8b2b034e08aa7fec03d06663fd67b281ba8daf1b5c7fa4ffb9ff62e8a7facff51ff23fee1c78bb29ff30bac17682ef047608e4244801903a93fd617582ed17ee2dec5d14c1585d60bb45d28b7b18293f3e325867b06620c1236bc6d71efb2fbc517ca2f18d12fee03981f8945f0e6462c46d78dae2fec54d8ab907062a94316803d1f9a2a7c54a8333145d301601e82f3187606a417586430c9a06e40ff8c050a4e2a5261dcfcd09862a7a602c5f705d6180417682ef180a121c27c81d5002e07c2602c2eb05de07fc0f98a9497f72a3436bcfcd0dae2f5c59b8c11162b2c541c18bfa962b0d3401e8fcd0c5a2e34517c1ff12eb3d940dc46d78dae2cc45a98399169520d601883410cf60c1236bc4c30682014401786d70c8a192c323861f0c5e188c3c8c6b900be0f0c26b46d784961ab217ac02f0682014417a86c50cea19f430f86310d720eec02f462d85d60bbc23dc4f700fe07e20f2cf7d060e079219ec02f04a61ab2115c4c305ea11ea0f2c4fb1f9a3df424d84bb096e12cc17782ed08fa0754175847f002e07e42408019048208ac02681e5189a301417582ef03f22e4c5a28341005e31540d384c305ea0cf45d582530d5a191423dc61f0d5e1ae427284e307420dcc613433d8a7a2eaa115cabd15722a7c55a8a8d152a2a5c27182f50986068c0ff853d04a61abc32281b683cb0bac17781f91f9a079455e8ab9153e2ad45468a95152e138c17a84c3067a16440d1853d08f613620f2cfcd0bfa05f420c8fcf106a0cfc2f785fd0b460bac17781f902fa05bc1768a2f0f2225d44f389cd080e08ac5a88c3b172e2ec401783f503ca049c58d81170c5908ae19f82f505d60bbc0fc84c309b21adc30f86b907420dcc36b8bb918e62e7411584e30d5d1b5e19f84c309b21aec35a86d716822cec5a98b2f07ea0e1c5b28b148daf0cfc26184d90d7e1934176802f0dae1ab4089811b04a63fd27e7cc0f166e2e9460a802f0a7a094c2c8855d1f9e1ab27fbc00d06153fd61528ba09fe719140dd4fe786ba3bc27becfe709f52d9624f825516c920d60ed8bc28d031a24340482b89463df43564705915211144564701884229c231ac427085a209a0b3c82b0f9a108441a409d88b602740b3462d817a06a417582ed00c218a4316861d0c6a1c04382822501c51f063e082910f853f8605e82511fc1))) (q (ReplayFast.packedGroup 6 0x17b42fd81830226168c4d38a8f1452083c2ff8365005e013c03081c9155b1974314436586ca2ab2547c29f0bea05e4544c2b91f11269e2518acd15d62a242c88b208bff2dd41b2c2651fc9060e0c1838714460d9406585f50bda05e415c85d717f608fa1b2c387019605c40bc84ed145207d4007905e8307069c81f8a230bfe17d40c185ed08be085c823836516e22dbc5bb85d7086a09942e589b086cb083c57981a70946288c2f685fb06ca16442d184d90d6e19740e3826b05490d960d38a2315e640fc2fa85ed0bae0d9429d8c3486cb128c1b285cb18950d9660e81a304ca0bdc22f84630abe26c44d386c706ca1aba0d3ca23008a0d8c5798acb16b6156c0d384ed1452083c3388b290ab6127c5a48a8f0b222c4602784d90c9e07222adc46108c6413a0d3c45f17022cfc59684e5034e127c81f8b430a760be435786b70d8e156c5a44a23870e01141b1845f14462b2c5c083f9167e2cd41c08b4e95b701cc0fa4ac589da19c2511c38715e62c445118ac515b6095c5e44adb87f22fb401e84a3060a19d432e90510bea05e41258baf208a3aac15c826b04e213b403981f517122dda562c36315dd288e5888af309460e1c1b1845f14322b145c08adb144631b45f0803d060a19d433e865d0c9a095c612824b03722ea40fd8eab172209ac2768073171207d256dc45f17020fdc56d8be29713083c0e34b21805e013c7964a23886a286457984a308ba118422f846306be28c45118b21064e01342338be9155a0f0427d4b21886a119c8268c0896230e1c1b18b1120aa117c5c083f917c20dec5f649a9964226a44314b21883e10b44304b1195e6128c75f4adb98720e0460c4ac5a04e2b6a50cc3f9070f0d8c56283871642117c5c08c4093b312cc763455b8b2213542ad852b0b8a14424afc21d01250e1e1b18ac508be118c1c3437788be118c03a837687bb117c2318f08808b17d42f68bb7162240ec5888bb707ba011433f895f18ee1734633495f8b96172463043dd962201145db8af30bda17ec33f81dd0b4a0f746338bc90b26075c5e4817f0bf60a0c5bb89d904da2ebc41ac0cb1ebe3dfa1eec5ed0bf6011433f81dd0b4a2bcc4af83dd171220d46229053177d20d621a8af30bfe17b441a8c77185e411c50c8b9e977f096c3ae4b8997822e2421a8bbe87bb0f742408f7e97132f4c57985ff0bda411c5c48a198a6e080c297896892bf117c4af8a1905a226c258cc073012d2c465db836308be118c5628b21070f2c647848387162141561fc8ada98832c641bd8b10976f0d8c8168b5d15890dc610d850c86c70d8c815837092ab0f044aa4371872e0dc25cdc4c50986305a5abc5c70ab50dc61b18b2106e22d5c22f846306de11fc7bf437186c62bcc82c8b9b072e2c8480d8bb706e2310280dc46108c613142619054976f117c23181a30946411c82d901b176e137c1b7501ba08e416c01a84a3203539ee00f80f6976f0be432b86af1cf6150429d82a7176e411463b5061809e1b4282fc15d01ed2e6e1b19059208e2e6c1cf8b94a0bb08840ed8216a0b7082c0fe8b9aa0b340ac1b15057819603da82acc131e822dfa41ac25b1069414e62285931781413e26284c31fef2ca47a08b388d9b0d243664ef98326183c1788ef91e7d2c3623084631fee0c9a1b1c363209d2c0e2308463098a130c5818f411619413622f846306720e8c5114363872a0d8a636c46108c613142618b6f1e822ff25edc46108c613142618b6b96d63d045ed4c1788c2118c5ba8f41181130361ad8a308e0311842318b831e82305a1eec46108be40ca1b1cc6d184201ac829904d15e6319c24f85ed0bf60fd461c85a3189616441b1835515650d8e82882f708ba118422f846306c6101c6068f4116ee2acc0d2804f09b21adc35e861d0c5e0f74380806086c7118422f846314c20d8c524505380562aca828c46108c613142618b771e823032636cc6d209f2c641c48b1098db0fe46368c21209b0e145f64c6d87f20e241cd8be098bb032c11f4c2584962dbc5df8ba904e23aaa579cc2515e60dfc1cb8c6c984b117c2318f09184a0dec62e504b885a2922636cc25205631b20f2c47d03c941260248eb286e3118422f846306e20dbc00f848f07e1411e22f846300fe13dc1bb50458196410e2a4823e91370f2c44d5041897206fa81fc46108be40c281ec285054940ee7e585d29e2f3c5c06f50398d3219da81bc45d08c2118c81b8827076e207a81bc3cd08ba118423183bb148940d61dc8a44a04f40ac8138aeea06703341f849a9884e26a2818c3011e1940be13481ba95bf2b7c7a08acca05b12d47bf502b88be118c814c4eb06dd409e1c0839b15c540962e1814305713d3602d8f4ca047185c2d545ad8c2616b27a5c29f050518d60b48f4a82cf18d40b35021833e3eda80fc21b03e940760fe8cb6a03719140dc5019891e07da80bc6170b4640562fc8536a0271644218501189da144a807c4ed0a1d4036108897ca017128c0dc500989d60dca803c4f706e94016262804f03910c46261834100a20c42340c3e30d021ae27d1c4c51f45400e261834109b119461a9852f09ad188632886209ff701f403f82b89f7316247dc4fc9806a00bc64041bd818a092c11a900303792f96568824b15ce12bc01e81bb0c9619ec182834b15092c165a58ba517ca2c1412584af007a) (q (ReplayFast.packedGroup 6 0xaae386870f0931069e20f81a684ab1e9c21087b4848b115422c8a6683b3148424c41c98bd617cc2e941c78c22168a0dfc8f5077e24020dbc291051e22b20d3c6091cd1062e29e8232830740ac1cb8c6082530efc4a240e58a9215ba071c03901ca06ea06fce690d1e1b4a036c25d0375011602284a1036e126c036904901c5011603680e3008a030e02480bb89763aca022c1a700da038c022802d08c2118c0db82f30d8a19f431c81291e8202ec25c8c1716ee045c06140bb8176071c0db82f3034e1b1433c86b503061c0205dc1b705e6069c362867d0c7201b40718045017600b40c581c9037e037a0e4c1a700da038c02281b7069a0bcc362867d0c72118c23081291e82072425c802d01ba030c5bb41c981763cdc0dfc117182d062e1ed806d01c6011406d8402830701b4071804508c2117c1808f0d03162d9460b40c38176037c0a581bf018504a60db82f3034e1b1433b8623069a01b4071804501b6000c0bf845d08c205c42318c17024e0d6c08b888d1116224420f83bf09a9038e23084631fed01b6251846108be04a41c3806d038e0c0478683f707ea062c3808c17036e094c0f5406d82520d8c06181a7005e128c0d1800305f20764380853b00da2db407186af0c8a060a071c4df06ee038c5fe406d83b21c0429d82f90252128c0d181a7000617d42f6846108c63d040e4806d0d5e137c122864b0cf61b140db84b3048f175c2894245834e07a601784a3030709940dd406d86c6030c0d3802f0946191433a81bb0d8a097c0db8183096601b41978b0c83930764380853b05f204a41b180c30946068c0018b7f03d21abc35b81c883d3137c270837716dd076617c8129070e07641fc81b683b304a40d384a300061184231834d0d8a288c33b862303923d043288c128393069c25180030ca22dfa0dbc46108c62daa094c129182d02ee05f80bd0176071c2a9818a8253069c01784a3022e3f840c5903f038e02fc1318fdc8177118422f80bb017e0fc40e340e389ca19c45c7404d807240ba001c4c50986069c07184c3098a12f4026818b00062db4788800d0252095412887010cfe156a094c4c5098601340c580e3008a092c2ad4003898a130c026818b0252060c5cd835501c607642ad825104a60e1c0018701203641441fc839917b504a60718245048e04a2026cb9b098613140bf85ed08ba05c42fd845f009a060c09685ab0236165c3829050809b038c26184c5036e0134380826903ba156a026cb9b036e1314261903f038e02fc08b80e3097a098c2ad9041005a030c0a480df03b218cc5b6862b009906de5cd8355098613142388045070e000c2ad901b005e06dc38081c90c9608240dc41c988ee19ec36283f917b506de022855b04ca038a0c5c46108c60722071c4c3098a038c60b4129808a156a071c4c50986038c0c5870081c7130c2628471097a118422f80e3038e0fdc1f9854716062f6c1f883490176006479b8f11022e2a8a071c4c3098a06dc07181e91431038e0db81290986131425e81a70556156c02281d9017e00b45b680e3009a18ac31942ab898a130c0d3835508e200bc0dd864b0c6e18bc0308009143200e407141e9822e069a0dbcbdb07b611c41fe80db008a07ac2ad4129898a130c0f481c7030604a4022855b070e0d8c0618c1708e211d40f58bdb07ba31b41fc8701036e1b1c36786870c9a06ec00283e3086a41420f5c03d06923fd20f4c129008a156c1c384c50986060c60b859708e211d41fb83f50e022f6c01e86cc83932e9c7a08b62825305fc0b880db0252130c2628c17030604642fd85ed0b56165c22e88ad08be22a42229050838f11842318b711e82300a0dbc47108ea2e32026c46108c60c94788832f009a01820d3c46108c62a8c7a08a928317155c26184c50bda17ec2d18fe5182d060e2308463177a3d045b3406d88be2e04001809b144601b4039818280db2bcc0228701093e1184231818b1e822ce45fe8ba7171e2a8c0d182f70a7a1394036418b893e2ca45b78b6316be068c17b853d09ca2a4c036c6430c9a0cf2001c09b14460e1c022836315e6117c25e847908ee11c426284c30ab61c040618b8118da000c5b68b631e22013400b8a93005e0cf4322864b0cf6060c5af806d0c3a03145b883f5060a2f6a0c1c5f502f213b415b81f680072bcc23084631e822b142618ba704a6117c5c08c6d08ea11cc5c7806d055207ec0f580030cae191436140c388c2118c56f409b86c62bcc2308463030613142618adf15e6060c2628a2309861c0426084bf08ea11dc25e8473034e0e1c22f8b8118da071c04d40c1802e025a04dc4a3034640fc2fa817908a60ae47c4827114fa2dc45b68b5f1e2201b40fd8265009a2a4c0db802f0c8a192c324800b0cae18bc35a80c101863c6c0f4806100be0aac04d818b0c4e17942c7855c838f00fc57984c509861c0425e84a3039201cc5b68f11009a2a4c132802f0376192c3178ed900bd060e57981a709460e1c065903f14460d8c2fa85ed08be060c57e8c45170230bc1b28b8318ce175c21a85ff09da28a4107837110ee09ac0e3865d0d6e138a1b8c48106e117fe81f8c4505f2068c2fa8179173e0ae427281fb047e14e435786410c8a1a2c0dc800507c50d962fa817904e20724544418383b6060a0e4c27110ee123c3384183834e0e1c511836315e6) (ReplayFast.packedGroup 6 0x37e46658d529a03083410182091a01135618a84d4986b0f1c1e28c349cd717cc2fc841b1bb305cc21f4d199bb207ec1038d189ccb270c70ec34306a232fa636cc6d1c39398e0cf812e982f305c50e4129929604a44a44c7d9cc631f2636cc6d1b7608146834e63840a082c6504e1d9c3e352c0fe8dee9c370e5c1be8d40938733141a98e5891bf237c4e14de5833602e26eccdb90402340a6bec421148d33662518e96894f129c2508df88f67128c25484af1ced157e29e855e8f1f1ecc3c583cb0f1d1ece1e283c70f65335e2908eff11d132d61db8a26996336541a38c9a981330246588345196930261a98c0898fb31f40ff8c7a90df0a444374ccb83fa389263bcc8b203a32b2622c04f188931b60ff8f5a988b00bc77481ba93b737840fd8e1c9387270c47348dd91ba239449b82cb13b51b5e36b884698070f2c6014c419d3628e461ac3b514a9270e4ee82cb1279237646e82d7058224c246ec8bd057e237243cc29313851c0636b870110a120360098021012d06de0db880d053621ca435c86b10f11c163828848984b18341784c17941e109c44249d393a60a3c4554c13835a06ac0ef4c09868e386a602c4b306bd24ce60283cb1265301650d8c03878e27ea5f4c42d085e27ea499c9fd078a286a46fc93311be0afc461494d90a210ac4a6493385ae0b044994b7f9e7a2dfc7984be59a920d4c6424be382d605ec05c4bc1857e278a369ccf7085a1b4a298c4d30a612bf617e82fb06ad256e4ad82c305b6237a4adc9ef0582242a435c42d085e278a406c1b713a91b2e1e58fb481ab21ac06a86cb073e0e6c735480b878227d23f7c80f05c21fba400c2c7059223aa3ffcafd17823cea3fec3bb14a91fb61e5880a8f872f8c43f47bf8f7e1fb440682990f851fb614a82970f991efe3ae87ef05361efa3edc7db12b620323edc7db052e0a443f647db9f521d723e0c7db0f820a6c14987fe8fb720343e6828f10011f4e3ed82d505b61f4a3edc7db05a61ff25afc5f916be07620b3c11302cd033606683fa80bb0c6402e4be3853226325edc3f50aa92f062f985eb1eb10b3e47389dd059e287a4d3c9a717a62f044554bd3885a109c5324bc1883e22825dfc4c70659277e2a4823c91d3028c1d648d591aa264c4ef82c711d12b2e1dc88f893a3028402e487590ea0a4444349c79596271a482c44d088a24122bac5730aea27425dec4d5113d25164a289929673131c1924b298036005c00681d11d5e0172451c891053628ea44fc8a3113d26265488b2891c70af416982d511c524d614d829710b91e4e2a48b3888471e4c2118935083e1e223c9c7930f6d24d621484228f530a5c4e647938f5210743c944238f46108c3c648e1926a0f2c1dc8a0691ab238446a82c11311238616982bd11c12ede038806f03092ea627881f4974f01ec0c24b9f82a6025a5cdc23f05092e3e18082fb07f5030600680c096732ce42004b8d8efa0edc3bb4693869a3212303c607085a112c234466f8d2619ba493c28b124d2e260b58ec297070a543ae491b876e246a45cc8b9116e0b0448a48b985a60af445c4637856a18dc15b4b7f827e07d25bac3e7082d2dc60b98ec496df0fcc1ad4b6d807e03da5b5c4e70a192da60d681b104fd2d9e273850e96c700bc77485fe96bf0c5459041d98a4a07625adc8c505b625a25abc0150046025a5a4c2e111752d0e1f584be9277107c49d4929926e0a3c4944a9186020bf420946d78dae2a4259cc1b10602154c24c47418e7e1d0424c4b3584ce37c2596cde5066a377a594c51508312c861f38412961b06742374b0396060a6c14b88429607211c14c891695fb15b40e44aeb810a22f256fc10f05092b362f585f90b4523d647a8a39085e29da565c29b051e275a1b2c19706c92a8e2b9840a95270d341a08dd88d9b01443668b14951f10ac21689fe9513034c0c24a7d852a0a3c4894a67805e17fc1a080511dd12866087828294130f443f249c99da21912387c70f0e19269e53b88b1084229aa4adc7ff051a1fba4a2c8870532288249aca1b076e28220a1c143057524b626290050c9e135a419c823076e20ca2acc5591cd123d6215842d147d22360068b688dbf1b7c496828912811ed6426841f10951c3e216842712ad1c3642889630842256a382c94d053624da380c29110891b7e1468297124d1b4e21488488d9f031c07b46cd9e52017a363c5931d211b160e682828d1f1a3c16a82bd12691a3e49782c912851a2e03980928cff033c11e4651857227b409f80968c8300c41a6804f200a18e6556805e8c6f01ec0fa463385e61b7a0dec54103790e1e5d283868c5712945ab41eb894207aa313c49d0ca116b61338c0486ef034c1bb406d807201b2174c2eb0b590276174809c88eb042c23a45ff805e402a2f2c1031e95163e01e8fc88abb0674781455b85e61b12271c0a30dd5138622f89c889bf010c77944d58b123d9a261c57504dd13061f284bf827210fa25ece6319ae0cc4666447980aa061223bc3c507920f1c419447583a20a0a239c4731afa092c6b0447384c609346e44403832e02840c243e3880611cc1f1833919a111ce2398403868e100a239c3e3199510d619d8de488070d4c19d8e6487c70d141988cd8870f2f9456b437782f205dc1b8c54d047d0d9623180a303090d8e0c6811c85f306b417e84cf0131)))) (q (q (ReplayFast.packedGroup 6 0x5cc20b430f886607a434186970c3e0c3c34c86c90d4219342c882fb009a0fd43518aed15862a1c56e8b65185a2b4c564837b0362154c0248ae1061613ac24c831b062e1e9a351c2fb00863b1c1ae86a30f2e0fb41f583e50f4e0c640ec8f67004d1e9e22d845908aa29247748a448f2f116c22b8b8107b211ac2f5861915d62942351c45b08ae1a3418a83e50f2d1a3622c84550f423ba43d341e985f60134219845908aa31245748aab00863b1c1ae81e906f6306c5c0807520120fb41f28319004e1e847a3846d033e02420f4cc3307be1a343268b5d03d22d1a319c24500ca10cc3198683072a3122319c4330d4218c431983f5072a2ac458b8c490166045c000469f8c3e1a1c18783df180118ce1ca86328d3713a4275843a8c67312461b868318ca0f7a218c4eb09310cf66298abb0866091422c84550b2210c403286970d0e0f7c61f86a10c9a0fd458f8631005a045c6168b5500c2013c0eb8b7c80cb091419e8065071a317a032c433009a0e441c6837915da019424f863317f2306a319c03d00762cf47bf8b0e80cb127c22982ff09d63c0428785130a3e184c24d80130052010401f8afb160a019461b852d169a126426586328d0b14cc301449b80ea27c21ecc45b08ae116422a8a5f062a293219ecbf5067a0f645ae8ad888a3087c04a43d9872a2faa19ec24508662ccc54e81e917ce192c34f868308650136026824504e3313c1a88ab6848b0d3c1a98aaa809b114425d84330d361a8c02682450a5e0df41c9804308b611545a68c1f00ea3b9432586851db20f62122caab04e23e6c21984510d362aac138859109661154122849b067a28ea122c45b08b21154522824514ab147c446c6170a6d0cf621984510d360134351847f0679126e30b8f2c867b0d7418a8f0106fa2a9a138c69b08661644228804d0a5e1a8c23e845b08b211541388a3914ca3c3452a427180861164138835d067a2b348108fb70c3205b40cc85a3012222342be807516f10cf622d845914b63c345354271945a28fc30c8f2c809b12ec2598b550902126c62985910d061a8434e864d0d76013458f8abb005e0cf454f84d9176a2f44262887704e22df2351c6a309662bd41c98aec8d4712cc1cb839518bd1a6e22884b318d60e4c62d468388b21154809456187262fd2228cb2517e22c945f38433157e116422a859108621a6c34c86830d461b245928beb06f62f7c1c98bf5072a2b6425a8b3300ea10cc55f849b08b6115c22a856108a21714288852b07b202c462b84048ac3051c22780970ac200fc1348b0a98af01d401f8092981701d40494b2588662c94605838d18870e3c62f4c0b957e126c25a838d169a00f46248bf988b211542c88bf9060918ce01e8c0b061e187c3194c2d84d21ab25fcd03908612c961c68c5a95f70c1477583df8a76115c22c83de957f2afc5f3835115392afe1a38343155510ce75b84331e962fe24f8c21f012510ce2198c2d1d8e3d7c57d4433957e3d6459289f11886315c1f0c45908aa045c21983e118cb1a1c34b49f193e230b62598c75072631924f8cabf18e20bec7ac8b2508b2115477d8f5f15f6010c62b8c65022e0e4c1bd843318ea30b434d84eb17023c0403a868307da0f944f84efb8a5614bc63a8c6506f63bec61649f188b6116422a83d9016202447a38a650f4227c27b3c06f00ea3ae2187c45b08b20c3a1f0c45708b202fc1f04eb79d6e2afa7adc61b0dcd27c64f880269eb33d6c7ac8c2c9eb70dec6324f599ebe2bec7a58bf9008e0bec22c845500ea3d64632839318ea276480483150632025c0768f471eb53d7e1ca8c649eb33d2c5fc804705f6116422a80751eb2054c632839318ea12cc5c084eb13b2402407683f509c210fc7a3850b0be227c42098f5b8f42009a7accf4b17f2011c04b4f4b871a319275bc35118ad3a66015805e965b01fc8034aeb9f8a11b2549c19d08d90086009802101251ae674c81d48d03021c575463d8c7a2a4c596463d9956328c1998ca48b3b161420c454f8a9a08ea29fc4ad1fa114b62a7854b0c05134e259830a886f15142a1860286c7183c0c982f10cda1b542b9859d01f618f4269829b0ae6183c0c9845505ca0efc2968ef905e219b4335863b0d221ac41b18aa3081214fc21b80bf00a21a0231ec29b0c7915ee336869115460f0458a8eb70d7115e62bd857909313cde2b984270b393cb62be85a29e2315f477bc3150dca05ec1d8463d823e18f477b4aa381f6109c5514f0d862a0d72781c6110ba53bfe14d8ef68b6b2f0c3ae40658c2616d430185b71dfd018e207805906550006032800100c53ba630c846a9da30c9459c8e9b8996180a077c0ef01d20bbc0528185026a3dba740c1ad042d39b602a8326929f39b448c893705aa253a736ce6d131a0b644cf4e6d85a20b7c500473d81e2056a39dc73b0e7a009a5bac9151fbe248a5b9c4f306dd256e2f985e70a6d039e2b481c681c306747db400581ce001407041b59fde06d2167c95b059d16b60168b72894b12942d644a7895e129a5a1c58116e92c862c08b208d5b00bc3564a198b762d0a3dac5b71e9d1c3e2c48a1881a30bf4068470d8e1a1c3c3da4e439c860e3c1cb8d289c8739241c88d3288d31824234471786fa390a389ce6d1a8e0e1474042558e26095438b47139d361c4c21387a09d3710b420f82aa9997) (q (ReplayFast.packedGroup 6 0x1ebc032804d03d2091434c83ab0a8e0762122c46b0026115c22a804d048a159c187c9ad14e60b5450a424588d6004c0f4845508ae1eb43d781d908aa004c235845700ca0c5475c869d1461004e032801307ca10f2009c06508d6004c0ba83a913720f82009c36700ca01341ec82450be615142db83b1062a0c3c00984850616144c1b4430f85fe013424c836d096e0da2122c065048a0c541d883e51cd50916229804d00ca09141ec836705fe0cf424c84b7061d0cf6009848506160c3a122c547087e05cc0bb8245086d0c3e032804d08a60f9421f817302ee091421b830f09620da2187c06507620c541ec836705fe11ac22a8499157e1e2a032c46b009a115c229845908aa297c3d187a100ca29a42b385b70ada076446b836709320cf41d8831709960c3c5158603068a3fb453f433d88aa116423587a30f4201340328a690ada159c22b8a5f0b6e076446b8175074e10fc5b7833c80cb11ac22c8455083629942e2845714be01341e7882701460e9421e83f300c90e96235845508b2106c2608a6509fe11042e287a10f46115c52f804d08a60d9c1d284ab06d22a0c25b84370931130622a845914ca0f3c41380a309fe171422b8a5f009a23a41d883670be612ac1b48c5f07e6113c25f88fe895712c4285444188aa116429283c7079e28ac41383170aa5106e235845508b2115c52f804d095623fc3d187a10a3e106c50c81390882171426044418b7612641b384408983121c28986e6895711ac22a845908730b8c4ab443182de3b0a20dc4b10a6d0fae17886dd0b310f86051818102f6114c30183eb05fa0c7c1d3831508aa0f840f485ba87d7106c21c83aa87c31e2c1e486f687bf274c50d436987be310c5f540659d720da40f4851f16d601921efc38d0ac10f66292831f07610db617f84b1086107a602684b1096e0da4032cc2906f22fd2026c06508d6013403283d90bd207a21b4c37d071e2f7a0f4c69f1f4904262f585e91ded0136032845b08b20134235846d0c36067c52383cf103d0136084806507b201347b48b8f08d63d1c236899d0c3605a40b6819f06ce2c9c77e83b108b207a41e483cf145a1e947a941e988b220b441487d909fe113c62f410980ca17ac235406586da0f7c08483d9009a116422a82fb00ca07a418a83190f420fb41f58309004e07641b480a71d7107a617d845908aa0f943d083ed07d60c240ec868d07620da40f4406587be04241ec8065009a0bec197845908aa313c1ae8ab7187a0f8418a8319062e2c743d085bb008e10f421f836902790f7e08483d9009a116c22c8455148a1e643cd836d07be0f941848337063616ec21d43df86da116c22a879b0f321164522810907b201341f28309066e0c7418d85bb087e01f409ec13d004d0db61af8108866f0f945908fab082a17c42c281730a2a12641b6844284e309c419b8351154109c6603833b1555042622a845b02122894032827082130f6408483e507bd0cc62558be70662301a255c33706862f621efc45908aa28ac3d0810906020f64032804d067a12ac1e383c9090e12242928a650982209a084c3d900ca013422c845502121e8c3d08a2b07be0d9c19e83a5078e0f24532882709561224260c633189e1a8444f8ec71e1d12ae026832b001a10ce1858abe87bf116422a810914560f641ef844302ea1a1c75c43df88b211540848a2b0be63ae405183c9104d04261ec875f021217e42f983a51f86105a084c75f063e0bf41ec804d021216ec009830b07f504261ec869b02f63ae41b481090ebe0c8417e8065009a10cc61e8c4f07be1a2433c84ab156e0d4426044ab80ca10cc22a86a117e21e2c25583050052009a260c455020a22447788ec709822f8c4778817010a2ba45618117150d1a6e3af831f05fa0f640268455082e17c42c0869b1d720d9c24c801306161a843c5469b82ea0e9c22143d988aa1aec22b869b08b2297c22d8a4d0ebe0f64064475f882a104c0bd85f907611aee7b486bb0dcb116422b8a630dca283235dc69b0d761b2620b869f82d611b234dc45708b21a6c34f86c91ed2298a364c69b08b2115c34f86c914191b9622c84570d933d1c16d88fc8d3f1a7c34d86c9062a116c22b86e51ed2294a372c45b0d3e1a6c364831508ae3d1c47b82db14091b26236816b08321aee2f4846a8d470c5c29283b08d3f1a6c22b86a30c363e7c34f46a180ca1a82351c46b0d351a7e351869f14651a8e1e483c710611a86627834317e11a7e1e788148d37115c22a869b019328c41e383c9019229ba34ec0a3079220ba34dc45508ae1eb422d8a4d08b2297c180804d07b22d7c1d583b102f6028c03c86e5105e0dd42f483cf09d614dc537469987560eb42fc869782f6106a346c3ab075a17cc3af443d887610f42f987fa8d0f116422a845b148a147c1e38a648b7716ec2df84988d07147c75c46338c2e126418785370b6e144a2a9c0a307610cf622d845908aa291451583c7079229942718826861f114c2658a810c0509162fc83a50835032610f882e80cb019421980c90b220d3c297849f0d061a7435d84dc819301941c98c4880cb0914032833d0c6603220f4c0ab004d032617d804d086607a42c886830d2e1a1c1ef830f07fe2b9434f80471de21e5c34d855306320c5418b868d093216ec77e843b019201f401345538f4e3c0421d843d0be2) (ReplayFast.packedGroup 6 0x1a630b82a10b5501261768107151215fc1404037809212ec185400b80162cc40c18037031601a401a81c3161206d45d28ba2836b06a4176825103c206d448941c380162cc40c5803500d200dc0c181a9034a0bac1768f89174607840da87351226089c5f78a9b009e18847d141b5834a08a411281c30e6606d20f0c2ed05de243c11289108317060c56b8ba516022e8c1548b8a83070bac01b800b16622e945d1824b122900de0058b31041207ec5f9885b1715002e0d48ba5174607745f78a9b17761314027826d0396194c32f8037001608bc11880bd0a7a2c247e58bf68017002c0ee8bbb174a2e8c124904117ed00de00581a917de13145d28ba303ba2eec1368a9b009e072c329865f03d641045fb82490315002e0d48bef098a2e945d181dd177609b454d804f039619540c181a505da2b5c01b806903d207ac00582f70e6a2f740f0862d171507ae0d48bef174a2e8c0ee8bbb1536089c11680bd16123f2c5fb8593093e0d4c02241e995ae01a401b81a917de13145d28ba303ba2eec1368a9b009e072c32a81a505d617bc17685fd0eca002c05e8b091f962fdc2d28593137d069e12681491195060e0ee81a905da0bbc5dd8183174a2e8c136896f057e24420c1cbbb035205f4175816f05da0bbc4b6897104da0a3c5d1885517fe04920a0c28f109d047e26284d681c70bac1768238817f0e441c68d50813706340c887c880a310b41e9866d0daa1a4431d829b07ae182455180fb1e6e069c08f849f00a215ea022c4c504da136435b865d0cb6072c0048232800f001c5a780c3017e2fb2003caf3000e026c559804509460d4c07183cf20c1026e57984a301360f74610800708ba118c0a0832f01c60e8c0b1c3cb12a1050604d80bf17da0f7461089d906fa3182071c0070006135c35f864d0bfe2aca05fc09b08be118c78483791841026e577818306fe3082003c09b1842001c1bc8bec8137411c0fd8b94800f001c1038aee800f001c1fc804302e205e40ad81fb012e01cc5ca400798ce001c5ca81ff03fa318457780bf04d2094c12f8baf17922acc6258351013502fe5ca845f1702308427282f718ce058c25681a3156600bc05f86af1fe502fe0018af2800f319c25685f502f2081c132820915de31840398a2909da40340fb820f16ee0adc5798003017e038c04d8bc90b26001c41540e3865e0d144ec8bec817f09940b184ad017e00e40dd80e30c920b8c31240bf817e02f40a041638a7a14ec0a0cbaf207e30e209ec4a30bfe3dec8014065939206e2026c56b0aca1262009c065009a0504009846d02d20fcc09e41418282004e22d801308ae01945028f4708d623dc30a82db14a50506032816303d205a40a0813c83d311b403241638026116c0328f47157e0d7c476414187ca01947b4801308b6116450182db149504f621f85e708d50196032801308b6115c22a8a4d0f361e6422c8a4502c607a418d85bb063a0f941af8309087e050409e41e988aa116c0098a25157e1154009845b144a019422c8a4508ae29341f28e9d1d8e2f8c31a8f7882c7116c22a801302c609c4512416388aa004c22d80650f361e6422c8a4508ae29341ab8309066d03260828195024d0196026833d009a12dc009845b08aa2afc5124013802617a403280c90bce0f946ec8fa480cb116422a816303d21e843d180c900ca004c4ce83670932110453286130026058c22c845503d201943d087a3019226741b384990882299430b856f009907a60b1804d08b2115425b824506be28aa0b1c0c90026185430d85e7009a2674236836702d212ac21f83f306d1032600985e9009a115c064816303d2185437281eb15260424447829b13f107a622a8457002603240b1845914be0a1c2f4804d03d2229c79083f7025507a622a8457053226b20b1c01308ae116422a81e914be058c0848a3082c707a4064801308ae1154187833114e6184c50a816314dd0cc60f4845708aa0cc2187c0c9074a1b6436081e90026178c22b85df08aa0c3c2988a6e861f184c1874331866228521d2c04d0aae17842ef859b069e1662198c2d5135907a60f48330867b12dc1af43318026185437241e98026186c22b81e9066204245194331802617a402681eb957e0fcc36441e980261854064804d08ae04241e389f9146e07a425b84b909620cc40b18bf516aa31ac16a81ea82c701342ab85e102c6177c29783ea83d3013403280130c2a03242c6856e8193004c0f4833d019107a600981e90bd6115c22a8a710c2e3c4453783c714610cf622b8619142e2a4c5c188a88193004c06481e988ae116422a8a5f0c322982064c0c9002617ac026845708aa29c478885a114622f341a78bc48193004c22b86190c3629d408483c71469019600980650c2a03240f486e4866301342ab85e102c6177c7e641e98026019402685470bd21b22032c4550192115c00985e90bd601342a3845914be019418a8a310902123c1e4882f01463ae41ba800f0865032602685470026179c21f84bf02d205cc236804d0ace116422a8b4314d210e447f40658d2e0ec2009c06508d6115c22a801303d20c540644245809a12dc55f41e980ca01340f485470ebd07a622b846b08aa004c3d787ad00ca09140ec83b102f607a4026875f0b3a0fcc1b68368848b013422b8455096e0cc460641e988d6115422b80130f5a))) (q (ReplayFast.packedGroup 6 0x26ec37783bb0dce1d2a1d9c72f035606bc1e683c5076e1bbc3a4874b09c63c3c18a86fb0e9a10846364305843e1bba180c21f0a1d0bfe24284930a1d0bf67a3874e8043087c01042fb802a18d40468f8c85cf12bc1a38c44855715a42f881c684df0adc159822589ea2b6a01dc03b1e2e0c1210ec16d02ea056a0fac1090dcd062e30b85a4826331f463b40f98be6175a07bc57f050503860fa82b8813b17c42eb4025831a309200ec18f0c0d005600e802505f6005418080e10b3a0ff407b80e10bba1784070859d0bba0bf41808fb9092a009411e8fad10ae062c17e830101c210540b58a910bd23b0c2ce85f905fe05ec1d985e30be210ec07c85710bba3ee415587190ece1ec43ae8773031e04c4112826f0cca02743a982bd04390aae0c582fd0602038420a816b152217a4761859d0bf20bfc0bd83b30bc6116c2f8843b01f215c47dc842d0c121c0c38886ff0e0e0b9c2d882250986198c3598519057a087437e418b85fa0c04070841502d62a442f48ec30b3a3ee424a80250906124417d848b002a0fec1fe8eab03161ee407b875b1f5a1db4162874083170c0417d80e10bba0fec24a84830b8a15ba070c2ab0bbe062c31080e10e5615ec3ad82e10f71062e23284230caa10742ef862d0c4a062c169857b0ec519562ef82fb06021c9c1fd87590c4215a417087aa8c430aac211830105f60fec24a8483033a3edc7ba856e8bbf0aac17d830101e20ff2155c2ab0c421e8c2ef8f6d1f7a1782310c5df0c4219547b685e08c433ef431042ab85562bf432c42ab892a120c248848b083a10ac15546598f12108438446558e2a109c3db45e38f36178c385465381460eca319c2a30255108e57e84228c5b2bf4392462585b6062a310c715084a2bf43c645f58afe08d630c85aa82f305e430140c5818a0aa411a86591e35068e09b82b280d7068c01a806b1eed172e13282631b4912f67718e4480471c4c0118e67071234e2011c3810736350200ec2fb05fa12f457e8025003a008c00a87570b961cea034c57f00d1172e168818a8ac302c4110450b8be217520c5c50b03160bf417f88e883172e340c587871f2a142e10e82210de6172c1dd87768317142c3c0818b0c49142e0c5877d0a160bf417f83bf0ac1142e1eb86f2831717d4391850b0ef2111c0cc85c505fa0bfc7618f710bd61e040c583ab09fe39f43bb83a31d1117d631685c50bea062c2e586210eed18b62e285f50316189617e82ff0a622e32310c3bb07721bcc4dd87808beb051c17d82ff16ae03522e5c2fd05fe14c22b0c8e90eed08762e585610eee08741dc87808bc710b4210879f0bba1e522f0c49509060bec180856f07f5177e01282fb002a0c0407b83fc8bbb15f454845cb84361bcc2b0877707861e022cec2fd0602041420a45998c2a3b522bdc569171d158629482fd05fe02b41d9454782e605ac0ad453b8a7617746fa453b83f6082471145318a3e0eaa285c139136913de0568ebc89cf09946e444c18962143a0dec4c104ca06f2260c4c11ace093c6ae44c1849a099c6e744bb897610bc214886289772664216885c89730e741c28c268957139c2748602894f0e341ca8d38807b12bc01e44a58bce155224dc5cf08090c4e23f831288d717e42f585aa86d7029c1b544598f66129c6f0849d1bbd00f601e897488af26cc1e687f888ab37b42c98df088a71b1c74744418c46047a21ec4cb0afa0cb221ccfcb0b5108c61188d5304620e3c69e44338bd20a1220dcd63049a3732200c3bb140d0dce051809f06e50fae6e985911bad0dae1b58eb887c312bc75f43dd8a3e2efa124c57d082d011629e824900890f662c48ade87530c542a943a7898a2caa1d2c4cf03b63b340ea42c18d021f820e2c07f09ee07d20dec2630496360a0a6c4eb0936143a01cc16f02ee0714589815b00720534623403980720bac46588cd057e3ffa01cc039038a2c4c1268b7b1755069e7f488e31002236a01cc1c516260bac17682ef18aa099c0d38b45007212b417a81bb0c8a192432686b5058231442e484a513161d844bf896b18622d845d580bd0a7a0aa40de42c1838a2c4c62a8267034e2d1417a82c116822e4c0fd89230b96311a17ac5f70bde175a0d3c1a70186002a160c1c516260bac0b781771fd62b9a0e2c2eb05da3e245d581c518aa093c2fb85ef02de05dc62385d70b96262c4cb82a905822e4c46c8b0102b907160d383f9001506f60e28b92834f06f418181a7170a2eaa0d3c38f18a2216c5c982a9037a2c4c17a808305d605bc0bb8157034d06f61c78c51205a06f217ac38f18a206f45ae8ae6837b0e9c5a283a517560e3c62882f5007a12bc18182ef15ce2c145148b93055207ec0de43a78736311a17acc5507222d14573838f18a20bbc5148b93074a2eac29e8253007a12bc36186490d6a0bd462343a596c22dec18182eb05da3e2420041bd87ee06f4618438788c23e0a1b4c54d04810d9e0cb815a867b271c4584337866e22ac1dc8898866f0edc44d433182de05f4093430f809e0a06250834d09f509c60f88077174d09161ca83931a7d08ce33086be84630e441cb8e76845b13ac1ba4229870e2b1a113c493090a144a0f5ce511a520de469541e99a1a07ec69140bf871e02fa0f0c7010dad070e1cb838f1a7106d670d8d4b06fe3a120c5c4910906142a0c1c1af1d01) (q (ReplayFast.packedGroup 6 0x1bec64e811919c1114e6a284528b0f25dc63c81191909160e4bb8c7e8a0b34b42c88d30866b14147d843338666365464d83351b310cce2c1834d0666325a2c1cc950682364a22ec5870b0612120b3c16708b91c261e587088e17005456644f389e617ea384c3cd10651c1e00f81108a9b153443b455f8abe27ea146c9c1051a27fa381c29311091c060ca81568b67144c2d984848dff022404387d68d2735243498d38808b164c24f80448dfb01cc13781f0887310e431946fb823604546d14279838206a42a682790956121237cc1c10352061424c86868def177c1b346f5995a0d4c6fc46ef82da056a2d6c5ad19460d4c6ef45ad868a0d1c655403b80761bbc472403b85b20b5c4794009822e16b401d867d001218c401646f38af2130a21bc5d1086d1bc602180928ddf0b8c50046ed809e131459746e58d32024a36fc6171e4601a40eac4c903a91b7681185a9096215e236cc0cb004d1b5e05b80b503091b4e3698d0d093a342a369c4a30952354a367c28d13891b2e36f8913122e0a443ae46c989761d7219ec9c710ea0cf2363ca0b051e273a361c54d04791b06405880483f30ac40fc46bb8dc23c7c81846b984121ace1038d4a8d5f36f468482051be904fe09f813b004d01f603e83748d4315ec05c412582da3d8a082c2ed02060612077c105032a03bc09240218042085a02bc2110389014e02b805303091a7e0ba8f071d4e14841d8469d893e3ac2083cfbb020e0fc20b1c3b902c516ae03d818488f315f42d54003800611e206cc00301b11a1600186848a9f000c2a7469b80061b3a255c003095509c6001827086d3000c1b44049800601221b8c00306e103be00180ee8d33000c5db452d800614b221bc003086d1a260018ed08d0f000c35c44038006100a174c00305d11536001854c81a3000c068465980063e3a291c0030a45180e0018f808993000c26444c38006130a063c003018d023e001808e8bf7000c3014185800606122d3c5790b4d0d8e14d8362800f19e452b40038006001a2f6c6470c462c522afc9f7084221fa2a0c41f0eb913760178f251e161182231c34b007911860178bd688bf007c0fb445d8f921f1c20f87cc880f128c027865884a712b4129855e82ff086451440c58a8207ec0624171843e3eba06dc48f0902143a001c0db06f6000a06dd02b0d0d000e001838d17c1000e001868913b20e5457140038d120e545718043080e121c0018c1d15520cbc57985ed08c217ec231835d065a005c06d8a23185e168c2c880971006144206dc17f08ba05c423180db022e049c19b440780061a241b7c4b30a1d000e22f8463080e0dbc344837b08c6117c203836f0a560e541c68ae317c2118c22f836f008612cc26e8b9113b20cbc5ae8b3f15522bcc251800309ae1a3635f864d03f617fa203c37b0d1a13ac243848f08c2118c1ca838d15c62f84021840717fa0cb400b89f0880f087c230845f206e30ec1f88c19080e307234bc00d18291a36343868987260dec615468788be118c7848393072a2bda342c5350d091a066ab81fd1c4d19e623286ca8ccb199444e841f112d1996210904a8cc3029c055853e8b5f112c22389ac857716bc15d465f850e16a232dc2051bf919662ff802f0c8a192c323865d0c5e0e0e3118fa304d60e0a32ac16d1d8510561f284148c5b14ac113438389b20e0c0304625892a049a23cc05908f1188605580268c0f06540b981570116023424a44238272108a2f1c3e516e23e9226ec0731452257c80744db80ea010c0498301896613ac18044c780e22e7a238c5f90bd616921f7c4dd08e2136a016c02d1ff903662638e9a809b0fbc2a480d8802b005402645bb802a16ea2f0c0151e09177e00a8f8c8af300542bc40ef802a03ba2eec0151ec116c600a87fe8b3b005459441d9802a07622bdc0151f7d14fe00a8fa68a47005477a4519802a148a28ac0151e85138e00a8f3a898700547894099802a026224cc0151d5d125600a8eac8923005428a4027802a009a242c0150931120e4d4875c84ab125c2428493091a095221ac435195505e60bb817887671634369430589020c121d2c05b07490dae2db85d280db128c036419382023b3a04dc19301350296290836a80430054107802101490c162448792835f335c2a9405d815601720c1c3b3036206bc0c18f3d060a3db42418491057e087c24a4491860a0ecc0c18f6d043e1242241c3b303063db439f8483060912be0518eb8892b1dbc1e5876a89231dfc1e5877a860b125418282bd057e1cc2182c30509220f343bd4305892a0c143784495836206bc0c18f3d0ed21d54168873689233da40c1448b849635a21d9c1b1035e060c79e83b28907087c1e5874288b7094c29e853e844f083c110418388b6089c0d881af05b20b8c0c181a30e41116e11381b1035e1e1415f82d70eea068c39642278e8e1ce40d881af044e0b6c15981370e35089e11387388847065439e43b38766108c39b82dd0e3d108e16282c70e350ece398875505961c72182c2bf0dd90bf62b485a8844f0b0c39b41838e721e1416687688043008410d82190306089c1dc83cf0de9089e37c83bb0f39060e056852903050086010880d044e0bf2010c0210442089c3a787510772398c3a5422780420f2c3a8402180420ecc113874f079a0c12113c995044d0ece1d9874f0c36) (ReplayFast.packedGroup 6 0x1f1c14788610856107414488708e6f227c214870f0e6d225645288af083e22d2436c1df043e390c38b804118151cde0db87c107a61cdc43682911129246e79584d6922b30445b647b78ace15b424247178f6e1c5c72449119d1a37ac1058d46921f05b476e48ffa01e2d9c10b48fd810e1902327d0050c9e1a72056c5290159238e4718cdf068a3332471c353068e39ba3a9c8e304121d4a471c8e31bdd02b605682168b831704242488b8782222a32dcd0f0cb6370a47bc203041236da3a6c74d1ba923d62dc865091e7033c12048ed94f6109c53445058a0a34d2047c0b5011d23ae03988e9842a2ea2471c2031b7523660ec84ae91af0fdc76548cd87f20d7a430c41d0856218239ac0cf047d10a6214873490131aec0e29024900f0f3c1e587f68d7307641d542c3930e0b0c4db42e18d72280417088e48ffb081c6a946b985aa0b4c47946b38796112c52042c993ba0b2450f42458d66083435c40bf817e09123ecc3cf0ff9100620083cd076e201a200c4011011059e3ec8166848b091473a83971a75232e28c821691730f2c1dc89a083d334040f443dd87ba14da454c8a904ca092c71948a99bc6093c6e348a78ba2173c38e489b965a0eba444c883083e222244cc3c1127120060b98800912f0ebc7a043df878a0f1c1ef4415882a227a2ddc5bb087d223e2fe85ef0b4509f617680cf04f91cae2fc872a8f730edc4a940cf819e1ee243ac81f0a2117362e68df690e71c4c04c48679366219421089aa8edb277c2a485a581a6033c3b6823a89e718442d244ef89de13ca385c4ef0a4a1c2a42ec9b3076e268a42ac29b1705214639d82e385c60b5c4cb484d85da15fc255484b8a22184440f85a290630e5c1be8d42905720ac0e2482f876e35f2416c6110bad1c76176871c8293351c0a48d9e9057269476048298be2179c2d1472f8bf217cc2aa81d88ccb184439743bf877e1992413c1d90761207e25885d10956143a405c263049635fa1c2c80b070a37741c48d02870b0e041c28d08901734146ed839b1bcd20060b5815680130d2c004479d8ef622e239dc73b0f39104626584108d9b0d04366477b85a21dea3cfc4eb0f3d181e0c18606860b123c18247ff8a12141c3fcc183090913260e084c880d70bdc0354363884e0d8a1bcce4506f2393a3ecc3bb079a209444c842714891f5e696837f1c9d1f3613182651b21070e0e18e710722352a3dbc38f06f2394a398c1830e611ea63d487b705aa0b6c469477784ca093c6e5472d8eee1cb23dbc99105c2239a3d4c90b143e0b4c4db45dd96d21772391c72313211dbe14a8894851b0a3414487a88e071dbc3db83951a5106de0db8702851f0a3c431828910e50a3e147829512f51f1e7ea8289052a21b23dcc0d303091ede3b78e468f6722142128a0e8f63124420b473189c61cc2214ca8f085221fa3c9c8cf131a0b6c4cf472d8f26219c3964515960621445c18940870f1424309851501320e1a3d7c84d12c60a6c49e47438c2607040d481ad0e851c5638a85fa8f4f248c3d389168f571a3c5ba479d8f3a2d244a1463d8af2039a199c63d04c60cca397c5790e5e173c2fd47a581160234013479b9236247a086c10d0bc11e663cc879b0f4a21323d3c2db116d1d062dc87408f4b1e6c21289568f4717cc2ec47a185d223723cfc4b30a260c2c2db800f04591e7616a82d311911e6e3cc841d0856212a3ccc849129210844a347978a6e146c28e80148f2b117426843b38766253467b44c9835213222a0c91f0a82247229fc09f014214fa392c51d0e49127e24f86ec8f27219c69d42499e5a0fcc124478d9a1208046de478b840e07ec68f47899ba2081c696478782e6020424c47858e76233416c88d885f7060c17d815a85970b2c46647818b5a07ec604477f97c6049a3bec987076e26123bdc2bf05ae232a2d3c5090a0e14d42bc85a70b9e1a1209dc2b902761b0c15a47798ef234740fd8d068ef308041038dba8eef0e541bd838d1a6d1dd61ae8bbc8ee7005c19647138b0a1c4a3b7c38d072234ba3b6c2eb03091d6e104875a8ecf1d9c656476b8bde180429b474b8e9636d23a7c2090e9d1da625186ec8ecf07ec65b47658bd240523b1c48706591d860ff820b1a411b3625186cc8ebf08241018ca08eb7080c6df46cd805e1b320f4c1e90402081c6e046b98d72341a3acc35319491d5e19c833b19551d563aa8e7f06a6336a3aac339067633a23a9c1fb1c3d1d4618e80268e9f080c6d8474d83f6385a3a5c1fb1bfd1d2627a81f28d671acc6f742059a1608146df4747994e082c64241a7834e0b5c17182cb13c11d0e0e987388e83184c2ea473d8e6e2254436829110fd1cee16882dd05be23aa39cc5070a12026438e4737960e0a3c14d89cc8e6b22145f48a1c885310a4444458782f63ae22c1c5870b051cce22e82848e6313e424244c7807e131a395c5f10e551cbe2bc85a28b03184c2c085fa8e5b0de46a145e181161782395c4f908b9170e47a88b1112610a445541438b86050a286c4b106261432393c699012d1c9628d870a8e0f005c383458181b20cac2c085148e470edc4c7472188fa1a1a2c9cd490b26353238fc11719911c7622e85fa8e373384738834d1d1d1c666078b6c8e2b0e1c2c284848d9f1b3c50e471386361342030caad00c11c46020868a8e0727143818a1c8df7))))) (q (q (q (ReplayFast.packedGroup 6 0x35e1e687ec819714447b483690196035c11d822103b60d7c259804716ce403c07580208197032c06b823b054a144411081db06be12cc02388ff20ae02747d0423ba05a036c750882110ed034e11e823b01a63c9a411c1c103bd035e06b80c30809035e06b84049043077c30ac1cd0441035e25984fd0a22060c30a836909fa060c25985110c2a0c2428784eb01b606f41ff80d701f50b2e3ce89810596245a065c511019620840aa803f18763dd406d8c0b03060d7c25980fa904314447b680cb16ba20840de83689043032c61d80db0a2208fc7c5900f09661012085c10b100f0f2c362c3cd0fcd042e3f283cf12c1032e0af80f10a223db4110815f0a22036c0c186c5054a076c7528ea901f2027410b828518ba032c0f68709021603d401346c58442057c06d85111d4a3aa407c809d0d8a21dc42b8fad100e085c47f8527096607aa403c0ed01ea060c0e78211004e1f4c275850f09661c0a3e6c7cd04ae096c12c8d668f9b1f346eb82671abd115e2f4845682170744085805c8fdf117424281d903a60c5c26847e99b3a1f661bf8cfc8b97033c11c44138b962cd46b040af889e02ba18dc31b082506060c086011d711f5618b852507551f4e09a80808817111422688d08123087404840fb8e1218840ec8eb881bf109c2b980fb01be102a30ac6150c051cf623b873c8f8f0a94765889e8f870f1c1da83c910451bfe37f83cb079a20ea3cbc62107611e4e1758238819b0fec06683f08ecf1d9c1a2834719d512fe0aa84be815f112453940778472154415c405580ee015405740cd819a1012377c00b007a2d2a34fc3b10d3e1bba39ece9f079e0f2c40b45a78b4e1c522cdc6090b350d6644b8358820f122481881068e6731041e58cb48e131c2439e431386261ccc152477782ea05b40ab407980f240221a1c34311c51dce17581a68ecf33541a98e788e7b1f6441083b910651bfe41b83cf14f1188605386208d9f0ec4053822c8a7f2f8c0cd80b90a7e049a07cc5eb01f11a262f584d0813b17a404e45758aea275c2bb8a6a86870d441a1834f19a11986040849080cb131403246038132175a2e0cf8910ee15444f645ab903a0f3c52045a78be621ca164c66f15450b0e16182c905aa0af44f742c3858626422d2c5af136d157643b823d01fe049a273cd6304ce37ea22fc7771bee092c71e424f88be093c273445f9c72092c6f844578be217e42fe871488a33134005407d89d601f221cc5a504790de606c848486d3201c22b43258eba217c14d898e855f055437242919e2a334c1cf8c80851713d4157845f06d100ee145803b0872077a145c28b007603c41bc428b8aba184c01d8ed5043e060c01d855d08a214242838325051639943ed83d305210a2e1af828b0aba00ec0c185a708a3114405f45a78a12141c192828c8517114401d8113043e14ac2d3835f0515169e6988d2918fe34442508031009e131448d455d8aba14d401d8ed50b4d157601d85ab0b4e157430d86888b4f16ac10f85a7065516ae01d8b0d043e169c1af8949079a1f822d3c8510f0912d62ca85971aa90de6095803a85230de43ae8991052225ea1bcc6cf05120a5c4ea432588ba3d52092c66102490a36146832486e301dc2d54325864a1d72195c3c507921f92192c97905222632141c6030b81070e34c8f5c80d3032c1b8403b83860a0c034803b0c36060c21885a6807701a430d828308f20de40e1835f0a663ef401d84b503bd00ee5fd81e50306144c275884d06560c941f1803b0ecd0a0e39e835f0386077c25a806906f2186c10f81830a0e0a0c37f473d86be070c29981df096a0de40c181e517f6144c275873d06560c941f187048e7b0d7c1bc821f0e1e1bfe3e083c90e790a0e22e8b8905051a26197895b0dce1dac34483e28d271a4c37f8c890692320237fc34b06aa34f20e1c1c3017d0de60e18702858302943b9428b8dfe0b020e1c069043e3dc404a406983861e4c1bc806906be238c14541a7834e1eaa145cfd50f8e21fc14589c08f2715fc811476f83061e5a195ceb90d7202ac1954767925221223afc75f0ecd0e761ce8cce8e0b1f0c360c9350ede1d72253c2651c950ef63e987ef0fa90b861708792838701a41af83790386238c38241c386f20d7c034821f0386238c25383bd010e351a1dec80510360a6c3e241c386be077c0e18533043e010436041c3877a01a40e147c38f8627fa1dec3bd00d2238a1dec1df06f20d7c39e8041043e1d942ee83bd0f67147c7b3437980d20de472283911a590de60ef8069043e010460583788d83024c7b38fae877b1b0445183bd0536222c3e246c18d8227ea3c3c7bf079a157a3a6c17b0f0d1cde3ef87e905361ef221bc4370b9e03643ff455f8e6e1d342af88848e9b0a6414a8a1c8e6f1d744c8829b10c5157e14b88ac836f1f041e681b6897f03b40a98003004d10a61f684be851f23dc3a640698852185c03481830dba408c1af884d09d615f40ef841d051e16a482081ea8853087c1af873700d2087c1af81df096a0ecc70e8429113e14d4299855f0a0e1ecc4368a3b10e2410438148719c3a060c15f89e3178616e438a486d885a21861e6881a8abf0d7c10f83b31c3a10a43d982d90abd1ece3e283cd1121157e521842d147901a610f886d06be1cdc81180690afa0a3c20ec55f0f6610ac20e8882851f) (q (ReplayFast.packedGroup 6 0x5160c180b5011602340cb828700ee0a9424c86d70cb204e47f181450dc20ffa0a2c21f0a2201dc0de83d9050a17a4776844709061d4c224407183ba0b8c11282a1043202dc05a8611043e303c03884390d86036c0e44071981e1dfc03881450b723cf45148f02828b05142db882c8eff02dc05a857508bd089617181dd03b6086405b822500ee0a9413986991f2a087c04b80430efe0d7c3c1c93305a60b4408880f28eff0d0c1af85d59232263416b88ce88670f2c4c94305860a2642112c077054a117c37e8225145205cc21985d48ee301cc7ce47638aa61cca0c9c21f05ae064a3b0c2d711c11d164a5872187962522303c31d0c0d055e0cb863502ad1aae65581171ac5093e127835319523d44659424f849e3a4a343c077043e0ecc0b18f0d0e1904461e283c712c1016602c81108cf314bc376463984e6066c0c2433580ee087c19a462596b624fa303c49113a10dce05080a30ec60dca233c79d025a119c165460380ee087c44983cb112116fe31c8fa28a971034265854b0b1513d6100820d173107e60e28c6c81c3172c43b8551091e03820bcc3d91f760cb2003c0071f6901ee03d817909ea07e22bacadb0dfa123c21c445f85c606f422f4523835a016c013445f9e7a0b2a163c2c7125d093e6f981ff1c4106fe0e081a91f2e3b4c343419b80f60ab480c873480ef093c03b4193820619e420f81be82072b2c48440f391e20f2c477407780ee0d7c081845f025603cc0cd8fd9121e064c29180770686237447a82e0820701dc1af810285c71cec171410388be040c079812100ee066c1a184c70e4e2ffc2ba42dd85ba22f416989368207066c78e807702060d0c2ba459b9232260c15f898c8aeb237479882e085bb0b4416e88e48a7f14fc65d8345197114fe1a983471c610b8e17187a68837202c20d4467925e0b1c45d445f830614fa0f9c2ab1e0507c60f881f3002e1d8a182c2d711a50a8e7a68217015a2ce2081c12702060c142ae412f825e087c399412d90c60b2a05dc921123e0f4448c40778546010c05d819b00ee04b4081845f043221ca22fc2a3033601dc096810302fa05cc10c8ec70e42077a151c19b00ee2f8c096407780ee093e078819b0c0e049a03bc07701e604840cd8183049e2ffc393853e849f060c03b80f3024214fc12782a2887722e442e42a383361c9c17582ca849f0a8c54981dd049e117c23388208817102c35541f79f82149c0fb85bf0875125e47782d713f503fe28884fd0c0501de24b819b0306010c3128073024e03fc7ab8f1d020a0a8c0618077037a0acc165407780ee1572286c20d1a150816665850d04091506259900e8a1b1d8466544979eae3792224c54111090cc66fc837d1bd1058e0b187b912c10a8e1fc812b05460fe425b819b1d8e1dfa151c3f9096e066c78e812701fe0404198849706620fe478e82a31dfa12dc2cd42a386620a8c1fc8a93015e3d5c0cd8f1d020a049c07f89df043e18cc28681dd0ae90cc615183f903363c7409380ff02020c241f985690ace3b147ba83311e5e060c3d243319eae066c78e8105024e03fc4ef8ebb066212dc10f81dd0fbe11242bac5750db7234c4c882d7123d15d63a286db0ae91d1650d89610e530b5c48446db8a0624f416988c28aeb37d46d382511c75112610f84491436258416b884c8893066c22487290c4a0ee447c8f0f03b23d9a224c19b089215d43d68f0f03b23d9c31246ab8fa611244d6457588920ee452642a387f2066c093810101fe3c7425b86ab092e1aac2ba82a30e761d72355c57507f23d5c0cd8f1d020a049c07f89df020215a43558fad1e5e1e943c18771057e1d12355c5750ad2087c1e58a2112ce0b5c48644979e5e1e9424b859b854615ba2bac59b07f212dc18483cb0b1a3d5c0cd8f1d020a049c07f89df050e155c2b78efd03ba15d22cdc3f91eae066c78e8105024e03fc4ef8309050e0fcc2ab8ec503ba0f2c2bac58d03363d5c78e81051d76087c2ba859b083e28440c186250d56240416b89588d57022c797459b8b361b6c3558473132626bc2228f3e9013117c1c688a88fd707fc69247b1a062202437047138a3a1c4a1f4c01f07d21ec23cac96512aa1faa3c2c5090a0e1e5439c42e385c61e123efc4fd0b16207a3c9c86f0fbd1b0e3c986c2855f025401f82ae86f312ac1bc4885922e3be448f486f913224f23fac86f110116963fa875c888f111c2d247f787760f344d047d38816234a344cea50fa516be2f48688888f16bc22289b0815f02bc483890b088e240a3fac7f7083e1fd2441c167049d1fce1db87f290ff0f343d44827862e209a436c331054921364828908894f095c253473985da1ce2363c86d0d8d20c67d987cc8e6730d439940af889a02ba347c39310611616426868e8637161418d44798c3211e236cc1b10db11ce6309873885f7065c17d46f9835a1be213cc1b104f1114e143845290f323a411d487383be2f541ae48718f9a21dc750486d853621e23c6c3190f2d1e2e3c5878c8cc305cc0bd866090c70b743ce82c511b5217e0ed80ad044121460078e7a909b0b4416282df13c11f4e3e9883781ea03b4013483382b604cc09c83f09043208416e82d31279208646182d111cd1fb63108eb88703081c68c81fb0702346a276c4ed16fe3dca145cc3b012a3e2c120423b851617ea075c89b0159) (ReplayFast.packedGroup 6 0x23820fcc21f03f10a4e061835e84df08241038d14848f13ac1b742278a5e374a09ec18d1f9d01463ae891f00a22472082c13f1e4d03a62f482750d85023e34c807304e6170203cc6cf205101b6123806589d216ca000c06d022a3b9c00040058732373c0028e011c7e128c03c8cbd005e0d4c02780651a4e02cc74c86ed0c5214ac32e8227200901961cc8dcf1c7e001470084c5197a0d4c25180650a56135c49686bf041e19342ff820903f6023c72040659c7e32f40748d830732373c0028e01005e00fc027807909460414107806503f61a2c707410580f20882074c3991b9e38fc0028e01098a32f41a98079094603a423086290c62197435f90050c5a135a074ccbd022e38e203cce3f00f20d3c71c40799c7202c40028e011c7e13141cc8dcf09462ee465e802f009e017c31886bf09b20e9c2c680791c59023e5148e0e800b00141088e0f0732373c0fd800503b638b40e685a90d95014e25185ff068217b2002c0051a4e0e646e7805303fa383c0e28e37071238f2029ccbd03b638b404783991b9e38fc2ff864b0c5e299c029408f800a112469340539c6a0e947a6832f073500160298cbd1c7e0e646e78bb901d2041435686470c461924333864b0c5e191430f802f0946023c6c180050f2238d40ed8bd51c5a09ac08a884305ae0a72082c1bd011f023c48a40e9873203a40ed8ea081d3051c71f83991b9e014c65e800502a61bf41378e0f03f6076c71680e917aa244c71a813d0526210a074c5150f5615fc2794005997a38fc6c18005022a076c71640539c7e0e6408980531b0606f40748147197a00161cc8dcf000a1ab2074c0770129014e03b809501d200fc71f81ad07322ee40ca815300a609bc013806f0d3204140908e390b5220c471685970eb903a603b80e918210e6e25280008733030c719839b1a4e2d7472083991c790e6e0618e33073638f2260c0b30cf1071e0ee81c6894b046c71c4449816632f2002cec90009050610f8140888f184c29b424193120fa43a841d1804e0744120409b81360bc221fc69f1e0110e62f4850a886730ec11f440b8b7217620e7c1cf044106ae2ce82a482bb06ac11081d7119504d60ae8135029d100e15f8982821b060c0868ea886c717e430080f9103e07ca028c84300a224841b1891680a3087c3ee884300a2245a1f5c77902890f961f585970b2a37ea1ebc07700b2067e176888f0549050e16982d1060901f6159814300f905160af814506090426084819f10790c16084883d060a230c0ce846f118a042441e8077079e1f420cfcb0d07c904261f288bb021223040cf85570806231c81083d688070634213857305363f3a0cfc19f07af0f5c3e8419f8212230410f819f1dda40844628f750bde231c45d807911921444213829b09fe396a1ebcf9b079e2312084c40b118a186c77687d1080622f41eb8109077622fa205c3d7080622f408483b9117d042618a81090caa0ec2201c3c7118a087c1e487d087af0f941eb88bf0bd63bb41dd87d087cb0c1446143d78bd60f5c77687d087af147c294856080a3014477f430587960f34462821f0fa10b0e51c8ef913f90ac627584c080f709c4158807b09e218da127c0771dda1c3205dc21f0175050649f8077043e05044954225871e2f3a0f9c5eb0f4500d601a81b8838f075c01d41798a5a1c541f8415792961f841eb894881c34014666404b8612012a047c077011d016603c8059043e144402ec2ab1059016603c81f302ae065c02c807900ba0d7c810812e80bb01740ab81530116065c10c805900f20a840ee80b501c215d413782c306be20242cd405980ba055c0cb80590172027c31a8be30806053a02cc05d00f2055c7de804700ee065c150821f0116054c0c180b50dae031c2488059159a0d743b1415780f220a478182e282930f9405741338bd2129203cc13300ba01dc10f8be30c6a076c10c82a50292144406d8157032e3e642018f6d0172027c03c897d1f1631740bc8775004612cc7f341578266087c0a480db0a2201dc152805d0432076c31a8be310a225f47938c5d013a0a120a4c13300ba18d45f18149032e100c05c809f029f060c41b41498bb60b8a099c18300ba00fc03b8719098e022c03b81330dad04460888744828b053c0a4413389320a92038cef91265017602e813303ba05140ab835f06ba01c40de835f0c6a087c18385db07fe403c79386e080e33e540c18077043e0c1c21d831700e207cc56686f309d612ba0abc1571f2a087c127878300ee087c36481c70afa0892127c15710421b6a0a2c05d026608640ed81dd1f2a055c31a8be3028a01dc143821f060a104c205824e860b02742db843f07ca20b43d8903c828b3e540a2424f9df210ca0a2c157050e2084182814483f3143c27588d8836b07e40da4145916e2214226891e826701740ab82e280e30a9426a848280bb01dc10f807100ba076c09982a50bb602744254133830602d4045808d032e087c24c86d70cb204cc2ed809d01b62e6a02ec071032e07740ed8219016a0514150824f00b90b0e3c087aa849f172c21c81370b7a15d415c405d80ba1bf409b8fe280bb06f40a290210306087c288808d03460b0c0b985df0272111c127805d0a761e6a127c59b049e0442161c1a3037a05148108183043e1444045808d00ee1b5c24887ab05861d4c112c3cb10cd))) (q (ReplayFast.packedGroup 6 0x191c1e7844080fb075c6b3406d84563672034c0b306a21b42028c0690a1201b4185800f043625f42998011001a00dc77880510c2601f40ef81c10e8606a40ea85cf015203e203ec0690a1201b4185800f043625f42998011001a0144283818303b601f406c87390f0a08fc087832681b31424185800f12fa01f4299800d0a0e184c10f818302120c9c0c3857901b104262848ef10a0e184c10f818308ae0424342816f02fa3aec12482a48213173c79680d99f5e3b54152407d8a66142418580110c2603643618109056601f43fd41098a66142428381830c7a142418580110472003401b8ef1054a04240c1886d1eae16041d841098b9e03e60af845e81b3142418580110a0e184c0c187390e3a08fc3cf858680db01a40288177043614cc0ed81dd03a61424283861300da042446e82eb0b721cb407c813b01b220aa084c3e309960ba409682cb0f3a0b1c08441d38a12141c309806d02be3aa424480f101da08fc43b82a503a613b42c685690b5a1d9c3c0858f08b614fa11fc489030611747dd82e9047d074e0788f6d043e21dc15285691012067e3f883cd1331062e79780f11e39061e28485070c26134403641778a0e14240bb818b030e0144381821f07921f6a0c3c533030d062e02880690e06141c28481770a660a340c3c743007505de0c185790ad2062a07cc5090a0e060c22e87a080d30d7c0618069043614cc1ae817703bd01a629980f907f20c24028821b03b60d74034809d05d101a62838509043e060c31e8f9b0c263dcc03480f100da0c5c200877b068101a628485070c26060c0cf82a500d21ce422e871d050a0c5c2db8b730e9905e6059849e81f303e410d853306ba05de3a18bd4820f184c0c18f4100b60be428f871d0436075207cc5070306142431e80f906123acc0288613043614cc1ae85a7086e041c18b87ff0a5a0ffa083c5330c2610dc0838f6902ee152c1ff41778c26087c1748f730a9e0fac0de87f70b49041e28485070c26060c39c871d0b6e041c1ff40f9861214247598507030618f40d481c105da21b40ef4051843e0254028817702de03e40ad40cd865a0d72028c533043e025461d85090a0e184c0c1863d00a22764066840509360ff40c388a702f2108c15240cd80a22764283821f0306142431e80950d2e184c13f803f106e03c40368c0b09121ed410d81d3055e0a9445380cc83a7087c04a8f6d03be074c5ea83ab1f5d0146028835e830f087c61d85090a0e184c0c1840509360ff43db82a302f1014610f80950086061c37282fb00a20c6e078838885f7060c1c3831b07ea151a028c21f0086061c37286f100e602547c585070306142431e8f6d0c261c1c0368547114e122413f87ef18ba220c3918051057e1df20c3c21f0de201bc039809509b61ed428381830a1218f47b68c3b0c26061c0b58155032a01b42448f3507e20ffc2ab88a70b9e10dc06985fb0dd62d7442b857105f6059c23942fb89061d747e787228547184c2db84c9007501b60c187b700d909e676682790e1d02b67a680ad1cda0a8a173ce2503f637e2157c04502aa1a6408782a484ff1c440ee809501e20b9c7bf8edb1f9616a401f809300ea011415780950902030c1fd8857021e033435d81d71e9e17c413f42e7812a03c401f809300ea01141578fcb16ba3dfc24080c307f60b9c7de8f490bce3d3c819810f054a215c38b42e79f9601141578b5d05ce07742d442e781863f2c1fd85db1efe1204173810f081e0bec2c280c30eba0d6c25d42e78bb61c3424180cd05be4094162887d13e6109c4f542558cea19f433b865d0c620e0a0e8c3f917b5064e7c281f3098501160c98ba500160e940d481d103ba0e345578c63175a2f1c62c83470089074607c8b3703a20e942fb85ef0bae3e4a0e8c0b103262d2c00583a5035217dc2f785d3075207441738ab883a3064c1c7800a832705bc2f78ec307d200e41d381d117fe03e41d2817d0bee17f41fa83070832155420b809500ee093c12a84df11b2064a20cc17d05da1ba415243e98bde05bc76189d9074e0e9401c817d0bee17bc2fe83f5082e174c44f80f10ee50e9e1d2888e83a306a40e081d081f30e9c3b5902d043e0e9407c82eb05da20c42da43a985d616121d3c21f074a05f42f782ed0bfa168c15286e901290e967e588cd00720fe45a5800b02fa17bc0b785fd08a20e941fb83e1082e3b0c1d382d108390e9e0be82eb0dd223721d2c3f90ddd0e6e3b58b3687333ad47d1436f9e3a1c02166c585059a0dba1c4c1951e3a056a1b7c99712460afc4c542cd8b8a1eac16682d913010d061a087e5076e1f8a1a0c3bb079a254217dc1370b820aca0f6c1ed04410bd610881de83f300ec0e8c0c303bd03e62fe818b166d020607f86350102087c60280db0a1e13ac77780cd0186087c0c18c0501b607e417a835d1e8201640ef408181f202740c180ff043e0ea42f18c052052403c1af83090cc20fa42bd841901021d4207fc0ff016e0d0417a80b501f2060c10f85e7043228a41b780db05f60d7c1ae8309074a19440e842fb83ae086451481830712154c2578f67063208b481282fb007e12fc77942fb8f9a0bec16543899e820d721b7c34116ba077a1a0c2f500b103fe0c1821f180a03fa0e8c0cf11e6074413b869885af0ee415f89e8853b01dc10f833711c20a6c00341938326) (q (ReplayFast.packedGroup 6 0x38a100cfa50072049c447889e83c300c40f041e38a5e05e20f0c00b008600d40b7812f0e7906de1cb8ab881cf1b1c3fa889c806b00d4022817d02de049c01a81b705d60bb402f82a501ce0b320dbc8590015039e2fe80e681530bac1664035865e06a401a86e3015206dc42d8acf166e14ac57881e1158e128c346811e83c306dc07c800a836f1b8c1cd40a98dc62cdc37181a9001607041cd84b3015241240ef40a9806a0cbc00586e3073614ac0ee80a90283014408740a9816600ac0d480a90ed20dfc61140a986fe2cea01ac6e307362a143718039156a00c419782ed10b62a5459b852b01521afc3268035151a07747ec8fd7036e2a6201ac4a303fa00d2054c1a9023e0fbc2518597151a077454c40318bde10c2005c1410062216c00581a906162d2c582804515e22b3c0fd80a88017002c0f0804507222a120f0c03100160e44582405f904606a2018c141001606a417582ed10b607740e38b37016201dc0f08031156a2a6454a84a1098a08045d28a85152e0114121826d05522a2c4de8869017a0d1414d822f04661362018c00b028207740e38b37016201dc0f0885b05e606a40d28031009e080c5e58b87069a190410081e300be2e9456a862917420114517861c8407002c0a0885b03ba071c59b80b100ee06a402781e105022e5c1008ba515e201140d482eb05da08a45cb41e190b606a417582ed040608945cb8bcb03c23f4c7e58b7b04532c6c5d8811504da0aa44344225861e06a2101c1a905d60bb454c8a9503c23f4c5bd8a9704da0aa449241419efa08a40ee81c7166e02c410182ed044a2a640a0807700162e9429782b2844b01dc05881a9098a002c25082ed0062013c1a6805f0c621afc26c858d03c20892159c1a9098a12841768ab9179e0bec1a681e10b1a0e62101c00b03520c445d2820315720bec018804f069a16fa101c4a103520bac17782b3150a3f8c1018a9486230bac17784f508f612e2114c22906170e4400542fb835240045d942298452011458242f985f208240fd8d7685f335941018d5a85470a8c4ed42f199ca3a4c1aa8e8c8297052c672402d809e00b42c882f0805b0d5401642f19e521a72174c41f08d10b2e0208b18858f3264182417986a605e2084ccb106a60422159c031069a140c37642af8412358a151c209040636e2142cc7b041a32b2141c3b30afa1e62135c08b02a6126436b4249872e08fe1c98d4e82c7058c10f8340840b015c102423986fa0e4c74341bf97fe1532082c1830209006e00d81be81d317e40744059843e0162115c0e5062507ae0d9838083ab00fc25f41d383060a0a0e5c1970bc1070e1e5882e837f00343c64191808a070a0c3c3cf0776289a0c0c5b90ce5040e08183cb076e23ea0bfc4350eae1d620bbc1771c9a0cec663417786720d4c6604059827601dc8078c0509660d0c0bf80590b5208640e2870503d505b67c881de80b304ec42d8058827712c4807412d8966091c46c410f89663fe2084cc9b068a325204dc52501360eac18f8323095e0ebc0848107044104262928181013611f424684870cca144a04dc52501363ae40b6817b024e14941d5831f0faa0d0c23e8eb902da043c0848ec717c90426084835306fe3372084c37f1d05026e2928eb902da05ec0938109050e1f5425783ab063e04b409d809b02ee182430589fa82ef28ec30789fe8137149475c816d02f6049c08482870faa12bc1d5830d063e04b409d8177079a28ec44889fb154619bc04d4177850e206c3e288171546182434a86690136201209dc5251d7205b41d5830d095e1f542378ec30c0a04ec40d88050f8a2064551866f004904ee09d819105e219b434883cf11262a8c51f413b879e27f2096c813025a0f34515412d88de0f3c516410f88da227a084c5250756133c0ef41078c2e0f7206cc1ff1c3101f6791846b09f101b603680d91b2d01b664f807d1b5e01b408382471b39041e08387d881f312cc824407d9b5a01f407c8d9080fb36b4143852f00f9041e6d68107021214bc2598dae8213010c036852f021e36ba083cdad00fa03e60ee81db01f2359a03ecda51b5a01b46c8812b0b52165c08d88b080db01f46cb806d071e36ba03ec10719fa01f46bc806d1b5e086c0e2838b1b39041e03e8d79043e010c345407d80da36bc64f821f030614ac03e81d71ace36b40ff805306fa0e5c6cd8d9d19fa016c03a80431876009a03ecc9f0186359c07c8dac80db01f467e8c9f1b5a01b407c8b5d1acd01b603e8cfd043628a46bc8dad193e0d4c29981830a56075c0ed8d67094601b46cd84cf17aa1ce43e686ad0c8e188c1f78d911ace07ec1718b03032a06fa036cdad193e0d4c03e8cfd0a562c5435b861f06220e841d1806c80fb041c6b38dad193e00ac10f852b06a602cc03e8d73009e131402f86290c62197435f81cb07de0774135858d1b2204ac3e0407d80fa041e6d68c9f0a5603e405986cd1b36133c59183911b2e041c04187e8820f12cc0d684eb048e144c2998387020d03e66b980d91b2e03e402181090a5614bc6d784b3021f276426d851101b6143c07f8f69092603ee61d80fa821335cc05480d91b2e03e4021802f06a6128c37680b10d1607ec6bc40a986a6128c017804f16c602a480540f981b2365c1a984a3005e33f43f480b3072e1bb46d7852b048d03661c68da88153) (ReplayFast.packedGroup 6 0x6c6259824700ca06da0cdc21b048d05f6021807500b6133c0d684df0126072c2ef80b706e6086437c4017802e407a0b8c299141505761448844813b02742b4865e828b030c0e3409d9eda1e1c04e8857050e04d47c28474813b0a1c42b800b013a11d409ac1971f0e060c3d2813502bd03fe3088569055603fc2e9413b80a216c4094c051088d0466129820d1b6901f603e801480bf017c424410982120d2c1a48ce8821339dc1aa8cd2820b322c1048c7a81f7046438f40d584ba05c2069c00f002e007c11d8105208502ee2b48077054a09cc06a80fb03ba09d475180d3043e02c4100845901760a8c3c0875f09f6013c07ac74f0e9502ee10f80770ad20a9406981dd01aa02dc05a82730a92089432c8f95019e2db405d835f0e8902ee19781090b5a098c05d40d580ee15a40ee82a504ea034c10f8549036203542e884b10b9e04ec1178eed02fa07641ae83e30eea1de409440d5817e034e2a480f50c22167c06a823d01a6007c11640f583ba12dc03b8549054a0fcc1fc827301aa3b2c7ca85e70ba203d444f8ec7021903d603b830901ea04f60ab848305a21c3207ac0f501f60436122814481f702dc05a819b037503d61f580b7016a194411240d58ad23bb4139827503ba087c1f983f904323b2c10083630bb216e43a4837703760fac03b824f02ae0b4424140c58796157a011c56d004615240d884e3088d008e011815f208a0fdc1fc84e102be03d47c580c5002e3e2c11081ef06ea0352062c1ed0db1008e7b685490362008c7c5840b044208440f784850b5e1cf418b870880471524219400b8ba2173c258800b02fa06dc5b3400b8016057c138805107f20ac4011400b80a2150c0c18569018a05540a9803f01f602d40dd800b021a13f42c540fb818a00fc13c8b8100a2150c0c184b11eda03ea062c27900a2150c7b680c5027a30ec1f8840d07e60d5c39e413d818a09e45c085430bf23db40cb84af106610341f9835702dd03160628279170217e4257807700a209c42b885690aae3db40ae8803066e238414b813c82bb2e04257843a818b0144258900f043a09e45c082710a8615a4110825102ba23fc0e684cd0516215c7158dd11c22393c23980c51ca909e62a185f903061ed4270836d09d6132c1fb843f02bd09c60288543030612c42b48f6d201e09c4265836d063609e40af8fcb07f20a041418321063a05ba141c02d0e190a060af81830d11072e05a81ca84f317e40c1854309960db4258856906363db4028900f1f1609e41af83f9043a3ae4140831d03961c22140c9a70e1a055c1df82d684f3276414186c906860b1443589e684e3014415885f900a23db4138822109ee1c22138cf6d0ca607aa12ac18309c5055e60b8889084210b4509401380261ac2054c0a902ae0f4c1ea8960834b013c2628254819b0334811821f03061b7427580950d2e3ef423581a5087a07ae1ae816e834b3d9c75c83ab03aa0872066c0cd04e2185c2cf81a50962060c2b184e303d509c606684b10c2e167c0d28512819b185c10f818304e2276437886a51e5a1a5c3928f67019909c6299821f04e23d9c049803f080909c604a835f1f7a3eba043c087060905060a0824684db03fc4ec426b99920e5c63f425384de33fa128c1830442146482e414b993a052c645400b801609aa121c00b06c9023e005808e8327002c0c9407b801601ea11dc00b06e10436005810c8467002c31c419b8016066a117c00b06f108b600588788453002c11d41d580160752112c00b0e69033e00580ce8397002c0e54203801613ba100c00b10e907ae005866483c7002c39341e180161b7a0ddc00b0dad000e0058002836f002c34241a980161a6a0d2c00b09550616005827081a3002c06840c78016031a0bec00b0bf505e6005818482e3097c036416f82e21cca0adc74719c1049e2ef815a823f2f547658f4081c7010c60540bd8b2201b2054c15714121f9a035c27917a9017e14a8936808b0b742ea4039808e415a01ac035040e08346fe40359a1e08246ab403184ae090c12c8d5c805b0e140f5878a80530a642ac401187ca11546e8400b8022017c01a8037001500460ee8011001600d41fc817d0bde05bc2fe83f31d86105c01c8127113e15a4054401185d60bbc008802d006201140148c73041607fc57c8fe31739011655e802918e631bc2ff86470c4606a42628626806300b4101801100622ad4017802918d201ac02281b880d70bac177820b03fe2bc47f18b96808b192435a8c590b8e0e7c1298af1176201145b083fe80630044018806b150a00a40db406b805a00bc0d4804f098a080c1768039111e0d542c884d90d7a0a943178ee080630bb4022888f10d900b65a88a8d00620d4c0228aff16a206a45ac802d007100c65638b5916a206a40088a8d00522d4c01581e2805300d4269800a8023002c0d48029008607842958011158e2a345ac817916a100460f0800b008e003c01a817d0c0217bc0b785fd0a6e0044116803104010046014800b0086011c295806b0bde180429b885b002101ae0d48ac116362a2c0bc806c8023080c0058043005206a40d2801101c6094405e81bb0c8e1934311806b098a047c1a98abd154a2a5429e82f709ca190a035c00b008606a45788ab518462e5c02781fd00d5080e2518ff081c706a45688a97176205e400240118022)))) (q (q (ReplayFast.packedGroup 6 0x14cc29a821b00d5091e2888f69048e1c241d7822082ab01640b1815504e900c6018805304c609346e2426d87f204aa040c4ad0101099e139876c84b7087c50d8077043e29dc14d88aa84ab10ac77c424f912a29b4476423f911a095480b422f898a0d54203422984520e5c1ca8e5c845334cc1c98d2e842b0a5c44e417182e20c920ddc215045106c60d8806d04ca323a0d8c26304ce32ba0cdc1b10b0505061a880f881b715bc0d38545056d03363a98fe304890326651820919a502c606e8052810f120c07c406580ca021c1af80ab8686253a032c0b100a20b8c05880650a6a3d240b780b1028201944ec81830d0602ac05388370eed021e02880b080cb02c402880b1010e12cc2998535043e060c06d80cd0de21a5c7b38bfb03ca0d74032832d045e03240dd40db810e057a058c19b01b602c4127885f0e1108f600181210e31066e058873d01b7016405883d709620bfc06d82b10335036606c8e6083d71444005809483630e5c37d41ab824a0ec2050c19702ea027c050883702b106360c682c91ec9064623f848f09d61ae2062c0c504d9039e3e0833d0786039a0bec17d07a60f54455417d8f960f443e441538cb6082c3f5412d872e34d2040c4a919b101661af808100b2087c06d82ff040204b406181b106b9020610f80810a2101661eb8f930b9e016405d82b50016119a085c1630ec2040a07fc07710ad02a603b821f0b85027611f8d52805300740a3817c803b24fc0d5801d109e0a54490401d803a259c182809d005225a204ec01d12ce0c147b689610152018c085816301fe3e62014c0291f7a2582014c44b01510076182801d1e8e258200ec93f035600744b4809d109e06444ac8eff015219b4222869112ba054c204401d8c1206ac427819112b2109c00e86a90daa00a449041ab952601dc36289608323064442781ab12c23d1c182859912d20b6c49f41ab835606460f58111032207ae7a3862512423da44b08305127e0a5422680a99df202a44ac84210357213c03b880681533be423281ab129610ac054884e835711940c8c35d062a058a0bec93f028624820aac7f70fe5048e04a872c824301dc09181210321054e1ed84e081db121c160408f85220a2a037c70d04820eca001c03f02aa054c7a381eb04fe3e1c0c180f100060d741af81d507f20fd4183808f00ea01cc0be80ed0e12086c09d823d023e021c152875307b2059a001c03f02aa054c7a381eb1f0e060c0788003106e01bc03a82990e79000e0c180031f5e1e5c310825b035508f630b80cd0ede405a0f5cf87030603c409a857b000606ac11e81ea85331a0c0b7428b990e0e746724289898a101a0ffc41f1cd23ce417441fd8d5e07f40ff820b1a3d0a160ee81e8845b351422980f8844f27b42c241878792061a0b4c47d044d00860078020804715a4116401b8016008a00cc019003501ee0b4807a825b087c096408f82aa023a141c00d0c0d089e2448826844b08942d5406388ca0a0c10f8063078a11340794151844e3752031c3c5050611940b780630aa6087c1b186b280c70544232816f050604e4121819700060a242db84e10852018c246828485130f14141821f0d650a163d28f988507119439e813b079a112c1e2881c82cb3d3401d4151878a0f341e58445102a087c519411d8d521a9c31d863f023a05940a842818afa178a13dcfad043e008c3a04279822e014a082c105040e0a12010c01f00e6008213ac99100a20b644db413b830604ea138c26300a50986130825f1ac909b64a2885510ca0a5c45841fd9aa207f4711425d8242048c0bc425b959a1484292801484ab12dc2a4825484b315fc2ee424f8a820d7a11ec3ad0e160ec20e0c1c10ffa37e20e0c2090a1906de1578daa815301dc05440ed8e5e1fb2074c0770441021e17180ed03060d7c259851103ca019480881b701d20ad41664085810a021a0d6c5330e71066e46c816e8253147c094414d84b6096403640f9998a396472b814d1c0603e40e0835f06ba1f5c0d6819a838303e469680b31386053470181d71ba2070470880590f121f820e0cd2d01660e440fe8e450fae0c043f040f9829a380c07c89d91dae391207ccac51c22075c6e880f906be071c37881fb02fb0d043d9810a829b208c0a6837d1cb62d740a683610fad05360e081df1c9e3b6c0be814d1a5a0e440a08e44829b01040a6417d9c9e396c0158d2d097a3b6c07180f91d8d00ae015849d06a6130207cc35d06be0a4c0ef80f91cb60e5c696817d1dbd03e614981df06be0d74609819b0fae087c02180b71f2603e400582fd03c6080406d827b082108ee0ca80f11d7508b6308836a844b0f241e3883a843b27d41dd880483ef057c057878a812302d4037809083df099c6b241ed84c6099403641d980fe07dc59641b183be08640d841c79f3602c20ddc589054906c67a0840d023d03e610f826d0a2102c67b4851080a703e467a80b11b0a014c26d81bb1b11014e05880531b0903e66498d8d016602c46c28c13072e363c07c8d5f03be071c3668d8703360dfc6c4419b899e12cc275819b036211745ea41c7816236141cb8d8f0a560dfc0e340f9816236141cb80f91b1d071e1238d8881630e346c540539b1e030c6498d8d0a5e357c1cb8cf50086014c6c381df02fa0df46c4405380a61b340ff80b10d1635d20ddc37b1b15) (q (ReplayFast.packedGroup 6 0x3c1eb8f9f0ace1ea2009c0bf0082203446c84df0091003e00083d70aae3e7c1438077043e02fc00983cb078a180c0c1884106ba0c5c7868189089a221c450860f03fe003c4584013817e016402d801306ba0c5c786801500e2018c16983cb1f3e01dc10f886680e3087c1e58a1080c7016405f801306ba0c5c00a844d00020a1c77c40139f3e0004143821f0026018c12a893280b73e7c0008287043e108402d806300e1016e02c80bf06ba0c5c00a821f0796016c51082d30eb9016e00083d70ad20b8a00ac0bf00020f5c10f83cb03062434007c0150b3e16842b58565001d016605f800107ae155c143821f00b60f2c1e2801306ba3c3418680591201016e2168609031e02fc00083d70aae01040418f9f050e087c226846903fe047406e805b1e1a01c202dc3cb043e26aa02cc60901bd010602082e280930d7c1a18012808318d400083d70176009679884668027087c0288f9f02de1c8400983cb1f32125a009c21f0f1e087c1e58c03004a004c04680f305a62662012c21f0116125c3a2401398060f2c10f8745012e00942488012804b028c0cb86591781004e1e58a2b012e065c10f87450002300c1438603004a19b4331866b014605cc24c89cb0aee03f41118013134a0ebc05680d103b1004e30682e50ee225cc28b82bf00260aec4f14001843e3e7c000816f022224cc05180411f32022c10c8f9d00920f2c1e382bf13c63e2c16c8a3c80933e7c0008045009201640cf80f880b3012400080451f3e05bc0208f990116023410f807700b201f47a6825900b501f60248001008a3e7c0b780411f32022c046821f0f1e01dc0d781390486126402dc3df01f101667cf800102de01047cc821f0f1e01dc0e5857d08ea0c841ef81768093087c03b8f9f000201141e288ab02de01047cc808b011a1e3c054842514ca072c2be83211311010610f8f9f000224cc0888041008a0f1439440419f3e087c000811107960f1c24b4001843e000402d804100fa012416580971ece17cc32888d50002016c0208049059601f404b8f670be619447cf83cb11bd01261ae807d062a0c6460980a302d2000402d8041009201647cf8077043e065c04587a50bbe086437c827d018e033c3b881a301fe014c07c868702ae269c28183cb057e03ec43d407d80b601240008c131f3e087c003829d014a075c043807d01f1021e045809e80b70d7405883150146000402d8049182601647cf80770432077c3b88bd5016e0d7c02184df060e078c25788d90e5609dc2f981d10062031404340b180b602960008c0f00923e7c03b8b6d0161016e02d835c813f0a0c0e5407d9f3e01dc10f8337085a109c81a8bd280b7065c10c80010116023460981df016a133c02d85df0df10126000835d00fa065c046808b04320a4c0ef80b517aa0124291407d8002304c7cf821f181e030403e8041004e01d40858191095d01f6000835d182601640ef84cf06be010c26f8b1900fa16a2007c20311b1000602c816d18260004007801f0d42065c04f80bf014a05a40b8400180b200047cf814b045102fe7cf821f0215000610c8635182601647cf80a31f323e740b4816d017e16a41fc84b707e616ec0c980c3000207dc1824171802a16a20b6c2291f3e03120a9c325052a05c206cc0d91bad052e03b821f08760cdc14a88e0818b01dc10f80c4826f023437b40b39b4e0e5c67c4079826e20fc10f83cd0f75000603c80c3000101e622680af07e63f04167400184da0fe4114800108d6066c178888d02fa0f1c19a8028800308a413683f9000202cc1cb807881670fe4114800106fa02cc04481fd1a860bd40e240b388d60fe444680b2826f21041e5883e816708a442980018296369c6fa8d511d2602cc0004045808a014208ac16d02c901ae32d81530d010116035800d129e011408a827b05a2100a08ac919001a253c02282bd04f624c2035c00d00d63d6c08a406b843e01aa08ac21f043901e667c8d2f022a321a028c1ad13fa01e44a58051026e0afc4f240518356065c0c1812f011601440b781af03aa0d9a0d6c1ab0e79014602881ab9e8e01e44fe405180a20f3451c4051903227f40d58a411f2a01420d5c2d51335014651c85b7035627f4339805100c60b0a0d5c077112628e40548421050228b203cc07911e1040e10482071a7d02c603b821f053a040c19b80b10875063603b821f14ca22ac50d818d14ed067e1e2825a83234104238417f841605fa0bac24901c608e20b6c05913b10596006824682ab0b6452c4125801a1b9a087c42f1fb503b6006851080f30b4c4cd406b900a0f344fd40518d8201dc028806b10c228ea035c6c100ee014414b819e80a32a4c382403b889e3542006c03b001a0d7201dc06503063e6c02886dd0a6600340b7803b00d60ec40bd81ab082901ae00685331f3605bc1d8821f00ca060c02886dd01f204943c34051801a060c0c8816e8077003428f80790a610036028803b001a0554035821f180a0d7c289810f01da1a0c3788ea4801b0794032806b00190556035806500a207940aa800d9e820cb4006816c82ab00ec02881e50a6614d4602835f2022043c341817503a6069a035c03b062a071c10f816308020b440aa403b80763d3403281ad00ca059401dc06b00ca00ec0d6c03703bd01ae10d8183099e01ac5ea81ad096602aa035c4cf00ca) (ReplayFast.packedGroup 6 0xb8a006c001027600340008145002e00641ae8f4103f20d7c07f807d00861ba40ca810101bd00360c582e28003051400b835d06be006410d800100aa07c40358059018a029c0068245018e185c11f807b056d01ae09b835e80ab01ac02a807c80d702540a280170242016600c816280ab00040a2801706ba0d7c00c821b0086031400680a902c6021c04b82b9018e0332000c095028a005c1ae835f0032029c18e80011d96105c0b9816b02c6015402c806b0086000c06f406b828a016400b835f02b20fe408382a480b301f40904055828a005c00c8163014e000420b817b02d605cc1af805902760314006821b038a110c09b8055015e244403581170166011c0d4406b80f21a3c0448d5080ab029c0008ea9082d00060a28017003200340b18055012a076c389835f018a029c000830706120fd41f983e7023a041c0468073025201d4035407380e6057a02ac145002e0d74207831d06be006409d800d043601c403e8163029207f402a818502f20c2406e4095828a005c1ae835f0032086c0ef811f07e6025407c80a720460514000800d02c602342c8822d025a04dc06c4095828a029c81180170032025202cc0591f36005c00c813b001a041409180f305aa1e6a02cc059026e3e6c00b8019001a1d7c0b1405986be005e02c801701f60004295804506a60d3c006815b0169016600b852b008a147c7b380fb00020d4c1a2800d016a02840644017802e186c0b740178a56011407e8059000214ac0228353001a005c475875e802f146c000852b008a0ce41a9800d002e1d540bf8c82802f14740068329002e04c202cc3c9076a0162035c06b0b2231b204ac0950abe0f040a98325042a2202042c2570269000604280b100fa04940004085816205140068085008602643ad82e6810b051400680851cee08246ef408581620514006807d010a000c00081b700320cbc0978df904c60f82097c145001a1d6c1048ec10661049600c8f7102c502c600682491aa60e54749409d80ba0b8a000c52b008a02740008342813b0034674852b01620112042c52b010a01140928239068604bc00680e3013904962958085008a0034092412f8a560214022800d072e049667480b186a23a3a042c01903f200340a58125013a04bc04280a7028a04fc1cb837f046a397c7458205016104be092801903f23dc409f412586be00640fc800d00fa02a409780e3043604947b88239023e397c1f984530119052e00c81f9029601f4097823b1e81052e5868019027f003404e8145072e058c1bf82051d1504be006852b06ba011409780e307c504e61348052826f010c04c4135826a32fc0938cc906fa09ac0718cc2826b04d40268cc8826b0c0c1c78cbe80bb15a402e413385ea01da03dc17300f504a60068730824b086c0f0412180ca0a12083c00d202d03fe078812081fb003429b40fb801a3d6a062c00d12b5029e0068764810f0034083407f83321962011c0ff004501360768f69001500b628284b50b25002e006800b00ca03042d480c48017003400580c0804f003407e400b801a14442b48293001a144400584b101fa0804158900f004e0fe407d402780ca04ac09383eb005a0ff41ad840d0e190066094835f024a029c7ab86a30d063c74006851f00320c24183853712b604d401382b9034d009e03f8527165a3ccc0138087046e0fb40268132826b038c1b7412586be003409a81f51eb6147c2238a55026e03e409287af079a02c2092c51f001a29542238f5b03ea086c0a28137024a06d209ac00d1eb6147c0fa844714aa04d409bc157049e0b643864135801a0d7c0ee851f014e0434092cf670141029e05381250c26186c43f80a4814f04942f38135014e1a0c7fd81250c260b3209ac51f0032053a028c24b1af5008e02881870772008a097c23919d239fc19f82391d1d00060008174824f00040b2412380021e5208ec183048103fe00087c281fb00040f540e78002039a037c18300dd03ee000812281c7000407140f380021e4a00dc001003503be000825080ab000402a40df8306049a06ec183027d035e000861481a3000413f40cf8002073a065c00101ad031e0008166818b000406540c180021cf205fc0010dfd02ee00083688173000411240b7830608aa05ac001065502c600087368153000434b40a580020ef2051c0010e11028600086f0813f060c077409980021a2a04bc1830bbd025600087be8127000423b408d80022092045c1830131021e0c1849481070004049407d8002025203bc001044101c600081a080c700043e540278306009a02dc0010f79016600087e2809300043e7404180022012011c001102100760008816802b00043e4401380021eea007c0011071001e4078001801e065c00080b903060282000c01306ba003c7a38147043e00040b1801d06320f2c39f80148003004c1ae830d0082003c0098f4700ee087c19b88e10306000414383d703b6155c043802307960ee43068a45057e037c4f4800703020552011c557001e3d1c10f88e100020a1c011818d0ad20b6453c4023801e3d1c03b821f066e0004032828703860edc77c860f148e111422580df149e297401180068083003c00983190269004e0078f4700250056000800f000604da009c00f032e04bc02480011f8e0f5a007c001001e0f5c7cf8015002615b43d440158002))) (q (q (ReplayFast.packedGroup 6 0x1942c781b308b206e4325867b0ab6019400281db06860a240088074800b00140ed801f07f2025400681b308e6202c00a801906aa00bc1178077041e01840898012803f00140ed83f9012a00340d98473101600541aa8019051201dc1078033022e092c0204019801a098c2454015801a098c1258c90800b0254006826500090036006801507f2025403d800d0032005425b8549022a010c0d983f9003e0a840728f69003607cc26f8b1900b2026c05d401f801a005400c89df003e028200ac1b30062077c05481b3002a003400c8095106221c424785510ce227b415c8f19007100c600c823d008d0066018800d07f2025412b82710062003402683f9012a06cc0ed80190382098c64d8d6f1b4233ec6d5804f095201a200cc031003200341fc815f05c5006601a800d00620fe40af804d07e606cc7b485691f0a0064139829f0f8e01c402580d300ee01bc04081e8803300c42b48035001a01341fc81b3054a044c01b8045003201da022c15f03b60b1c04a822f04c633c46b6839f1ae100d6018800d009a0fe40d9810c806300c403281db00a600d474a8d55073e3a5a01ac065036600d4022805b19da32341cf8ce680b701941178d17072e3832022c0651a9a0114748405384ca0252023c1ed01290116705802b19c500c60068095024e00c402385a90366077c00480770152029c10782f510ee3e2436586d90a720a9c09a80f900ce00bc02286450c92195c35a81e71c32384c70b8e150b2218aa018c1b30062035402982690259008608a804303920082009c115008606cc009809900b500f67b480ae801b01dc107807900ca076c03f803d000e0cbc00685491d56277c33f8083054a16842cf81bb00c5020e0d981130dd2303c01981c080c706cc15180f500b613743af400d812a0194006823d03d900360d9800d0382041413788fd00c500f603f809500f2076c04380890a923aac2ae819d015e0cbc01e826301050226043807f012a01e403281db00ee07b47c4887701e2123c2a88f4504ba0ab410b81c905c5021e03f809500f2076c15280891d56031c30c80af065e00f41328086811301e403b807f054a01740b0809503da15242d0859f0cfe105c0dd835f012a06cc4a780ad06650206109823280ff01e40ed82a1053e003c13980950366019422c8077041e0204197803d04ca098c041823d010e163c82281b90c8a1974044808b1ed201fc39d408b91ae1c32044ce0501c239ba040c0af1ed202aa03fcea500fd01e603b81b303be00240e6809501023aac03c40879ce639e466a822f1c11020e6b58d950512325203cc079007a129a040c09500f7095c1384079812a1d9c12f8e6480eb34f464082891a250126024884880e73d1c04b405184c60142031c009006a041412982450da607042c8802680b71d4c3af811705f1015e1ae813d062a022a02acf6900160fe42ed4049823609e2022c081037100fe07280da806f2a4c043402d83da139a00ec927108d00661078032802f03ac0454011872e381a007c35f000f00741a1801d000e3f1c026803f001e00dc0e0400f809a00dc00b4007803a013400381dd001e005c0e0400f803a0134008800f0086004400381dd003a013437a81fb013200647124011800e077400e82090b5a010c04c804d00321d6a003c01d017e001c026822d041a00b4104801101a2053404a4041809a36046ae820b19e5007600e83cf008900760208049003a3da416c808c8093119404b4033809a0024082803300c209bc08c403f809a1a4c106800f82121c6a003c00f00ba00fc04a809d05a20b7c7de800680430084041400d809a040c006820d1bc1001e00383d3143d003e01f80490792003a024c3c7007f025c7b4808d05c20b647de89fe807700240ef403180aa375409c8e60804f01dc10784c5162100260eb80090092084403b400983b60022011c0310129002601d803f001201dc0538027004601f404f8f47075e0d640b7402380ee08440eb8009051e1d7c01183af0126046c3a9402380ee08440eb828f015200ec00483af017211e41ac80228077075c004811500ae076c03b80a9042204ac1478753075e00ec77480b880af0fe401fc1d703b6005403b8211007e0454147875f0ea6046c03e80f1002500fe0ed81d700ee084405485a9009a0a8c147875f0ea60d2c1af828c8013075c02680570ebe07a403a808300fa038c01f814708b20a8c17c80090ea5012602681e880770be43af8117012500563e680948027004c00a803b079a01ea01dc01500523da403982d900f100561e7801380b603247b480c100920054009807d01da022401d401580c63d1c00a40c980c600561e58014812b03247a38094819302547b482e2818f3aac56681be80c340140278060818b05ec13340c18092140403140bf828204d2000c001026502ee000810a817300040734029800200a205ac001017d02ce00080e88163000407740af80020442011c001004502a600080d6814f000406740a38002032a04bc0010181025600080ba8127000419b408d800202e2045c0010145021e000809280ef000403b40638002018a03dc0011155003e000800e80f300044434073800222ca035c1431281016604584f90ff10016125800480ab03541308dfc80331d7c1aa8752802f04141aa8244801b040c68140019f3604ec000800d0476) (ReplayFast.packedGroup 4 0x1ea2002c00502a1000e004800300e500260018007007a0b8a001c35f00120c1c00a80431e8e077404c81db0006004c04a85470122004402e800d0aca02c2006c00d001e02d2008c0030022005c00d80b6802f015c209401586be00240ed815f07ea01547a38077059a3f0400b401386360022006c00503de37f2004c35f0012025402a873a80130d7c0098009001a0b8c02181dd012a3da42b48071002203140f1400d802607740ed809d05c63da40064009802607740ed832f012a104c01681b100ee050c171820f004200240198846802702543198f1d002612dc0a1803f1ed2028c4104013816607743198cef02260cbc04a820f00fa06f42098143005a0b8c0b080331ed210e4790806b127624f2008c05708e5003e00285c90b99002600286ab022e00246ac864f00d9003600280571b6637b46f78ca70056341a004c0050d56045c05e40058022001404a8085001e092c0d981df04ae002400684631c5100460d98005012a003475083f90045003e12b80f8800b076c04a8005001e004411e80148023025400681b3002208f420d401180ca06cc22c8095002208f40178095001a06cc0288019002611ca008c00d069a0d541258e2e801f0014032808f000a003c0328230801f00140078010802701dc10781a5004e043c0304011800a)) (q (ReplayFast.packedGroup 2 0x1cec7938466800b003400280c300120d7c003851501f202bc70e8f69129d002604a80050186075c2d490411f960d7c003800901f204d470e80488013001c17e805f001e17d407b880100110016008803b009a00a428a80048023025417e8f230002089c39d400f803a29f40ae400d80ca000a004c0a507a6) (ReplayFast.packedGroup 1 0x28a930016000c0028f191ed604ac00081d71f960b8c21c85e5106a0092000c003000a3dac78c80950002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22986 : (runProg 6 (evenMask 217) (s22986,get4 s22986 0) p22986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h38 h40 h68 h84 h86 h88 h90 h96 h102 h104 h106 h108 h110 h116
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4836,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u30 Z1084 30),(R Z5716 u96 96),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6579,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3261 127),Z7331,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z244,(R Z5004 u96 96),Z244,Z244⟩,⟨Z1390,(R Z5943 u116 116),Z1390,Z1390⟩,⟨(R u113 Z2527 113),(R Z6721 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3647,(R (R Z7808 u108 108) u110 110),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z543 79),Z5180,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6106,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,Z6902,Z2768,Z2768⟩,Z4071⟩,⟨⟨(R u79 Z754 79),(R (R Z5521 u90 90) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1929 38),Z6290,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z3056 127),Z7105,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4544 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5750 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2249,(R Z6616 u110 110),Z2249,Z2249⟩,⟨Z3319,(R (R Z7483 u110 110) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z331 79),Z5044,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u84 Z1429 84),(R Z5995 u68 68),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2544 49),(R Z6749 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3732⟩,⟨⟨Z594,(R (R Z5337 u86 86) u90 90),Z594,Z594⟩,⟨Z1809,Z6164,Z1809,Z1809⟩,⟨(R u127 Z2846 127),(R Z6943 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4146 u96 96)⟩,⟨⟨(R Z810 u96 96),(R Z5562 u90 90),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1977,Z6402,Z1977,Z1977⟩,⟨Z3110,(R (R Z7164 u108 108) u116 116),Z3110,Z3110⟩,Z4678⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4918,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1287,Z5787,Z1287,Z1287⟩,⟨(R Z2345 u110 110),Z6668,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3465,Z7632,Z3465,Z3465⟩⟩,⟨⟨(R u1 Z421 1),(R Z5082 u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u30 Z1503 30),Z6030,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2596 49),(R Z6820 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3823⟩,⟨⟨(R u79 Z659 79),(R (R Z5371 u86 86) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1828,Z6210,Z1828,Z1828⟩,⟨(R u49 Z2932 49),(R Z7011 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4300 u86 86)⟩,⟨⟨Z917,(R Z5598 u96 96),Z917,Z917⟩,⟨(R u40 Z2039 40),Z6472,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3165 127),Z7200,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4738⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4973 u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1304,Z5855,Z1304,Z1304⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6696 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3561,Z7687,Z3561,Z3561⟩⟩,⟨⟨(R Z482 u42 42),Z5135,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u30 Z1519 30),Z6071,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2706 49),(R (R Z6876 u68 68) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3868⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z5412 u86 86),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1871,Z6242,Z1871,Z1871⟩,⟨(R Z2991 u42 42),(R Z7048 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩,(R Z4419 u90 90)⟩,⟨⟨Z1025,(R Z5662 u96 96),Z1025,Z1025⟩,⟨(R Z2105 u42 42),Z6540,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3242 63),Z7255,(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4789 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4855 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z1094 30),(R Z5729 u96 96),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2212,(R Z6584 u108 108),Z2212,Z2212⟩,⟨(R u63 Z3270 63),Z7361,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u38 Z267 38),(R Z5010 u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1395,(R Z5956 u68 68),Z1395,Z1395⟩,⟨(R u113 Z2531 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3703,(R Z7813 u110 110),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z551 79),Z5187,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u106 Z1753 106),Z6130,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2790,(R Z6913 u110 110),Z2790,Z2790⟩,Z4084⟩,⟨⟨(R u15 Z762 15),(R Z5529 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1933 38),Z6304,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z3063 127),Z7110,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4568⟩⟩,⟨⟨⟨Z35,Z4891,Z35,Z35⟩,⟨Z1247,Z5766,Z1247,Z1247⟩,⟨Z2259,Z6623,Z2259,Z2259⟩,⟨Z3351,Z7568,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z343 79),Z5049,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u30 Z1452 30),(R Z6000 u68 68),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2548 49),(R (R Z6760 u68 68) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3760⟩,⟨⟨(R Z614 u108 108),(R Z5342 u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1814,Z6172,Z1814,Z1814⟩,⟨(R u127 Z2852 127),Z6972,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4174⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5573 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2019,Z6420,Z2019,Z2019⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7169 u110 110),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,Z4688⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4942 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1292,Z5826,Z1292,Z1292⟩,⟨(R u38 Z2357 38),(R (R Z6675 u108 108) u110 110),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3493,Z7650,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z437 65),(R Z5087 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1507 30),Z6035,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2633 113),(R Z6827 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3843⟩,⟨⟨(R u30 Z688 30),(R Z5378 u86 86),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1832,(R Z6216 u108 108),Z1832,Z1832⟩,⟨(R u113 Z2947 113),(R (R Z7028 u108 108) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4330⟩,⟨⟨(R Z940 u20 20),(R Z5606 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z6480 u110 110),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u30 Z3195 30),(R Z7222 u108 108),(R u30 Z3195 30),(R u30 Z3195 30)⟩,Z4747⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4979,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1308,Z5859,Z1308,Z1308⟩,⟨Z2477,(R Z6702 u116 116),Z2477,Z2477⟩,⟨Z3613,(R Z7744 u110 110),Z3613,Z3613⟩⟩,⟨⟨Z486,(R Z5145 u96 96),Z486,Z486⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6083 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2731 113),(R (R Z6881 u68 68) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3883⟩,⟨⟨(R u79 Z742 79),(R Z5416 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,Z6254,Z1912,Z1912⟩,⟨(R u106 Z3003 106),Z7055,(R u106 Z3003 106),(R u106 Z3003 106)⟩,(R Z4470 u96 96)⟩,⟨⟨Z1046,Z5683,Z1046,Z1046⟩,⟨(R u106 Z2113 106),(R Z6552 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3249 127),(R Z7269 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4797 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1156 88),(R Z5740 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2235,Z6594,Z2235,Z2235⟩,⟨(R u127 Z3291 127),(R Z7429 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z295 u102 102),Z5017,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1401,(R Z5966 u68 68),Z1401,Z1401⟩,⟨(R u113 Z2535 113),(R Z6735 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3719,(R Z7848 u108 108),Z3719,Z3719⟩⟩,⟨⟨Z562,(R Z5314 u86 86),Z562,Z562⟩,⟨Z1788,Z6140,Z1788,Z1788⟩,⟨(R (R Z2803 u86 86) u102 102),Z6920,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z4104⟩,⟨⟨(R u15 Z766 15),(R (R Z5538 u90 90) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6320,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z3085,Z7117,Z3085,Z3085⟩,Z4581⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4895,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1257,Z5779,Z1257,Z1257⟩,⟨(R Z2263 u42 42),(R Z6654 u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3359,(R Z7594 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z353,Z5054,Z353,Z353⟩,⟨Z1493,(R (R Z6015 u68 68) u110 110),Z1493,Z1493⟩,⟨(R u113 Z2572 113),(R Z6783 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3767⟩,⟨⟨(R u15 Z634 15),(R Z5353 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u40 Z1819 40),Z6194,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2881 u24 24),(R Z6979 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R (R Z4258 u86 86) u90 90)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5580 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2028 u104 104),(R Z6438 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3140 63),Z7173,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4704⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4950 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1296,Z5830,Z1296,Z1296⟩,⟨(R Z2371 u42 42),(R Z6682 u108 108),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3500,(R Z7663 u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z447 65),(R Z5110 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u30 Z1511 30),Z6050,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2645 u116 116),(R (R Z6845 u68 68) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3854⟩,⟨⟨Z693,(R Z5393 u86 86),Z693,Z693⟩,⟨(R u40 Z1836 40),(R Z6222 u116 116),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2956 113),(R Z7032 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4358⟩,⟨⟨(R u84 Z951 84),Z5640,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z2047 40),Z6487,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3214,(R Z7233 u108 108),Z3214,Z3214⟩,(R Z4752 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4985,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1369,Z5864,Z1369,Z1369⟩,⟨(R u49 Z2509 49),(R Z6707 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3619,(R Z7761 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u106 Z498 106),Z5154,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1631 u24 24),(R Z6090 u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2739 113),Z6885,(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R Z4006 u96 96)⟩,⟨⟨(R u79 Z746 79),(R Z5443 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1919 u102 102),Z6272,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3018,Z7066,Z3018,Z3018⟩,Z4506⟩,⟨⟨(R Z1070 u86 86),Z5705,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2135,(R Z6559 u116 116),Z2135,Z2135⟩,⟨(R u127 Z3253 127),(R Z7286 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4816 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4865,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5746 u96 96),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2240 u108 108),Z6608,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3296 127),Z7433,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z5032,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1410,(R Z5982 u68 68),Z1410,Z1410⟩,⟨(R u113 Z2540 113),(R (R Z6744 u68 68) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3726⟩,⟨⟨Z581,(R (R Z5330 u86 86) u90 90),Z581,Z581⟩,⟨Z1798,(R Z6156 u110 110),Z1798,Z1798⟩,⟨(R u63 Z2826 63),Z6936,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4116⟩,⟨⟨(R u79 Z788 79),(R Z5547 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1941 38),Z6342,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z3093,(R Z7142 u116 116),Z3093,Z3093⟩,Z4634⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4901,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1282 u90 90),Z5783,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2338,(R Z6660 u110 110),Z2338,Z2338⟩,⟨Z3420,(R Z7626 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5076 u86 86),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1497 u94 94),(R Z6022 u68 68),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2576 113),(R Z6808 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3794⟩,⟨⟨(R u79 Z648 79),(R (R Z5365 u86 86) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 Z1824 40),Z6200,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2912,(R Z6996 u108 108),Z2912,Z2912⟩,(R (R Z4270 u86 86) u96 96)⟩,⟨⟨(R Z887 u20 20),(R Z5584 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6446,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u127 Z3154 127),Z7192,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4720⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4967 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u30 Z1300 30),Z5834,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6690 u110 110) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3521,(R (R Z7679 u108 108) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z455,(R Z5114 u90 90),Z455,Z455⟩,⟨(R u30 Z1515 30),Z6063,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2671 u20 20),(R (R Z6853 u68 68) u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3862⟩,⟨⟨(R Z719 u110 110),(R Z5405 u86 86),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6230,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2978,Z7037,Z2978,Z2978⟩,(R Z4400 u90 90)⟩,⟨⟨(R u84 Z998 84),Z5652,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u40 Z2055 40),Z6535,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R (R Z3227 u94 94) u110 110),Z7248,(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩,Z4762⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4992,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1382,Z5870,Z1382,Z1382⟩,⟨(R u49 Z2517 49),(R Z6713 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3637,(R Z7767 u116 116),Z3637,Z3637⟩⟩,⟨⟨Z512,Z5168,Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6098,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R Z6897 u110 110),Z2750,Z2750⟩,Z4038⟩,⟨⟨(R u79 Z750 79),(R Z5511 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z6282 u116 116),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u127 Z3045 127),Z7081,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4536 u96 96)⟩,⟨⟨Z1075,(R Z5712 u96 96),Z1075,Z1075⟩,⟨(R u106 Z2182 106),Z6567,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3257 127),(R Z7290 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4823 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u30 Z1085 30),(R Z5726 u96 96),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6580,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3263 127),(R Z7338 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z247,(R Z5006 u96 96),Z247,Z247⟩,⟨Z1392,Z5947,Z1392,Z1392⟩,⟨(R u113 Z2528 113),(R Z6722 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3691,(R (R Z7809 u108 108) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z544 79),Z5183,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1712,Z6108,Z1712,Z1712⟩,⟨(R u38 Z2769 38),Z6907,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z4072⟩,⟨⟨(R u79 Z755 79),(R Z5522 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1930 38),Z6292,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z3057 127),Z7106,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,Z5763,Z1235,Z1235⟩,⟨Z2250,(R Z6618 u116 116),Z2250,Z2250⟩,⟨Z3320,(R Z7484 u110 110),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z335 79),Z5045,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u84 Z1440 84),(R Z5996 u68 68),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2545 49),(R Z6754 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3745⟩,⟨⟨Z603,(R (R Z5339 u86 86) u90 90),Z603,Z603⟩,⟨Z1810,Z6166,Z1810,Z1810⟩,⟨(R u127 Z2847 127),Z6944,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4148 u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5563 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1978 40),Z6410,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7165 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,Z4680⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4938 u86 86) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1289 30),Z5788,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2347,Z6671,Z2347,Z2347⟩,⟨Z3467,Z7644,Z3467,Z3467⟩⟩,⟨⟨(R u1 Z424 1),(R Z5084 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u30 Z1504 30),Z6031,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2597 49),(R Z6821 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3829⟩,⟨⟨(R u79 Z660 79),(R (R Z5372 u86 86) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1829 40),Z6212,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2940 113),(R Z7012 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4302 u86 86)⟩,⟨⟨Z934,(R Z5600 u96 96),Z934,Z934⟩,⟨(R u40 Z2040 40),(R Z6474 u108 108),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3166 127),Z7201,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4740 u96 96)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4975 u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u30 Z1305 30),Z5856,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6698 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3575,(R Z7736 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z483 u42 42),Z5137,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u30 Z1520 30),Z6072,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u49 Z2707 49),(R (R Z6877 u68 68) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3875⟩,⟨⟨(R u15 Z730 15),(R Z5413 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1873 38),Z6244,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2992,(R Z7050 u116 116),Z2992,Z2992⟩,(R Z4420 u90 90)⟩,⟨⟨Z1026,Z5668,Z1026,Z1026⟩,⟨(R Z2108 u42 42),Z6548,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3244 63),Z7256,(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4791 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4856 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R Z5730 u96 96),Z1095,Z1095⟩,⟨Z2214,(R Z6587 u110 110),Z2214,Z2214⟩,⟨(R u63 Z3271 63),(R Z7391 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z275,Z5013,Z275,Z275⟩,⟨Z1397,(R Z5958 u68 68),Z1397,Z1397⟩,⟨(R u113 Z2532 113),(R Z6729 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3704,(R Z7815 u116 116),Z3704,Z3704⟩⟩,⟨⟨(R u79 Z555 79),Z5189,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1761 u102 102),Z6131,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2800 u102 102),(R Z6914 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z4092⟩,⟨⟨(R u15 Z763 15),(R Z5531 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1934 38),Z6310,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3068,(R Z7114 u110 110),Z3068,Z3068⟩,Z4574⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4892,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1248,Z5775,Z1248,Z1248⟩,⟨Z2260,Z6624,Z2260,Z2260⟩,⟨Z3352,(R Z7573 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z344 79),Z5051,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u30 Z1456 30),(R (R Z6011 u68 68) u108 108),(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u49 Z2549 49),(R (R Z6761 u68 68) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3762⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z5349 u86 86),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1815,Z6174,Z1815,Z1815⟩,⟨Z2859,Z6974,Z2859,Z2859⟩,Z4176⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5574 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2024 u104 104),(R Z6430 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7170 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,Z4692⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4946 u86 86),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u30 Z1293 30),Z5827,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u38 Z2362 38),(R (R Z6676 u108 108) u110 110),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3495,Z7651,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z440 65),(R Z5103 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1508 30),Z6036,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2634 113),(R Z6839 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3847⟩,⟨⟨Z689,(R Z5379 u86 86),Z689,Z689⟩,⟨Z1833,(R Z6218 u110 110),Z1833,Z1833⟩,⟨(R u113 Z2952 113),(R Z7029 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4338⟩,⟨⟨(R Z941 u20 20),Z5613,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z6482 u116 116),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u30 Z3196 30),(R Z7223 u110 110),(R u30 Z3196 30),(R u30 Z3196 30)⟩,Z4748⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4980 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,Z5860,Z1341,Z1341⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R Z6703 u116 116),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3614,Z7746,Z3614,Z3614⟩⟩,⟨⟨(R u106 Z489 106),(R Z5147 u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6084 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2732 113),(R (R Z6882 u68 68) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3886⟩,⟨⟨(R u79 Z743 79),(R Z5430 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1913,Z6256,Z1913,Z1913⟩,⟨(R u106 Z3005 106),Z7058,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4498⟩,⟨⟨Z1048,Z5697,Z1048,Z1048⟩,⟨(R u106 Z2115 106),(R Z6555 u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3250 127),(R (R Z7283 u108 108) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4798 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1158 88),(R Z5741 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2236 u108 108),Z6596,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3292 127),(R Z7430 u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5018,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1404,(R Z5968 u68 68),Z1404,Z1404⟩,⟨(R u113 Z2536 113),(R Z6736 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3722,(R (R Z7849 u110 110) u116 116),Z3722,Z3722⟩⟩,⟨⟨Z565,(R (R Z5327 u86 86) u90 90),Z565,Z565⟩,⟨Z1789,(R Z6150 u108 108),Z1789,Z1789⟩,⟨(R (R Z2804 u86 86) u102 102),Z6922,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z4106⟩,⟨⟨(R u15 Z768 15),(R (R Z5539 u90 90) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z6330 u108 108),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z3086,Z7128,Z3086,Z3086⟩,Z4584⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4898,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1259,Z5780,Z1259,Z1259⟩,⟨(R Z2264 u42 42),(R Z6655 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3413,Z7596,Z3413,Z3413⟩⟩,⟨⟨(R u40 Z366 40),Z5055,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1494 u94 94),(R (R Z6016 u68 68) u110 110),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2573 113),(R (R Z6789 u68 68) u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3773⟩,⟨⟨(R u79 Z645 79),(R Z5359 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1821,Z6195,Z1821,Z1821⟩,⟨(R u88 Z2889 88),Z6980,(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R (R Z4259 u86 86) u90 90)⟩,⟨⟨Z864,(R Z5581 u90 90),Z864,Z864⟩,⟨Z2029,Z6442,Z2029,Z2029⟩,⟨(R u127 Z3151 127),(R Z7183 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4710⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4951 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1297,Z5831,Z1297,Z1297⟩,⟨Z2401,(R Z6683 u108 108),Z2401,Z2401⟩,⟨Z3503,Z7665,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z449 65),(R Z5111 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1512 30),Z6051,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2664,(R Z6846 u68 68),Z2664,Z2664⟩,Z3858⟩,⟨⟨Z702,(R Z5394 u86 86),Z702,Z702⟩,⟨(R u40 Z1837 40),Z6226,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2958 113),(R Z7034 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4364⟩,⟨⟨(R u84 Z952 84),Z5647,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 Z2048 40),Z6488,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z3224 u110 110),(R Z7235 u116 116),(R Z3224 u110 110),(R Z3224 u110 110)⟩,(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4987,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1370,Z5865,Z1370,Z1370⟩,⟨(R u49 Z2514 49),Z6710,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3620,(R Z7762 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u106 Z500 106),Z5156,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6092 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),Z6888,(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R Z4008 u96 96)⟩,⟨⟨(R u79 Z747 79),Z5469,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1920 u102 102),(R Z6274 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3024 63),Z7067,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4508⟩,⟨⟨(R Z1071 u86 86),Z5707,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2170 106),Z6562,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3254 127),(R (R Z7287 u110 110) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4818 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5747 u96 96),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2241,(R Z6611 u108 108),Z2241,Z2241⟩,⟨(R u127 Z3298 127),(R Z7450 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z308 15),Z5033,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1413,(R Z5990 u68 68),Z1413,Z1413⟩,⟨Z2541,(R (R Z6745 u68 68) u116 116),Z2541,Z2541⟩,Z3727⟩,⟨⟨Z585,(R (R Z5332 u86 86) u90 90),Z585,Z585⟩,⟨Z1799,(R Z6158 u116 116),Z1799,Z1799⟩,⟨(R u127 Z2834 127),Z6938,(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u79 Z789 79),(R Z5548 u90 90),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1942 38),Z6344,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3094,Z7144,Z3094,Z3094⟩,Z4636⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4902,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1283 u90 90),Z5784,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2342 u110 110),(R Z6662 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3434,(R Z7628 u110 110),Z3434,Z3434⟩⟩,⟨⟨Z406,(R (R Z5077 u86 86) u96 96),Z406,Z406⟩,⟨Z1499,(R Z6023 u68 68),Z1499,Z1499⟩,⟨(R u113 Z2577 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3797⟩,⟨⟨(R u79 Z656 79),(R (R Z5367 u86 86) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1825 40),Z6202,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2920 49),(R Z6997 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4274 u86 86)⟩,⟨⟨(R Z888 u20 20),(R Z5586 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6454,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u127 Z3162 127),(R Z7197 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4733⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4968 u90 90) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1301 30),Z5835,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6691 u110 110) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3553,(R Z7680 u108 108),Z3553,Z3553⟩⟩,⟨⟨Z459,(R Z5127 u96 96),Z459,Z459⟩,⟨(R u30 Z1516 30),Z6064,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2672 u20 20),(R Z6854 u68 68),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3863⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z5406 u86 86),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z6232,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R Z2986 u42 42),Z7038,(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4408 u90 90)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5653 u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2083,Z6536,Z2083,Z2083⟩,⟨(R (R Z3228 u94 94) u110 110),Z7249,(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩,Z4767⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4998,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1387,Z5871,Z1387,Z1387⟩,⟨(R u49 Z2524 49),(R Z6714 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3639,(R (R Z7788 u108 108) u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z519 15),Z5169,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6099,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,(R Z6898 u116 116),Z2753,Z2753⟩,Z4062⟩,⟨⟨(R u79 Z751 79),(R Z5517 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6286,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u127 Z3049 127),Z7097,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4538 u96 96)⟩,⟨⟨(R u30 Z1081 30),(R Z5713 u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6570,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3258 127),(R Z7291 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4824 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4849 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1086,(R Z5727 u96 96),Z1086,Z1086⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z6582 u108 108),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3264,(R Z7357 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u38 Z262 38),(R Z5008 u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1393,(R Z5954 u68 68),Z1393,Z1393⟩,⟨(R u113 Z2529 113),(R (R Z6726 u68 68) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3694,(R Z7810 u108 108),Z3694,Z3694⟩⟩,⟨⟨(R u79 Z545 79),Z5184,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1736 u42 42),Z6118,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u38 Z2773 38),Z6909,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z4075⟩,⟨⟨(R u79 Z757 79),(R Z5524 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1931 38),Z6298,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z3061 127),Z7108,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1236,Z5764,Z1236,Z1236⟩,⟨Z2251,(R Z6620 u116 116),Z2251,Z2251⟩,⟨Z3324,(R Z7486 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z340 79),Z5046,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5998 u68 68),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R Z6755 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3756⟩,⟨⟨(R Z612 u68 68),(R Z5340 u86 86),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1812,Z6167,Z1812,Z1812⟩,⟨(R u127 Z2849 127),Z6945,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4152⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5564 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,Z6414,Z2015,Z2015⟩,⟨(R Z3119 u116 116),(R Z7166 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4682⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4939 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1290,Z5824,Z1290,Z1290⟩,⟨(R u38 Z2350 38),Z6672,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3488,(R Z7647 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z426 1),(R Z5085 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u30 Z1505 30),Z6032,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u49 Z2598 49),(R (R Z6824 u68 68) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3830⟩,⟨⟨Z669,(R Z5374 u86 86),Z669,Z669⟩,⟨(R u40 Z1830 40),(R Z6214 u108 108),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2943 113),Z7014,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4306 u86 86)⟩,⟨⟨Z935,(R Z5604 u96 96),Z935,Z935⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z6475 u108 108),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z3177,Z7215,Z3177,Z3177⟩,Z4741⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4976 u90 90),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u30 Z1306 30),Z5857,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2454,(R Z6699 u110 110),Z2454,Z2454⟩,⟨Z3578,(R Z7738 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R Z484 u42 42),(R Z5138 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6079,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2719 49),(R (R Z6879 u68 68) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3880⟩,⟨⟨(R u15 Z731 15),(R Z5414 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1885,Z6246,Z1885,Z1885⟩,⟨(R u106 Z2994 106),Z7051,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4423⟩,⟨⟨Z1037,Z5669,Z1037,Z1037⟩,⟨(R u106 Z2110 106),(R Z6550 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3247 63),(R Z7262 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4795 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4857 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z1096 30),(R Z5738 u96 96),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2229,(R Z6588 u110 110),Z2229,Z2229⟩,⟨(R u63 Z3273 63),Z7397,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z284,Z5015,Z284,Z284⟩,⟨Z1398,(R Z5962 u68 68),Z1398,Z1398⟩,⟨(R u113 Z2533 113),(R Z6730 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3706,(R (R Z7844 u108 108) u110 110),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z556 79),Z5190,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1765,Z6136,Z1765,Z1765⟩,⟨(R Z2801 u86 86),Z6915,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z4098⟩,⟨⟨(R u15 Z764 15),(R (R Z5532 u90 90) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6314,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z3071,(R Z7115 u116 116),Z3071,Z3071⟩,Z4576⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4893,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,Z5776,Z1254,Z1254⟩,⟨Z2261,Z6627,Z2261,Z2261⟩,⟨Z3355,Z7577,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z346 79),Z5052,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1490,(R (R Z6012 u68 68) u108 108),Z1490,Z1490⟩,⟨(R u49 Z2550 49),(R Z6762 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3763⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z5350 u86 86),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1817,Z6176,Z1817,Z1817⟩,⟨(R u40 Z2865 40),(R Z6977 u108 108),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z4186⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5577 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2025 u104 104),(R Z6434 u110 110),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7171 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,Z4694⟩⟩,⟨⟨⟨Z88,(R Z4948 u86 86),Z88,Z88⟩,⟨(R u30 Z1294 30),Z5828,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u38 Z2363 38),(R (R Z6678 u108 108) u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3496,(R Z7657 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5104 u90 90) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u30 Z1509 30),Z6040,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 Z2635 113),(R (R Z6843 u68 68) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3848⟩,⟨⟨(R u30 Z690 30),(R Z5380 u86 86),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1834,(R Z6219 u110 110),Z1834,Z1834⟩,⟨(R u113 Z2953 113),(R Z7030 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4346⟩,⟨⟨(R u84 Z948 84),Z5615,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z6483 u116 116),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u30 Z3197 30),(R Z7224 u116 116),(R u30 Z3197 30),(R u30 Z3197 30)⟩,Z4749⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4981,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,Z5862,Z1343,Z1343⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z6704 u116 116),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3616,(R (R Z7759 u108 108) u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u106 Z492 106),Z5149,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6087 u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2733 113),(R Z6883 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,(R Z3986 u86 86)⟩,⟨⟨(R u79 Z744 79),Z5431,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1917,Z6260,Z1917,Z1917⟩,⟨(R u106 Z3008 106),(R Z7064 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z4500⟩,⟨⟨Z1063,Z5703,Z1063,Z1063⟩,⟨(R u106 Z2116 106),(R Z6556 u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3251 127),(R (R Z7284 u108 108) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4813 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1159 88),(R Z5743 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2237 u108 108),Z6598,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3293 127),(R Z7431 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z5019,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1406,(R Z5970 u68 68),Z1406,Z1406⟩,⟨(R u113 Z2537 113),(R Z6738 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3724,(R (R Z7850 u110 110) u116 116),Z3724,Z3724⟩⟩,⟨⟨Z579,(R (R Z5328 u86 86) u90 90),Z579,Z579⟩,⟨Z1796,(R Z6154 u110 110),Z1796,Z1796⟩,⟨(R (R Z2805 u86 86) u102 102),Z6930,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z4108⟩,⟨⟨(R u79 Z785 79),(R (R Z5540 u90 90) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z6336 u110 110),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨Z3087,(R Z7134 u116 116),Z3087,Z3087⟩,Z4628⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4899,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1260,Z5781,Z1260,Z1260⟩,⟨Z2300,(R Z6656 u108 108),Z2300,Z2300⟩,⟨Z3417,Z7604,Z3417,Z3417⟩⟩,⟨⟨(R u88 Z382 88),Z5056,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1495 u94 94),(R (R Z6018 u68 68) u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2574 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3774⟩,⟨⟨(R u79 Z646 79),(R Z5362 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1822,Z6196,Z1822,Z1822⟩,⟨(R u88 Z2900 88),Z6981,(R u88 Z2900 88),(R u88 Z2900 88)⟩,(R Z4263 u86 86)⟩,⟨⟨(R Z885 u20 20),(R Z5582 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z6443,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u127 Z3152 127),Z7186,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4714⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4954,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1298,Z5832,Z1298,Z1298⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6686 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3505,(R Z7673 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z450 65),(R Z5112 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1513 30),Z6054,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2668,(R Z6847 u68 68),Z2668,Z2668⟩,Z3860⟩,⟨⟨Z708,(R Z5396 u86 86),Z708,Z708⟩,⟨Z1838,Z6227,Z1838,Z1838⟩,⟨Z2961,(R Z7035 u116 116),Z2961,Z2961⟩,(R Z4374 u90 90)⟩,⟨⟨Z969,Z5648,Z969,Z969⟩,⟨(R u40 Z2049 40),Z6490,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z3225 u94 94),Z7236,(R Z3225 u94 94),(R Z3225 u94 94)⟩,(R Z4757 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4988,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1371,Z5866,Z1371,Z1371⟩,⟨(R u49 Z2515 49),Z6711,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3632,(R Z7764 u110 110),Z3632,Z3632⟩⟩,⟨⟨(R u106 Z503 106),Z5166,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6095,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),Z6889,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z4018⟩,⟨⟨(R u79 Z748 79),Z5471,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1922 u102 102),(R Z6276 u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3025 63),Z7070,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4510⟩,⟨⟨(R Z1072 u86 86),(R Z5709 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2171 106),Z6563,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3255 127),(R Z7288 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4820 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4867,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1218 88),(R Z5748 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2247,(R Z6612 u108 108),Z2247,Z2247⟩,⟨Z3317,Z7451,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z320 15),Z5034,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1415 u20 20),(R Z5991 u68 68),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u49 Z2542 49),(R Z6746 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3729⟩,⟨⟨Z588,(R (R Z5334 u86 86) u90 90),Z588,Z588⟩,⟨Z1800,(R Z6159 u116 116),Z1800,Z1800⟩,⟨(R u127 Z2837 127),(R Z6941 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4134 u90 90)⟩,⟨⟨(R u79 Z791 79),(R Z5549 u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1943 38),Z6346,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3096,Z7151,Z3096,Z3096⟩,Z4638⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4905 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1285 u90 90),Z5785,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2343 u110 110),(R Z6663 u116 116),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3437,(R Z7629 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z414 1),(R Z5078 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1501 30),(R Z6026 u68 68),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2594,(R Z6817 u68 68),Z2594,Z2594⟩,Z3799⟩,⟨⟨(R u79 Z657 79),(R (R Z5369 u86 86) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1826,Z6203,Z1826,Z1826⟩,⟨(R u49 Z2921 49),(R Z6998 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4276 u86 86)⟩,⟨⟨Z889,(R Z5587 u96 96),Z889,Z889⟩,⟨(R u40 Z2035 40),Z6460,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u127 Z3163 127),(R Z7198 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4735 u86 86)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4969 u90 90),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1302,Z5836,Z1302,Z1302⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6692 u110 110) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3557,(R Z7683 u110 110),Z3557,Z3557⟩⟩,⟨⟨Z471,Z5128,Z471,Z471⟩,⟨(R u30 Z1517 30),Z6067,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R Z2673 u20 20),(R (R Z6858 u68 68) u108 108),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3864⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z5409 u86 86),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z6234,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R Z2989 u42 42),Z7040,(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R Z4414 u90 90)⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R Z5659 u96 96),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2096,Z6538,Z2096,Z2096⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z7253 u110 110),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩,(R (R Z4785 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5001,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1388,Z5890,Z1388,Z1388⟩,⟨(R u113 Z2525 113),(R Z6716 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3641,(R Z7792 u110 110),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z531 15),Z5178,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6100,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2761 38),Z6900,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z4064⟩,⟨⟨(R u79 Z752 79),(R Z5519 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z6287,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u127 Z3050 127),(R Z7102 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4540 u96 96)⟩,⟨⟨Z1082,(R Z5714 u96 96),Z1082,Z1082⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6572,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3259 127),Z7292,(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4825 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4851 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z1093 30),(R Z5728 u96 96),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2191,(R Z6583 u108 108),Z2191,Z2191⟩,⟨(R u63 Z3265 63),Z7360,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u38 Z263 38),(R Z5009 u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1394,(R Z5955 u68 68),Z1394,Z1394⟩,⟨(R u113 Z2530 113),(R (R Z6727 u68 68) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3697,(R (R Z7812 u110 110) u116 116),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z550 79),Z5186,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1752 106),Z6122,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2781,(R Z6912 u108 108),Z2781,Z2781⟩,Z4076⟩,⟨⟨Z758,(R Z5528 u90 90),Z758,Z758⟩,⟨(R u38 Z1932 38),Z6302,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z3062 127),Z7109,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4552 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4890,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1241,Z5765,Z1241,Z1241⟩,⟨Z2252,Z6622,Z2252,Z2252⟩,⟨Z3325,Z7488,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z341 79),Z5047,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,(R Z5999 u68 68),Z1447,Z1447⟩,⟨(R u49 Z2547 49),(R (R Z6759 u68 68) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3759⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z5341 u86 86) u96 96),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1813,Z6170,Z1813,Z1813⟩,⟨(R u127 Z2850 127),Z6970,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4168⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5565 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,Z6416,Z2016,Z2016⟩,⟨(R Z3120 u108 108),(R Z7168 u110 110),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4686⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4941 u86 86) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1291,Z5825,Z1291,Z1291⟩,⟨(R u38 Z2356 38),(R (R Z6674 u108 108) u110 110),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3489,(R Z7648 u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z434 65),(R Z5086 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1506 30),Z6034,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 Z2632 113),(R (R Z6826 u68 68) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3842⟩,⟨⟨Z671,(R Z5376 u86 86),Z671,Z671⟩,⟨(R u40 Z1831 40),(R Z6215 u108 108),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2946 113),(R (R Z7027 u108 108) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4310 u86 86)⟩,⟨⟨(R Z939 u20 20),(R Z5605 u96 96),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z6478 u110 110),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z3194,Z7217,Z3194,Z3194⟩,Z4745⟩⟩,⟨⟨⟨Z194,(R Z4977 u90 90),Z194,Z194⟩,⟨(R u30 Z1307 30),Z5858,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u40 Z2465 40),(R Z6700 u110 110),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3585,(R Z7743 u108 108),Z3585,Z3585⟩⟩,⟨⟨(R Z485 u42 42),(R Z5144 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6082 u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2727 113),(R (R Z6880 u68 68) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3881⟩,⟨⟨(R u15 Z741 15),(R Z5415 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,Z6248,Z1911,Z1911⟩,⟨(R u106 Z2997 106),Z7052,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4464⟩,⟨⟨Z1044,Z5670,Z1044,Z1044⟩,⟨(R u106 Z2112 106),(R Z6551 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3248 127),(R Z7268 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4796 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4858 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z5739 u96 96),Z1129,Z1129⟩,⟨Z2230,(R Z6590 u116 116),Z2230,Z2230⟩,⟨(R u63 Z3274 63),Z7422,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z294 u86 86),Z5016,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1400,(R Z5964 u68 68),Z1400,Z1400⟩,⟨(R u113 Z2534 113),(R Z6731 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3716,(R (R Z7846 u108 108) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5313 u86 86) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1786,Z6139,Z1786,Z1786⟩,⟨(R (R Z2802 u86 86) u102 102),Z6916,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z4100⟩,⟨⟨(R u15 Z765 15),(R (R Z5534 u90 90) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z6316,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z3082,Z7116,Z3082,Z3082⟩,Z4578⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4894,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1256,Z5777,Z1256,Z1256⟩,⟨Z2262,Z6628,Z2262,Z2262⟩,⟨Z3357,(R Z7592 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z349,Z5053,Z349,Z349⟩,⟨Z1491,(R (R Z6014 u68 68) u110 110),Z1491,Z1491⟩,⟨(R u49 Z2551 49),(R Z6763 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3765⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R (R Z5352 u86 86) u96 96),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1818,Z6182,Z1818,Z1818⟩,⟨(R u40 Z2871 40),(R Z6978 u110 110),(R u40 Z2871 40),(R u40 Z2871 40)⟩,(R Z4254 u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5578 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2027 u104 104),(R Z6436 u110 110),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3124,Z7172,Z3124,Z3124⟩,Z4696⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4949 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1295 30),Z5829,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u38 Z2368 38),(R (R Z6679 u108 108) u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3498,(R Z7662 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z446 65),(R Z5105 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1510 30),Z6042,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2636 113),(R (R Z6844 u68 68) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3849⟩,⟨⟨(R u30 Z691 30),(R Z5381 u86 86),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u40 Z1835 40),(R Z6220 u110 110),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2955 113),(R (R Z7031 u110 110) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4354⟩,⟨⟨(R u84 Z949 84),Z5630,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6486,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z3208,Z7226,Z3208,Z3208⟩,Z4750⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4983,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1364,Z5863,Z1364,Z1364⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6706 u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3618,(R (R Z7760 u108 108) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z496,Z5153,Z496,Z496⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6088 u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),Z6884,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3990⟩,⟨⟨(R u79 Z745 79),(R Z5432 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1918 u102 102),Z6264,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z3013 u90 90),(R Z7065 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4502⟩,⟨⟨Z1064,Z5704,Z1064,Z1064⟩,⟨(R u106 Z2119 106),(R Z6558 u116 116),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3252 127),(R Z7285 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4815 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1181,(R Z5745 u96 96),Z1181,Z1181⟩,⟨(R Z2238 u108 108),Z6600,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3295 127),Z7432,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z5030,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1407,(R Z5978 u68 68),Z1407,Z1407⟩,⟨(R u113 Z2538 113),(R Z6739 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3725,(R Z7852 u116 116),Z3725,Z3725⟩⟩,⟨⟨Z580,(R (R (R Z5329 u86 86) u90 90) u96 96),Z580,Z580⟩,⟨Z1797,(R Z6155 u110 110),Z1797,Z1797⟩,⟨(R u63 Z2815 63),Z6931,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4114⟩,⟨⟨(R u79 Z786 79),(R (R Z5541 u90 90) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z6338 u116 116),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z3091,Z7136,Z3091,Z3091⟩,Z4630⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4900,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1280,Z5782,Z1280,Z1280⟩,⟨Z2301,(R Z6659 u110 110),Z2301,Z2301⟩,⟨Z3418,Z7611,Z3418,Z3418⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z5074 u86 86) u90 90),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1496 u94 94),(R (R Z6019 u68 68) u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2575 113),(R Z6791 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3793⟩,⟨⟨(R u79 Z647 79),(R (R Z5363 u86 86) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 Z1823 40),Z6198,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6993,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,(R Z4266 u86 86)⟩,⟨⟨(R Z886 u20 20),(R Z5583 u90 90),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6444,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u127 Z3153 127),Z7190,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4716⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4966 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1299 30),Z5833,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6687 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3517,(R (R Z7678 u108 108) u110 110),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z452 65),(R Z5113 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 Z1514 30),Z6062,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2670 u20 20),(R (R Z6851 u68 68) u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3861⟩,⟨⟨(R Z718 u94 94),(R Z5404 u86 86),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z6228,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2965,Z7036,Z2965,Z2965⟩,(R Z4384 u90 90)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),Z5650,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 Z2050 40),Z6534,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z3226 u94 94) u110 110),Z7237,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩,Z4758⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4989,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,Z5869,Z1381,Z1381⟩,⟨(R u49 Z2516 49),Z6712,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3633,(R Z7766 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R Z506 u90 90),Z5167,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6096,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6896 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z4034⟩,⟨⟨(R u79 Z749 79),(R (R Z5510 u90 90) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,(R Z6280 u110 110),Z1923,Z1923⟩,⟨(R u63 Z3037 63),Z7080,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4524 u96 96)⟩,⟨⟨(R Z1074 u86 86),(R Z5711 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2172 106),Z6566,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3256 127),(R Z7289 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4822 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5749 u96 96),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2248,(R Z6615 u110 110),Z2248,Z2248⟩,⟨Z3318,(R Z7481 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z328 79),Z5043,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u84 Z1428 84),(R Z5994 u68 68),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2543 49),(R Z6747 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3730⟩,⟨⟨Z590,(R (R Z5336 u86 86) u90 90),Z590,Z590⟩,⟨Z1808,Z6163,Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R Z6942 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4142⟩,⟨⟨(R u79 Z793 79),(R Z5550 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1944 38),Z6348,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3101,(R (R Z7163 u108 108) u110 110),Z3101,Z3101⟩,Z4644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4917,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1286 u90 90),Z5786,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2344 u110 110),Z6667,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3452,(R Z7631 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z415 1),(R Z5080 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1502 30),(R Z6027 u68 68),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u49 Z2595 49),(R Z6819 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3800⟩,⟨⟨(R u79 Z658 79),(R (R Z5370 u86 86) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1827,Z6204,Z1827,Z1827⟩,⟨(R u49 Z2929 49),Z6999,(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z4298 u86 86)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5596,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u40 Z2038 40),Z6464,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3164 127),(R Z7199 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4737 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4971 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1303,Z5853,Z1303,Z1303⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6695 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3559,(R Z7685 u116 116),Z3559,Z3559⟩⟩,⟨⟨(R Z481 u42 42),Z5134,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u30 Z1518 30),Z6068,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2700,(R (R (R Z6875 u68 68) u108 108) u116 116),Z2700,Z2700⟩,Z3866⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z5411 u86 86),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),Z6236,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R Z2990 u42 42),Z7041,(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z4416 u90 90)⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5660 u96 96),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R Z2104 u42 42),Z6539,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3235 63),(R Z7254 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R Z4788 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5002 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1389,Z5915,Z1389,Z1389⟩,⟨(R u113 Z2526 113),(R Z6719 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3642,(R Z7794 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z539 79),Z5179,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6102,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2767 38),Z6901,(R u38 Z2767 38),(R u38 Z2767 38)⟩,(R Z4068 u90 90)⟩,⟨⟨(R u79 Z753 79),(R Z5520 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6288,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u127 Z3051 127),(R Z7104 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4542 u96 96)⟩,⟨⟨Z1083,(R Z5715 u96 96),Z1083,Z1083⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6578,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3260 127),Z7305,(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4827 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22986 ok22986)
