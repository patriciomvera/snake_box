import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s20949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558702215196) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 1004410480452206634) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434513) (lf 11006246948) (lf 62127843434513) (lf 62127843434513)) (lf 139104664527069)) (node (node (lf 110512261111941) (lf 1116988373153185838) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315365937) (lf 778320) (lf 7315365937) (lf 7315365937)) (node (lf 51133398278219) (lf 11408900138) (lf 51133398278219) (lf 51133398278219)) (lf 3440927)) (node (node (lf 720655664502898824) (lf 981894675969966152) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001394393259) (lf 7305793433487435923464) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 1098999263142838320) (lf 942183) (lf 942183)) (lf 3408225)) (node (node (lf 14698111115) (lf 1062924286098661384) (lf 14698111115) (lf 14698111115)) (node (lf 128106595131529) (lf 7453367388276404027404) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722695761) (lf 129757942218856) (lf 62129722695761) (lf 62129722695761)) (lf 9150341744470226436112))) (node (node (node (lf 1409359877) (lf 8855220874082240544808) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128487) (lf 122610311200816) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033618231379) (lf 103365099356196) (lf 50033618231379) (lf 50033618231379)) (lf 2056439)) (node (node (lf 11476770955) (lf 12482871354) (lf 11476770955) (lf 11476770955)) (node (lf 130853629149326) (lf 16376389748) (lf 130853629149326) (lf 130853629149326)) (node (lf 68725987057755) (lf 882798990822244394) (lf 68725987057755) (lf 68725987057755)) (lf 3309875)) (node (node (lf 12013723795) (lf 8855419050058031251528) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 81373255860236) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 120958627840056) (lf 6912794663) (lf 6912794663)) (lf 3342697)) (node (node (lf 121508719730829) (lf 1062972117002059788) (lf 121508719730829) (lf 121508719730829)) (node (lf 14631420107) (lf 8707908114877520871436) (lf 14631420107) (lf 14631420107)) (lf 7986913395) (lf 131951059927056))) (node (node (node (lf 13221666949) (lf 927833887450169384) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 945859282216828988) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327135158341) (lf 120957285662756) (lf 64327135158341) (lf 64327135158341)) (lf 3285391)) (node (node (lf 702640716170477700) (lf 16643981388) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619585683) (lf 6272631650169745866760) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103053766869) (lf 1044936275599491120) (lf 139103053766869) (lf 139103053766869)) (lf 3342661)) (node (node (lf 954848892909928580) (lf 1080983764853276748) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11953832472922519257092) (lf 6936723446222775697420) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16712081641) (lf 891820483728162884) (lf 16712081641) (lf 16712081641)) (lf 3187075)) (node (node (lf 1269903) (lf 945837291984273428) (lf 1269903) (lf 1269903)) (node (lf 59928820162629) (lf 1062930883168043028) (lf 59928820162629) (lf 59928820162629)) (lf 8121147447) (lf 9150512881256066826256))) (node (node (node (lf 13355901063) (lf 119858445107246) (lf 13355901063) (lf 13355901063)) (node (lf 12483674283) (lf 909835982755938374) (lf 12483674283) (lf 12483674283)) (node (lf 990909030104334484) (lf 8707691956389057855526) (lf 990909030104334484) (lf 990909030104334484)) (lf 3424531)) (node (node (lf 13892968591) (lf 136353804124246) (lf 13892968591) (lf 13892968591)) (node (lf 1107986125593821334) (lf 93467615510536) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778319) (lf 111056043720752) (lf 778319) (lf 778319)) (lf 3293521)) (node (node (lf 18143619751945) (lf 122606552866852) (lf 18143619751945) (lf 18143619751945)) (node (lf 117661167575174) (lf 9395634188) (lf 117661167575174) (lf 117661167575174)) (node (lf 68727060930637) (lf 8707908145663846449220) (lf 68727060930637) (lf 68727060930637)) (lf 138546787221539)) (node (node (lf 1319057) (lf 909817291058266148) (lf 1319057) (lf 1319057)) (node (lf 113813078204559) (lf 8707610890496253411364) (lf 113813078204559) (lf 113813078204559)) (lf 136905574121656) (lf 1116988373152940056)))) (node (node (node (node (lf 90119) (lf 7896107269240841109532) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 1044928579018416170) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192781) (lf 1098968476816900132) (lf 62128917192781) (lf 62128917192781)) (lf 1139548161054703836)) (node (node (lf 7379454313395251101828) (lf 9150593962542034059310) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315169293) (lf 1004423677276291154) (lf 7315169293) (lf 7315169293)) (node (lf 138003542139083) (lf 1098971775351783466) (lf 138003542139083) (lf 138003542139083)) (lf 3195173)) (node (node (lf 1204243) (lf 1135017065582264392) (lf 1204243) (lf 1204243)) (node (lf 1126002723126591642) (lf 891787498379329544) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2007273) (lf 8707709977384637136946) (lf 2007273) (lf 2007273)) (lf 3514795)) (node (node (lf 18143888187405) (lf 76972189679628) (lf 18143888187405) (lf 18143888187405)) (node (lf 1044945627757707400) (lf 8707745985290935238668) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 111225898279995991999184976) (lf 8264925050528321617936))) (node (node (node (lf 4630618117) (lf 109962437656616) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128485) (lf 134155384815664) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438020455122562727954) (lf 882795692287361060) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2023647)) (node (node (lf 11476885643) (lf 13422395464) (lf 11476885643) (lf 11476885643)) (node (lf 7583703087) (lf 1099000919389798492) (lf 7583703087) (lf 7583703087)) (node (lf 68725718605853) (lf 11409162282) (lf 68725718605853) (lf 68725718605853)) (lf 3522871)) (node (node (lf 14161436819) (lf 9150666034429723279432) (lf 14161436819) (lf 14161436819)) (node (lf 12617973920) (lf 6272631652368769122316) (lf 12617973920) (lf 12617973920)) (node (lf 66527500755017) (lf 8707908139066776682552) (lf 66527500755017) (lf 66527500755017)) (lf 3457393)) (node (node (lf 221207) (lf 747678908379611156) (lf 221207) (lf 221207)) (node (lf 119860593516682) (lf 6936714443421567451156) (lf 119860593516682) (lf 119860593516682)) (lf 7718199347) (lf 8264961079325340647440))) (node (node (node (lf 4764803079) (lf 8855364989270316662824) (lf 4764803079) (lf 4764803079)) (node (lf 101716168319113) (lf 1062952873400721468) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132995510293) (lf 8707908128071660404772) (lf 51132995510293) (lf 51132995510293)) (lf 3449251)) (node (node (lf 85771571798148) (lf 119860592590926) (lf 85771571798148) (lf 85771571798148)) (node (lf 102266796662930) (lf 7305649318299359805448) (lf 102266796662930) (lf 102266796662930)) (node (lf 123709890928797) (lf 1062952873400696880) (lf 123709890928797) (lf 123709890928797)) (lf 3424585)) (node (node (lf 116558702747780) (lf 1135030259721961548) (lf 116558702747780) (lf 116558702747780)) (node (lf 47834058006599) (lf 6789167508031340363788) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016041) (lf 111063828348996) (lf 16712016041) (lf 16712016041)) (lf 3539325)) (node (node (lf 1826959) (lf 1004423673115541524) (lf 1826959) (lf 1826959)) (node (lf 59928820162573) (lf 8707709960891962720276) (lf 59928820162573) (lf 59928820162573)) (lf 16577650871) (lf 9150666003643397701648))) (node (node (node (lf 22541666230281) (lf 138550143057966) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094042155) (lf 14966898758) (lf 4094042155) (lf 4094042155)) (node (lf 47834326425623) (lf 107763280150566) (lf 47834326425623) (lf 47834326425623)) (lf 3326229)) (node (node (lf 44531361898505) (lf 136354475212896) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524279136281) (lf 882780298319101960) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 655408) (lf 1827023) (lf 1827023)) (lf 3277139)) (node (node (lf 10330428900450345598984) (lf 1004384089891045384) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 57729259987013) (lf 1098955282677366796) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314408012) (lf 127556637229126) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 9663873040)) (node (node (lf 319523) (lf 11006631972) (lf 319523) (lf 319523)) (node (lf 999912930287337614) (lf 7231889378995314442276) (lf 999912930287337614) (lf 999912930287337614)) (lf 8389615675) (lf 13825064984)))) (node (node (node (node (lf 1138821) (lf 1008892084881031196) (lf 1138821) (lf 1138821)) (node (lf 95668787273862) (lf 122608834625584) (lf 95668787273862) (lf 95668787273862)) (node (lf 53331750363153) (lf 101166076067876) (lf 53331750363153) (lf 53331750363153)) (lf 1056863)) (node (node (lf 1138699) (lf 109963377180726) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 1099000918718709842) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956933029675210) (lf 101166478721066) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162407)) (node (node (lf 3422773267) (lf 9150512912042392404040) (lf 3422773267) (lf 3422773267)) (node (lf 68723570860061) (lf 1044909887320621064) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941701) (lf 8707746009480191049784) (lf 1941701) (lf 1941701)) (lf 3309923)) (node (node (lf 85837127663781805736230924) (lf 909804096918732812) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 50033081294923) (lf 8707773006888699510796) (lf 50033081294923) (lf 50033081294923)) (lf 111225898279995991730552880) (lf 102264245534736))) (node (node (node (lf 9463472261) (lf 117659019165736) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061833) (lf 122607492530226) (lf 31339370061833) (lf 31339370061833)) (node (lf 119861130461395) (lf 891802891542118436) (lf 119861130461395) (lf 119861130461395)) (lf 8658067569)) (node (node (lf 42333143932939) (lf 131954818023496) (lf 42333143932939) (lf 42333143932939)) (node (lf 7583703081) (lf 630578717843881992) (lf 7583703081) (lf 7583703081)) (node (lf 68725987057741) (lf 127554758180906) (lf 68725987057741) (lf 68725987057741)) (lf 3522875)) (node (node (lf 15944596496389) (lf 1080977167783411788) (lf 15944596496389) (lf 15944596496389)) (node (lf 581699) (lf 7231862344203410636812) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 8707773033276978577468) (lf 66528037642281) (lf 66528037642281)) (lf 3277173)) (node (node (lf 778263) (lf 801722103908155412) (lf 778263) (lf 778263)) (node (lf 44535388921869) (lf 765693303735009300) (lf 44535388921869) (lf 44535388921869)) (lf 1675405039932162132) (lf 8265042144118633463824))) (node (node (node (lf 4765048839) (lf 9298239969427482083368) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468516) (lf 13154115652) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 134705007206611) (lf 828753594659766310) (lf 134705007206611) (lf 134705007206611)) (lf 3293449)) (node (node (lf 5301985295) (lf 117661971955796) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 8560027915313891016712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008927827197329564) (lf 13153894448) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3490125)) (node (node (lf 5838675991) (lf 9150593980134220103758) (lf 5838675991) (lf 5838675991)) (node (lf 98530627489893313900199942) (lf 93467883945996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621220008) (lf 1044942872669454404) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3539327)) (node (node (lf 2214830097) (lf 1099000914557960212) (lf 2214830097) (lf 2214830097)) (node (lf 100344827939109294114947084) (lf 129752305074196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13872528070710259515448) (lf 837761893560287256))) (node (node (node (lf 79791760533807327459983364) (lf 9150404811357684154414) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2885984269) (lf 945866978798223434) (lf 2885984269) (lf 2885984269)) (node (lf 135804116164807) (lf 1044926379995037734) (lf 135804116164807) (lf 135804116164807)) (lf 3490073)) (node (node (lf 44533509398537) (lf 7600959378354602573878) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711622825) (lf 1044909887320358920) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450695200) (lf 14093533232) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3424599)) (node (node (lf 3959660571) (lf 909801897895477256) (lf 3959660571) (lf 3959660571)) (node (lf 57729259986953) (lf 8560117989505461846028) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211023) (lf 120959835799626) (lf 7584211023) (lf 7584211023)) (lf 85771570872336)) (node (node (lf 2751766533) (lf 1062972118612672548) (lf 2751766533) (lf 2751766533)) (node (lf 53331750412365) (lf 8560054952304818077732) (lf 53331750412365) (lf 53331750412365)) (lf 70926889558125) (lf 109956263641112)))) (node (node (node (node (lf 1204363) (lf 95668786282536) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 122609640030256) (lf 26940786663461) (lf 26940786663461)) (node (lf 101553310987325458780586000) (lf 7231970443788607258660) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974959)) (node (node (lf 5033517067) (lf 117659958689846) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 15571083368) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956382669815962) (lf 7231970447087142141994) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506479)) (node (node (lf 10134659219) (lf 8265105225299742343240) (lf 10134659219) (lf 10134659219)) (node (lf 16980091037) (lf 6051198665889813790732) (lf 16980091037) (lf 16980091037)) (node (lf 1613989) (lf 12348686392) (lf 1613989) (lf 1613989)) (lf 3539303)) (node (node (lf 103914654638221) (lf 14966423564) (lf 103914654638221) (lf 103914654638221)) (node (lf 99739700883462732043010058) (lf 120955675049996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507124990184) (lf 116557896908816))) (node (node (node (lf 10000375941) (lf 138549740404776) (lf 10000375941) (lf 10000375941)) (node (lf 89462576903014139050622984) (lf 12348547128) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 119861130453138) (lf 8707773020082839044132) (lf 119861130453138) (lf 119861130453138)) (lf 8657969249)) (node (node (lf 5167620109) (lf 14227767372) (lf 5167620109) (lf 5167620109)) (node (lf 1466419) (lf 76974940848136) (lf 1466419) (lf 1466419)) (node (lf 51132995575837) (lf 8707908131370195288106) (lf 51132995575837) (lf 51132995575837)) (lf 3195205)) (node (node (lf 10182981046450943836164) (lf 1008922871206674508) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 46734412161093) (lf 8560027917512914272268) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196226605860044840) (lf 129754989428796) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3424633)) (node (node (lf 1319063) (lf 891794096455729172) (lf 1319063) (lf 1319063)) (node (lf 59929625469003) (lf 909808493555744788) (lf 59929625469003) (lf 59929625469003)) (lf 139104933028053) (lf 1008885487811264528))) (node (node (node (lf 13355786375) (lf 11677564974) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 1044942872669577284) (lf 1400875) (lf 1400875)) (node (lf 121510330671253) (lf 1044926379994775590) (lf 121510330671253) (lf 121510330671253)) (lf 3408145)) (node (node (lf 13892722831) (lf 136353669906516) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669463) (lf 8560036922513145774088) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 1098986069003108400) (lf 1826911) (lf 1826911)) (lf 3490127)) (node (node (lf 12282159239) (lf 8265123247394833252438) (lf 12282159239) (lf 12282159239)) (node (lf 118210990497927) (lf 846753699786522636) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 120959433146436) (lf 7181262891) (lf 7181262891)) (lf 16107044899)) (node (node (lf 6509830161) (lf 122606552743972) (lf 6509830161) (lf 6509830161)) (node (lf 44535523106831) (lf 6936723459416915230756) (lf 44535523106831) (lf 44535523106831)) (lf 136905708437736) (lf 11677319192))) (node (node (node (lf 110510650499207) (lf 9150485876150976970798) (lf 110510650499207) (lf 110510650499207)) (node (lf 4094042149) (lf 1044946171204460618) (lf 4094042149) (lf 4094042149)) (node (lf 1108007568553951382) (lf 129753513033766) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3473693)) (node (node (lf 82209907429036952849055752) (lf 9150666024534118629430) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 94905178124558541550600218) (lf 8560117987306438590472) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709958095008) (lf 15838576688) (lf 123709958095008) (lf 123709958095008)) (lf 3539291)) (node (node (lf 12550643867) (lf 9127583752) (lf 12550643867) (lf 12550643867)) (node (lf 57729796874249) (lf 846753701128798220) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194287) (lf 1062977062656868432) (lf 16175194287) (lf 16175194287)) (lf 756683907336044560)) (node (node (lf 1368103) (lf 1004413778718703654) (lf 1368103) (lf 1368103)) (node (lf 62127843434569) (lf 846766893926055972) (lf 62127843434569) (lf 62127843434569)) (lf 114852675792889672658288700) (lf 92369446043676))))) (node (node (node (node (node (lf 90117) (lf 131951865233436) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 909820589593149482) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750395977) (lf 990882084149395492) (lf 53331750395977) (lf 53331750395977)) (lf 139104664527037)) (node (node (lf 110512261177481) (lf 8265069182209072152622) (lf 110512261177481) (lf 110512261177481)) (node (lf 7315267597) (lf 1826896) (lf 7315267597) (lf 7315267597)) (node (lf 104576584825608357357961242) (lf 990885382684278826) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490079)) (node (node (lf 87970662170764) (lf 1008916274136842312) (lf 87970662170764) (lf 87970662170764)) (node (lf 1126003273486450858) (lf 882780299124572168) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 942187) (lf 1062977062656868400) (lf 942187) (lf 942187)) (lf 3440993)) (node (node (lf 14698373275) (lf 1004384090159480844) (lf 14698373275) (lf 14698373275)) (node (lf 127556839325892) (lf 882782498147827724) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129722695729) (lf 134156257230956) (lf 62129722695729) (lf 62129722695729)) (lf 9297915697060171284496))) (node (node (node (lf 2483101701) (lf 9150368779262130241576) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 127550328922160) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026216531) (lf 8707709969688055742500) (lf 63228026216531) (lf 63228026216531)) (lf 2056431)) (node (node (lf 13624254603) (lf 116560715481146) (lf 13624254603) (lf 13624254603)) (node (lf 130853629116558) (lf 1044956066809110620) (lf 130853629116558) (lf 130853629116558)) (node (lf 53332555816989) (lf 8707746001783609655338) (lf 53332555816989) (lf 53332555816989)) (lf 3326259)) (node (node (lf 14161207443) (lf 8855446071655795523656) (lf 14161207443) (lf 14161207443)) (node (lf 12685090977) (lf 8559955859918876213260) (lf 12685090977) (lf 12685090977)) (node (lf 108203214782563847118569510) (lf 127555697705016) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3244397)) (node (node (lf 6936696433977169445004) (lf 1099000914021089292) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 119860593516682) (lf 6272631656766815633428) (lf 119860593516682) (lf 119860593516682)) (lf 7852679251) (lf 136349106503696))) (node (node (node (lf 1105927) (lf 1008898681950797864) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 1004418178241675324) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734814781461) (lf 127554355527716) (lf 46734814781461) (lf 46734814781461)) (lf 3318163)) (node (node (lf 79174300680324) (lf 16912449612) (lf 79174300680324) (lf 79174300680324)) (node (lf 12483739827) (lf 738665108900970504) (lf 12483739827) (lf 12483739827)) (node (lf 121510733455517) (lf 1062950674377408560) (lf 121510733455517) (lf 121510733455517)) (lf 3162439)) (node (node (lf 116558702747794) (lf 1135026961187029068) (lf 116558702747794) (lf 116558702747794)) (node (lf 11953868501719538221060) (lf 91268860657676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175145161) (lf 108864805060676) (lf 16175145161) (lf 16175145161)) (lf 3219847)) (node (node (lf 1826971) (lf 1004418175557320724) (lf 1826971) (lf 1826971)) (node (lf 44535388872717) (lf 1098959680723877908) (lf 44535388872717) (lf 44535388872717)) (lf 7986667575) (lf 8265123208911926280208))) (node (node (node (lf 13356032135) (lf 123156980039726) (lf 13356032135) (lf 13356032135)) (node (lf 11678343306) (lf 945864779774967878) (lf 11678343306) (lf 11678343306)) (node (lf 1098995421161226388) (lf 7231970444888118886438) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3490067)) (node (node (lf 7600842263877932630150) (lf 123159932829786) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 8707628889501600137224) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 13556596784) (lf 1843423) (lf 1843423)) (lf 3342673)) (node (node (lf 31337759285257) (lf 14965792816) (lf 31337759285257) (lf 31337759285257)) (node (lf 117661570228358) (lf 990868890009862156) (lf 117661570228358) (lf 117661570228358)) (node (lf 8389533805) (lf 13288210502) (lf 8389533805) (lf 8389533805)) (lf 138546787221571)) (node (node (lf 15100813457) (lf 1004413778584485924) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717199) (lf 6567806592340562624548) (lf 131405532717199) (lf 131405532717199)) (lf 8389615731) (lf 12214255640)))) (node (node (node (node (lf 155655) (lf 8855337961075482624028) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 1062942977796333610) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750395921) (lf 6936777502612443775012) (lf 53331750395921) (lf 53331750395921)) (lf 1139548161054703804)) (node (node (lf 900812293645844612) (lf 9150666020136072118318) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7315365901) (lf 1044950569250971730) (lf 7315365901) (lf 7315365901)) (node (lf 121510733373595) (lf 8707664936990316838954) (lf 121510733373595) (lf 121510733373595)) (lf 3260709)) (node (node (lf 1543675923) (lf 7896134315027861192776) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 8560181037701221892104) (lf 1548349) (lf 1548349)) (node (lf 1908933) (lf 103366441533496) (lf 1908933) (lf 1908933)) (lf 3539297)) (node (node (lf 85835946946058649289785356) (lf 1004400582834143244) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127556839325832) (lf 8707754992490189996044) (lf 127556839325832) (lf 127556839325832)) (lf 111225898279995991999184944) (lf 8855220860888101011472))) (node (node (node (lf 2483200005) (lf 11274911784) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 1004406082942500914) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410953392339) (lf 107763145932836) (lf 120410953392339) (lf 120410953392339)) (lf 1958111)) (node (node (lf 13624500363) (lf 113263120072776) (lf 13624500363) (lf 13624500363)) (node (lf 26941189333009) (lf 1062977062656868447) (lf 26941189333009) (lf 26941189333009)) (node (lf 53332555767885) (lf 1044928579018293290) (lf 53332555767885) (lf 53332555767885)) (lf 3359035)) (node (node (lf 7748434236364146507923) (lf 9298239987019668127816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1540256) (lf 738667307924226060) (lf 1540256) (lf 1540256)) (node (lf 66527500754985) (lf 9003074058645175894072) (lf 66527500754985) (lf 66527500754985)) (lf 3482023)) (node (node (lf 221199) (lf 1004393986301149204) (lf 221199) (lf 221199)) (node (lf 44535388921925) (lf 90169885884436) (lf 44535388921925) (lf 44535388921925)) (lf 2007157) (lf 9150404794865009737744))) (node (node (node (lf 2617368583) (lf 8855401018067335692328) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160357) (lf 1062952873400983612) (lf 128105521160357) (lf 128105521160357)) (node (lf 64327672045589) (lf 9003074047650059616292) (lf 64327672045589) (lf 64327672045589)) (lf 3383707)) (node (node (lf 1171471) (lf 123159127523406) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 738665111048454152) (lf 1499191) (lf 1499191)) (node (lf 139103322218653) (lf 891820483057057840) (lf 139103322218653) (lf 139103322218653)) (lf 3162443)) (node (node (lf 1237015) (lf 1117024657037197388) (lf 1237015) (lf 1237015)) (node (lf 56630151028807) (lf 6936741460621285212172) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638012073) (lf 8560199085085080240196) (lf 15638012073) (lf 15638012073)) (lf 3359103)) (node (node (lf 999887088542466190) (lf 1044916484390510612) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 59929625468997) (lf 107762072190996) (lf 59929625468997) (lf 59929625468997)) (lf 2039929) (lf 756690501989793816))) (node (node (node (lf 40133852274697) (lf 6863008546213539004462) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288686605) (lf 990900776048754758) (lf 3288686605) (lf 3288686605)) (node (lf 12617996332616565440534) (lf 8707745999584586399782) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3375385)) (node (node (lf 26939175837705) (lf 136355548954736) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524279021593) (lf 74772159791112) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843297) (lf 120952453726256) (lf 1843297) (lf 1843297)) (lf 3342675)) (node (node (lf 10330428900450345582600) (lf 738665112055087112) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 40136939708425) (lf 6789203536828359393292) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980517101) (lf 9003056051943247773766) (lf 16980517101) (lf 16980517101)) (lf 79169937670160)) (node (node (lf 352291) (lf 14966620196) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 7305676355290286866468) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16980599003) (lf 15033171992)))) (node (node (node (node (lf 1204357) (lf 1080949679992700956) (lf 1204357) (lf 1204357)) (node (lf 100066833784966) (lf 111057050353712) (lf 100066833784966) (lf 100066833784966)) (node (lf 62127843385361) (lf 8560118002699601379364) (lf 62127843385361) (lf 62127843385361)) (lf 1007735)) (node (node (lf 1006739467) (lf 12214435894) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 14764728412) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8191345281055680184474) (lf 8560118005998136262698) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309863)) (node (node (lf 5570256915) (lf 9298086864632337252424) (lf 5570256915) (lf 5570256915)) (node (lf 8389107741) (lf 1062924286098538504) (lf 8389107741) (lf 8389107741)) (node (lf 1941669) (lf 108863999754296) (lf 1941669) (lf 1941669)) (lf 3342691)) (node (node (lf 103914386186381) (lf 945832893937762316) (lf 103914386186381) (lf 103914386186381)) (node (lf 58829174317131) (lf 9395896332) (lf 58829174317131) (lf 58829174317131)) (lf 111225898279994892218925104) (lf 109960827043856))) (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (node (lf 57728186064937) (lf 14966734898) (lf 57728186064937) (lf 57728186064937)) (node (lf 981902380739747986) (lf 108862657576996) (lf 981902380739747986) (lf 981902380739747986)) (lf 8658067553)) (node (node (lf 1946296333) (lf 136352864600136) (lf 1946296333) (lf 1946296333)) (node (lf 7583703057) (lf 6789032397843495747592) (lf 7583703057) (lf 7583703057)) (node (lf 53332555702301) (lf 129753781469226) (lf 53332555702301) (lf 53332555702301)) (lf 3350935)) (node (node (lf 46731190542357) (lf 1117005965339246668) (lf 46731190542357) (lf 46731190542357)) (node (lf 614467) (lf 7453223273088327909388) (lf 614467) (lf 614467)) (node (lf 62129453998121) (lf 12617121852) (lf 62129453998121) (lf 62129453998121)) (lf 3309941)) (node (node (lf 778255) (lf 1004400583371014164) (lf 778255) (lf 778255)) (node (lf 51132458688581) (lf 8707628896098669903892) (lf 51132458688581) (lf 51132458688581)) (lf 1675407238955417684) (lf 8855337954478412857360))) (node (node (node (lf 9597689991) (lf 100067235512366) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 14966882372) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510330785941) (lf 846767993437683750) (lf 121510330785941) (lf 121510330785941)) (lf 3326217)) (node (node (lf 9731956875) (lf 119860995244116) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 8707601867903835865096) (lf 101717107957927) (lf 101717107957927)) (node (lf 9298167940976811344028) (lf 990899676335603760) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3359055)) (node (node (lf 5838659603) (lf 9298167932724164952142) (lf 5838659603) (lf 5838659603)) (node (lf 98531217785703672605851654) (lf 8560054939110678544396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742795) (lf 1062957271447371844) (lf 7315742795) (lf 7315742795)) (lf 548888)) (node (node (lf 6509830173) (lf 1004393987374891044) (lf 6509830173) (lf 6509830173)) (node (lf 100344827939109294114897932) (lf 134150351650836) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13872528070710259417144) (lf 92364077334552))) (node (node (node (lf 79791760605864921497911300) (lf 9297978763947629002798) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315218469) (lf 1004418179181199434) (lf 7315218469) (lf 7315218469)) (node (lf 118211661586583) (lf 1062940778772955174) (lf 118211661586583) (lf 118211661586583)) (lf 3375389)) (node (node (lf 82208726765350394861289480) (lf 8265042165009354391606) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 136351858475176) (lf 1062924286098276360) (lf 136351858475176) (lf 136351858475176)) (node (lf 106390194929471084095471648) (lf 1098993765584617520) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3473751)) (node (node (lf 6107144219) (lf 1004413776705437704) (lf 6107144219) (lf 6107144219)) (node (lf 57729796874309) (lf 8707691942095406694412) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584210991) (lf 129755928952906) (lf 7584210991) (lf 7584210991)) (lf 6420223621556246741008)) (node (node (lf 1315073083908046852) (lf 1099000915631702052) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 62127843434573) (lf 8707628904894762926116) (lf 62127843434573) (lf 62127843434573)) (lf 68727329366109) (lf 927851479636181016)))) (node (node (node (node (lf 80273610948740) (lf 7379481348182792060968) (lf 80273610948740) (lf 80273610948740)) (node (lf 22542605918217) (lf 778288) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553901283135817486237712) (lf 7305757420083579682852) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 974943)) (node (node (lf 80396297311661228071944203) (lf 119858981978166) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 131403384938639) (lf 15838576735) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810525) (lf 846770193803214890) (lf 1810525) (lf 1810525)) (lf 3178801)) (node (node (lf 10403094675) (lf 8855401035659521736776) (lf 10403094675) (lf 10403094675)) (node (lf 138551150198940) (lf 666609713886167052) (lf 138551150198940) (lf 138551150198940)) (node (lf 1099008067021340836) (lf 1044936275599687736) (lf 1099008067021340836) (lf 1099008067021340836)) (lf 3178857)) (node (node (lf 103914386137229) (lf 1004423672578670604) (lf 103914386137229) (lf 103914386137229)) (node (lf 99740291179273090748661770) (lf 127552744914956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175186156) (lf 117657408552976))) (node (node (node (lf 11074117765) (lf 900812289551695912) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826477860678582280) (lf 12348809272) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1744981) (lf 11006509092) (lf 1744981) (lf 1744981)) (lf 3162371)) (node (node (lf 86321394720907) (lf 14630469708) (lf 86321394720907) (lf 86321394720907)) (node (lf 11289920815357227327522) (lf 8707493781512778776584) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725718491165) (lf 1044932977064558640) (lf 68725718491165) (lf 68725718491165)) (lf 3227973)) (node (node (lf 10182981046451145187332) (lf 1080980466318344268) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 42336097181701) (lf 8707601870102859120652) (lf 42336097181701) (lf 42336097181701)) (node (lf 13282160193960348811304) (lf 134153036005436) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3449251)) (node (node (lf 1319055) (lf 1004411578487455764) (lf 1319055) (lf 1319055)) (node (lf 51132458688525) (lf 9932505108) (lf 51132458688525) (lf 51132458688525)) (lf 16712114389) (lf 1080943082922934288))) (node (node (node (lf 11208351879) (lf 113261375242286) (lf 11208351879) (lf 11208351879)) (node (lf 3959808043) (lf 1062957271447494724) (lf 3959808043) (lf 3959808043)) (node (lf 134705007206549) (lf 1062940778772693030) (lf 134705007206549) (lf 134705007206549)) (lf 3440913)) (node (node (lf 11745222795) (lf 138552693194836) (lf 11745222795) (lf 11745222795)) (node (lf 828762948696850582) (lf 8707610875103090622472) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 794719) (lf 108857020432432) (lf 794719) (lf 794719)) (lf 3178833)) (node (node (lf 14429642887) (lf 9298239996915272777818) (lf 14429642887) (lf 14429642887)) (node (lf 117661570236615) (lf 882782497342357516) (lf 117661570236615) (lf 117661570236615)) (node (lf 1941613) (lf 127556503011396) (lf 1941613) (lf 1941613)) (lf 16107044931)) (node (node (lf 10805813393) (lf 1004400584444756004) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929465358) (lf 747687703466000420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1121531563521933496) (lf 819750793317302296))) (node (node (node (lf 110512261111943) (lf 927837185985052718) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288637453) (lf 1062960569982378058) (lf 3288637453) (lf 3288637453)) (node (lf 1108007568553853078) (lf 828755793683021866) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3490077)) (node (node (lf 79724190736521) (lf 927851479636213832) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916399648939) (lf 8707691939896383438856) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709958095008) (lf 16375513136) (lf 123709958095008) (lf 123709958095008)) (lf 3277149)) (node (node (lf 14698127515) (lf 14966390792) (lf 14698127515) (lf 14698127515)) (node (lf 12101424440460528091144) (lf 103363488743436) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040714415) (lf 1099005860212703312) (lf 16040714415) (lf 16040714415)) (lf 7600815242275805528080)) (node (node (lf 30239321546759) (lf 14966636582) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535523123217) (lf 882795691481890852) (lf 44535523123217) (lf 44535523123217)) (lf 114852675792889672121417788) (lf 95667980976156))))) (node (node (node (node (node (lf 155653) (lf 136349911810076) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 1004418177033715754) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843418185) (lf 1044925280483147812) (lf 62127843418185) (lf 62127843418185)) (lf 139104664395965)) (node (node (lf 756683911430455428) (lf 9150512897748741242926) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4093943821) (lf 14093639762) (lf 4093943821) (lf 4093943821)) (node (lf 121510733439179) (lf 1044928579018031146) (lf 121510733439179) (lf 121510733439179)) (lf 3522847)) (node (node (lf 87970662170760) (lf 1080973869248512072) (lf 87970662170760) (lf 87970662170760)) (node (lf 1126003273486450842) (lf 107761266884616) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13060808272824844697634) (lf 1099005860212703280) (lf 13060808272824844697634) (lf 13060808272824844697634)) (lf 3473761)) (node (node (lf 1286173) (lf 738667311078342668) (lf 1286173) (lf 1286173)) (node (lf 110514207752328) (lf 107761535320076) (lf 110514207752328) (lf 110514207752328)) (lf 62129722499121) (lf 95667175669776))) (node (node (node (lf 4630585349) (lf 100066832859176) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061861) (lf 129749620613168) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438020456222141603906) (lf 9002857874867945439268) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2056415)) (node (node (lf 11476787339) (lf 131953878499386) (lf 11476787339) (lf 11476787339)) (node (lf 3288719401) (lf 1062970465587028060) (lf 3288719401) (lf 3288719401)) (node (lf 51133398294557) (lf 9002893906963499352106) (lf 51133398294557) (lf 51133398294557)) (lf 3359031)) (node (node (lf 12013756563) (lf 9150593976835685220424) (lf 12013756563) (lf 12013756563)) (node (lf 12617973920) (lf 8707529812508821061644) (lf 12617973920) (lf 12617973920)) (node (lf 1908841) (lf 129754720993336) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 270351) (lf 738671709124853780) (lf 270351) (lf 270351)) (node (lf 13826089098) (lf 738671705970737172) (lf 13826089098) (lf 13826089098)) (lf 7852679219) (lf 138548129792016))) (node (node (node (lf 1006706695) (lf 1080956277062467624) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160359) (lf 12617244732) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327135158293) (lf 129753378816036) (lf 64327135158293) (lf 64327135158293)) (lf 3326211)) (node (node (lf 85771571798154) (lf 116562057658446) (lf 85771571798154) (lf 85771571798154)) (node (lf 12215279762) (lf 6789140484234552836104) (lf 12215279762) (lf 12215279762)) (node (lf 139103053766813) (lf 12616958000) (lf 139103053766813) (lf 139103053766813)) (lf 3211591)) (node (node (lf 116558232961156) (lf 1080987063388209228) (lf 116558232961156) (lf 116558232961156)) (node (lf 11953868503918561476612) (lf 8707610877302113878028) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175145129) (lf 8560181070686570725444) (lf 16175145129) (lf 16175145129)) (lf 3391869)) (node (node (lf 1237135) (lf 9932890132) (lf 1237135) (lf 1237135)) (node (lf 59929625501773) (lf 101165002326036) (lf 59929625501773) (lf 59929625501773)) (lf 16712130775) (lf 8855446040869469945872))) (node (node (node (lf 1122313) (lf 131953073193006) (lf 1122313) (lf 1122313)) (node (lf 12483649674) (lf 1004418178912763974) (lf 12483649674) (lf 12483649674)) (node (lf 1098999269653250196) (lf 846767994779959334) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3277077)) (node (node (lf 1187857) (lf 136354072559706) (lf 1187857) (lf 1187857)) (node (lf 31339772715033) (lf 828737101985349640) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827035) (lf 990902974870536240) (lf 1827035) (lf 1827035)) (lf 3162451)) (node (node (lf 10330428900450345598996) (lf 1826879) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1646665) (lf 1044912086343614476) (lf 1646665) (lf 1646665)) (node (lf 7584194637) (lf 1062958370958999622) (lf 7584194637) (lf 7584194637)) (lf 1080977167783411747)) (node (node (lf 1843361) (lf 945846088077295652) (lf 1843361) (lf 1843361)) (node (lf 131405532684431) (lf 6789167521225479897124) (lf 131405532684431) (lf 131405532684431)) (lf 8389615723) (lf 13422362648)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848888547278876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800968704134) (lf 122607492284464) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 62127843418129) (lf 97867541135396) (lf 62127843418129) (lf 62127843418129)) (lf 1056891)) (node (node (lf 900812294115631238) (lf 9298239972726016966702) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1433647) (lf 1062964968028889170) (lf 1433647) (lf 1433647)) (node (lf 138003407855819) (lf 7231952432688632627242) (lf 138003407855819) (lf 138003407855819)) (lf 3309861)) (node (node (lf 3422724115) (lf 8265069196502723313736) (lf 3422724115) (lf 3422724115)) (node (lf 4094124061) (lf 8707754990291166740488) (lf 4094124061) (lf 4094124061)) (node (lf 1908901) (lf 8707709980683172020280) (lf 1908901) (lf 1908901)) (lf 3162467)) (node (node (lf 85837127537679366701088780) (lf 846753702135431180) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127556839309448) (lf 909804095912099852) (lf 127556839309448) (lf 127556839309448)) (lf 111225344864161882050265136) (lf 9150368766067990708240))) (node (node (node (lf 4630683653) (lf 113260972589096) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999397) (lf 1004411580500721714) (lf 57728185999397) (lf 57728185999397)) (node (lf 118211795902611) (lf 8560172045895129923620) (lf 118211795902611) (lf 118211795902611)) (lf 137455464202462)) (node (node (lf 1155085) (lf 116561655005256) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 1099008066416705644) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725987057749) (lf 1062942977796210730) (lf 68725987057749) (lf 68725987057749)) (lf 3440955)) (node (node (lf 1220629) (lf 981897974504865868) (lf 1220629) (lf 1220629)) (node (lf 1507488) (lf 6789140486433576091660) (lf 1507488) (lf 1507488)) (node (lf 57731273269289) (lf 7453367414664683094076) (lf 57731273269289) (lf 57731273269289)) (lf 3506545)) (node (node (lf 778267) (lf 81370236190740) (lf 778267) (lf 778267)) (node (lf 51132727140427) (lf 8707601874500905631764) (lf 51132727140427) (lf 51132727140427)) (lf 68727597867123) (lf 900799095412162576))) (node (node (node (lf 4764852231) (lf 8855446054063609479208) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160329) (lf 909834883244310596) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327135043605) (lf 6936741474914936373286) (lf 64327135043605) (lf 64327135043605)) (lf 3178761)) (node (node (lf 3154255887) (lf 131955220676686) (lf 3154255887) (lf 3154255887)) (node (lf 30239992635415) (lf 90169080578056) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053717661) (lf 909834881834975280) (lf 139103053717661) (lf 139103053717661)) (lf 3195211)) (node (node (lf 1677910023) (lf 1135039055815114828) (lf 1677910023) (lf 1677910023)) (node (lf 56630151012359) (lf 7231889365801174908940) (lf 56630151012359) (lf 56630151012359)) (node (lf 136905372803273) (lf 8707773037675025088580) (lf 136905372803273) (lf 136905372803273)) (lf 3383707)) (node (node (lf 1318945) (lf 1062930883168428052) (lf 1318945) (lf 1318945)) (node (lf 51132458639373) (lf 115458653700116) (lf 51132458639373) (lf 51132458639373)) (lf 70926621122665) (lf 85767007469592))) (node (node (node (lf 40134926016521) (lf 7379517380278345973806) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315267627) (lf 1044943972181205062) (lf 7315267627) (lf 7315267627)) (node (lf 12618104422856248672278) (lf 8707755006783841157158) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3408153)) (node (node (lf 44531361882121) (lf 138554572243056) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639145) (lf 9127198728) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450695248) (lf 127550328799280) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3424597)) (node (node (lf 1946378259) (lf 1004396184519131144) (lf 1946378259) (lf 1946378259)) (node (lf 57729796874311) (lf 7231952416195958210572) (lf 57729796874311) (lf 57729796874311)) (node (lf 16913400045) (lf 1044946171204337738) (lf 16913400045) (lf 16913400045)) (lf 1080943082922508304)) (node (node (lf 417827) (lf 1044925280483532836) (lf 417827) (lf 417827)) (node (lf 1071978770998018190) (lf 765702101975515172) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846119099) (lf 16107044888)))) (node (node (node (node (lf 1138823) (lf 8265069172313467502620) (lf 1138823) (lf 1138823)) (node (lf 100067236438150) (lf 122609103093808) (lf 100067236438150) (lf 100067236438150)) (node (lf 62128917192721) (lf 8707691955289546227748) (lf 62128917192721) (lf 62128917192721)) (lf 1007727)) (node (node (lf 5033271307) (lf 113261912113206) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 14967079004) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675162) (lf 8707691958588081111082) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424553)) (node (node (lf 5570453523) (lf 8265096218100487585864) (lf 5570453523) (lf 5570453523)) (node (lf 12685107357) (lf 127552476479496) (lf 12685107357) (lf 12685107357)) (node (lf 2007237) (lf 8707755016679445807160) (lf 2007237) (lf 2007237)) (lf 3424615)) (node (node (lf 121508719730843) (lf 1004418175020449804) (lf 121508719730843) (lf 121508719730843)) (node (lf 58829979639883) (lf 1044912086343876620) (lf 58829979639883) (lf 58829979639883)) (lf 132507192107241) (lf 9664299024))) (node (node (node (lf 11074084997) (lf 131952670539816) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 1062947375842844722) (lf 57727649128457) (lf 57727649128457)) (node (lf 117661972979858) (lf 8560181053094384680996) (lf 117661972979858) (lf 117661972979858)) (lf 8658034801)) (node (node (lf 42333143965709) (lf 138551887888456) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695639569) (lf 6936606350433440595976) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725987057693) (lf 134151828045866) (lf 68725987057693) (lf 68725987057693)) (lf 3547567)) (node (node (lf 10182981046451145187346) (lf 1135020364117164108) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 680003) (lf 738667310071709708) (lf 680003) (lf 680003)) (node (lf 66527500509225) (lf 1062952873400860732) (lf 66527500509225) (lf 66527500509225)) (lf 3252619)) (node (node (lf 86441664369572614215221262) (lf 828743701672427540) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551710789) (lf 882786895388868628) (lf 59928551710789) (lf 59928551710789)) (lf 1675407239156768852) (lf 9150485859658302554128))) (node (node (node (lf 10134560903) (lf 102266258800686) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468488) (lf 990899676537126980) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134704470319253) (lf 882796790993518630) (lf 134704470319253) (lf 134704470319253)) (lf 3440907)) (node (node (lf 9731956871) (lf 123159530176596) (lf 9731956871) (lf 9731956871)) (node (lf 101717107859607) (lf 747672308155727880) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520860) (lf 1044942872669356080) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3440975)) (node (node (lf 12282159251) (lf 9150666037728258162766) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821732469624815622) (lf 8707628891700623392780) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 1098986069003206724) (lf 7315742763) (lf 7315742763)) (lf 11677319203)) (node (node (lf 2214797329) (lf 1004396186398179364) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 747687701318516772) (lf 1695823) (lf 1695823)) (lf 136905775554745) (lf 1008898681950502936))) (node (node (node (lf 79791760605869319544422404) (lf 8265042160611307880494) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7315365931) (lf 13556768842) (lf 7315365931) (lf 7315365931)) (node (lf 1108007568553951430) (lf 120957419880486) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3391773)) (node (node (lf 82209907356971112272592904) (lf 9150485880549023481910) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 67623924949019) (lf 1098953083654111240) (lf 67623924949019) (lf 67623924949019)) (node (lf 12987084341976450596896) (lf 14764703792) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3359067)) (node (node (lf 10537361555) (lf 945830694914506760) (lf 10537361555) (lf 10537361555)) (node (lf 44535120437257) (lf 9002839847275296391180) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449731119) (lf 15570108496) (lf 7449731119) (lf 7449731119)) (lf 92368640737296)) (node (node (lf 11342749829) (lf 1004396186532397094) (lf 11342749829) (lf 11342749829)) (node (lf 44535523155985) (lf 9002776810074652622884) (lf 44535523155985) (lf 44535523155985)) (lf 68727329366077) (lf 113254932774936)))) (node (node (node (node (lf 1089541) (lf 783718699239850024) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 1826864) (lf 57727112241189) (lf 57727112241189)) (node (lf 101553901350691461298454544) (lf 7453331372673524531236) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 909407)) (node (node (lf 9597722763) (lf 123157516910646) (lf 9597722763) (lf 9597722763)) (node (lf 96218677297294) (lf 15839518828) (lf 96218677297294) (lf 96218677297294)) (node (lf 53332555817045) (lf 8560136020396645777450) (lf 53332555817045) (lf 53332555817045)) (lf 3211569)) (node (node (lf 12013707411) (lf 9150548940839411433544) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 6789068428839538032652) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 1062950674377605176) (lf 7047274567) (lf 7047274567)) (lf 3211625)) (node (node (lf 121506572181645) (lf 1044912086343999500) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291233316286277107722) (lf 129751768203276) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16175186152) (lf 119856431841296))) (node (node (node (lf 13221601413) (lf 7600959370658021179432) (lf 13221601413) (lf 13221601413)) (node (lf 89464347826477860678565896) (lf 14966784056) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 51132995625029) (lf 1044925280483409956) (lf 51132995625029) (lf 51132995625029)) (lf 3187075)) (node (node (lf 86321394720901) (lf 15033172044) (lf 86321394720901) (lf 86321394720901)) (node (lf 11289920813158002606098) (lf 81372987424776) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 105181121531399715726983244) (lf 882806686598234160) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3260741)) (node (node (lf 117108525670547) (lf 981902372551442508) (lf 117108525670547) (lf 117108525670547)) (node (lf 11953868503918762827842) (lf 9002749775282748817420) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 13282196222757367775272) (lf 8707908141265799938108) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3506553)) (node (node (lf 1826977) (lf 909808494965243924) (lf 1826977) (lf 1826977)) (node (lf 59928551710733) (lf 990873288056373268) (lf 59928551710733) (lf 59928551710733)) (lf 138555110105300) (lf 1116971880478769168))) (node (node (node (lf 13355835527) (lf 116559910174766) (lf 13355835527) (lf 13355835527)) (node (lf 102816082649227) (lf 1062972120760156228) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704470204565) (lf 1098969576328527910) (lf 134704470204565) (lf 134704470204565)) (lf 3457297)) (node (node (lf 13892706443) (lf 123159664394326) (lf 13892706443) (lf 13892706443)) (node (lf 1107986675685277846) (lf 6789167505832317108232) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 778331) (lf 13288128560) (lf 778331) (lf 778331)) (lf 3211601)) (node (node (lf 14429905047) (lf 9150666047623862812768) (lf 14429905047) (lf 14429905047)) (node (lf 963883583378350214) (lf 909804095509233676) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7584194667) (lf 129755526299716) (lf 7584194667) (lf 7584194667)) (lf 16643981347)) (node (node (lf 1319069) (lf 891802892548751396) (lf 1319069) (lf 1319069)) (node (lf 100949364644900102929432590) (lf 91270471270436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905708437688) (lf 900815587817930776))) (node (node (node (lf 92918464454789) (lf 1008901980485681198) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315267621) (lf 1062972121162809418) (lf 7315267621) (lf 7315267621)) (node (lf 9076798001593970114710) (lf 882798990016774186) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522845)) (node (node (lf 88520417976457) (lf 954873077803089992) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916399648923) (lf 7231970428395444469768) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101313184) (lf 1044956066809086000) (lf 15101313184) (lf 15101313184)) (lf 3318163)) (node (node (lf 12550627475) (lf 990866691188293640) (lf 12550627475) (lf 12550627475)) (node (lf 110514274869385) (lf 8560136003903971360780) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957436039342) (lf 129757136912476) (lf 131957436039342) (lf 131957436039342)) (lf 8264898028930557345808)) (node (node (lf 56628540153895) (lf 1004423674323501094) (lf 56628540153895) (lf 56628540153895)) (node (lf 62128917192783) (lf 909817289648767012) (lf 62128917192783) (lf 62128917192783)) (lf 114852675792886373586534460) (lf 8264925057125391384604))))) (node (node (node (node (node (lf 286725) (lf 900805692481929244) (lf 286725) (lf 286725)) (node (lf 96218610196615) (lf 14966669354) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535388905489) (lf 1062939679261065252) (lf 44535388905489) (lf 44535388905489)) (lf 139104127525053)) (node (node (lf 900799099506311300) (lf 9298140893534214635566) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315365925) (lf 14966997074) (lf 7315365925) (lf 7315365925)) (node (lf 121510733439131) (lf 1062942977795948586) (lf 121510733439131) (lf 121510733439131)) (lf 3178789)) (node (node (lf 87970662154376) (lf 1117002666804346952) (lf 87970662154376) (lf 87970662154376)) (node (lf 1126003273486385306) (lf 8560172030501967134728) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1941737) (lf 101167015591986) (lf 1941737) (lf 1941737)) (lf 3490145)) (node (node (lf 15944730714125) (lf 765688908842614796) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044945627757707400) (lf 8560172032700990390284) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129454063665) (lf 7379481334988652527632))) (node (node (node (lf 2483134469) (lf 102265856147496) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 129757338239024) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438002440724053245970) (lf 7305793448880598712356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2023663)) (node (node (lf 13624270987) (lf 136351925076026) (lf 13624270987) (lf 13624270987)) (node (lf 3288719377) (lf 1062972122370768988) (lf 3288719377) (lf 3288719377)) (node (lf 68725718605901) (lf 891806190077001770) (lf 68725718605901) (lf 68725718605901)) (lf 3424567)) (node (node (lf 14161240211) (lf 9298167929425630068808) (lf 14161240211) (lf 14161240211)) (node (lf 1540280) (lf 6125057699778824273932) (lf 1540280) (lf 1540280)) (node (lf 62129454243913) (lf 134152767569976) (lf 62129454243913) (lf 62129454243913)) (lf 3441009)) (node (node (lf 778273) (lf 1004392886789505044) (lf 778273) (lf 778273)) (node (lf 14631395466) (lf 6789140490831622602772) (lf 14631395466) (lf 14631395466)) (lf 8255332403) (lf 7379517363785671557136))) (node (node (node (lf 2617319431) (lf 8265069178910537269288) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 14966816828) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327672045637) (lf 134151425392676) (lf 64327672045637) (lf 64327672045637)) (lf 3350935)) (node (node (lf 85771370446980) (lf 117661569302606) (lf 85771370446980) (lf 85771370446980)) (node (lf 12483715218) (lf 7231862342004387381256) (lf 12483715218) (lf 12483715218)) (node (lf 139103322218709) (lf 1044938474622779440) (lf 139103322218709) (lf 139103322218709)) (lf 3293511)) (node (node (lf 954848892909928580) (lf 1117015860944044108) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1630279) (lf 765688905688498188) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 909834882237677636) (lf 16712016073) (lf 16712016073)) (lf 3416479)) (node (node (lf 1826967) (lf 14966489108) (lf 1826967) (lf 1826967)) (node (lf 51132727140365) (lf 103364025614356) (lf 51132727140365) (lf 51132727140365)) (lf 16712130743) (lf 9150593946049359642640))) (node (node (node (lf 22541129293831) (lf 136351119769646) (lf 22541129293831) (lf 22541129293831)) (node (lf 3288686629) (lf 13288333382) (lf 3288686629) (lf 3288686629)) (node (lf 1761367) (lf 8707709970787567370278) (lf 1761367) (lf 1761367)) (lf 3293461)) (node (node (lf 26939175854089) (lf 131956428636256) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524279136297) (lf 846751500763267080) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 1062960569982206000) (lf 1827031) (lf 1827031)) (lf 3195219)) (node (node (lf 10330428896601853558792) (lf 630578720997998600) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 44535120453701) (lf 1062926485121531916) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389501005) (lf 1098987168514834502) (lf 8389501005) (lf 8389501005)) (lf 756683904919994384)) (node (node (lf 303139) (lf 1004418176631062564) (lf 303139) (lf 303139)) (node (lf 1071978770998051014) (lf 6936741473815424745508) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8389615707) (lf 622616)))) (node (node (node (node (lf 1106053) (lf 981870486714155036) (lf 1106053) (lf 1106053)) (node (lf 100067236446375) (lf 122608700391472) (lf 100067236446375) (lf 100067236446375)) (node (lf 62128917192777) (lf 8707664933691781955620) (lf 62128917192777) (lf 62128917192777)) (lf 1056879)) (node (node (lf 900812294115631236) (lf 9298276001523035996206) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 26941189349415) (lf 1062972121699680338) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410684874907) (lf 7305739408983605051434) (lf 120410684874907) (lf 120410684874907)) (lf 3326245)) (node (node (lf 5570207763) (lf 8855365006862502707272) (lf 5570207763) (lf 5570207763)) (node (lf 8389107771) (lf 9127460872) (lf 8389107771) (lf 8389107771)) (node (lf 2007277) (lf 107764488110136) (lf 2007277) (lf 2007277)) (lf 3228003)) (node (node (lf 85837127663781805736280076) (lf 1004410478438940684) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663051) (lf 111060070252556) (lf 1663051) (lf 1663051)) (lf 111225898279995991998988336) (lf 100065222246416))) (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 1004413779524010034) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410819158163) (lf 8707745998485074772004) (lf 120410819158163) (lf 120410819158163)) (lf 8658067577)) (node (node (lf 1140957195) (lf 123158724870216) (lf 1140957195) (lf 1140957195)) (node (lf 3288670225) (lf 6051162634893771505672) (lf 3288670225) (lf 3288670225)) (node (lf 53332555767837) (lf 120957688315946) (lf 53332555767837) (lf 53332555767837)) (lf 3506491)) (node (node (lf 15944596496403) (lf 1008919572671742028) (lf 15944596496403) (lf 15944596496403)) (node (lf 565315) (lf 6936714439023520940044) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 8707746011679214305340) (lf 66528037642313) (lf 66528037642313)) (lf 3178869)) (node (node (lf 516119) (lf 122605479002132) (lf 516119) (lf 516119)) (node (lf 59928820162635) (lf 91269397528596) (lf 59928820162635) (lf 59928820162635)) (lf 68727597867093) (lf 7600959357463881646096))) (node (node (node (lf 4764917767) (lf 9150666016837537234984) (lf 4764917767) (lf 4764917767)) (node (lf 828755251310133384) (lf 1004413780731969604) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12544308438262509879316) (lf 8707628905994274553894) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3211529)) (node (node (lf 5301739535) (lf 136353267253326) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 8117306057544056471560) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520916) (lf 107757508788272) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3391821)) (node (node (lf 3691192343) (lf 8855446074954330406990) (lf 3691192343) (lf 3691192343)) (node (lf 98531217821735768226848834) (lf 765688907835981836) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132506789159081) (lf 13153992772) (lf 132506789159081) (lf 132506789159081)) (lf 3506559)) (node (node (lf 2214830105) (lf 1062972117538930708) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 120956211920916) (lf 59928551661581) (lf 59928551661581)) (lf 66528306077753) (lf 11274616856))) (node (node (node (lf 40134926082057) (lf 819750794793762862) (lf 40134926082057) (lf 40134926082057)) (node (lf 4093992997) (lf 1062958370959122502) (lf 4093992997) (lf 4093992997)) (node (lf 12618104422856248573974) (lf 11140726822) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3424537)) (node (node (lf 44533509398541) (lf 138555109113976) (lf 44533509398541) (lf 44533509398541)) (node (lf 16711622839) (lf 990866690986606600) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600452128) (lf 129749620490288) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359063)) (node (node (lf 1946378251) (lf 1004410478170505224) (lf 1946378251) (lf 1946378251)) (node (lf 44535120453641) (lf 101164465455116) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 1062960569982255178) (lf 1957999) (lf 1957999)) (lf 6198808649475800924176)) (node (node (lf 1351717) (lf 1062939679261450276) (lf 1351717) (lf 1351717)) (node (lf 44535523156041) (lf 93469494558756) (lf 44535523156041) (lf 44535523156041)) (lf 2072701) (lf 16643981336)))) (node (node (node (node (lf 1204359) (lf 8043735265026314502172) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 115455096930352) (lf 1384489) (lf 1384489)) (node (lf 101553901350691461298487368) (lf 9002839860469435924516) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 1007711)) (node (node (lf 2885804043) (lf 116560447045686) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971431) (lf 15570108511) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029609626) (lf 9002839863767970807850) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359023)) (node (node (lf 82814444134824463330082835) (lf 8043744296414825070664) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16980091067) (lf 129751499767816) (lf 16980091067) (lf 16980091067)) (node (lf 2007205) (lf 111063023042616) (lf 2007205) (lf 2007205)) (lf 3506535)) (node (node (lf 121506840682645) (lf 9396019212) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291233317385855918146) (lf 1062926485121794060) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 132507124990184) (lf 113259361976336))) (node (node (node (lf 13221568645) (lf 136350717116456) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 1062972119552196658) (lf 57728185999369) (lf 57728185999369)) (node (lf 119860996235410) (lf 8707755005684329529380) (lf 119860996235410) (lf 119860996235410)) (lf 8658034785)) (node (node (lf 5167521805) (lf 13825065036) (lf 5167521805) (lf 5167521805)) (node (lf 11216124826914795094032) (lf 630578719991365640) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725718556749) (lf 8707854088174666743850) (lf 68725718556749) (lf 68725718556749)) (lf 3178821)) (node (node (lf 10182981044251920580612) (lf 981901273039798348) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1613893) (lf 90169349013516) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044872) (lf 127555966140476) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3375481)) (node (node (lf 1319067) (lf 1004410478975811604) (lf 1319067) (lf 1319067)) (node (lf 42336231399437) (lf 891794094777827348) (lf 42336231399437) (lf 42336231399437)) (lf 16980582645) (lf 927820693310636048))) (node (node (node (lf 11208302727) (lf 109962840309806) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962452104) (lf 1004423676336767044) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 134705007206597) (lf 11140464678) (lf 134705007206597) (lf 134705007206597)) (lf 3375377)) (node (node (lf 11745239183) (lf 131955623329876) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669479) (lf 91268592222216) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232471708) (lf 1062957271447273520) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3457359)) (node (node (lf 14429642899) (lf 8265123246295321624660) (lf 14429642899) (lf 14429642899)) (node (lf 118211393167559) (lf 828739301008605196) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266891) (lf 115461874925636) (lf 8255266891) (lf 8255266891)) (lf 11677491246)) (node (node (lf 6509830169) (lf 90166329212964) (lf 6509830169) (lf 6509830169)) (node (lf 44535523139655) (lf 6789149506826970382372) (lf 44535523139655) (lf 44535523139655)) (lf 136905775456441) (lf 1080956277062172696))) (node (node (node (lf 92918464454791) (lf 8855337970971087274030) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315218445) (lf 14966931530) (lf 7315218445) (lf 7315218445)) (node (lf 999917328870719638) (lf 127554489745446) (lf 999917328870719638) (lf 999917328870719638)) (lf 3440925)) (node (node (lf 82209907429036952849072140) (lf 9150593966940080570422) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 94905178124558541550665754) (lf 101164197019656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101313244) (lf 15570108464) (lf 15101313244) (lf 15101313244)) (lf 3440987)) (node (node (lf 10537361547) (lf 1004418174752014344) (lf 10537361547) (lf 10537361547)) (node (lf 57729259970569) (lf 7231970430594467725324) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194319) (lf 15838576720) (lf 16175194319) (lf 16175194319)) (lf 7379454313390888255504)) (node (node (lf 11275640964) (lf 1004411579695415334) (lf 11275640964) (lf 11275640964)) (node (lf 53331750412361) (lf 828752495148138532) (lf 53331750412361) (lf 53331750412361)) (lf 68727329235005) (lf 131948912148504)))) (node (node (node (node (lf 872488965) (lf 8264925063722461151272) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 120952655151152) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 846766895268331556) (lf 1728595) (lf 1728595)) (lf 115457138689183988937637950)) (node (node (lf 10403029131) (lf 131953610063926) (lf 10403029131) (lf 10403029131)) (node (lf 130853629149350) (lf 16375513183) (lf 130853629149350) (lf 130853629149350)) (node (lf 53332555817037) (lf 8707709972986590625834) (lf 53332555817037) (lf 53332555817037)) (lf 3162419)) (node (node (lf 14161191059) (lf 8265123239698251857992) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 7231790286609372577804) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 115461069619256) (lf 7047274535) (lf 7047274535)) (lf 3309929)) (node (node (lf 121508719730837) (lf 1062926485121916940) (lf 121508719730837) (lf 121508719730837)) (node (lf 99740291233317385788735498) (lf 134149814779916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175169768) (lf 123154966773776))) (node (node (node (lf 11074183301) (lf 8855337967672552390696) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335525) (lf 891816086688284732) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132995624981) (lf 1062939679261327396) (lf 51132995624981) (lf 51132995624981)) (lf 3219847)) (node (node (lf 702640716170477700) (lf 16107044940) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920815357025861650) (lf 6125057697579801018376) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709890978005) (lf 12348489776) (lf 123709890978005) (lf 123709890978005)) (lf 3293509)) (node (node (lf 85771907383428) (lf 1008926169741606988) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926090784102505085681668) (lf 6789149493632830849036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196226605859799080) (lf 9003074060844199149628) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3539321)) (node (node (lf 1269911) (lf 1004413777510744084) (lf 1269911) (lf 1269911)) (node (lf 51132727140421) (lf 1044916484390125588) (lf 51132727140421) (lf 51132727140421)) (lf 8121147479) (lf 8265069165716397735952))) (node (node (node (lf 11208417415) (lf 117659421818926) (lf 11208417415) (lf 11208417415)) (node (lf 102266259726474) (lf 1099000917779185732) (lf 102266259726474) (lf 102266259726474)) (node (lf 1098999269653364932) (lf 101166210285606) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3490065)) (node (node (lf 11745222791) (lf 131955757547606) (lf 11745222791) (lf 11745222791)) (node (lf 1107986675685179542) (lf 6936741458422261956616) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778327) (lf 1044943972181000240) (lf 778327) (lf 778327)) (lf 3244369)) (node (node (lf 963870385950048390) (lf 9298240000213807661152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 113263121064070) (lf 76971183046668) (lf 113263121064070) (lf 113263121064070)) (node (lf 7315742797) (lf 134153572876356) (lf 7315742797) (lf 7315742797)) (lf 16643981379)) (node (node (lf 15100813469) (lf 1004411579561197604) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 8560036937906308562980) (lf 131405532717255) (lf 131405532717255)) (lf 136905708339384) (lf 1008901980485435416))) (node (node (node (lf 110510650499205) (lf 1080959575597350958) (lf 110510650499205) (lf 110510650499205)) (node (lf 4094042125) (lf 1099000918181838922) (lf 4094042125) (lf 4094042125)) (node (lf 1794139) (lf 93463857463338) (lf 1794139) (lf 1794139)) (lf 3359007)) (node (node (lf 720655664502898824) (lf 963880277192048712) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399583387) (lf 8707709954294892953608) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 1062970465587003440) (lf 876647) (lf 876647)) (lf 3375457)) (node (node (lf 12550627467) (lf 1004423672310235144) (lf 12550627467) (lf 12550627467)) (node (lf 128106595147913) (lf 8707709956493916209164) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974385) (lf 134155183489116) (lf 1974385) (lf 1974385)) (lf 8855193839290336739344)) (node (node (lf 56628540203047) (lf 1004400584847409194) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412305) (lf 90165322580004) (lf 53331750412305) (lf 53331750412305)) (lf 139105067180221) (lf 10469605404))))))
set_option maxRecDepth 524288 in
private def p20949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c074864900e219bc0b246659bee0e9a233c44d088e11045e28d211a3e047c332439d8686111c2208e03074d009e013839d1a1e144469285191be90e76013839d1bf110d66df86b6873b009c1ce8b6f0142324470c85131c2a30421cece0b1a4e0e742d28d07004e00641db84351a4a119c13b8c9088cf37ec1458d0a873b0e7469284670a22343c01386cb1a2e028c5b783c31a311b2e1ce8d2508ce144468783ab1a31199621d84411be11906303856c88cf0e7469284359c16349c01385111a1e37cc21a86bf0c861a342898c1103ce388c703439d804e0e7468b80ab0146324413b8b6e886b0cbc19e843b1bc90e762a98027086a304428c8d0f1c0a0cbc04885251a320dcc2c084670c7a1b2c1ce839b070637a2233c02700221c6c320439d9c16349c2a98581004e10d460885191a1e38141b9832f0122006400a80110d961b941ce839b08fe0f541b18467086e10ec19e86650d71119e23385191a1e0cbc51e8d1f1bbe110421381151c1910d66f58027886a30440138d0f1bdb144470440279c42382c6938e290d0e18f43728027006200cc5b78bc5076e0f342268d171a42376c1d340279c521a3432186bf086a3044017832f004e382c693801b1c3e2f142268ded0685387e084868d0c861afc343863d0dca0cbc7058d27023a047c6838d1f0b4a1104213834308ce387a714c435182200bc0f38e069c4310d4608802f065e079c7058d271c5200cc5e28e211bc538a621a8c11005e079c0138e0b1a4e006c7148e218d7e190c3468e06886b144c69284351c422dba714c32f1bc60d145e28441023e347a70fc36506d2383e1b08d12886b10d47078d0a8ccb18fc38e86419c3e07da21ac027006a006c08485191a1e0cbc2898d251c16349c51e8435178a00b42268e29030a068469083cb1bc61af43208665027138a601a80c69c3f085c120853b0a3e317a21ace1d0336046c07d80be804f003c00b84351c3e342c01385191a1e00a40168b6f178a066c05f8d9f03ed009e21a8e1f1a1628f4608802716de38a46488e279c4e0992714c4351c32388e2898511182200bc6874e1f886a383c608802f1a1e14441438d249c1f144c7148d24886b28f421a8e0f1822144c6928e1f1922388c5b782651c4e342c714c281197d389e02a8053001e3874712c2ff0395388e21a8e0f1822144c6928e21850632fa391c7350e45387e21a8e0f1822144c70cce191a4938760cc8e1b81fa02fa70cc26d197d385e0c981ca9c1f015c62f81e91c1d38561338cbe9c2707a428c8c111c1f08740f9443580b2344c0218017086a343c7078e118a323042707c04300b2344c343863d0d22015c62f81e90a3a08741008e0f19220a3c65f44358d1a190c35f86870c7a1b0c28e83311c16349c1b483550686119c21d8441086a347a707c0591a26147402b8c5f0d0e18f4348804303d20874100828d04c538361628d069c17145c608850f1c13349413e8cbe9c0f381c0f94df386ca37ca703c229197d38161da83cf1a2e028c5b74e039a42121468f4e018c821cc42d94dff851230426fec5c902ba0b726fdc2fb058d37ce6f98df99a2e37de05580a319222dbc13b82711a4a144c6084df39be6348c28685071bed37ce6fc8df30d6e18f4365832f012200541b48d1306be0f541cd85590aa6324469280a10a262dbc608827b197d37e60178c110a1a34641b98d229be737cc693850f0a2e37de6928df59bd630426f9c32f068a10ec6f1844708822f146908d1f1be6344c1b38d189be7006421b8181086a00540088a3d06be11cc06e81cb032e051a6f8cd1f090a10da6f7c6cb0e821ada6f6c3731a3137ae1398289192202845b74de9802a0f541eb835f1a25379e00a8011010d37961978de3178a0064008833d0682111c0148d2116de06740a04de3805a11341a24de1888a043c09c4ddf8b92057423c4ddd83a606d4278867f0e9a1bfa6edc47f090a347c19a85a3021e10a26ecc1390d16375e39286649bab05442df81690ba619c4384873c8e6f06ec0dc82a30c4e0b7a352c5790545052618f814f0b820b442e986a50e9a1cda0a1c1490026050a6e9cdd304fa09ec55d4dd3955e0a0c569408f814202fa046c08f001e02326e8c4e309f9373e1228dcd85aa017c1094dcb823604fa6e2c0ab07493436686823f18cd001e00380051b89329664685cf1949046e08d81190395372611f81f69b7336e43484dc78af60faa6e2c5a50579370e27483ea8d8f1bf43634dc18e821b2a6dfc63d0d8536f600380010a3e08026ddc6c31b731d0438d4db78d8a1b32374c6410dd136d628e83529b6718fc38e46c58c7e1b126d7cdaf1662142c59c4db18e821a426d7c50d0a322e1a6d6c7050cbb1cac32e4dab82ae056c00d415582b2055400d4da98bd605ec24a4da78b36141c2ce4da580c6084a6d1c3151b4307741954d9f80ee01f400d4d9d816603ca643cd9b168e0a246434d9b84fa09ec1338b549b3331146008283166d2cf66258c0905062cf26cbc28304d6327a6cac5870b0a34a26c9c11d0589331e6c985850b02331a6c9ccc90b0e34f26c6cd8d1b12363c6c8c903082a1eb26c7c40f07f224ba6c6cd8d128a1eec20889049b1b1efc6c5c92308161eca3dfc403080e0fbc3df4d89880a10241f9890c9b0f016c02f81ca9b0b0a2c1408275168d35f65ce83cd1af9) (ReplayFast.packedGroup 6 0x1c0c337c73b0cdd2ea619182f3106e2ea401989eb175e04fc5ee82d51bd12ebe4f58033106e005c08d808501ae219c1528c0097532bd460044f9988213e47024af5854a0abc43386650f452af625d88c0828f047c0a342ab8af20a820d1cae70fde146441b88b311de068c21d81f71a3e143400e80350a2e144c57a886705560a9455e4af5861e119c47587a30562158c0348af2957b31747018c548d7f0a7406f80d70109068e3f78519106e16f446c81f71a3e00d40d1886705560a945d78c5c8347068c23387a3055e01a457a844d15d10aae2868d570421068e23387a300d22af2003c00711de1afc6104041805a0d0a003c51711de0aac0d18007064e1fbc17982cb05a61afc6128ba91816043415e869f0e821cbc2d8813300811a5639d8694800f1fbc41b8007065207846f9cdf30f4601a45624007800e1afe18980419b422012003c2f305a60b2c6128c0b1b42050c21d85b10e5e1ccc3a086fd0d3e1afc15e80070686042460c8041027d1a9e39d86a69c0b12d447441a3855623bc0d18ae7807e07da187c5790b31068e3f7883703ee347c007803504222b9c189830f100a229c0ee817903452b9e23387a3055e01a457342ab91de0aac5ee4e038b6237ee1a18d210e65314e0868dea855720dc5e287a3065606ec28982ab18a6316c2fa8c5c85570ad415588eb0d4a219a6fcc6670e6537a66f980571bd1355e02b806307110a6e316829b039531a606f80db00350d0e1978342898f131c27c46c388121b0a5e6cbcd088a11045e54bcd979a11346ab4baf98d211345d74df781ae1a9233ec6b50cf913d626d84f49beb1c0c39cc73b0e7137ce02b8033010937c6197802d025e0d0c15e8ded94721ada6f5c32f005a04dc68b83429bd3006c0ed80d302ee072a52fc9d11522110c52f4cf399b22f0c2218cf29bcb00d46edc0570109361608f843696ab015c109443189ca139c21842bd83da0af2145c28105162caa328c71f0dfa19425a5c0ab04c92d1e0ee832484eb09d45a38b4b04da2dfa5a3cd8504d22d5213acb4716b209d45b34d9784fe365a19fc32f067d371e6da8d5b06e2350a6dac37706d635a26b7cb6f02c62c826a3c3770685349e11f8d2385ba08524a6c03f027d25064a0894d09422512690c6fd0d7d199e37e86669a3f00ec0fb4d1985d616c268bc6c10cd31acc3344d1383ca0caa687c57306420ab406682909a0f035c0814c9186320caa62fc4db0c7210542794bc583c20caa5c6c32f07820d0251dc4e909ce0d8a064c1e30191175e2eb862c94731d0434f48ff8ac615944a448fd89c6079427e4807825210e2167c31f059d07ce0f986b88ec700941a0471d80ba03841b1470785a63692375cd4f079e2e4a1d1c0a307451b2e2738dab003605d40e546c3882a0ff43db46978e9a1a5a0c6c4db09e60634348c7010ceb1d1c33a466583c2032606b8104818b031400880c88c9f028c1d2464b99de0ed4670464985de0cb2321c6491aa6190c6a346498c920edc1da8b968c9335bc1e78b8c8c8f06ac07b410783c2041a321c3bd076a2e0a31fc4e901c2371a31ec0a3074d0fae15183eb0983018c1b144bf8e121c1a247c1e1020911fe01c811b003511ae0f2832c88cf035c0f080fe88531134086813886ab14840288354873b1a240f9c7430c9d044e2bc859a804f009c691850d1822141c7044071807204fa013c02715ee044c1ce8c1103ce08bc0388c5f08ce343c235863d0d2207cc1bb86890c7e193c38e842888cf1444692802715ee01c462f80470a3e0e74608822f03ce044c1398deb1922384c1318687051a18f434882008283078c6e84071873a30446f6802715ee0e74608822f03ce044c0f9802715ee343c1bb8e0b022601c468b83331a4e1a3432186bf06820d0c1db83b3087611342338b6f1a422f140318039033a387c0a04467804e2bdc1ce8c11045e044c235863d08cd11ae0f3868703e5119e0138af71a2601246878377022601c468b83330d8636d41eb8d18885307a428f8223008e0804039853b055a32fa1eac1a1018d0e762898d25004e2bdc28c8d0f06ee044c0388d17076a1464292838d1151044e01280231c22343a038cdf71c16349c038832f066a343c68f85111a4a0e9c242848d1a4234642f983c50c121d8a038c02715ee01c468785190a223044692822f05122dbc01e81530d1e191c37581131a31054e0f381f2822716040138af706f237dc1d283d5074e11fc7058d270d1218fc36e871d0a76140428e851f1a26317c031801b0212044c1e28d21090a347c2148445178a067406341138836039406140719bee01c41d340e98dde1d34335407180e234847058d2708ce37dc0138af706ee0cdc29283a51a320e341df88fd08be119420f848f085604b447f80e90086012470740e98a4a0cdc0138e0b1a4e37dc57b8377073a1adc31e86c3071a0f5435c863f0c9e36d468980e906c2054403180750446317a074c02715ee28f451d8d1308d60d841f086ef00c2018c32581cb18be19ac0e6822302ca01d2038ce0b1a4e119c6fb802715ee0ddc1ce86b90c7e193c35b863d0dca0cdc2928a391476199423f84851bb6347c5e285a3085210940058153022634641c6807107860f045b78d2500720674060851301ca3044117807280e3126c47e84c3098212fc40389091206074c31984f11bba)) (q (ReplayFast.packedGroup 6 0x6a217bcc5f05571a440c741af81ae0aaa098c805035e23a419c8837000e20140d788e90fde04c43d188c1055e01a40e9830b081602d407c86590cea0c5c0c78171114d04c640281af11d20bdc19c81af11d2201409880068a670c5c45380b909f305c40c7413183a613e409884ee89f3074c18587010cea0c5c4538171031e02e446042f7835e23a440288b305ee0ce625988c085ef0ce417b88c1180633ac28c8d1f0993334c1e18b6285ef001c41b82b105ee15ac47544bf8146031a19cc1e1067112e634884268673001c40281af11d220dc30382f711820ce403f81f70172301c5ff8b2b075e031c0518bfc8673041408380d91a3e233c1f88bfe85ef0ac44758113054a219a15cc63b0d6d08f626388d90972230211cc6750cd906be003883703ca1fbc4028141098e050c46c81330f46201446080b5018a0abc58d40b1829a13d2003c00711de1d14003849b016206a60ef84fa800f02c40ee88ef035e23a431987ef03ae001c6e487010e2a1bfc35587030d2a19bc41b806f01620c2c18a88a70bd217ec19687ef106e0b8c1798169029606a40a882f705f2238415c826d0b9208e40fc82e0835f02c400388370fde01bc1b2832d05e606bc11e87a3011a1d1c577851909922ba446c8339118108f6271800701620d9427d81a1032a13240838acf11b223040458339006a00dc5fd41af89c60abc39582a50f460b5427c414d897e1cb2058c80511de2af400388370fde20140e780b111de1d3c0a688e90c663724382865d065a07843d184111a8d05ae2bd82a0829b02c4235408981ae0222098c4031181042e5e68cf281630c8c171880511de0bcc55e8007106e1fbc0378805039e23bc1858dd111d2136c3198dc90e061bfc380866f0d921a5437a86750e2a05a40b5814b035206bc0a8810b029a04c4099818f11c223642e4876308fa0d1c05885e31b3a17e42fd823d0b42156c29285330e1e23ac2b785989b3b0c2c2f182830bf50dee37486bc81631d7c3ae88c1096a18cc20180b106f618ec1e7872f0b6217f23b1c41f085623942f38482800f001c6ce8837000e1d8a57acdc90e6b17ec398c7150e01068e1118c04800f1cd46008007106e07dc01a8af4800f001c39881a28cff348433f4c0b8e821e8a003c0071816367641b874f065a078441b87ef0f4601a439d8aec9a8f01a405980f89a4f07741964acf80a601540e54747959e06843a38aae981720dc00387638e9e30023a8c01501091d3e19681e1055e1e8a3a6c5770b2d1d2e2bb859c8e8f02dc4604745981623a23a1c4b51b911d0620588c0800f001c39ac7350e7700d40fb47358a3222cc286838c800f3004003873183f220dc395c2a505620abc43388eb1bee1e8a394c129058d001e17180068e4b01a43f747199a4e0842384c4db1bb906360e9818c89e318dc278414985d2052237ec1d11b39131e27184c68db300946a3428b850e0a2a35ac32f0ec513ce0188e1c885300b4214429186420a421cfc333073d109e26d84f2869f0cc41a742d1863e0b42100c1e90401080e0f4820287370ccc1cd429386420a4a15fc1ed057d0aee0f682ba86830cbc1a0433d865e0cf21a2c32f06890cd619a842686a30cc41a8435386620d4a212c33508490f6e27083da8cc71ad433146b18d6a1ac2354c6b50d5106d638481b4822f1c2408b467b8e1219ea368c7090da11ace38486d88cbf1c2432f46718e1219c2006c6b300191a3e359868e8ca71acc32946a38d661a8a370c6fd0dc11c5e39587288daf1cac36b470d8e761c32322c73b0c891bb639d86ec8de31cec37846c98e761b2238ac7470e891b3e3a386ce8e1f1d3438746558e9a195237ac74d0de91bbe3a686ee8da71d3436946ab8e9a1aaa389c7250e611bee39286fa8dbf1cd436f46dd8e861b7234ec7430d391a0e3a086828c771d0431d46e58e821b9230fc7510c3d1c463a7861e8e1f1d2c30f45238e32148a386c7150a451a1638b85228a0b1c3c28246838e1a1412340c7130a0919fe3888504836b1a0c0da46638d0a06d2330c6810369195633f81b4822f198c08b46458cc2045a04dc65501350036322800c8c7718ec00642f7863a0bda17cc31d05f1120e26e848288db137c236446f89be11ba1eec4e107b9363e2028d8e87330ccc1cc439786660e5a6e4c4db09e113b626d84ec89df136c2774da984822d52648c2411bc9317e0ec8c5e98bb07846834c25865e378a1aac33106a930362628da897af00fc6e4449189ca12421f4c4e907d10f9e27483e687db13a41f6447d89ce11f223dc4e708f511e6273847888eb139c23a447789ce11da24cc4e509311256272849489271394249449789ca125a27bc4e309ed13ee27184fa8d3f077464844fd89ce377a0d1c1a305e60c8c34f883683471fbc5ee82f306460b4c4f58805039e0c2c47785e309fa23a426d8633096a13c460687010b4a1d1c3a285f8800f068c0038c10975315e42ce412f820a016c1084007800e0c8c17981a3175220dc097869f8d3e1e8c1578c008d3f27ac5ee8c0105aa0a9427cc86701ae072c0c98102825f1fbc402812f11b204cc5d5445780620212097c8ef0fde0bcc191880517ba0b4c4f584f908760b2c5d58c0d025e37c415e8c2b0d3e115c3a08c470e5e16c25d4cba917ae309462ac1e1065930963f78df3106d302e25888c0975f) (ReplayFast.packedGroup 6 0x18fc5a5816a84731d740b4418b8472062a3b1c1c11b851d7e176832c8cf719ec35743d182e217a41e8818e8ebb19bc330474f8382125a0b5c0e102d51d266d986b88e8f2b3c04247418e62372233cc1c10209001e3a387a30cf2001c0f2874111d1001e003832a8c97192c66746798cf21d1e0038bc48e8b1bc4381473582aa0bca395c35707051c9606780f68deb0bdc1a146a58376374233cc0071b421e8c003867911d60cac19381bb0e4a0abc153883710ce15e435282450b3919e640287a301660acc33c460f8dde1bfc27a4177817a1b2a064c171019105d60ba81770035032618880c8873f15cc06686ff0e0a1a5c32e87171a1e0e7c07b458f876e335a2bac39109df15d41ed439f84ee163a1a6c53d035736cc344416f896a18cc21340cb82e203262f482f8800f001c06480cb03b606ac460816f03420d3446081ab0192032c0ed800708060fc437a434d89f623a20d5c0c90196076c1858319062a23bc45387ef0bd223041a681a109f606ac474434d81920c5445380cb03b6001c1968d07020e040c433824901a6096c12f8bed18fe07c613d8b4e83bf17a40d5c1d70b41032e06580070f460e7c47e87a311d20764064830b06320c5430788ee8197001c47581ab1182032c1a681f10f4603240d588eb0552219c0ef84fb034231721a6c8c1019223ac18c88ef0ada158467741f191d60acc064831911d623044778561019206ac0ef856d016e2d9c0d084fa835723ac06488e903560c6447788e9118203241858315114e17a40f840b18162163a0e8c4f5175e05a2064c1d10192050447440c9800e032427788eb1182100c1f8834c89df06ac064c0c9100a074c1858317114e05c446084b3017213ba265c2650539074600387a303a2132c475839f873e23020e8c0c903a223a43d184cb11d61c94153886703ca13ec30381128e4b20143d180b30cf303145af44cb8192074447488c10aca132c2c9c60709ed153e0b4866f0cb507463d1874101921e8c40280b303a20c2c46084b3062e229c0b884ef831e19d438084ee8a4f054c17bc68f0d8103e603580f91b5a13d20d5c409118105b606883dc819323bc4028007019223a418d82f711d61fbc0d587a303c20cb4176816d11820fc446780d90cf105b625a863303a60c2c3af875d084e1c0433a86cf118202e42b383d3032200b40b641ab896a18cc00381ab08220ffc1a641ab8166074c003830b084e1c0438286750cba063c2c981ab054e03d4433806b0af222cc2a7859c85ef12d4003830b05ee1e8c0f08527081e0ff437ac8b3119e020c05a4527861612d417b87a303c2158c31981d3000e109c38187010e0a19bc38a87170bf617f430a85e50bce178c2c7858911ca0aa4272818310ce035c33281cb0106052c45981d30ebe1d7429386830e5e16c419682e30fde04cc0b242f783a6105415980b318be0bdc38281ab0cba03da336c15505b5096624c84970856135a064c259100a001c46080c9063602e40f2846b05da19b43d180c516be0a9c43386c98af2369a336c8c111de159c40280b90cda19e406b80d301aa369c2ca8263042a144c12980fb0d572cd45a7826716bd19f600982c48cf3040c082807d049a031c2ce801902fe02843118673858a0c22336c59f022633bc122824d10ce31cc082828f01a6098c656460d807203022c6c0cf01e9032646088ef11d6158412c8805000e15b418d80b903ca0cb42658cef172e0aa443380c901ae01f412180c704ba0a72265c8c1100a02e43d180c505662d9a1e8c5fb0cfa1d2212cc0071182032c47582590f460e7e20383f5069b22cc467854f0e95096600381e31182032c475825908d60bb41a688b307de233c2bb80d90b3a0934082434d83c6153c04180c9020a035410a851304a505be0838103010603640b742598b36167c2bb854f02df233c1f788b2819710341f984050f46233c459808303c602d606c8104800f05bc46084cb11fa23a425981d30b1a02d40b7800706160c5c45380b902e2063c33986790cea1aac32e8701084e183417c825904ce096c43385790542032c06b80f70f4508f60a581ca82df23bc2c6816f062a23f4474830b114e17a446081f1847a16820b7c75d0ebe0c2c47e88e911de16344028007106e07c4460816d8c66074c25a84270e021c5436786750dfe1b4c05c85670b420f4c0c7819107a217f430a85e50bce178c0d5816d02de11342d8872f1b821a0c31d839f069a0f72323c0570421163647e88e90b1a302a318c2630611163605a88fd11d223040f083f10b1a233c2bb80d907da16741bf81048c1f229c2f488c10b4318cc25885670e6a109a2c9c647031d163645983ef119e14ce2bb8da68977180c23242f783a60bda098c5930c1e163205ac8c111d6001c41b80b511d218e4204813111de12ec265c319100912ee18581d30966109c38086750a6504c62048639061615842588131084e08f60eb87ee82631c0438287150e2e17ec30a858f0452162205ac8c111d620dc09884bb016a06a440240b5861605043d181d1016a103426586590cea0c5c0f288a7047a13e2265c72501f112ee25d81df1ba112ee47588c111de15843188131106e0c2c40284bb0fde073c0a087a3016a103403480f90cb2197c38a872d0bf618542c74131906e0ad40a087a2800f001c18c81308673035c15041a98996))) (q (q (ReplayFast.packedGroup 6 0x6ac0a94505805a0d0c35b8a39021a0af45958dea88d314042348e03068614ac29344698a0214a4296868a88b70674268445984862d5222acdb10c9910f601786f4886706344f541b5887a0ecc0da43d988aa10ca199c2291c0d06364e3803f8a2600fc0e1819d09c613940c684d086230f5c487418d807e246c543803f03860ccc0c683108667067401d8333018e005451d431189ce13a471c418d8c5200fc22d85d908b2070c0ce849b153218ac1a38333090206342348aa1153a165c54183110b0217344944311953a259454c862b09c61394274859715061604405890f124624840b983d90e1106366fa862b09c6139c27284e9123a20244858917123218dc0b9818d0b2e0c42240c36914a50cce22c8382838737d44cc403f8c4a144c01f85170c1100fe19985131bea00fc1dc8481038606f419541c38c5618940e481c30336347c5eb82a306360bb44a68d93003218c2240c99b134217cc28b89a2807f0ccc289862b0b322a6401f83b9837a0cb201fc03f0a2e18ac0e48bd703ee0a8c28c821704921ac41dc8aa714422aa44fe8a5712fe2a242c1804706ee110444682a71bfd0ee60e4862b0546138c27284e907420ee4282848111fe160c24f8940890329f42408a8e8a0b256c15488868773139450a8a2714320ee472543338a2637d454c862509ce139427489830dde273c4e4851713a218242f983a3137e0ccc2a983b90ec2250c24089c3100e26cc2d285050e461be2725c4811285392622884309c8f147c28e86f69c6f006409f4df59bea09ec50e4df59bea38dc54e405187ae014271bc51313d537d61418a1c89a706142f784d293770ddc35a42018a3e011c1118200935f0d044d5c3731505246e22984328df315a42c189ae8ddf139c274851f0a3a26ac26089ba8cd719ac377846e8def139c27489fb098229a2378c05701151ac627384e51c6d13c62188a8689530474163448389ca13a41d1431189c6139c48c83fd12350146028852106a5032e6fa85d280971694334832f085204342d985b1039e05cc27882bf057a12a42418311029e1bdc37c86a70d62198c595804b0195198637886609c8b016451d44cf8c4a138c27284cf09a20684305435d89ce13a41ae4e019c021af2721c8bd0ffe128c45d4e3589c6139471a435d80b20df41ae4719802a1c621d4c4e509d202ac1d44e4189c613942f784d49c7f139c27288068b2305342c84e3d814238ee2b6831704c938e61ad8a689c6f047c21c499589ce1394084810f0872265271ac601099d10ce27384e5023e10ca4c5c995100e262a156c53b055a01ca719c4e509d20e822fec05906b9174631985fc89e3169c2f482be895b136c25685af09e237d42e847498e9214ea718c051040138b617d8b4a836b120449b4093812606d2590cb211c5a2f42717c22f1be138b61448baa9c4702542a98e229c570a2458b4e2985a6084a711c3bd07352af655e8d809c430d6c1b180590719387e00c80c69c3b12146c24e19862216ca70ac019018519de0c785d30e7219da351c031018d0ab615682008d030afc3518680809707a404b804b0019384e6908c249c2300540614de38062378a707c0190181383628e85811c19382628e8e089c1b0db429d4e0b80e6194429d4e0986da381e2c3853a9c0b147429d4db79b6e0e6a17bc15305ee0d026ffc025068607cc0394c53889a314a6fcc5cf000d317e015816318bd1bd637a81529be736cc29d4df18046054a486c55907350d361a681528f5f1ebc3df890d07ea1ec26f4c063042915362a685d89bcb005410a4de3810e377e00a80c0869f14741a7472f890a18f2350c05906c1199e2d2810d1bbe0af43508a390cce1cbc68ccd19026d377e17282e7026e37e42d8468b8d16054a6eec0a104bd1a2e2d887130d15083602b820c9b3b0c742f4870e8bf717a42fd4d9983c613ea6a3c1bf093113be06884ee9a1f16fc0a8846e9a0f00d400d43db83b2033c1ed84f499e7008c62fc22b00ea0e761ce81528bdb060c2f684949827034c06a801a8e4b07641ff8724981707845fec2f106592be66d184ca88db05442df846c95cb08ac602467b82e20c4433d43d186220f4233dc67b01952b165628ae51826089c6604ae5846a08bc5fb4ac595ca2be41148ac4979b048c00d470b89ea2cac354870a975f36ac23d4b6380de2bb223fc0a108fd2d3e05080c69673074c0b984a305570aac6e4412785d2049a595c2e9029e17041684abd957a0a241418c04957b2d9413e8b3892bf37fc5ab827d165925765b9827b182923fe47f895f0ace25124aacd9912a32544144827d16c1254667c827b1739252e0eb8168824f053c4774123824e048c0e549118bd21682483c0b90f9523be31b81d183ae0742475c00f002a031a3e0c8eb0f8e0fc43e048eb88160fd44a848e982f2072a472c179060d238647088e51252100448848e587f6104c4aa48e18f921f041fc87b4919f233c4ae48d98142098a3d7c3f10816100c3d748c19182233e4a583f112a92306204840f120d19ee33d818e916700c405f47a38af61e8a2f3c5e70bf5229e14e825d02a92216567808690cf0b0463443db87b620de36b87048bf312b40eb85f88e63057423d45f99b921cc42fc461f8d52187a402c0cf019a2212105c2a3040e082c17947ef98d20a8a3d1c0e10545096e12d8c808ebb) (ReplayFast.packedGroup 6 0x250e315819b1b9524a60f087278e4e23a60e280fe816b199405a48e581b215f2328c65100e502d605a857c90a307d434580a1062a031a3b7c19b1c1e04fa188c1a101890c1631385d8824304841888305064d032e06584f48e4f214407f880901ae15f2182c281060919f62e085d2860b0c1461041f3804a07ca2c4c67f184914161bf85cc860b14342828283050209b45be8c9d01420c1434541f380e607cc35a45058a1a0a0c1408d1f16f90c460908c450a1a3602182c6230656368417681b703c202fc33e8304860f18d42e082c98b12174c39c872683eb035c14e41258e0a1c5c2c44121864e149409281210b060a0413681f50f062f9c05082630af60a5c6e28253183a24a460f864d183507d609081250c46146412481f506220b241408283060e270c1e08b76860f0c1c05080c3018e098c06b81db02090b261648120862309b414082830622266c1e082c8862332643458b768593160c45f4179879e0ed45994121824a149409085150a2e308c3c1826917e60284131857b052e37141298c39006224a461f80c3128630dc2c380830621048609285250c4618ac30582c918461e0c28d8269007a2fcc34580a111ca030c063825301f6367c07e817911d2048418242c985c608fc12482c90a32085c311850513a2161c15982a91aa62c4c30f8c728a0b07d428c82171a5e34344dd8aff1a6a0f0c3b78b7e8593266c1248519042e0b8c2c3850513a234bc6868aff059203c464f828f0c3d266e4cd868b1385272605080c291cb188c01e89c9060d21460db81c101fd1dbe3b78307860e23940bf80c68edf028413180c3051a039430f42c98d162d2c5bf83b71a61049609282c90b061dbc110828104da2f644df8be68edf188c3b788450c160a0428a8c190782307a164c1250c46308c4fe88510b0e21143c1826905922fcc30580a10a2a098c617857b0756371461c49fd984608845f089bf04d22fca428c125187d187e012837708ab011c100845500e50b2609282c918450b4e01880c2824b188c28c85170c160b4c2c381250ede088411a88510502187a428c2af178a1eea30fc3c107920ebc57e8c6316ee187c696412585a6161c31185170c1627442c38ae70a2e14646978d3f17920dcc016844d024a0d0c63386b90a3e08846f942d385a60a0416985830c46145c30582830ede088463289bf1a3e09d23b7c8450ace214230fc6470af6193a169c6230a2e182c69a82c905622742164c9d11b421dba092c5191a5e2b9c5e4802d0a2e34fc22683430d7a1c4c35b8a39149629242b781f9024a0b2468485a5021a0b4a2e6c05906bd0c0e28f83028a0b0b8c31185190a2e092430589d113750c0e1b9853b0e361c7c6d88d211b7a0d02169ce03057e0af42d985cd0b8214142f4861e858b169408682be824b188c4df8303060e0b4c09282c493a323b41898da1100526ee10b8d2f1a1a26ec57f47498e920d024ddc51f13751e0e3c1828104fe2cea3c1cb2f0506308a3b7c2b3065607843c183130edd273e086860e93930a5c46c49bb804a0ddc4dd82ad808e1adc36086b91b62194c6d982ac9387270c140827f172d270e5bc82831a6926fe14b82111367005413143038c460c0c18282970152098a4d1c29704c10b261698e29002e0b224cdc99b050209a4656499b9a6a09b464d43eb8e3a0faa105c0df04150e7e159839e81f3075407c4469805e11a2256c62f09590f6e1ff83da8bf318cc2fc45758056054a104c0d10ae905660ac820882df074c0b746d9865e1b6201fc12d007d260e2728c0c92ff00bc1a0496599560a3c638495b836e0704081494d81de03c4557494386da0dcc6134941807a12fa497cac5044a08cc56849298062016406380c306c603f407d86ca923b028471347318b921cc2167c5c1059d093e127850d04a92466050809d05411efe213883707b9056e31384e702b611ec3dcc05d03950fee3df89190f720fec497491988220fdc3db44138826104420784030f75104e20987c5080a1ee2209c413080e2512104c20905bd245e118823715c9221e44380ed01e22d82443cab901de2bb2405c917101636d41b888869017245c4058b0306da2c1a48bc9191b6a245c443491990162c0248bcdb506f23502443c8871aa1242e1b48373186123fe47f836906ce35ea47fcd6b06e6359a446c10d0c49221e1bc836f1a89202e4058b1106d22c22405c37306ce2c2a404c4e901b2072a3b0c4af179d1be60ea81d70f8d1bd610a82528ddf144c2cf4571819e10042b883dc8d170284132464d875e18c61eb89308c1f169415e446d8c6e075c307846c890338cc53b43d98a2a1bdc1988e4709ca13a4292848114a618c46fa818d138e143c1ec864d133227ac54e8a871466079c01785a90d161a0c35b8341076a1ac61d18a768d17154c2418a768c9b149431889c70dee1204287818d1bea294c4fd8d9305a626644f58a9d147a120c017822d14ee0ed417b463194a610fc37b8481005a0d0c35c8db30c62391c29d851713d608a450e4631943a161c5414625805637640a9452d85f60b72295c637167113c6124808a899f110c543444587e6211a21fc43f087613c221fc43f0886294a21fc43b0a2a1464218843f13e611144f3443f887610c428a843f0a22133c4cc8289153910fe21f8aa9088a2a2221fc44b087e2a42293c2290666)) (q (ReplayFast.packedGroup 6 0xa720bcc82100c615ec1af41218c4e04840bc82010a720cb462a81b90f1e266c39a8ad30a5a094416f85490d2514b63138057052e268c29682148f1f0cb40dc8c550c4e145c28682410bb60b7c34980268e3323343d083ff11cd1a4e34982b3128514e610085390e76255229cc20102f20484018832d18aa1d44279420182f204843138a19065a31540dc8201049e14e42868735052e268c13182fb002a348a29cc24f0c4e095c28b85db0a72288438c878192860814597476d91160a9c3e4471985660aa434982050f091a4e003876905d21e3a29cc627052e1c644d1420184020bd62868954840331543b9828d05ea374c39a8abd15a608c44df8aa90402147c6d8871b0a721e042e78b3d0a2a1a4c3b687d700d614ea349c2b30b061a4a3c0c7810566213a29ccc550b961e2c29c42f58a32145c3138c550bb60bd443381f7001e0e3458342f58f160bd43b6c77f0f920bac3b64ae7870e2b9a38cc2fb0e32098a510ca2116e609ac64a4ae196ea0a0c6954ad392be3052510c28304da2d2250cc17913370cb462a899a9287001c44f82e90fd92476003879f0f3a14ac3b8477b8efe1dec472c3fd0ef9219e6ca8d1d0b06346a41bc849106e21323accdc715c11c3e6948afb06ee34420bcc1790e1e2c9a39ac75914311c3e09081790e6a09342858509161600c447283650a8e247407d807915a60c8c17989430596288438789bf0d161a04433470f83ea38a4387491d82f21cd4090824d123a1dca472c0310646093459c470f84da26fc3878b0317462f8c5fa83c1184a04346f6860e90a3317447281028e6b05e458589550e6a05e459d807d04860484585885115a52cee0bc8b0b12aa04840bc8b0b0e6a2f240408b3a96072c0c6174bc9961622144aa46c7813e1b1a59dcac116571a2c18a808e8e531ca417048859bce00c43638de70c5600c42798884964f2c2c4aa4aa997c20a0c593478b85660ac43ba47738f160acc15482b10ee51cd6090817916162cac19187350afa03645698102858f18ac313808b05e6005c56782c715512ce6315808b14ae2b3a39ac3230c56035c62e803116760bcc5e481cb05aa2ce439a4bc998ba2de60188a56967731740188a4901ae15ec191862b0c4e0bbc2ec8b550a2a1a040fa8383039602846d58e209493035c1918a48967302840fa4a498de22922599c8fd1b192cae0908179161628f43c58955123b00c46ed891c965330fc1418b349617092439d4b0990ae0aa44584b0384da2fa255fc5630aca242243bc6650afa0364247481b903620fc152887690370aa4158881a951323644aa472795121c9a519c03d071905e60bc8b33024124ae4958567120920de1f888449043018c108475b957e088456846938c3e30ba0bcc83702421a4c3ad850b02f220842a582450f6628cc4aa855715a7236456045578af6155c26549d18c4618ac3138dcf0535208609088370eb605e4349877f10421dbe3b78acc82f31a4c0bc854b11fa2c2c2bd8d8d187505e615785250d261e2c2bd89d109ee211418880b71b5e2cec0bc826d1b8a2ca24e8c2af0f1615ec424884d07fe1c3c4e8475b906e1a4c3ad87a0904326fc560475b906e2b4c129870f01e2208414b875a95a70abc349878b0af6212415788fd109a0ffc61d4ac1988a09b45f745a78eb6169c1368bf106e22faa0f9c04703e528665f9826b167527465658bdb043e20d24a6c0db143124a628f82011b7214ea410c94d01e223643adcad304da2b023acc28304da2ca2387cc3f0caa0a0c14b88d91669195661f826d17d9155e1af800f13a10bd6157883482230b8c2b7875b000e1d6447388cd05da136c0ec8637019e1fb444f83db09ea208418f814f0b821c0c37f86a70caa1c3c59582cf0222155c17a4837960624a2410c00711ce233431b81d907fe0f7441b84f48d030704340829c82f7060c0bd831a8f1720843bf82a50f15208615382af10410bf63d982a710ed0b1e17e82c695cf202c453c83f055e1eca433c867038a229a433c62b0c4e072c43382e09253048428c850d15ce24a411f8b0916670c8c05a4b2f8f422c2e153886496130c8c3d082a710ca132c40588b09253143428c81f71a3e003c4948b0796121dfc3d982a5160e1e2a584c2a7055e208441f8b078af60d7c4054ae78242143428c8ae7047e0c8c05a82b105520acc3ca8565162e36046ae861f18f111563c787690f3e001c0a785c1024e18e40eb84f50e0619bc353873902ca2cac2e9802108a92c0e2868b018a320e3257ecd750b0635da265c57b09952b9e15882b31a3e0c8c393877495cb004400a808a923b18ac0188085123a1afa557cc4304422f72554c05700aa0b82553c63703ae13d2544c215001e017c5444a91801e377a544ca571011288619180d718ba250c5108e2903ea0bec345476f843e2f72363c193017d00e601c876e8d2731142c28c3a89970d7c1ad801501be056c26582ff05390d5634986c706a92926045862b002a2b3c52481f494af027c0c980c694930bfc2654a3d988a160c62145a79892169c5694a33959a30ac1b58c32944330bc6258bad181e00b422685a5021a0af46f683428d030bfc05484ca8b4f0dc461b40cb8c6e032a17ac5a70a420bd4340419f833e050a50cc0a1053927f60d0846493a306ec0cc808f0539270e18b82c693770cb44cdc1dd0189) (q (ReplayFast.packedGroup 6 0x3634088c1110f41056609085070a26052c0bc862705da05641938257065a021c0dc801305ba270c2b6420184022cb41338b48840309ec1358be482f3052c09281210a22144c2838773011a15ec6c68aa9107e1dfc5838ae7099601ac007801501be08040bc827b15f2023c55b414b824a04840f0832b029608f4458852111ce100c45f45218a1e141c2ab8c5505da144c2b6829d0af61c9c1298065000e239c093889e853b0784195831718aa15f443b80d704862144345829c873b0484283850f0c4e31542ec82f2829704940a58835060f0a94432414b98aa07840a5832a824b0484092823d1a2507362978306824b073409283550ee615ec04681210a22144c2838d8d1016132c100817906be0a64007801515f2023c13d8ab7172a0ddc5c14355856215220e6c1210a0e143c31385d9039a001a163c05907d1052e43b814b1491073662a85cb03c20cac0928877058e052e0188850824b048428885130a0e143c0928065029618940e685210aae0e742bd85cd11fa0e742bd88e106aa0b8c15987c713361eaa1aac6f3073a094414b890b15960d522abc62705e2176a290c62705da09442ed8205073b0aa4159878c839b04842ad85070a261444092814b039a0b26689823d0241073603281cd05920e742bd8d8d05661e9c09387b0859318942b7852f0aae0b242bd85cd1b1a242c1aac27b172907362b782ed04a20cb410281cd05920d541cec2a905661e1a1aac40f07390b2615982a90f11052e09081e10656052c11ec5930ad907461aa852082973154176812505c6302c032814b047a249447a82a90c72053c43c857b1182074211ecc551816052c0f0832b05da049412182e300ca0aa411e814f1346222462a824300fa19f211ec62b10e223dc06b8681047a268a0a5c12500ca078462a82e304860bb419582a90592052c03e867110ea19f606b81e10d7e2142338c14f0c6a049c4a585870ce21cf433e414b8c5621b4479857b01ae1a0447881cb07fa052c47742c9855218d462a82ed024a0b8c03281210ab615bc29785570df2053c2e0867d05921cf41fc867102d2073c3c787938d3e15b23c7c7fd0af6205237cc56f0a5e22742abc40f15a5049647e88770242144c283825303f2095c17882ed0ab6155c09286f385661ed2092c1210a26141c12b82f110ee156c176825303f2155c37c85110ade0aa4159888b0f1a1f1c2bd8207081e04941af8aca8aaf15bc2ab86d785661e4a2abc55705661ea420781d70739033e067878e869309e413f8b36834b0d245108b0d0de6069436b83dc9217242c61e4b0d82a2288456dc0e902d12b4e0eb812482af055c21b4acb9216099c65383691941242e4858c28944305445104aa9955208d41148aca957b053c16744f983a60c3427c4aa9987a089c58849518c6e2542510c3490b7e11ba4a8c1d70e151ece31c84f4831718e42764165839e062c0b242c98c6a0b222abc52f0aad1a761bb8371184d132e5658c2906ee30f21cec52f02490bf634081ca82430484133827d05fa0e740f784cb0106152c1298aa91579132e090827b04ce09f417e80e5073a085c5108951157a0a342bd82b70d361a746d886890996090c2e687b3168a14845c547b3848601f406b86bf929a2be406344cb83c20cac45881ef0996094c14b87b289970a3410b850b048a132c35f85211be22c3255ec12104f6099c13e8b9d11b232ca510c951024209f417e839d144235dc2c38d8095530a5c65947278afa078419582ed04861c9a510c24d10ed28662e082e90ba5049631c812509e926fe0418876934718e420781d09337053c31c81d092a3315417ec12105fa2542445c25304ae0a5c13182ed1bc922160ae82de903f2e842c38b968aaf18d40a444b7805e054a17ec39d0242155c17e881f165d0bf617e854b03de095c12982ed03f212dc10a829704fa099c44287a101e232b22abc39d02420bf42a58557006209e413e8267111634d45958cac9117161c6638b2b1971207e01880c5018607744a682430659155e17e854b03de095c12982ed096e085413e8267103d12de315800f002a016c02f80bf1b42077470b42fd8c4a12dc13c827d04ce0bf42ab88d90f672b8c656837906ea266a2abc57b0c4a07bc599855685fb099c13e82fd0af6243c3d980c5120a368c1fa868b19592216571829715b518964428de71b4222ca25bc27d042e099c15980c5030a36846d1869f03ba06840cd868b065a2ecc65b82ed0586322c08687a50f2a12dc312481f84a60a5c65685871971207665c8ae306ee328a2abcb131a6a32b414b82530a16155c6a9836b1ac91e3e0ec84f51b5a03d2290c5211c610e7638e839d03c221421cec71d024209f4133839d0432089c445881d0f1e0a6a40ec8d90c8e313a1cec8fd073a20d23c7c1e1065602ec0c9878e873b0484133827d0e3a0aa41ce88d9103e20742048cac933732e42858ca2873b0784195887700620a6c52b80bb0f1d01ce1ce80728d7f31ac35f8ada91172b8c4df8ada8d7f0dac636429b83c20cac62a8031018e295c050829b0d7d1e3e0f08c5501ae0a6c57c46918f1e1a423e4c27904fa09ec5bf429b8c4618ac3138dcd05351c76348878f05621a4638e8834832312d40b7869103211e3e15787a08e3b0acc3ba454985661dda100c179040114e6260871d053908062be835f01be) (ReplayFast.packedGroup 6 0x5ec05a85790a8a167c62a82ed0a2605b404180e70aee03440ac83f108061fca0acc7f107ee1fd2068c0b501ce05ec2a280cf18aa167c2bc82ed0a2605b404185770b9a060c31984db042e1f9c25887e50ea6001c3f184ed0e021b3c3f4838f04ce1704190856f01a2059c34c8711052617940ff8158830715e43ec417b816a039c2bc87d9054a1f3a0b6c1070dea0824007801503b6031a0b3c3ef0ade1acc368816d09de0d2c1c981598ace167c1c781830b5a0cea073c0b50c4e039c2a0859f024f143c2ec40e7819e315417181e1016a2f142f785770af2188c2b780e7024e0a94419854505da167c00388cb113a144c288814f117a082403280830b9a22bc1f78183121606942d788dd11aa05ec36a866f0d4e05a40b382cf039e2232093c57910c5039e0678c5505c602d45e2830b03c217bc2bb85790c4618cc0eb81cd024e159c25880e70a8a0bb42cf80070a2605641048dc900ca1c0c37f87010cde1b4c38a894b0bce053c0a88895112e22641f883da81cf12c42b382a503ae18cc5e2830b0aee15bc41680d107e21efc2d08427068e0cc42f185e50e021b3c073882906960cec1c785950a1a30fa1c7c59f0a261444485433b83ce09ec34183d30d0e0cec0a940e7905a0fc42a182dd0a22039a15bc7410bf5039e25881d70c66109c37f86d3105a039c0b64127854a033c0f08c55016a15dc2bc882b0a8a0bb42cf80070a2622dc449820900ca020c09383f71151082608280d50de907360678c5505c602d45e2830b01ca15dc2bc857f0412216c1f8838f039a085c15b8856839b12c431981d70af215dc5e2830b10b60fc421387030e721684309856718aa0b8c0f0812f039a14942ca850d0ba631cc61f821910450e3e2bc857710b60fc42a182dd0a220e740e6c579039a2062104c0b50af221620bdc4ef04120e3c471817b085612621edc895113613bc0bd842b071e126215bc1d70c6613d43818739056e1a6c42c85a10c26178c2f280070eaa1d5c2e985290d050a762d381df84ce09f465941cd8b3e144c2bc81df0c8e07320adc5cd06b60d7c007805d053a056a1e8c22904322b6214eca5701fd060e28788ff0305077e0ef829c873b020c1c642dd8a86167a157c22718850a7661e821918e104be323812e824312c40eb812083bf08a41108bda83a308d410f822717bd06466cd87348307143c2888d5482df0c14287859e82b3075c25685af0c2617e2073c3470705033e05a80cf01ce23f42bb87950f2e0fc43cf40e782b202d414e800711fa033c0738da11b461a7c18587910f4a1e543b481df0f3d039e07380cf02b202d406287690ee21e7c14e85770c461e540b781d7059202e425987a50e0215ac33a84f90f220c5c3e4860b0a2e1e0a0b7c5670c5e1e5c3cf877103ae12c40b780b906260f4437f891d03221e443698183026613bc3cc838f0932107c215846d0f3503d617d826081cf033c05a85790f09033e15380b5019e15e42bb88fd01ce21f41fa888281cf0ffc205887a819f0a9c05a85790fb2033c15380b50af223f443140cf83aa0a9c05a81590a8a15dc2bc80e700d6167c287856b0aae033c4408805111e02dc25880f50c6636b46e440cf80d6075415385770af2074406740e782b202d4073829d000d039e0ea82a702b202d42bb857905921c1432e81d101ce1fec42d80b30b19074616486ff0c6e136c2bc856f1b42368c34f81dd06160cb417681d10b8221546ce886883a321ac439891110dd039e07580e703aa0b2438086750dfe1b4c38186ed0c6e13ac15380b502b2151410b85770af2188c2b780c50ff6216c42c83db07ba12cc1c7839109f2218442a8183092e126420f846d10be0744215870b10ba050c26b88530266113c59185cf055d033e31b87fb10b602cc06742c98c6e13d214ec5450c4e0a72157c62705da0c9c1968b1d062e06e425482dc853b0bc42ef429b82ba0b820e6c5070a262aa20acc0b50af2056415782a50f0905663ba82a71031052e0e7862f096a04863a085d0816b02d409087ec824b0c5c2b64121824a04840e681e1047a0caa092c1cd024a0aa4090850f0a0e155c05a814b0fc215ec14e856c829704940e68c5505da0b8c154829b016a04842ad856f02b215ec14e814a82b31f743ef81590fb50a6e09289bf039b0acc05a8768824b0b240924159881e0732092c12503c20cac05a82b102961a7c18b87d30faa1f2c3e88409120e12cc31c81d3097213e20a5c56d0241049605a82b105661d9a088c8030266235a05ac1210ada02d46898593024102d605a817902b202d409085130a0e143c2bd81250e32239c348889f0aae053c4a1800711de04440328256824b15ec1468159016a04941b281210a0e143c0a5855705360acc3cf429b842e0acc349879707fa11520acc0b502b205e659782a905661e120acc1210a0e02d4289815902961a420acc2ed040a09420a5c78b016b04840f0832b047a02d4092812111ce075c0a589bf0739052e47381e106560c2c62a82ef0ada001c18c83170c6e200c45288bf017205c425982aa816b0784092814b010602d20a5c14b05620aa440c414b8cca035c090856d03c20cac18c829b02050496164814b0242144c283850f02f2155c0ac8125064e095c128832d0c4a06e4296869304010496092814b165e05e40908507024a052c28785570af6))))) (q (q (q (ReplayFast.packedGroup 6 0x2aac28989ec88ff138426f80e508fe010c02c8709077e0f043a18441084a1b9c362835114da141c537470989c2137c26d870b08321b6c6df835114da14344ee447f81ca138426d8745088e110438483c10e16106436e86b9171a11fc28689e88e13039427084db0e7a1d0c38483408e870f0c1d587428e8b039436783c3077e0f041d5873d0e860dee1a1837b08491d0e3a08507133a2a8c53c872f15151d06552899f14f61cbc546442589ba137c2d184248e7b00bc23f87398a0e14344f746cf89c2136c20c86cf067911fe0168029005e13644f6899d1396144c07e80fb1556288c23f826d1411037606e873594a21ca61b98a96891703f44044361806218f41f080a30916386c0e541978146006a06ec0dd14a1051e050801a81bb1434283836509b20dd41b387290e6a25e453389e90a0a01640178731150a0d8439c8345184a10ec22389c51b0a2a4c019811f090e006c06e81cb032e051a39cc0590d6e370438b828714ea29141f084d90512265c01880a309e62f32398c4dd09be11042d1873106891cde2f984bc8e6b141c54d473186f61092394c3c115351c9e04e80a31b851c5e27084dd0aa60e5a1a7c4e109be0d3a38ac22d0ae9025604a83988e2324143a688fa8e17138426d897f0e131b3c20c46d589c2136c36a45a98b520af2237c7b30e8a11ba381c4150802232a290c5210f5e240c1ff88fa874f02ac1d3470180c60d7a37cc0b51b4d1bd60098e148d3b361c10a4369816e02e43b841a586d21a740d2436995a22b1c1b48ac88ce301bc036876882cf059c33846f3885a31a2180c30104c91bb645a85af11591b7e14f82a101be084a2d7c5af000d1b564bf86cf082d1b463d6883b00d21fc2367c6df0d75108627384e509d2231c464842111891afe2e285d889eb18e40ec841509e90d86239806106c11ace00d8c6900ae0a8a31ac52f106910e621c84608bf317e466845a18b42334c680844d177915be31a840f0add0f660ae873109fa2084394413b8c42176209ac3d91531001609d800502690dc60248583046a14741b88e0a8d370a5c323469996ca09c4642469185d22af233cc5c91109190e321867907820f241d78b808d0f35645cc83b71ae11a060098017011519f61df83ad199919e633c83b10786353233ccb8907562e42337c66f1b1e0fbc1fb89308ce3300467b821d18ad19be6c7894507df363c20183ef129d0bde01782f68b6b00b42268dfb0b690f1e1e383cd199d111641b8671081211122d0c5a11786111c5da45a18896112466c41d18b4219ba0d1c1d1034516862d08bef04ee2cda338c84307fa2102337ccb3173a09c4622465595660ddc5b643d1813224320e8c1d107a21d6a312c10f088637aa1a6c21d0699187e111861e8b4f086c2d34613990209cc67c45f999f611345dd41a383462bc42fc8ac28347184c0d18bd48c2708bc10d8c588c172bc41168ac28bf7004c70f45f9845e087456a45ef8b4616ca2f3cdef073517965768c57043630022f1ccef04e631fa2edcaed19ee088c62b45d38ba62bac6768377199d174e2e9837306f22ba22e9caf106ea335202ec2a5036e0414404805c8ba32bb4600822f19ed155e2ab89028b830fc448745a7808e008a2d0c273190d01ce5d581631821008e01180728b2700b42268e028b232ca413e8b9704f62ca22c6cbff05122d7a2bec3af078233320a6c57d029a33541b38cde8afb333c66d836919d9128e25189368adf1ecc29785908aaf362449141b596ca173c5b4418b99ea334467181b519e105361b68373199504c60c5814d0261153665f8cf70b9e33ea058c6390161152609987608a871c5c2c545419a76173c69b452d8c5e1d0a164c1d9059114a620a840b117d14863d783fb0f5913e6018808689df102c20a87f685bf0cb40dc82de89db092c19342b7896a0ada275c02f00562f2a265c0d907d112e657e85870b0a3602256ccaf051e31d2254cb0f1a9e0ddc6ba44a1837223a2152c1b9054911b631582fd813e02740e542998c560a5c14c82fc86ab0d5445344558d3e0312227c62b04c203447124427973e09ac65a405d80ba0d7a0dbc1b70cf10a4e0dc829287bb12c425088ba87b7128c0b9870887a70ba4429439d84da2d4a1c9c27d04f62c921c7c5630aca230a1b5c03b011d09d66cb82748697257c4ae433b85e60cb2198ce2107050c86313854c859f089c56b42a5838a0412149c1c5020508c62b68d8283ff0bb462a41df85da1d7c1028736839b00c404541a5986a0dac6164167955e08a410c8c7682b724bc1188ac482b3056432a415781c6072a073c47b02ae11d2068c0a504c5033e565890b04ce32aa05ac8fd016a15e4067856b0b3e14340ad40cf81ce034405a8577019e059c493895307de25220b3c16708060fdc49a416792120fc4489415b9512060a067c0d101ce22d406781e1016a2f142bb81670a0e14440ad816f9aea353c1b48d6282cf167c6bb850d02dd039e07380cf01a202d42bc854305ba144c2b5816718aa0bb4041816c82cf0a9441c40e7816a059c2a185770af2039c0d2415984fa05620d2c0b502ce14342ca817a8307077c560417b9aee05be13e8c3a82cf03440b380b481d303a44a541678af2167c2b5886881a323f40684159995a099c61f40e790ae216c1f7885881a302d4068854102dd034607387eb019e) (ReplayFast.packedGroup 6 0x136431681e707c20d5c00184db0a1e14240d985970826240a0f3c47d091a0f9a0d3c005038a189c1f2847a80cf143c28a801d803a019a0c7c77d081a2132073c4d9003a18b4244806794aa0f04552401d877e0f1452d4005800a019c313843b0006039c1ab83df0a2a15dc00184dd0a2e143c28481b315361cd400e81e712410016002806787da0d5c006c0030a2a2944001850f153614241e08729001a160454b40058006136c2bb818f0a2a143c2848005090a0f7c27b81a70706248c48181ef00ce296a0f7c3c103cf160452c40058006145428b850903660014528801d8e52007438b8a7913c2160436a401d9b821adc36686dd003a25fc4f640058366000c284850f0a2e145453d8a5b155627bc1b98005144906ce001850f0a2a06cc53d83ab14b5063e313818f022d06ce1d783c1149906c626d84df11b906b60088e36834f29441b38a66831f188c1ef8d4708f1054e0f081ca823307041f08498822f11dc23a81c50c4e0fb2079c4dd09b6238a078c0d90f86101c49f40dd87ce0fa4311874e817f124424986230ec5026e06c83ec812b189c1ef847c812300ec05f4075806a13c2021c6dd0d99000e00185190086286c13e89e880d301641be808a8087144454d400d89c21c42001c00314a1001627084dd09b6161c20b86db0dc2370438f839709fe0cca001ca9f01ba0034001800515260efc22380430679019e1df8aa480871ae436e8a9b003b138426d83c10b02105a002c005077e2a4a002c0dd0a2627a436a85871435000e0068a9f01ba138426d800500060f0c01483410d721b7420b858100862a6a001c005001a2a7c06e84d9132e000c220837b084a0074012802d0dce1ba436286bd069e0cf41e083ab00d2144c4e68a6f130229ec0ce873d00cd01a626c896b134a27744f08059033a019e051864f003604641b04003800a000c021c51313d1000e54f80dd001a265c24d800307820eac3a0400389c2136c00180431849000e27084db00060cf4021c6b90dba010a001c4e109b6000c021c4170b022a6a001c4e109ba1b6c36e8dc10d720d04001839900cd00160068525153e03740f7851b00860012033c45300d1001603383ab005e0dec03a856d0afe02444cb80c5030a0674034802f09c2069c0d881b309b611341a184690d821ae429386690d1e1b7400287151c5e10742a780f2812315fc27084db01ca1074371868f132e00bc1bd815304520254509407580ce0eac01784e109b6181c03a80e50122161c114841d0dc61a3c0a94091805e0dec5098091005e0dec04ac72f142d01d6017837b00ea264453880c50dea1314266843680eb00bc1bd80750123264c4c68485074e09bc4c340758e5e18f44c180c480cf1c2c36a80e50afe161c2b68067018a2622033c4dd09b613140d4893e80870374017837b07860d0438586d50d6e03bc2bf8dbf1b820d3c14280431426190427084dd09be290451f8485120224b41ab893c8087138426e8094801b2a7c06e8043152e141c28682030d6e03c46e0800d130225ac1e08717005e1cc44b889750e5e0a244b3400d8d721b7435b8dc109c2136c012837b031e0f0438b8419082e03b4006898513ca1cbc4f0400d801a019c17b4069937a1cbc4e0400d8d820a1c24d86690c3606b40d38611001a317c17b856300d216d433b8004801b137c35b8dbf09c20d440728dc10e2e00941bd86c10ca600340488cf300ea085c10d809b0b4a09cc23f82910576028c0508a0281371ab426f8dbf09c20d4414381e714720cbc30e861b0c2e06b40d8809b04e6157417c86830476148c35482d08137137c6df84e106a2370438b837b065e079c30e861b035a06c40d982730aba026c341863b022e1a12006c0e5001a024603482f6801b137c6df84e106a2079c6e08717004a0dec329832f0c3a186c0d681b119e601d410b821b0e1a157434185a50c8a0034048847f05760a464c98291132111fe4dc89b513621c1c4d442bb833a1832002c44d000908ee2d282ba8407080c01286b506f62e3439c4203930225ac0178b8c81e31af437d80f1130225f41e08447040503c60788447152503c635e86fb04760f0410186cf01e2287a11dc02506f6063e38487390e1603c45124043953e03740218a96815f01641c14043815e0f0427084df0476010c02c847f067a1adc35e8dbf1b821b9437d83510e2e10941018a6314c229ac148818e88ff143405783c1088211fc35b8dc1031e1c5c229447f878211fa11dc50d015e0f0411d86b708ff25fc4f4423b88fe063c019823a88a710ec2238a93150a387453a429188a6387211dc0850a96021a0c7c0af0782143427084db031e269461286b90dba105c2c289d68407137426d8736831f02bc1e0870b0daa1614017897f0d820a1c35e86fb0e2619a46d880650c3a13740d681a70366136c14480f30cb6195c32c86950d4e1a5c33a82730522158c17b89ad089a16d425e85b3031e14042d28139000a1a4400582eb040608ea057c0650c3a138426e81a703661844384802f06f61ce4385897f0daa1adc3608dc10cd236fc54b8507151a1cf43a189cd0566162c396865f01e61bf40578271050a10a41cc8a0b149628d47168a7a8e87138426e8033023e006c048839914f6028c055899f04e2282a39ec4e109be010c02c835114dd1ce61df874286f711041bd47098e72)) (q (ReplayFast.packedGroup 6 0x5446e680e70af61d746e1816b0156006c0be848b12a9039e07180e901ae0544060809d1b9a01fc066805901ce006c0b4814718b905a619c819101fa11b2073c09d01c603a406b815101ce016451d80cd024603f44aa41518792038a074c09d00b2115c07440ef90920ffc426409d8182020c121809d0dea03a6066895481c70dfc25c80c101d20e9c1bf859f106a03bc04180c101d2027400c801306fe167c02c815103ba237c1ab80e30d950546060808301d2027400c80cd11662552077c0c105e2020c07780c105c60dfc2cf834700ca1fb40a881d5052223e42e1816883ab075c0ea88fd0f8903be06082ed018203a404e8117074e0b8c1bf859f068e01943eb884b01de0bbc148884e822f079c079c12909f903be0eb835081d3090c41040c1819a0df41bf836500b223f462a80e9042e02041288a3b0606172c2f08bfd0376077419381a70bbe37a431385c507d60a8405585bb0b6e0f940a1859f0182135c13e811701e6161c29f87a10e4203bc3478b1f0aea2cc213ec59f07c209f451e43e5815613cc2c843e192761fdc4a2854910250e7e473840b0f410c0e1bf84b9060509f613e827b103d0c0e0748c55019a0dfc128859f0f020896692827d182105ee48c88b281d33154066837f0b3e0c0c018817b01d2089441a40cd96163154066431d9a3e31720bdc37f097103361bf8b0b07c2090404e84b9004e167c3d087ed11fa167c1a388e709b60e7c4a1867903be05ec160832d03ba07544018007114a237c432831d02e2054468780cd0cc10f8601a830287bf1e8c6e241698cd605a2181c059010905ee00c80130cd9051628b89fc813b05140bd837f0972051404e83df0606311413d8b9d028e060a181c3a704fa0f041418bdd166e0c0c147814717dd051604e83df06fe167c1d38059006a006c0a2858307c20f041f2828307ce0c0c43f894d16850f9e04183c10b060a9c3dd43e5828a0f7c1f083c1013a160c1bf859f074e21121f0cc6f013a05142c183df074e0d9428f853b0e3e3484136837d06ca32a40a38b9301e20f820a2cd7718f202742c38059006a006c1ef83a706ca147c29d871f1a420f8c5ce800d01420f9419e8303068210ec147802d028a2eca1f2c3ab1ae50f8e1e183e180520d021efc3df06fa35721efc09d06fe167c1d3837d00b2160c13e828304da0f7c5818b4d006a145c585801b0bc232944a6884f01061db21efc37d028e2e121cfc5170bc1051e02c8031028d02761bf809d04fa36021a7c267197102761be837f07c202741ef834f014602842cf84b9073e35e46a889651ada0ed443f439f8b3e028c0508c771b0232c4147839f10fd0f7e02c8d0707bd0d3e25c81170b3e0ebc1a787ba813b0f7c1bf837d00b200d400d809d014e190c2cf84b9117d0f861e483df006a31a21efc37f18850f2605a82a2875f07840814117822e2e8408b83af17290e7e1e0839e869f0d3c6ba43af822e0f045c343a786fe059c10b873a873f0ebc6a54321864216721cbc1bb05450dee48c80c286e3036406983a486c32464063435191fa21321a7c0ef17350c96313859c85f3099413080a505450b4615882f68577246435942339876161c62142258466089462140e996de09ec60840e186fe0aec17c80e101d21dd42988d7481d3016451d8da5104201fc0f08c5d01ae03a426082d101cd03a606b8c5d0af605ac48c832481c3016451d8da51042102441583fd08120d1c03288b706ae15ec0b580e10c7e02ac192879b01d21da2192c07f03c231740aa86b3039605f434542f980b228ec6d28821068e01943d0883500fe078462e80d70fda03a446f84fd05a3057409182fd00350aee29481d906fe0d1c15d82b505a220c42df846f02a21f3a168c34706ae20b42b886d30dfe2a9c3e742bb81ca0aac6488c3b045235d2155c835053702d42ce429182a22b6c68740e985d605440748d0e851715dc1b1427981ae0a8a11dc087006a0942101c5bb0d7d07be18581ef04f21e0a0f7c28b180e0a145b341e78b920a6a073c0e70981037601a86f0803f007c06e41b98876050c2d041b3863e053c33140f7854e033407b41b1862e0caa0d3c2ef0b8e177a0cbc63909ea10541cf4119800e0bac4154115822a16a208bc11707860f3c6bc41179ac20f246a840f3878235f2078c6eb07920f045c240e789fa369206ec0eb06e102fe1d585e712fd019e0dc832c803b074c155400391fa136c2708003119500360188196800b07841924003801a23f400184db0a2a1424033800503661cac481400580ce001400e800d11fa136c242811706ae22ba04ac24d18a9001600e800d11fa001400184dd09b6255c228811706ae019c48f401d91fa03cc00688fd000a136c00e80bf01ba10ac1ab891500cf000c28a85090e69007600688fd000a136c00e81c107c6079c31084950856019c49c401d801a23f400e86210c460fb41ab800309b6143c28a850901ce03c200ec00311fa001426d81190a2a025400e89388233143c0014095801a23f400184db085612540df809507da0d5c2878509003a03c639a8902800b0014006c8fd03610016006800309ba136c08c8005123e0d5c0f74005801a001408c84dd09b603c208cc6a50009003600281bb1ba2003400281a703ce046400181ef8a2a14241c1406780ce000a08cc62108e204620f3c0d9038a) (q (ReplayFast.packedGroup 6 0x3b454183c30319086e147850d04350ab64fc83a913e9086e10d89ea851f086c35c8db3051e29a45418a991c1238344ec8513144d0a3e722801e84df03b4541801f09ce13a4137421b950603b400f84e709d2086c137c36506ce17f4534421b81da12dc3468d21005a2a0c5c683e305ee086c4d083ab090629f210dc4e909ca0eb454a83a101da2a0c21e82f7087611341d58e3514fd04b6076844d005a04b419b83ad152a138c272841f1bc217bc23184d2838f03b410e843c837b015c123821081ff1f0449987bd07fe251a076ca530a22294c00f850b153218ac2cb835d09d229a454e8a830b02193453b83a90906281c13b899880471054423401f839206f40828023038e294c54180ff12f6007c4f5826f13321204076821b09d21edc1eb85a70ded09be01181c714a6007c4f5803d075a09bc54a421b875a2a5410d8999007a09be18889c9148e09bc503421b89ca13a41d88452838f2a0c07f897b003e27ac19b8385068e1bdc10d85a705ee03b40c6c18d133104066d98e048047138c2748a8307f62a0c00f89eb12f603fc0118a9906b629a40e481bd0202142c529818d09ca13a41d183dd11f5063627284e907561ac2011c4e309d2391c22b822f1c5e008c34480e51b6614ec2bf846e81ff0d941ad836f14d103ae1d68a9513ce246c4d3403f948638fc515401f8772007c125823f153206344fd8e4701d600b450e80ff075a2a5401f8e49003e085c125818d047e27ec0758a1d153200b419781e91c8e072431582a309ce13940e389770886108446988d110ba108c147896d075225cc1c883950cfe0d120e3c3ad152a3924016848c807f007c125818d047e27ec0758a1d153200b419b8e47007e071c4bd82ad089a10c452f41c7803e092c0c6823f13f603ac50e8a99005a391c07fc43b055a25ea075c519003e283c0e4862b047e0a8c12589fb153203ac289859908f6219414788d9140103ae507896f039206f427284e901fe263c07583a10f3a1e5c52783910f29007e289851914a6143454c84930a1a347c1c48a99075a2a540e386291c9238fc2ec82f305c228740fc897b13322a7400f86f687131464286818d007e139c274848b026a27ec21f846309820e24456448b807e1464245850d031a12444bd44999c7e27fa156c221055912561d68e411529124654c822309222872249c37712f50ab61bb82ad0db11246529848d9c8e0ddc15684cf0db1122e245802d004a25a2245c9b7004225ba1b7c97b06de2a0a244c80714c911fe019813e88fb246400d403f8a1a00fa1adc4e709d20d6a23dca5d0b06283a09cc02d0272345c19f421984322842238c5a30b4a11c44f3447789ce1394517880714e511d627384e5146e201c54744719c7e276a237cd8d150511b6110821d13b10f761eb8a76869b28bc51883d7145900ae015834c875b11b434f83ad09c613941ee88c288db0eb427184e51c8511a623484af094511a6407849d1019115e02380490ded0eb61d6848088a70e8453b43ad875a2a0a228c0110ea110be0188746847708ec0464335821e110c19a43dd87ba22f425388e2827b10bc09e846080c301843dc40ab8156098a200c8eb01fd04de20088e4800300040058136857716c42c98733080a384a0f8c2bb04ce07c215dcbed04d62cd2081c07f0576040a227c7131bae346215cc32f07c600a415c42b78c4616720e9c1d3056d0fee1fd852085330a6422742c182fa0b02220c2410c8d000e0018a8085630ac4183404b89ba012a15bc633056d04863198120882319bc2ab40f9882203e2215c1cf0a5910960b58538883b178c5ff42db81b2370a033c06705b5078e0f184c687bf0bc4046430987be07d2160c2c1061110664a3893307fa233a203c24716a90fde016866687db147c10e853c87d7235420a879887670ecc33e8ce50756334a1d9cce119d60ecc66743e78932124c2f584d6879f2d7466683cf19cd0f960b18aec859302cc58d41d98b5a162207bc40b03b20b2405b87050cba03da1edc2e318a9080610083da832f07640cb43e185d6001a1edcc7b17ee09c45ab43cd887a35721ddc39718010e9e0c1861318010e5e1cb8b5104f632021cbc26704e22d821a8c36707ae0f8c6f78e22863305bc1b383731ad10c0e34383031a920eec5c2430d8c660f6a181c3b3079a2e3a167c0b316c10ad63b78219059d0aae31085dc85230b5c109427d83ba2ff2119c6070655079e0ee83190651055e0f08648813b02740ab808c81730bcc62a401d82e212cc18680b90039075624f84b30956205a0d8c25909a905a61fb88e682af027402c81e1039a256c149880906bd054e2bb85cc82a316740a3c627024d0446145859c819b0bf40ab409d813a03341d3837f055502760668111013a035c1e4409d813a0dfc289823304ce09ec0a385871726236465441479736236465841118afe1dcc0668111016a0a8c14f81bb03620be2088c57f028d03861cb832a819b0dfc4108ba91b4a033447e81a7000e044407041478ada0272070c8fd01c2239a088c0e10f3e0ad441940e982221fb2066c0cd18a9039e0ba81db0396040c05d8154819b020c41080d700b228ec6e680cd003202d419c826502fa054a066c083104201fc02c801b016a0332071cc2104f62dea066c91918b90306180862c813b027407180c1019a0164074807f01ae) (ReplayFast.packedGroup 6 0x11040ec41eb847e00120bec0d7075e035c071803b03b236a407e80b512321acc19c81550d1605f401f41d99602038a0bac21302ea055401f41d387d6235a0e5c91905a5072601282b30c3d070e28e874881c72f1407140e1816a0382071c1c301c5071e01e80c2808f11542b64025808e147c11a8025125214ec153865083873684062419d806227220c6cb470189038e1a480e28313014c16341878f321da4099877082ff001c1e987d882e716442c68cee82d3300c641827319fd056e00c87ee8293056420e41358d5602b40f88bff04e231fa096c12d026a0fe40b44135825a233420788ca825b22c445583fd115d048e5ad8ccf0762333208dc14d0b9a174a08bc5110a16167a02fc64b0afa339c1d58cd680b7017c02d803e809f11342148d17068500ce019804e822b078462a80d71bee04546e6803e822b06bc5e280a985fe02a4132410f815200fa076cabf125503ae2e4815d07b2045c00d8c1302fe00fa073c62705b60d7a039c07315990006000842e819b000406640c180020302064c00101cd02fe00082fc8127000434e408f8002048a032c001159d018600085d6809f00046e5404d8002046a025c0010c5900fe00081ca803f0b8c48b815b0c150026000806106bd00066fa8009133210ec00083ad152a138c272845b138d00260e18009153200fc07689ab038e1bdc1a3843d042e27ec00f8031066e0e0c3784009950603b400f84e90a0a00241b38a68801313a400f8505075a2a5401f804b123603b401780310c5610f41a186b714720024532804f13ee015c20381bd059604540268a2c809f13a400f850504310026241800914ed013608e847c801300fc076802f06861adc6e08dbf075a2a54025819d003e00c454183ab07ae01441e88009169e27d2004ca8301da0eac01f802f06861adc6e08dbf07ae002435c86dd1472012c00f862b039206f4150801f080e0b2c02b83ad152a06740188a8301da0284047801b01ca042408e841b057a0b44506404b8002271a01fc03f000210ca01fca8301da007c2748505007e0d9c064403f89d2007c28284830062000454180ed0c5600fc20381bd0596143414789df13c6269c075833d07ae1adc51c8dc1022a0f444ed89d5023a0284359403f89d2007c282804b007e0322025c50d13a500fe241850d150603b414789e3067a002e21a80508003002c55085090001002628185010011002e54180ed0096002c1e083ab1c6600fc23b404b81da09bc016844d06861af438986c10cd216ac096400b8016000401f850708e900fe076826f005a11341a186bd0e261b0433486b714720004292821b003e019427184e709ca1694629810d07ee183c21482bf0b2616cc18f8e19039e18bc0258dd503a62562005c0ed04de00b422683430d6e3704274801f0002141427384e5009a013c00581eb0aaa00fc04984831315024e54184e709ca11dc1e8834d07ae122201fc0ed04de00b422683430d7a1c4c35b8a390002149410d832f0b4a314c086860f0b2616cc341862f03fa0522005c04d01da09bc016844d06861af438986c10cd21adc51c83ad00161694629810d08520afc2d981cf0cf5002e02780ed04de00b422683430d7a1c4c35b8dc11b7e13a400f80010a0a2a0c00583a908ee154c01f85b30a0229a41eb8009873600241a9403f809e0134076826f089a0eb454a85f5007e12540c281a1132a04e2027c0ed04de00b422683430d7a1c4c36086690d6e1b9400085250436007c032810f0b4637842f78625089e0cd42c981cf0be23752026c001051209dc0268093026a17c402780be826b03b4137802d089a0d0c35e8713000216cc2868470817f13a400f8505150603b405f83a908ee0d44064c50d13bd02fe28689d4812707a4076826f005a11341a186bd0e261b0433486b71472086c54184d90b4a314c086860f08520b3415f85b3039e0c7c0fd818701920ae404986ae809f03b4137802d089a0d0c36086690d6e1b9435e80010a4a086c00f8065021e168c6f08625066a164c22781891ba9013613b80ed04de00b422683430d7a1c4c36086690d6e28e42d584e9003e00042828a83025a29a41a882ad080e0b2c4e784770752002e24c8a04800338cc53b8a990436002c000846d0ded0006000800b009a18ac5418597031a13a4318404d950603b40168a99031a26bc35c8db30d6e36fc723821b04de160429889f107da1bdc09a843f07ae2ab41a982bb0012140c05f400b8002002c00f862b1506165c076802d153206344d786bb0e461ae46d98e4704de0cbc2748a270b02154c2b485370a2e39145148a1103b20f5c3b2400b950603b40168a99031a26bc35c86dd043609bc00f858704421bdc4fd83d70836039464840018622144c0008a99043611b44b08a8301da00b454c818d135e1ae436e86bd0e261adc6e08dbf1c8e086c13786f7026a10fc1eb89f306a611c4004800b009e01342c985b3073204e4298830d082d000654180ed005a2a640c689af0d7236cc36086690d6e37046df8e47043609bc1168333043a1bdc21f83d706a60024005804f009a00041cc8139039e05cc00f806509b2258c11c43118a26278c54c8a8301da00b40c689af0d7236cc723826f0666285210dc21b04de03b4016818d067e309422183ad152a2a847248a86851f2a0c07683ab09ca13a41d089e2831b)))) (q (q (ReplayFast.packedGroup 6 0x1dcc12982570646085400786c700b5036e00b80db071a206c40588210346038640c82a91069037e02e880a81b7005c0b640918ada0e9a00bcba901b602d407080170e761a7c048815b02f6064407180de81b702d404880e1002e15b439d82a101b6056c169819081c32ea407040e3812200142ff80b5053e0a8402581bb05ae0cb206fc0b50dbd0246002801701c61cec04880df062a1a2c4aa40df81c6005c39d80df01c6028435140e3802e199404880b50b321c72070c0170cca1c7206fc09112a903760fb800f0425024600b8005012217fc18b8265002a15ac05a804b05f20a4462a871c80e317ec0384091975215b2024c09d0705005e5d48217000a005c09f80df0202024428c815b03be049413e83150d3e0124349818d01c5012605a82a1038a070428c80050076145c0cd8c6905861a4c095818701c203743798425101607641368c8f15ba32340248c92830f325c1368d2a82b702d419c410184820402048c0df027e005c0ef812501222ff40dd80b50541024662a80b50542036c04881ca81bf005c00280df062a061c01a824102b5061e06f827d000a0c5434581df027e119c0e58005002e037c18a823f02b6004413240df83be04fc00b828d000a14640d281c704aa00d40c3815b0376035c06f8517062e0bec5fe836b0476085c1b2869315c203740f4828318c23444694851f00520d0c35c8db310ce14ea0f4cb3f16d62db45b88b7303d2147c2d2832f0b0614ec38d871f1b621a0c6908dbd0abe0d020e3c0170a2e071a0eccd151a222bec0248d28838f005c1208297038e06942f0801706d606940ef813f03971a4c0be41c788ce00ec1b041a5802e1464585823f05e21e8c05a820b04f20e341af880b008d058e0b18b16833b35bc55c418d83b20a0c387415b816a056c132418784820f220becb6f0506349209fc513002d049611f8101816a0a7a012c44d0896356200bc017030e04041288257040e049427c813f04fa021c01b80250b76146a09fc34b03be1a4a092c101030e005c092813f04fa00942dd85e0827f040400b81250696077c0c38692824b040412b8081030e05f2080c017030e04041218955016a067414f4101802e25540808253000a061c00b818d062a011c345813e8203005c4aa80b51232061c0e3838c804b00940a181248093012436c8dff0d720acc080418d818a061e332801703be302c05a827908b212e44a18224827f0d940b58701053904961c98b1905062eb200bc017027e0634092846b06ca02d40e58187000a379c71d4125827e001412180b5024906360ef813f03c202d413c8459065904fe2888005016a094c00b8365027e0a542b6831716960ab209fc36502d61c040d282670eb1005e288813f008e02d400b8279040a116462a418782d636340f8413f827e0bc4002856d0c0617820afc01902bd04fe0c3801701060204002818d04a2081434982010a1e07ac0fd856d0c0e0c5c34f8265003204fc23241fb81c21a7c0128143174e09ec58e41eb96ea09ec60b41c9872e2cdc1358bee831b02d400b80050486049614f812505f1061e00b8081010605f605a837a802f144400b40e98d861e7a00bc01701c70e3402340e181ba1e6415988d6811309946d5808881bb16bc47682b30f49022617f803e802f005c23340478dae22c200bc005016a005c0234025830e0acc07440179c7a0ce2002c0e30a1a063400280b50b31001607180050e76005c012818d01c61464044821911b207ea044c089002e00940c680e30a3209a446c81ea8113001400b802501c6208422080e30a32202a00bc0e30a1a063418780e302fa001406e801701c2063404440dd831a038c002817d01ba0c3c070818d01c60014044c5190392347c0fd4017806a02d43f782a3002e0222070c0e1031a0c3a070c00501c61cec07081c9800a05f4071831d06a903860c680e3000a146468f81ea804b00140be881a800b038c27680e1004a063413a80e302fa00140e4818d004a038c28c81eb03f70aec10d41eb850209fc5c48abb06ee2e820e4c0e1004a063413a80e302fa0724002c24904c600146f341c981c607f40c6802501c614640e4418d8a26038a070c32701c608fc0704025804a0634002802581c607ac46c850d0a26146411f824904d20a3c11c81fb04320094137426984d20a0440e827283d7038c05a803b1232030c07180b503d609e210cc26f04720ae41bb821885770ae41418b7d06ee2dda15ccd3d06ee34ba156cdc30e02202a0ecc65516e105f6071817d0a32347c39d850d03b108661368c9c82fb08640be8b46854f1504685417d81c6092c124851903b2038c28c8249049605f401d8513016a0a9c46c82791391086607184ed055a0c9c071851904920766289817d06ca07260e4821b03b208641418d3d004a34ba156cbc501890a9e0be836504e607ec1378239004a0a3e64e826d1a7909ce1348281189e32e45718025194509be57f826d15bd08e664c826d1a5d086e57f8283156908665be802516ed0726140827f15762e845a28b89004b0724154802483f731341368c6683b32d041418c6682fb038c28681fb01c605f4193851304ea26cc0ec417d843205f4071871d0af2144c2cc421981c607f611f832683f7038c68f80e3047e2d1c0be80c482c7058c5e8417d81c614340be41d9847e08420bec0e302fa) (ReplayFast.packedGroup 6 0x33741b38cd0817b030465f4091839a01940488bc4817702ec05e801a82170ad42f24109846a08a456640f3842e059c62b8cf70e76088c57640c195ee089c60840098182144c5e280c101e6054400441018c662bd2071c46508c6065424384d4805f00bc49f8939094a2042017c1d508d1007e00f8ac48013045c01780f3071a00bc0f080f30012001408a85d3025e068c414407f82de0c646a1836d1ab501a601b8068808730241388c88805f0304288804300fe01e404880f301f603f46d3803f005e05741458382805f03040218da70aee193c07e809101f600fc2bc80090c8e01fc03c836501e60adc002802f0a1e038c1b188fd00ea096423984d508be062a071c04300fe03cc1c1402f80120f6c07980c1000a15fc30383b305e631446608bf7005e32f203fc09101fa0024071404381821444095807f00f20d940608da7052615e400486470c46189c002857f01ca0494287813f05c20ebc07a8c1306e204d408081090582047409480890636042c0c284fd051604e4021413f801202e2095cda70af200242bb80f3000a054c08b8ae5029a098c1d28135011222a2092c56b018104060028b5b17f609c463e404397722c6c5db8043176103ce28380c18182167a073c04d011e118a017c02f0a3e08743a4404387620f5c20d804307a1037e1ac801a81b7001457640998ab202641eb8db700a1030628683a705ea044c46c4095962e08ac622400980122f12049ccf706e63342023c00503de2fe45ac82891991002600485450ddd00260238009035e151412b8253036e024a023c009008e025462a80830b3e144415b807d000a295c176859d0aee046c327856b018206841d988a8818317ec339831a8127078404940478182144c02340c18012019a044c12307860eac5ae4067800a0eea023c009000a00f66408cf904ee2d82004c57f001200f446c8df70cca236406b868b0142085c002808300fa144c12380fd1b3e011c28883d50112023c2f686a10c7a053466e8cf7180213ac66883b3038500f601e84670942019a01ecc55048637dc06883ae801300242bc8df718aa09142cc400991b231540f082f50b320a6459384a0800b002428380090a1a2554004850d074e00f4002868b062a031201ec0090a0e00f417a800880cf078406f403d800a00f403380c101ae076c05d8193017a036c57c40c180ce035c62a803d000a23ac060815704260f22060c0b51232035c05a82f305460ce416b80c080cf0024283806681c701940e6406791b2019a06dc05b02e902465bc81b680cf0024286818280bb066c038404781f601346cf403d807a002462a824d020d00f60a0803d01221e4c60580b50012315412282790122236401e800500ce0c6c303804700ba0aa425688030966239a048c0b50012315412282790496019c6ee818280cf00f40048c550496001418b8091001202d462a824504f2236201ec5450011005e0798dfc8013002406d803d011a001400b80090062036c01e81cd01fa295c032401780ce00f406d8009002e2b9407182630321038e004803d0e75037e13180a901a600fa033c03d0012144c06d801715ca037a01ec29b007a036c004801700ce0f7c2f081a70a2e094402b821480eb02ec0bb4067981600f6073800901c601d400b80050202090428b812502fa250c03380f5007a37e42134125802e0014154812500ce03d401e8583173a09ac6594125802e05fc0be410181c601d44aa40e780ea038c593800881c7038c004803101b600143638de709f213cc03240e381c600241248c5481c701d400b80cf91b20e9a03ac513002e01d400480db1bce098c0e4807501b600242b6869f1bc501d662a80cf001201dc06d80750ada001400b831704c20722067cc5501b6144400b88d9001201f403b80b5000a01d42b686070bfe1a7c27b804b097e039c16d812d019e2c2206dc0b501c6166400b80db02f1038e00b800501c6036c18b82610d3e031428981c881b704042cf80da8203001408081250c060c8406dc0090106005c06d41258df215b2080c0b5000a038c0048083062e01e462a85ff00960a4417c81e106760b6434f851300fe072405fc0bf018d038e05a859d0ad9033600a815e8187064c05f80cd001e030a023c00710b2218c31b804681c3355c10a40df84c60722049c2ed0125002637c80088077094c01d82148013005c004817881b70ac4070405d917e0aa442c404790c6215400e87fa80130024083403d807a0e745d0403d84d60a0c65c4009802e002401e877305da26ea01ec009007a07fc68f403d83c2002400b8005007600f418a869f017602f40c981a10ada097c0aa8809008e13dc0ac866f103500f60f08009007617ec02380171036037c082803d1825011e004803b03c2005c00282a5036e02fc40480db062a1a7c0d0825f0ada011c183805c81b7078415280bf1466031a01dc2ed04ad002600b8005001200f401d87730d8e146412982570646024a02ec4f7088a052201dc0050012146401d801701760c5412f869f0121011e0a48a3d0b0a161c1a7403b83c2002401e80e28013036c01d800500ba1b1c1c680c50186077402380b510161c9c004405d81b600ec0f0805d0d3e038e2fd8c130209017606d8005071a347c605803b0ada078428b82a500ba02fc40580c701da066c0a286ed1b05036e00b800501b6)) (q (ReplayFast.packedGroup 6 0x17c1858313168e1fe202fc5ab024220aa026c54700550126024850d000a013402bcaed04563002026c50d0179012602685e0807f016c108402b800a00ac02b88290f9e012401f405780560014013807900ae00fa019c50d0a9900ae0028033005601a42f0852500ea20cc3e7805f009220d202fc0050936103c02f813080eb01a42f0802b000a00cc03a87eb011e015e0048056811f1494002849b0fda103c098808d8aca1f9a03ac00516c501a601580050a2e142402688330f9e01a4024c00900921dd2034c7cf18aa1dd40358069159900ae013802b034e171c2ee88290a1a01d401340898af2143c2cc407990520f843f2404d8a2e007a019c0270066013428b807580ea08ac1168509162901d656682370a12310a034c06b000a20d431c80f90512143c58b405f8aca20aa019c0270066001402683e10fca315402bc67115d90136002882918aa1dd43e7804980d62bb201fc551011100ce01385e10a0e315415585e10a1a1824019809501b608ac3388c47188217cc45a4033800a20cc3ba883910521f3c319806b01f238ac566402f81ae0342015c8910fca0b944144029881a10243cf400d88120fcc465400b8806239a000c001011a002c07e8090800300042a380288003002c00080fd01e100060148509001603c403c80290a0e0004006837f07020d94018809d006600142fc802f11b200ac1798ce911720134092402f8612017c45c402b8192031c051802e8003070407d8000801b00a428480290016141c05780fb00f200ac1bf838106ca00c4073801b001a0284002802f80be0262015c02900160e040188057037a021428480d701ce006c081809f13a20cb2014c0050056002c03480af0092347c05c85cb0a2a0c1404d864f005100ae00580af0706012462a80fd0656347c03c8033017205140a080fb0b960d940188a57007e01d404780930056031c05f80a1014611cc02f83e709a200ba015c00b0066002434f80f30055023e2fc80f3105d01d6195814500ea080c05f407580ea02ec0d0813d011d00ce07d80fd006502fe06380cd017d03a60cc8193007d02e6024800b0062015c04280fd0c922d52017c02f027d012600580af01fa0cb41798005001602bc07d80790062032402480b911fa002c05780fb001201a44a083e90a3204da05cc00b015e03f404ec32d001602bc07d80fd00f200c417980c905aa02fa024c0af009202e2026c007013a001c41282e90f9d012602480e88067013405d803281d302bc5e280af00f2002c01880fb019217ec0578079001600c407d80c90012347c056801b001a027c05083a7061615b42ff860709ee0ecc24b8007117a22ec29587fe81a733e466883c119d103062398382816b00242b640af81e2002a04ec2eb02b9024e2ea8126811333dc028c00700a220a429888b080a314d431a402b80560e3c41a403d82aa0f3a005c005001633a201bc00701820bac3b484ef0fd5002e069803d001602344ad829311fa07844048d8907de1704208400b8016024c47e80d3007a02bc01b80b500a20274283838280a32d841e18cd0806f014428580370111034e005809311fa0562060c775106a1054419409386e20eba044c08500ae059a028c18f081610243bf404b916e22fc1fe88bc806b1c6438180e88047239c1f888cc801723f40118035001601a4285803d18ba069c1068519099631741d780d304c6059c2228134805333a46718c5719ee300466e836d00a236ec1f6400b800a022402580290a1a024c060800a812700a4011850500ff03641d740298096022401a85cb19d233445b08c5719ee024c014851f06821ae46d980f30a79012e01a804b037a18fc28285070225012e02b873b12aa019c287813b00961782032c11f08fd00d600280230526256c01e807f006a1434289851902b6190c28b8c5d03c2054403288090d020cc467480eb08320bcc2a6407f80fe008c03484cb0a1600f46748cf719ba338c091844508320f5c298893082b7008c01e815b09960e0c0968ce882b7008c62e882080ff0224011803d00fe15441bf836502b6002e6748c0119a233746718c57001625fa0adcc5d037901fe04480230526256c01e8c5d00fe0784404803d026f33a40b3844480ff208403f84cb0706240c482813711f505162e38144804702bc0028022815f023401a850d0a3202ba011c8fd02b600dc0428057007a142c0c4802282b723f40ad415d85ce1f8a0adcce90112056601e8157917e1e5420a88bc82ab05542c78b6682ab0ed41de8b5a80970a4434d804a815f02bc042402b9a062f04603802b18b5054660983ae826f0ff467440ef99f633442238cf48047059c674877b01de1dec09b8022829b00146008b61050a33120a2c2ef05bd04fe0028168809f066c0a2402d805a013a09ec4c3027904e65d28bb104e22c6a01ec00908a20b4c0048451027216742bc8263007a144c03341398a0e00f2015c51f0055026666e8c8119d2338c04c8c5682472d8467483b119c50226044812319c20edc5af411396c2334467c8ce919ba0d44671403d801200f4078c0311c22021205ac0f11aba2e741e18d76807b044c2cd80b50079044e004811308a2098a097cd591abe112c5e5412b879633aa094c2af1629049666183c1197904766d5847881c7038c0d88464811f11840478438822b15e410740c199d2) (q (ReplayFast.packedGroup 6 0x85c06e80530646083c02a88fd004a0a5c08a821300b600340078a570269009647e8217008e014c1918055041e0374000800500920094187800d00f10096024850f004a016c17f86de8093016c03081c1037e188c02482a0808f085c023806d01ba01ba012c3050049011e19581e11b421434283821700ae084c548804680af085c000810a80ab01540b5820e80ab02a402d4053842e0272026cdfd06c5010e2a2859e80830004578402795220154013403b815e3342013c05301d1006600280268007000c00c402f805e33bc02b8cfe805f00bc66783c519a500be1e0812a804b083c109804d0dbd00760978025005e2f3a008c5070b3a00242bb85790b2a0e8402184850022144401a85130076025c00e403b8b2a002401a85790aee00561c18041014100462bb83a5002a00443278dc50012144428980870b2a15dc00280990af2002409a803b042201b405d883a8087022406380090aee143c3278dc50b2a14440028513006a080409a808d09ee03fc2e780430369031e2ca8146811315dc32785950a2200140448099115102fe1c788bf0ace23b205ec38b104201b2056c5110069026e28c82568097012c67c404980920c02017c449005d025e2898511006a095a031c12d00120fea011c0071056001c68f8001062e008c283868b074d001e3f380970d3e02fc003869f0ffe0b8c0f0814f06560c5c185869f114205c40f18143017a059405680a5164202e404d400785e2001c06480c700c622fa064c1d7039e2042031c2e3000a22f403188a8818f020c01940bf85da224a031c56f0a5e103c031409785da224c34f80970ed600143e680c5059d025e1788007117e00143ca8097117a00a44a88aa7032e07e438288590cba1a7c3d187ff116e02cc39240978f2a00140f281a9098e1ffc0628143012e0b2205ec7e7012f04cc45c406f8002008a036c217000201162ed8045046a087c63b4045962a176c1108ad6808337a427e84c0805f111c5e940199a0a2efc6428cbb00323352016c02f074d006e00b801a8043085c368806d00de1daa00cc44d065e1694010810d03da00b462980410b2600640b086b70c5e28e402289cf058a05c405e4045808a025c31d40bd83661cfc50c4025825e00942248d7e810b020c04240bb8eee0fd441e40199c020d0a009c013003102e6004856d178a0c5c130868b18b902c640c87f90f9e20d44198573039e02c205bc19b1b4102be5dd844919e9029e28880a7178a017423240a783c208ca020c44d00810296124803280b7016c10940a38032037a035c06b0ef102861288000813f349c18d40658012019204ec001006d01de03b8000812b03542004033812a152c01940958066092c004850703c205040db82a5091e199440480d1025a0522031c6190195002e03184050015018e45e840f117d00ce01981e105da199410440338a26146411f821701ca00cc0028cd115da315c06981f28097235c46d85611171006e031801a804717440848128801b012c006802280cb00d416e4057877e335a01ac0a100ae027404a800500ca09341c1823d06ae00d204ec0a100ae0924121824d042e0d94002857f1802334404e81ab096d023634c8c0480330064216811c80f7300417b8cd080cb027c051809f00ae01940508249042e0d940028ce9180233442b6807b0c0233d41df82f680f7025404681d280cb143c0508057049a01ec05280a702220254303869f00c9029e0508057049a0e0a052c56d013f028402b807b049a04441c1406580ca027a051c23d0129027e04f84648143000402b409f8c0e025204eccf718ae147c29d401d870e208400e409b800a04e204cc365023502562898793018a0532049c0b70ee10246674805f8826017a01ac03519d10196032845e8107020c000408f84860002046c0ef033e17e202fc05f1b16103420487b0811302242648cea81130f1c5ad83bf16bd01e65ff8ced045e2baa03acc69054101ce6018cfd045e2bba034c0a70749017e2098d911209015e283838c8053055c014839e809b00541324049814a043a00ec46b049e0072015cd27005500e630384ba806f11ac00e4033895200cc58a8373160900ce1bc83751ab500ae00480c4804f2bcc56182891561007600e8009000a00ac013803700661da43f587e701ee1f6201bc049000d009e002850d006e015c013403780561f3a019c0890a9900ae002801d0012012401383e10eea007c1f28887177600e4193401f800a33a200ec049000a001c00e85170065007600e80370056007c3f68507011a0252015c01d003e00dc28387ed000a00ac3f34037803a01241f0802680571594661401d809200ac0138833009a00741858326803b079c3fc87cf1066007419481e1006e34ca00ec0070c6e0c5c00e8826809b1f3c41a83651072158c02685170a1e16f40b18c45087611741e6404d800e01343fc8563000a017c11880070b9e17dc09884090231017e0eb800700be0c5441385e9020212c408c405f854e141c69c404d8ac6075c31b8005096a10ac189814b02021c142e786150a85007600e8118809301342f0804900d2002441588330f9e1dd405b805f107216e40f38143018a067202fc56700bd01a602685e10a2e01244198835004e1f3c2f08069107216e40f3882f0ff2050c2a4813300e618142878bc7050e058a034c56300bf) (ReplayFast.packedGroup 5 0x6003c0028cf90002000e34f8017000a1a7c0048b60800302fc0008117002600340028015000600f4286800700060044006800b0031001e0328006802b00542868012802b000c00681d10d9202aa003c0070003004400040038012000c0154007802200da001cda1000a006c00980090006006c00a838d004e00c400382170049001e0048015003a013c003836500f5001e00480150342001c017401d800e00240d08015016e00ec34f804a8037001c00a8009034202dc28485a108ca00bc45c4003834213dc00140158a1600240d0819919d2004c27d80148007000c04840178006007200ac0030051002e001802080130314001cc55001600cc001850d001619940f08009036e00fc085400398aa000c0058665017a00260a0801f0016002424780d90889004e006859e80230034021400f8ada0036007800d0a0e14441c1400f8a0e007c011874b00c500360038327003615ac283800d000e144c128400d805a01642838111000e00b41208507064a0adc01a80110102002400680130146003c2bc807504ba027a007c35706fa003c02c8007002a0384060804d0a1e03d400b81ad01c5005e01c8066801b00d41ab8007005a09042838325056e0044040837d001e2ea400a80e1002e003421b81811a4e096201ac02d02a6369a016c02d0a0e001c12a85330e0100b6283838d000e026a00dc0010035008e003846a803700dc003c8fd003e001c288801a800f141c03180070e96017a003c0070005006e01a800798aa2f1400380b50c0e3664004801b0106143c0198513000a141c0538511004606e446a8801105e12cc039401d803a0da4016402780ee009a01cc199018500b60598794803700243c9400d8cf2006c5d74003800600340528d1e801b000c5858106800f001c0834003800602e40f0802d000e0412001c3a7000e00140f080090ab600cc2b6869f012a000c177800d042620a441a882b03ea10140a080b08007002400380330ada2f14301869f0a0e0014028808d0082017428885fb1386174c0014025810a022a00ec0930ffd002e62a8007800e23f40048005001633a2003c8fd0106007404780630f462c2c00380cf00fd00765858007000201f40418009000a33bc00e869f01d900760b98b4f0291001e62a851100020074004856d178a001c1d7807f0c0e01a4181401d801215b434f8071003a144401c8bc4803b0024288856d0d3e050c05c8c55178a0c5c047850f0c0e07d400e800510ba096c45140218da2008403587d2801f0504056846a801b003410b8001008a1434085400d808e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20949 : (runProg 6 (evenMask 217) (s20949,get4 s20949 0) p20949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h44 h76 h86 h88 h90 h96 h102 h104 h108 h114 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s20949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5108 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z940,Z6312,Z940,Z940⟩,⟨Z2040,(R (R (R Z7210 u44 44) u88 88) u108 108),Z2040,Z2040⟩,Z3220⟩,⟨⟨Z183,(R Z5479 u102 102),Z183,Z183⟩,⟨(R u22 Z1091 22),(R (R (R Z6635 u44 44) u104 104) u108 108),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2300,(R (R (R Z7406 u44 44) u88 88) u108 108),Z2300,Z2300⟩,Z3463⟩,⟨⟨(R Z401 u104 104),(R Z5756 u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1482,Z6839,Z1482,Z1482⟩,⟨(R u49 Z2515 49),(R Z7563 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3759⟩,⟨⟨(R u79 Z659 79),Z6023,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1860,Z6993,Z1860,Z1860⟩,⟨Z2871,(R (R Z7846 u44 44) u108 108),Z2871,Z2871⟩,Z4782⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5219,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z977,(R Z6388 u88 88),Z977,Z977⟩,⟨Z2084,(R (R Z7243 u44 44) u108 108),Z2084,Z2084⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5523 u26 26) u90 90) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z6688 u44 44) u108 108),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2351,(R Z7446 u104 104),Z2351,Z2351⟩,Z3560⟩,⟨⟨(R u65 Z446 65),Z5780,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6896 u44 44) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z7678 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3800⟩,⟨⟨Z717,Z6096,Z717,Z717⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),Z7034,(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,(R u49 Z2914 49),(R (R Z4823 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5277 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,Z6511,Z999,Z999⟩,⟨Z2144,(R (R Z7283 u44 44) u108 108),Z2144,Z2144⟩,Z3324⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5557 u26 26) u90 90) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1273,Z6749,Z1273,Z1273⟩,⟨Z2380,(R Z7509 u88 88),Z2380,Z2380⟩,Z3641⟩,⟨⟨(R Z507 u76 76),(R Z5808 u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1735 u50 50),Z6921,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2684 114),(R Z7734 u104 104),(R u114 Z2684 114),(R u114 Z2684 114)⟩,Z3866⟩,⟨⟨(R u79 Z748 79),Z6147,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1936,(R Z7093 u88 88),Z1936,Z1936⟩,(R u63 Z3025 63),Z4881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5426 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),Z6571,(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,⟨(R Z2184 u108 108),Z7341,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3405⟩,⟨⟨(R u79 Z346 79),(R (R Z5575 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1393 u95 95),(R (R Z6788 u44 44) u108 108),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7539 u88 88) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3694⟩,⟨⟨Z576,Z5886,Z576,Z576⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R (R Z6954 u44 44) u88 88) u108 108),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2767,Z7766,Z2767,Z2767⟩,(R Z4617 u102 102)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z6203,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2016,Z7186,Z2016,Z2016⟩,(R (R Z3123 u108 108) u128 128),(R Z4964 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5151,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z951,Z6339,Z951,Z951⟩,⟨Z2044,(R Z7214 u88 88),Z2044,Z2044⟩,(R Z3224 u128 128)⟩,⟨⟨Z190,Z5504,Z190,Z190⟩,⟨(R u22 Z1095 22),Z6660,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2329,(R Z7410 u88 88),Z2329,Z2329⟩,Z3489⟩,⟨⟨Z406,(R Z5760 u102 102),Z406,Z406⟩,⟨(R Z1499 u95 95),(R Z6849 u104 104),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u114 (R u113 Z2569 113) 114),Z7586,(R u114 (R u113 Z2569 113) 114),(R u114 (R u113 Z2569 113) 114)⟩,Z3763⟩,⟨⟨Z682,(R Z6047 u88 88),Z682,Z682⟩,⟨(R Z1868 u108 108),Z6999,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2880,Z4809⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5225 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z983,(R Z6400 u88 88),Z983,Z983⟩,⟨Z2108,(R Z7250 u104 104),Z2108,Z2108⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5542 u26 26) u90 90) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1186 22),Z6700,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2358,(R (R (R Z7469 u44 44) u104 104) u108 108),Z2358,Z2358⟩,Z3579⟩,⟨⟨(R u65 Z452 65),Z5786,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6902,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2655,Z7685,Z2655,Z2655⟩,Z3829⟩,⟨⟨(R u15 Z731 15),Z6107,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1923 u97 97) u117 117),Z7042,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u49 Z2932 49),Z4834⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5289,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1010,Z6525,Z1010,Z1010⟩,⟨Z2154,Z7290,Z2154,Z2154⟩,Z3333⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5561 u26 26) u90 90),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1287 u81 81) u121 121),Z6755,(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨Z2387,(R Z7520 u88 88),Z2387,Z2387⟩,Z3654⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5813 u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1770,Z6934,Z1770,Z1770⟩,⟨(R u114 Z2688 114),(R (R Z7743 u44 44) u108 108),(R u114 Z2688 114),(R u114 Z2688 114)⟩,Z3879⟩,⟨⟨(R u79 Z755 79),Z6156,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1940,Z7126,Z1940,Z1940⟩,(R u127 Z3063 127),Z4901⟩⟩,⟨⟨⟨Z158,(R (R Z5430 u26 26) u90 90),Z158,Z158⟩,⟨(R u22 Z1078 22),(R (R Z6584 u44 44) u108 108),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2204,(R (R Z7357 u44 44) u108 108),Z2204,Z2204⟩,Z3420⟩,⟨⟨Z360,(R (R Z5582 u26 26) u90 90),Z360,Z360⟩,⟨Z1404,(R Z6796 u88 88),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3703⟩,⟨⟨(R Z590 u44 44),Z5960,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1821,(R Z6958 u88 88),Z1821,Z1821⟩,⟨(R Z2774 u50 50),(R (R Z7788 u44 44) u108 108),(R Z2774 u50 50),(R Z2774 u50 50)⟩,(R (R (R Z4737 u26 26) u76 76) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6215 u44 44) u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),Z7192,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3128 63),(R (R (R Z4971 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5161 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z966 u81 81) u115 115),(R Z6368 u88 88),(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨Z2048,(R (R Z7233 u44 44) u108 108),Z2048,Z2048⟩,(R u63 Z3235 63)⟩,⟨⟨Z194,(R (R Z5511 u26 26) u90 90),Z194,Z194⟩,⟨Z1153,Z6672,Z1153,Z1153⟩,⟨Z2342,(R (R Z7429 u44 44) u108 108),Z2342,Z2342⟩,Z3498⟩,⟨⟨(R u1 Z423 1),Z5766,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1510,(R Z6866 u104 104),Z1510,Z1510⟩,⟨(R u114 (R u113 Z2573 113) 114),Z7650,(R u114 (R u113 Z2573 113) 114),(R u114 (R u113 Z2573 113) 114)⟩,Z3773⟩,⟨⟨Z697,Z6071,Z697,Z697⟩,⟨Z1873,Z7014,Z1873,Z1873⟩,Z2884,(R (R Z4814 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5229 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z987,(R Z6424 u104 104),Z987,Z987⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7258 u104 104),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R u63 Z3266 63)⟩,⟨⟨Z256,(R (R Z5548 u26 26) u90 90),Z256,Z256⟩,⟨(R u22 Z1195 22),(R Z6717 u88 88),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2362,(R (R Z7480 u44 44) u108 108),Z2362,Z2362⟩,Z3596⟩,⟨⟨Z470,(R Z5793 u102 102),Z470,Z470⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6907,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2665,Z7710,Z2665,Z2665⟩,Z3847⟩,⟨⟨(R u15 Z737 15),Z6119,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1928,(R Z7068 u88 88),Z1928,Z1928⟩,(R (R Z2989 u26 26) u50 50),Z4864⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5311,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1018 u88 88),(R (R Z6551 u44 44) u108 108),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2168,(R Z7308 u88 88),Z2168,Z2168⟩,Z3357⟩,⟨⟨(R u15 Z320 15),(R (R Z5566 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,Z6761,Z1366,Z1366⟩,⟨(R Z2396 u102 102),(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3677⟩,⟨⟨(R u15 Z519 15),Z5833,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1787,(R (R Z6941 u44 44) u108 108),Z1787,Z1787⟩,⟨(R Z2698 u115 115),(R Z7751 u104 104),(R Z2698 u115 115),(R Z2698 u115 115)⟩,Z3886⟩,⟨⟨(R u15 Z760 15),Z6168,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1948,(R (R Z7165 u44 44) u108 108),Z1948,Z1948⟩,(R Z3094 u44 44),(R Z4925 u76 76)⟩⟩,⟨⟨⟨Z163,Z5441,Z163,Z163⟩,⟨(R u22 Z1082 22),Z6607,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2229,(R Z7380 u104 104),Z2229,Z2229⟩,Z3437⟩,⟨⟨Z372,Z5609,Z372,Z372⟩,⟨(R u96 Z1438 96),(R Z6803 u88 88),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2477 u44 44),(R (R (R Z7552 u44 44) u88 88) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3719⟩,⟨⟨(R u15 Z621 15),Z5999,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1828,Z6979,Z1828,Z1828⟩,⟨(R u63 Z2814 63),(R (R Z7808 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R u22 Z876 22),Z6228,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z2032,Z7199,Z2032,Z2032⟩,Z3188,(R (R Z5012 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5208 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R Z6380 u88 88),Z971,Z971⟩,⟨Z2052,Z7238,Z2052,Z2052⟩,(R u63 Z3241 63)⟩,⟨⟨(R u1 Z213 1),(R (R Z5515 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,(R (R Z6680 u44 44) u108 108),Z1171,Z1171⟩,⟨Z2347,Z7434,Z2347,Z2347⟩,Z3542⟩,⟨⟨(R u65 Z434 65),Z5775,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1542 96),Z6884,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u114 (R u113 Z2577 113) 114),(R (R (R Z7668 u44 44) u104 104) u108 108),(R u114 (R u113 Z2577 113) 114),(R u114 (R u113 Z2577 113) 114)⟩,Z3792⟩,⟨⟨Z711,(R (R Z6084 u44 44) u108 108),Z711,Z711⟩,⟨Z1893,(R (R Z7027 u44 44) u108 108),Z1893,Z1893⟩,(R (R Z2907 u88 88) u128 128),(R (R Z4819 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5234 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z991,(R (R Z6473 u44 44) u108 108),Z991,Z991⟩,⟨(R (R Z2135 u97 97) u121 121),Z7270,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u22 Z267 22),(R (R (R Z5552 u26 26) u90 90) u102 102),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1235,(R (R Z6726 u44 44) u108 108),Z1235,Z1235⟩,⟨Z2366,Z7486,Z2366,Z2366⟩,Z3633⟩,⟨⟨(R Z484 u26 26),(R Z5798 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1723,Z6914,Z1723,Z1723⟩,⟨(R Z2669 u50 50),(R (R Z7725 u44 44) u108 108),(R Z2669 u50 50),(R Z2669 u50 50)⟩,Z3860⟩,⟨⟨(R u79 Z743 79),Z6135,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1932,(R Z7087 u88 88),Z1932,Z1932⟩,Z3003,(R Z4872 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5422 u26 26) u90 90) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,Z6559,Z1023,Z1023⟩,⟨Z2180,(R Z7317 u88 88),Z2180,Z2180⟩,Z3393⟩,⟨⟨(R u79 Z335 79),(R (R Z5570 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1377,Z6776,Z1377,Z1377⟩,⟨Z2401,(R Z7530 u88 88),Z2401,Z2401⟩,Z3686⟩,⟨⟨(R u79 Z555 79),Z5853,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1800,(R Z6948 u88 88),Z1800,Z1800⟩,⟨(R u49 Z2719 49),(R (R Z7759 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R (R Z4409 u26 26) u90 90)⟩,⟨⟨(R u15 Z767 15),(R Z6180 u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1984,Z7177,Z1984,Z1984⟩,(R (R Z3118 u108 108) u128 128),(R (R (R Z4952 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z174,Z5471,Z174,Z174⟩,⟨(R u22 Z1087 22),Z6619,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R Z2238 u108 108),(R (R Z7390 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3455⟩,⟨⟨Z379,Z5650,Z379,Z379⟩,⟨Z1471,Z6826,Z1471,Z1471⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R (R Z7559 u44 44) u88 88) u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3741⟩,⟨⟨(R u79 Z647 79),(R (R Z6011 u44 44) u108 108),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1837,(R Z6985 u104 104),Z1837,Z1837⟩,⟨(R u127 Z2841 127),(R Z7830 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4775 u102 102)⟩,⟨⟨Z917,Z6264,Z917,Z917⟩,⟨Z2036,(R Z7204 u88 88),Z2036,Z2036⟩,Z3200,(R (R Z5059 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5112 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,Z6319,Z943,Z943⟩,⟨Z2041,(R Z7211 u88 88),Z2041,Z2041⟩,Z3221⟩,⟨⟨Z186,Z5484,Z186,Z186⟩,⟨(R u22 Z1092 22),(R (R (R Z6636 u44 44) u104 104) u108 108),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2318,(R Z7407 u88 88),Z2318,Z2318⟩,Z3465⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5757 u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1495 u95 95),(R Z6841 u104 104),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2518 49),(R Z7564 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3760⟩,⟨⟨(R u79 Z660 79),Z6032,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6994 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2872,(R (R Z7848 u44 44) u108 108),Z2872,Z2872⟩,Z4783⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5220,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R Z6391 u88 88),Z980,Z980⟩,⟨Z2095,Z7246,Z2095,Z2095⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z5525 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z6691,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2352,Z7451,Z2352,Z2352⟩,Z3561⟩,⟨⟨(R u65 Z447 65),Z5783,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1644 96),Z6898,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2619,(R (R Z7679 u44 44) u108 108),Z2619,Z2619⟩,Z3813⟩,⟨⟨Z718,Z6100,Z718,Z718⟩,⟨(R (R Z1919 u97 97) u102 102),Z7038,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u49 Z2920 49),(R (R Z4824 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R Z5281 u102 102),Z88,Z88⟩,⟨Z1004,Z6512,Z1004,Z1004⟩,⟨Z2145,(R (R Z7284 u44 44) u108 108),Z2145,Z2145⟩,Z3326⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z5558 u26 26) u90 90) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R Z6750 u88 88),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨Z2381,(R Z7510 u88 88),Z2381,Z2381⟩,Z3642⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5810 u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1736 u50 50),(R (R Z6927 u44 44) u108 108),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 Z2685 114),(R (R Z7736 u44 44) u108 108),(R u114 Z2685 114),(R u114 Z2685 114)⟩,Z3868⟩,⟨⟨(R u79 Z750 79),Z6148,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1937,(R Z7094 u88 88),Z1937,Z1937⟩,(R u63 Z3037 63),Z4894⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5427 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),Z6579,(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,⟨(R Z2186 u108 108),Z7343,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3408⟩,⟨⟨Z349,(R (R Z5577 u26 26) u90 90),Z349,Z349⟩,⟨Z1394,Z6791,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3696⟩,⟨⟨Z579,(R Z5898 u88 88),Z579,Z579⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6955 u88 88),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u22 Z2768 22),(R (R (R Z7777 u44 44) u104 104) u108 108),(R u22 Z2768 22),(R u22 Z2768 22)⟩,(R Z4619 u102 102)⟩,⟨⟨(R u79 Z793 79),Z6204,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2019,Z7189,Z2019,Z2019⟩,(R u63 Z3125 63),(R (R (R Z4966 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5154,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,Z6343,Z960,Z960⟩,⟨Z2045,Z7216,Z2045,Z2045⟩,(R Z3225 u128 128)⟩,⟨⟨(R Z191 u76 76),Z5506,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u22 Z1096 22),Z6663,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2330,Z7421,Z2330,Z2330⟩,Z3493⟩,⟨⟨(R u1 Z408 1),Z5762,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,Z6853,Z1500,Z1500⟩,⟨(R u114 (R u113 Z2570 113) 114),(R (R Z7638 u44 44) u108 108),(R u114 (R u113 Z2570 113) 114),(R u114 (R u113 Z2570 113) 114)⟩,Z3764⟩,⟨⟨Z692,Z6052,Z692,Z692⟩,⟨(R (R Z1869 u104 104) u108 108),Z7007,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2881,Z4810⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5226 u26 26) u90 90) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z984,Z6408,Z984,Z984⟩,⟨Z2110,(R (R Z7252 u44 44) u108 108),Z2110,Z2110⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z5543 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1188,Z6703,Z1188,Z1188⟩,⟨Z2359,(R Z7471 u104 104),Z2359,Z2359⟩,Z3589⟩,⟨⟨Z455,Z5787,Z455,Z455⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R Z6903 u88 88),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨Z2656,Z7687,Z2656,Z2656⟩,Z3830⟩,⟨⟨(R u15 Z732 15),Z6108,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1925,(R (R Z7048 u44 44) u108 108),Z1925,Z1925⟩,Z2965,Z4836⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5300,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1011,Z6527,Z1011,Z1011⟩,⟨Z2155,Z7292,Z2155,Z2155⟩,Z3341⟩,⟨⟨Z300,(R (R Z5562 u26 26) u90 90),Z300,Z300⟩,⟨Z1341,(R Z6757 u104 104),Z1341,Z1341⟩,⟨Z2390,(R Z7522 u88 88),Z2390,Z2390⟩,Z3661⟩,⟨⟨Z512,(R Z5814 u102 102),Z512,Z512⟩,⟨Z1771,Z6935,Z1771,Z1771⟩,⟨(R u114 Z2689 114),Z7745,(R u114 Z2689 114),(R u114 Z2689 114)⟩,Z3880⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6159,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1941,(R (R Z7132 u44 44) u108 108),Z1941,Z1941⟩,Z3071,(R Z4904 u76 76)⟩⟩,⟨⟨⟨Z159,Z5431,Z159,Z159⟩,⟨(R u22 Z1079 22),Z6587,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2211 u44 44),Z7360,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3432⟩,⟨⟨Z365,(R (R Z5584 u26 26) u90 90),Z365,Z365⟩,⟨Z1414,(R (R Z6799 u88 88) u104 104),Z1414,Z1414⟩,⟨Z2454,(R (R Z7548 u88 88) u104 104),Z2454,Z2454⟩,Z3706⟩,⟨⟨(R Z591 u44 44),Z5963,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1822,Z6959,Z1822,Z1822⟩,⟨(R u114 Z2790 114),Z7795,(R u114 Z2790 114),(R u114 Z2790 114)⟩,(R (R Z4742 u76 76) u102 102)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6216 u44 44) u108 108),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),Z7193,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3153 127),(R (R (R Z4975 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5162 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z967 u81 81) u115 115),(R Z6371 u88 88),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨Z2049,Z7235,Z2049,Z2049⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5512 u26 26) u90 90) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1155,(R (R Z6675 u44 44) u108 108),Z1155,Z1155⟩,⟨Z2343,Z7431,Z2343,Z2343⟩,Z3505⟩,⟨⟨(R u1 Z424 1),Z5767,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u22 Z1520 22),(R Z6867 u104 104),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u114 (R u113 Z2574 113) 114),(R (R Z7655 u44 44) u108 108),(R u114 (R u113 Z2574 113) 114),(R u114 (R u113 Z2574 113) 114)⟩,Z3774⟩,⟨⟨Z705,Z6079,Z705,Z705⟩,⟨Z1874,(R (R (R Z7017 u44 44) u104 104) u108 108),Z1874,Z1874⟩,Z2885,(R (R Z4816 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5231 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z988,(R (R Z6432 u44 44) u108 108),Z988,Z988⟩,⟨(R Z2131 u97 97),(R (R Z7260 u44 44) u108 108),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u22 Z261 22),(R (R Z5549 u26 26) u90 90),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1198 22),Z6719,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2363,(R (R Z7481 u44 44) u108 108),Z2363,Z2363⟩,Z3613⟩,⟨⟨Z472,(R Z5794 u102 102),Z472,Z472⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6909,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2666,(R (R (R Z7713 u44 44) u104 104) u108 108),Z2666,Z2666⟩,Z3848⟩,⟨⟨(R u15 Z739 15),Z6120,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1929,Z7080,Z1929,Z1929⟩,(R (R Z2990 u26 26) u50 50),Z4865⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5418 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1019 u88 88),(R (R Z6552 u44 44) u108 108),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2169,(R Z7309 u88 88),Z2169,Z2169⟩,Z3359⟩,⟨⟨(R u79 Z328 79),(R (R Z5567 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1369,Z6762,Z1369,Z1369⟩,⟨Z2397,(R Z7527 u88 88),Z2397,Z2397⟩,Z3680⟩,⟨⟨(R u15 Z525 15),Z5834,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1788,Z6943,Z1788,Z1788⟩,⟨(R u49 Z2706 49),(R Z7752 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,(R (R (R Z4067 u26 26) u76 76) u90 90)⟩,⟨⟨(R u15 Z762 15),Z6172,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1950,(R (R Z7166 u44 44) u108 108),Z1950,Z1950⟩,(R Z3096 u44 44),(R (R Z4928 u76 76) u102 102)⟩⟩,⟨⟨⟨Z164,Z5442,Z164,Z164⟩,⟨(R u22 Z1083 22),Z6608,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2230,(R Z7381 u104 104),Z2230,Z2230⟩,Z3451⟩,⟨⟨Z374,Z5613,Z374,Z374⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6804 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2478,(R Z7556 u88 88),Z2478,Z2478⟩,Z3721⟩,⟨⟨(R u15 Z622 15),Z6000,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1830,Z6980,Z1830,Z1830⟩,⟨(R u63 Z2815 63),(R (R Z7810 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4769⟩,⟨⟨(R (R Z888 u26 26) u50 50),Z6232,(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨Z2033,Z7200,Z2033,Z2033⟩,Z3194,(R Z5013 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5212,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z973,(R (R (R Z6383 u44 44) u88 88) u108 108),Z973,Z973⟩,⟨Z2053,Z7239,Z2053,Z2053⟩,(R u63 Z3242 63)⟩,⟨⟨Z218,(R (R Z5516 u26 26) u90 90),Z218,Z218⟩,⟨Z1174,(R (R Z6683 u44 44) u108 108),Z1174,Z1174⟩,⟨Z2348,(R Z7437 u104 104),Z2348,Z2348⟩,Z3545⟩,⟨⟨(R u65 Z437 65),Z5776,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6887 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u114 Z2593 114),(R Z7670 u104 104),(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3793⟩,⟨⟨Z714,Z6088,Z714,Z714⟩,⟨Z1894,(R (R Z7028 u44 44) u108 108),Z1894,Z1894⟩,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R Z4820 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5268 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,(R (R Z6475 u44 44) u108 108),Z995,Z995⟩,⟨Z2136,(R (R (R Z7273 u44 44) u104 104) u108 108),Z2136,Z2136⟩,Z3317⟩,⟨⟨Z275,(R (R (R Z5554 u26 26) u90 90) u102 102),Z275,Z275⟩,⟨(R Z1257 u26 26),Z6729,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2368,(R Z7498 u88 88),Z2368,Z2368⟩,Z3635⟩,⟨⟨(R Z485 u26 26),(R Z5799 u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1725,Z6915,Z1725,Z1725⟩,⟨(R Z2670 u50 50),(R (R Z7726 u44 44) u108 108),(R Z2670 u50 50),(R Z2670 u50 50)⟩,Z3861⟩,⟨⟨(R u79 Z744 79),Z6136,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1933,(R (R (R Z7090 u44 44) u88 88) u108 108),Z1933,Z1933⟩,(R u114 Z3005 114),(R Z4873 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5423 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1025 22),Z6563,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2181,(R Z7318 u88 88),Z2181,Z2181⟩,Z3394⟩,⟨⟨(R u79 Z340 79),(R (R Z5571 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1388 u95 95),Z6777,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7532 u88 88) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3689⟩,⟨⟨(R u79 Z556 79),Z5867,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6949 u88 88),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2753,(R (R Z7760 u44 44) u108 108),Z2753,Z2753⟩,(R (R Z4411 u26 26) u90 90)⟩,⟨⟨(R u79 Z786 79),Z6184,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2001,(R Z7181 u104 104),Z2001,Z2001⟩,(R Z3119 u128 128),(R Z4953 u76 76)⟩⟩,⟨⟨⟨Z177,(R Z5473 u102 102),Z177,Z177⟩,⟨(R u22 Z1088 22),Z6623,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z2240 u108 108),(R Z7399 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3456⟩,⟨⟨Z380,(R Z5753 u102 102),Z380,Z380⟩,⟨Z1478,Z6827,Z1478,Z1478⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R (R Z7560 u44 44) u88 88) u108 108),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3746⟩,⟨⟨(R u79 Z648 79),(R (R Z6012 u44 44) u108 108),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1840 u44 44),(R (R Z6987 u44 44) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u127 Z2852 127),(R Z7831 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4776⟩,⟨⟨Z925,(R (R Z6276 u44 44) u108 108),Z925,Z925⟩,⟨Z2037,(R Z7205 u88 88),Z2037,Z2037⟩,Z3201,(R (R Z5088 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5113 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z948,Z6328,Z948,Z948⟩,⟨Z2042,(R Z7212 u88 88),Z2042,Z2042⟩,Z3222⟩,⟨⟨(R Z188 u76 76),Z5486,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1093 22),(R (R Z6655 u44 44) u108 108),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2326,(R Z7408 u88 88),Z2326,Z2326⟩,Z3467⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5758 u102 102),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1496 u95 95),(R (R Z6843 u44 44) u108 108),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R u49 Z2524 49) u50 50),(R Z7565 u88 88),(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,Z3761⟩,⟨⟨Z671,Z6035,Z671,Z671⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6996 u44 44) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2875,(R (R Z4799 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5222 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z981,(R Z6395 u88 88),Z981,Z981⟩,⟨Z2104,Z7247,Z2104,Z2104⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z5529 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1183 22),Z6695,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2355,Z7452,Z2355,Z2355⟩,Z3572⟩,⟨⟨(R u65 Z449 65),Z5784,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z6899,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2647,(R (R Z7680 u44 44) u108 108),Z2647,Z2647⟩,Z3823⟩,⟨⟨(R u15 Z728 15),Z6103,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R Z7039 u88 88),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,(R u49 Z2921 49),(R (R Z4825 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5282 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1005,(R (R Z6515 u44 44) u108 108),Z1005,Z1005⟩,⟨Z2146,(R (R Z7285 u44 44) u108 108),Z2146,Z2146⟩,Z3327⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5559 u26 26) u90 90),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),Z6752,(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,⟨Z2384,(R (R (R Z7517 u44 44) u88 88) u108 108),Z2384,Z2384⟩,Z3644⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5811 u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1737 u50 50),Z6930,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u114 Z2686 114),Z7738,(R u114 Z2686 114),(R u114 Z2686 114)⟩,Z3874⟩,⟨⟨(R u79 Z751 79),(R (R Z6151 u44 44) u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1938,(R (R Z7113 u44 44) u108 108),Z1938,Z1938⟩,(R u127 Z3050 127),Z4898⟩⟩,⟨⟨⟨Z141,(R (R Z5428 u26 26) u90 90),Z141,Z141⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),Z6580,(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,⟨(R Z2188 u108 108),(R Z7346 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3417⟩,⟨⟨Z353,(R (R Z5579 u26 26) u90 90),Z353,Z353⟩,⟨Z1402,(R Z6794 u88 88),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7542 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3697⟩,⟨⟨(R Z588 u44 44),(R (R Z5934 u44 44) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1818,(R Z6956 u88 88),Z1818,Z1818⟩,⟨(R u22 Z2769 22),(R Z7780 u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z4637⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z6211,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2022,Z7190,Z2022,Z2022⟩,(R u63 Z3126 63),(R (R (R Z4969 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5158 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u81 81),(R Z6352 u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2046,(R (R Z7222 u44 44) u108 108),Z2046,Z2046⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z192 u76 76),Z5507,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1129,Z6667,Z1129,Z1129⟩,⟨Z2338,Z7424,Z2338,Z2338⟩,Z3495⟩,⟨⟨(R u1 Z414 1),Z5764,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u22 Z1508 22),Z6854,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u114 (R u113 Z2571 113) 114),Z7641,(R u114 (R u113 Z2571 113) 114),(R u114 (R u113 Z2571 113) 114)⟩,Z3765⟩,⟨⟨Z693,Z6059,Z693,Z693⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7009 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2882,Z4811⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5227 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,Z6416,Z985,Z985⟩,⟨Z2113,Z7254,Z2113,Z2113⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨Z247,(R (R Z5544 u26 26) u90 90),Z247,Z247⟩,⟨Z1192,Z6712,Z1192,Z1192⟩,⟨Z2360,(R Z7472 u104 104),Z2360,Z2360⟩,Z3593⟩,⟨⟨Z459,(R Z5791 u102 102),Z459,Z459⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z6905,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2657,Z7689,Z2657,Z2657⟩,Z3831⟩,⟨⟨(R u15 Z734 15),(R Z6115 u88 88),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1926,Z7051,Z1926,Z1926⟩,Z2966,(R Z4859 u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5307,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1016,Z6539,Z1016,Z1016⟩,⟨Z2156,Z7296,Z2156,Z2156⟩,Z3351⟩,⟨⟨(R u15 Z308 15),(R (R Z5563 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1355,(R (R Z6759 u44 44) u108 108),Z1355,Z1355⟩,⟨Z2393,(R Z7523 u88 88),Z2393,Z2393⟩,Z3663⟩,⟨⟨(R u15 Z517 15),(R Z5815 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1784,Z6936,Z1784,Z1784⟩,⟨Z2690,Z7746,Z2690,Z2690⟩,Z3881⟩,⟨⟨Z758,Z6163,Z758,Z758⟩,⟨Z1942,(R (R Z7158 u44 44) u108 108),Z1942,Z1942⟩,Z3082,(R (R Z4912 u76 76) u102 102)⟩⟩,⟨⟨⟨Z160,Z5433,Z160,Z160⟩,⟨(R u22 Z1080 22),Z6591,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z2212 u44 44),Z7368,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3433⟩,⟨⟨Z366,(R (R Z5585 u26 26) u90 90),Z366,Z366⟩,⟨(R u96 Z1425 96),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2475 u44 44),(R (R Z7549 u88 88) u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3710⟩,⟨⟨(R u15 Z619 15),Z5972,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1824,Z6972,Z1824,Z1824⟩,⟨(R (R (R Z2803 u86 86) u102 102) u117 117),(R Z7800 u104 104),(R (R (R Z2803 u86 86) u102 102) u117 117),(R (R (R Z2803 u86 86) u102 102) u117 117)⟩,(R Z4748 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6223,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2028 u104 104),(R Z7195 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3166 127),(R (R (R Z4976 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5168,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z969 u81 81) u115 115),(R Z6372 u88 88),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨Z2050,Z7236,Z2050,Z2050⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z201 1),(R (R Z5513 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,(R (R Z6676 u44 44) u108 108),Z1167,Z1167⟩,⟨Z2344,Z7432,Z2344,Z2344⟩,Z3510⟩,⟨⟨(R u1 Z426 1),Z5770,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1529 96),(R (R Z6875 u44 44) u108 108),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u114 (R u113 Z2575 113) 114),Z7658,(R u114 (R u113 Z2575 113) 114),(R u114 (R u113 Z2575 113) 114)⟩,Z3787⟩,⟨⟨Z707,Z6080,Z707,Z707⟩,⟨Z1885,(R Z7019 u104 104),Z1885,Z1885⟩,Z2886,(R (R (R Z4817 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5232 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,Z6443,Z989,Z989⟩,⟨(R (R Z2133 u97 97) u121 121),Z7262,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,(R u63 Z3269 63)⟩,⟨⟨Z262,(R (R Z5550 u26 26) u90 90),Z262,Z262⟩,⟨Z1201,Z6720,Z1201,Z1201⟩,⟨Z2364,(R (R Z7482 u44 44) u108 108),Z2364,Z2364⟩,Z3620⟩,⟨⟨(R Z482 u26 26),(R Z5795 u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6910 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2667,(R Z7716 u104 104),Z2667,Z2667⟩,Z3854⟩,⟨⟨(R u15 Z741 15),Z6123,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1930,(R Z7085 u88 88),Z1930,Z1930⟩,(R (R Z2991 u26 26) u50 50),Z4866⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5419 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1021 u88 88),Z6555,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2172,(R Z7310 u88 88),Z2172,Z2172⟩,Z3365⟩,⟨⟨(R u79 Z331 79),(R (R Z5568 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1375,(R Z6765 u88 88),Z1375,Z1375⟩,⟨(R Z2398 u102 102),(R Z7528 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3683⟩,⟨⟨(R u79 Z550 79),Z5835,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1789,Z6944,Z1789,Z1789⟩,⟨(R u49 Z2707 49),(R Z7753 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,(R (R Z4313 u26 26) u90 90)⟩,⟨⟨(R u15 Z763 15),Z6176,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,(R Z7174 u88 88),Z1977,Z1977⟩,Z3101,(R Z4933 u76 76)⟩⟩,⟨⟨⟨Z165,Z5469,Z165,Z165⟩,⟨(R u22 Z1085 22),(R (R Z6611 u44 44) u108 108),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2236 u108 108),(R (R Z7388 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3452⟩,⟨⟨Z375,Z5615,Z375,Z375⟩,⟨Z1466,(R Z6805 u88 88),Z1466,Z1466⟩,⟨(R Z2479 u44 44),(R (R (R Z7557 u44 44) u88 88) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3733⟩,⟨⟨(R u79 Z645 79),Z6007,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1831,Z6981,Z1831,Z1831⟩,⟨(R u63 Z2826 63),(R (R (R Z7824 u44 44) u104 104) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R (R Z4770 u26 26) u90 90)⟩,⟨⟨(R u114 Z906 114),Z6236,(R u114 Z906 114),(R u114 Z906 114)⟩,⟨Z2034,Z7201,Z2034,Z2034⟩,Z3195,(R (R Z5021 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5213 u102 102),Z35,Z35⟩,⟨Z974,(R (R (R Z6384 u44 44) u88 88) u108 108),Z974,Z974⟩,⟨Z2055,Z7240,Z2055,Z2055⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z221 65),(R (R Z5517 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z6684 u44 44) u108 108),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2349,Z7441,Z2349,Z2349⟩,Z3546⟩,⟨⟨(R u65 Z440 65),Z5777,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6889,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7671 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3794⟩,⟨⟨Z715,Z6091,Z715,Z715⟩,⟨Z1896,(R (R Z7029 u44 44) u108 108),Z1896,Z1896⟩,(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R Z4821 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5269,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z996,(R (R Z6476 u44 44) u108 108),Z996,Z996⟩,⟨Z2141,(R Z7275 u104 104),Z2141,Z2141⟩,Z3318⟩,⟨⟨Z284,(R (R (R Z5555 u26 26) u90 90) u102 102),Z284,Z284⟩,⟨(R Z1259 u26 26),(R (R Z6743 u44 44) u108 108),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2369,(R Z7502 u88 88),Z2369,Z2369⟩,Z3637⟩,⟨⟨Z492,(R Z5802 u102 102),Z492,Z492⟩,⟨(R Z1733 u50 50),Z6916,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R Z2671 u50 50),Z7730,(R Z2671 u50 50),(R Z2671 u50 50)⟩,Z3863⟩,⟨⟨(R u79 Z746 79),Z6139,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1934,(R Z7091 u88 88),Z1934,Z1934⟩,(R (R Z3014 u90 90) u121 121),(R Z4874 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5424 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1063,Z6564,Z1063,Z1063⟩,⟨Z2182,(R Z7319 u88 88),Z2182,Z2182⟩,Z3395⟩,⟨⟨(R u79 Z341 79),(R (R Z5573 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1390 u95 95),Z6781,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3690⟩,⟨⟨(R u79 Z557 79),Z5869,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1813 u97 97),(R Z6951 u88 88),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u22 Z2757 22),(R (R Z7761 u44 44) u108 108),(R u22 Z2757 22),(R u22 Z2757 22)⟩,(R (R Z4413 u26 26) u90 90)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z6199,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2002,(R (R Z7183 u44 44) u108 108),Z2002,Z2002⟩,(R (R Z3120 u108 108) u128 128),(R Z4956 u76 76)⟩⟩,⟨⟨⟨Z179,(R Z5477 u102 102),Z179,Z179⟩,⟨(R u22 Z1089 22),Z6624,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2241,(R Z7401 u88 88),Z2241,Z2241⟩,Z3458⟩,⟨⟨Z390,(R Z5754 u102 102),Z390,Z390⟩,⟨Z1479,Z6829,Z1479,Z1479⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z7561 u88 88),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3756⟩,⟨⟨(R u79 Z656 79),Z6015,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1848,Z6989,Z1848,Z1848⟩,⟨(R (R Z2855 u115 115) u117 117),(R (R Z7844 u44 44) u108 108),(R (R Z2855 u115 115) u117 117),(R (R Z2855 u115 115) u117 117)⟩,Z4780⟩,⟨⟨Z926,Z6280,Z926,Z926⟩,⟨Z2038,(R Z7207 u88 88),Z2038,Z2038⟩,Z3203,Z5098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5148 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z949,(R (R Z6332 u44 44) u108 108),Z949,Z949⟩,⟨Z2043,(R Z7213 u88 88),Z2043,Z2043⟩,Z3223⟩,⟨⟨(R Z189 u76 76),Z5502,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u22 Z1094 22),(R (R Z6656 u44 44) u108 108),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2328,(R Z7409 u88 88),Z2328,Z2328⟩,Z3488⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5759 u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1497 u95 95),Z6845,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u114 (R u113 Z2568 113) 114),(R (R Z7573 u44 44) u108 108),(R u114 (R u113 Z2568 113) 114),(R u114 (R u113 Z2568 113) 114)⟩,Z3762⟩,⟨⟨Z676,Z6043,Z676,Z676⟩,⟨(R Z1867 u104 104),Z6998,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2878,Z4803⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5223 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,(R Z6396 u88 88),Z982,Z982⟩,⟨Z2107,Z7248,Z2107,Z2107⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z5530 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1185 22),Z6696,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2356,(R Z7454 u104 104),Z2356,Z2356⟩,Z3575⟩,⟨⟨(R u65 Z450 65),Z5785,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z6901,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨Z2653,(R (R Z7681 u44 44) u108 108),Z2653,Z2653⟩,Z3828⟩,⟨⟨(R u15 Z730 15),Z6104,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),Z7041,(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,(R u49 Z2930 49),Z4828⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5288,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1006,(R (R Z6516 u44 44) u108 108),Z1006,Z1006⟩,⟨Z2153,(R (R Z7286 u44 44) u108 108),Z2153,Z2153⟩,Z3328⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5560 u26 26) u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),Z6754,(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,⟨Z2386,(R Z7519 u88 88),Z2386,Z2386⟩,Z3649⟩,⟨⟨(R Z510 u90 90),(R Z5812 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1765,(R Z6932 u88 88),Z1765,Z1765⟩,⟨(R u114 Z2687 114),(R Z7741 u104 104),(R u114 Z2687 114),(R u114 Z2687 114)⟩,Z3875⟩,⟨⟨(R u79 Z753 79),(R (R Z6152 u44 44) u108 108),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1939,(R (R Z7123 u44 44) u108 108),Z1939,Z1939⟩,(R u127 Z3051 127),Z4899⟩⟩,⟨⟨⟨Z147,(R (R Z5429 u26 26) u90 90),Z147,Z147⟩,⟨(R u22 Z1077 22),(R (R Z6583 u44 44) u108 108),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2189,Z7351,Z2189,Z2189⟩,Z3418⟩,⟨⟨Z359,(R (R Z5581 u26 26) u90 90),Z359,Z359⟩,⟨Z1403,(R Z6795 u88 88),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7544 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3699⟩,⟨⟨(R Z589 u44 44),Z5955,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1819,(R Z6957 u88 88),Z1819,Z1819⟩,⟨(R u22 Z2773 22),(R Z7781 u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,(R Z4734 u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6212,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2024 u104 104),Z7191,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3127 63),(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5160 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z965 u81 81) u115 115),(R Z6364 u88 88),(R (R Z965 u81 81) u115 115),(R (R Z965 u81 81) u115 115)⟩,⟨Z2047,Z7225,Z2047,Z2047⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z193 u76 76),Z5508,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1130,Z6668,Z1130,Z1130⟩,⟨Z2339,Z7425,Z2339,Z2339⟩,Z3496⟩,⟨⟨(R u1 Z415 1),Z5765,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u22 Z1509 22),(R (R (R Z6864 u44 44) u104 104) u108 108),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u114 (R u113 Z2572 113) 114),(R (R Z7647 u44 44) u108 108),(R u114 (R u113 Z2572 113) 114),(R u114 (R u113 Z2572 113) 114)⟩,Z3769⟩,⟨⟨Z695,Z6064,Z695,Z695⟩,⟨Z1871,(R (R Z7011 u44 44) u108 108),Z1871,Z1871⟩,Z2883,(R (R Z4813 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5228 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,Z6420,Z986,Z986⟩,⟨Z2116,Z7255,Z2116,Z2116⟩,(R u63 Z3265 63)⟩,⟨⟨(R u22 Z250 22),(R (R Z5547 u26 26) u90 90),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u22 Z1194 22),Z6714,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2361,(R (R Z7479 u44 44) u108 108),Z2361,Z2361⟩,Z3595⟩,⟨⟨Z460,(R Z5792 u102 102),Z460,Z460⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6906,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,Z7695,Z2664,Z2664⟩,Z3842⟩,⟨⟨(R u15 Z736 15),(R Z6116 u88 88),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1927,(R (R Z7063 u44 44) u108 108),Z1927,Z1927⟩,Z2977,Z4860⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5310,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1017 u88 88),Z6540,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2159 u44 44),Z7305,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3352⟩,⟨⟨(R u15 Z309 15),(R (R Z5564 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,Z6760,Z1364,Z1364⟩,⟨(R Z2395 u102 102),(R (R Z7524 u88 88) u104 104),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3672⟩,⟨⟨(R u15 Z518 15),Z5832,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1786,(R Z6939 u104 104),Z1786,Z1786⟩,⟨Z2692,(R (R (R Z7749 u44 44) u104 104) u108 108),Z2692,Z2692⟩,Z3885⟩,⟨⟨(R u15 Z759 15),Z6164,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,(R (R Z7163 u44 44) u108 108),Z1943,Z1943⟩,Z3086,(R (R (R Z4923 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z161,(R Z5434 u102 102),Z161,Z161⟩,⟨(R u22 Z1081 22),Z6595,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2214 u44 44),(R (R (R Z7378 u44 44) u104 104) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3434⟩,⟨⟨Z369,(R (R Z5586 u26 26) u90 90),Z369,Z369⟩,⟨(R u96 Z1427 96),(R Z6802 u88 88),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2476 u44 44),(R (R Z7550 u88 88) u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3716⟩,⟨⟨(R u15 Z620 15),Z5992,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1825,(R (R Z6977 u44 44) u108 108),Z1825,Z1825⟩,⟨Z2806,(R Z7801 u104 104),Z2806,Z2806⟩,Z4751⟩,⟨⟨Z864,Z6227,Z864,Z864⟩,⟨Z2031,(R (R Z7197 u44 44) u108 108),Z2031,Z2031⟩,Z3177,(R (R (R Z4977 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5173,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z6379 u88 88),Z970,Z970⟩,⟨Z2051,Z7237,Z2051,Z2051⟩,(R u63 Z3239 63)⟩,⟨⟨(R u1 Z206 1),(R (R Z5514 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1168,(R (R Z6679 u44 44) u108 108),Z1168,Z1168⟩,⟨Z2345,Z7433,Z2345,Z2345⟩,Z3536⟩,⟨⟨Z429,Z5774,Z429,Z429⟩,⟨(R u96 Z1530 96),(R (R Z6876 u44 44) u108 108),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u114 (R u113 Z2576 113) 114),(R (R Z7662 u44 44) u108 108),(R u114 (R u113 Z2576 113) 114),(R u114 (R u113 Z2576 113) 114)⟩,Z3791⟩,⟨⟨Z710,(R (R Z6083 u44 44) u108 108),Z710,Z710⟩,⟨Z1892,(R Z7020 u104 104),Z1892,Z1892⟩,(R (R Z2906 u104 104) u128 128),(R (R Z4818 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5233 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,Z6444,Z990,Z990⟩,⟨(R (R Z2134 u97 97) u121 121),Z7263,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u22 Z263 22),(R (R (R Z5551 u26 26) u90 90) u102 102),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1207 u32 32),(R Z6724 u104 104),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2365,Z7484,Z2365,Z2365⟩,Z3632⟩,⟨⟨(R Z483 u26 26),(R Z5797 u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1712,(R (R Z6912 u44 44) u108 108),Z1712,Z1712⟩,⟨(R Z2668 u50 50),(R (R Z7724 u44 44) u108 108),(R Z2668 u50 50),(R Z2668 u50 50)⟩,Z3858⟩,⟨⟨(R u79 Z742 79),Z6132,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1931,(R Z7086 u88 88),Z1931,Z1931⟩,(R u114 Z3002 114),(R Z4868 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5421 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1022 u88 88),Z6556,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2179,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2179,Z2179⟩,Z3392⟩,⟨⟨(R u79 Z334 79),(R (R Z5569 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1376,(R (R Z6774 u44 44) u108 108),Z1376,Z1376⟩,⟨(R Z2400 u102 102),(R Z7529 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3684⟩,⟨⟨(R u79 Z551 79),Z5843,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1796,(R Z6947 u88 88),Z1796,Z1796⟩,⟨(R u49 Z2717 49),(R (R Z7754 u44 44) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,(R (R Z4315 u26 26) u90 90)⟩,⟨⟨(R u15 Z765 15),(R Z6179 u88 88),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1978,Z7176,Z1978,Z1978⟩,Z3106,(R Z4934 u76 76)⟩⟩,⟨⟨⟨Z173,Z5470,Z173,Z173⟩,⟨(R u22 Z1086 22),(R (R Z6612 u44 44) u108 108),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2237 u108 108),(R (R Z7389 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3454⟩,⟨⟨Z377,Z5648,Z377,Z377⟩,⟨Z1470,(R (R Z6824 u44 44) u108 108),Z1470,Z1470⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z7558 u44 44) u88 88) u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3737⟩,⟨⟨(R u79 Z646 79),Z6008,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1834,Z6982,Z1834,Z1834⟩,⟨(R u127 Z2840 127),(R (R (R Z7825 u44 44) u104 104) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4774⟩,⟨⟨(R (R (R Z911 u81 81) u86 86) u90 90),Z6260,(R (R (R Z911 u81 81) u86 86) u90 90),(R (R (R Z911 u81 81) u86 86) u90 90)⟩,⟨Z2035,(R Z7203 u88 88),Z2035,Z2035⟩,Z3196,(R (R Z5026 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5218,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R Z6387 u88 88),Z976,Z976⟩,⟨Z2083,(R Z7241 u104 104),Z2083,Z2083⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z225 65),(R (R Z5518 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z6687 u44 44) u108 108),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2350,Z7442,Z2350,Z2350⟩,Z3553⟩,⟨⟨(R u65 Z441 65),Z5779,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6891,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z7673 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3799⟩,⟨⟨Z716,Z6095,Z716,Z716⟩,⟨Z1897,(R (R Z7030 u44 44) u108 108),Z1897,Z1897⟩,(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R Z4822 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5274,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z998,Z6499,Z998,Z998⟩,⟨Z2143,(R Z7276 u104 104),Z2143,Z2143⟩,Z3320⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5556 u26 26) u90 90) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1260 u26 26),Z6748,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2375,(R (R (R Z7507 u44 44) u88 88) u108 108),Z2375,Z2375⟩,Z3639⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5807 u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1734,Z6920,Z1734,Z1734⟩,⟨(R Z2673 u50 50),Z7732,(R Z2673 u50 50),(R Z2673 u50 50)⟩,Z3864⟩,⟨⟨(R u79 Z747 79),Z6140,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1935,(R Z7092 u88 88),Z1935,Z1935⟩,(R u63 Z3024 63),Z4879⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5425 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6568,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2183 u108 108),(R (R Z7338 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3397⟩,⟨⟨(R u79 Z343 79),(R (R Z5574 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1392 u95 95),Z6782,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7536 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3691⟩,⟨⟨(R Z562 u76 76),Z5870,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z6952 u88 88) u104 104),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u22 Z2763 22),(R (R Z7762 u44 44) u108 108),(R u22 Z2763 22),(R u22 Z2763 22)⟩,(R (R Z4415 u26 26) u90 90)⟩,⟨⟨(R u79 Z788 79),Z6200,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,Z7185,Z2015,Z2015⟩,(R (R Z3122 u108 108) u128 128),(R Z4962 u76 76)⟩⟩,⟨⟨⟨Z180,(R Z5478 u102 102),Z180,Z180⟩,⟨(R u22 Z1090 22),Z6628,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2295,(R (R Z7404 u88 88) u104 104),Z2295,Z2295⟩,Z3460⟩,⟨⟨(R Z400 u88 88),(R Z5755 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1481,Z6837,Z1481,Z1481⟩,⟨(R u49 Z2514 49),(R Z7562 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3758⟩,⟨⟨(R u79 Z658 79),Z6016,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1854,Z6990,Z1854,Z1854⟩,⟨Z2859,(R (R Z7845 u44 44) u108 108),Z2859,Z2859⟩,Z4781⟩,⟨⟨Z935,Z6300,Z935,Z935⟩,⟨Z2039,(R (R Z7208 u88 88) u104 104),Z2039,Z2039⟩,Z3212,(R (R (R Z5106 u26 26) u90 90) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20949 ok20949)
