import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s26070 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277139) (lf 90117) (lf 90117)) (node (lf 6936696433977169445004) (lf 10469998620) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834057990151) (lf 7231952420594004721684) (lf 47834057990151) (lf 47834057990151)) (lf 15906717868)) (node (node (lf 1138699) (lf 548888) (lf 1138699) (lf 1138699)) (node (lf 57727112241161) (lf 1008901980485484590) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 1507384) (lf 1728595) (lf 1728595)) (lf 8121147479)) (node (node (lf 10035389081661512728588) (lf 9664200720) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 133053122240658) (lf 100063880151094) (lf 133053122240658) (lf 133053122240658)) (node (lf 121510733373595) (lf 8117450199120411656248) (lf 121510733373595) (lf 121510733373595)) (lf 1056891)) (node (node (lf 5838659591) (lf 7516717080) (lf 5838659591) (lf 5838659591)) (node (lf 33539064422427) (lf 954876378217087054) (lf 33539064422427) (lf 33539064422427)) (lf 16443613413) (lf 3490077))) (node (node (node (lf 1597587) (lf 3162467) (lf 1597587) (lf 1597587)) (node (lf 1269911) (lf 837761893963087912) (lf 1269911) (lf 1269911)) (node (lf 14027382921) (lf 9002956945263654748180) (lf 14027382921) (lf 14027382921)) (lf 62129856946281)) (node (node (lf 13624500363) (lf 426019) (lf 13624500363) (lf 13624500363)) (node (lf 129204361732267) (lf 136351119769646) (lf 129204361732267) (lf 129204361732267)) (node (lf 1744981) (lf 114362363281476) (lf 1744981) (lf 1744981)) (lf 9150697582724241866934)) (node (node (lf 1204243) (lf 756690501989793816) (lf 1204243) (lf 1204243)) (node (lf 11363716799950764785684) (lf 116560715481146) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 68725987057693) (lf 7453376421863937851452) (lf 68725987057693) (lf 68725987057693)) (lf 8658067569)) (node (node (lf 10330428900450345582600) (lf 136347495825432) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548349) (lf 103363220307976) (lf 1548349) (lf 1548349)) (lf 16040911047) (lf 3359023))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 15100813469) (lf 8265096200508301541416) (lf 15100813469) (lf 15100813469)) (node (lf 120410416439435) (lf 108862791794726) (lf 120410416439435) (lf 120410416439435)) (lf 7718199347)) (node (node (lf 95117487743109) (lf 1597564) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218155) (lf 954865381221548084) (lf 15906218155) (lf 15906218155)) (node (lf 134704470319253) (lf 1704016) (lf 134704470319253) (lf 134704470319253)) (lf 141303956185273)) (node (node (lf 7748434236364146507923) (lf 1008898681950502936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828762948696850582) (lf 1015872) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 141302345474257) (lf 120959433146436) (lf 141302345474257) (lf 141302345474257)) (lf 3285391)) (node (node (lf 14698111123) (lf 783712105391308828) (lf 14698111123) (lf 14698111123)) (node (lf 33538661785629) (lf 103363488743436) (lf 33538661785629) (lf 33538661785629)) (lf 15638257833) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 94566322012204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858267791) (lf 101167015591986) (lf 114912858267791) (lf 114912858267791)) (lf 66528305913909)) (node (node (lf 9731956875) (lf 9150341744470226436112) (lf 9731956875) (lf 9731956875)) (node (lf 130853629149350) (lf 16643981364) (lf 130853629149350) (lf 130853629149350)) (node (lf 135804116164807) (lf 6936804531906789441586) (lf 135804116164807) (lf 135804116164807)) (lf 16846315707)) (node (node (lf 83418980840616371656237060) (lf 7516618776) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737953542169) (lf 123159530176596) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925351) (lf 9003002015344788996178) (lf 1925351) (lf 1925351)) (lf 3375377)) (node (node (lf 85837127663781805736230924) (lf 837755300114546716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 614467) (lf 97866467393556) (lf 614467) (lf 614467)) (lf 16040943787) (lf 3227975)))) (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 8117414155484147122316) (lf 963856089681149980) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503843527) (lf 9002839851673342902292) (lf 15503843527) (lf 15503843527)) (lf 7584211047)) (node (node (lf 2885804043) (lf 10469269532) (lf 2885804043) (lf 2885804043)) (node (lf 15637749927) (lf 8264961095818015064110) (lf 15637749927) (lf 15637749927)) (node (lf 102158438020455122562727954) (lf 134152767569976) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 7986798679)) (node (node (lf 114908697059469) (lf 113259361976336) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579221) (lf 136351656640566) (lf 31339638579221) (lf 31339638579221)) (node (lf 1126020867820241050) (lf 115461069619256) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1007727)) (node (node (lf 12282159239) (lf 14227767320) (lf 12282159239) (lf 12282159239)) (node (lf 11585104750433446215706) (lf 9150593983432754987092) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 2007269) (lf 3440927))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 1116985074618204200) (lf 1318945) (lf 1318945)) (node (lf 15638077577) (lf 93469628776486) (lf 15638077577) (lf 15638077577)) (lf 62129722695761)) (node (node (lf 24740152582155) (lf 8322048052) (lf 24740152582155) (lf 24740152582155)) (node (lf 102816082649227) (lf 954858786836348974) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158341) (lf 129755526299716) (lf 64327135158341) (lf 64327135158341)) (lf 66528306077753)) (node (node (lf 5570207763) (lf 837755296490422296) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 136351925076026) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709890977949) (lf 9002947960054632546364) (lf 123709890977949) (lf 123709890977949)) (lf 8658034785)) (node (node (lf 3959660571) (lf 756690503600504860) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 127552476479496) (lf 68723839311931) (lf 68723839311931)) (lf 15503777959) (lf 3162419))) (node (node (node (lf 1543577607) (lf 3539313) (lf 1543577607) (lf 1543577607)) (node (lf 352291) (lf 1116985074618597416) (lf 352291) (lf 352291)) (node (lf 981897982089117834) (lf 107763548586026) (lf 981897982089117834) (lf 981897982089117834)) (lf 16443662515)) (node (node (lf 774698310208405636) (lf 9663873040) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15906349229) (lf 524340) (lf 15906349229) (lf 15906349229)) (node (lf 134704470204565) (lf 1720402) (lf 134704470204565) (lf 134704470204565)) (lf 1121531563521933496)) (node (node (lf 46730922074131) (lf 95661001654296) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107986125593821334) (lf 123152819290176) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140752589652128) (lf 8707908145663846449220) (lf 140752589652128) (lf 140752589652128)) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 10469408796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399599773) (lf 120955675049996) (lf 103916399599773) (lf 103916399599773)) (lf 16712016041) (lf 3473729))) (node (node (node (lf 13745036271621) (lf 3506557) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005338443943) (lf 119858310889516) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071971074416623758) (lf 114361155321906) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 112434528969722038816768052)) (node (node (lf 11745222795) (lf 783705503489703952) (lf 11745222795) (lf 11745222795)) (node (lf 32439284441139) (lf 981901273039798324) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211594469526) (lf 8117504239017405317170) (lf 118211594469526) (lf 118211594469526)) (lf 1130536563082215610)) (node (node (lf 954848892909928580) (lf 12214255640) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953443865) (lf 123159664394326) (lf 35737953443865) (lf 35737953443865)) (lf 1990851) (lf 3490065)) (node (node (lf 103914386186381) (lf 954848888547180572) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663171) (lf 108861583835156) (lf 1663171) (lf 1663171)) (lf 9224444023324234301610) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 270351) (lf 9150368779262130241576) (lf 270351) (lf 270351)) (node (lf 15503777927) (lf 8560136008302017871892) (lf 15503777927) (lf 15503777927)) (lf 7449731119)) (node (node (lf 9597722763) (lf 11274838056) (lf 9597722763) (lf 9597722763)) (node (lf 15637749897) (lf 1116988373153087534) (lf 15637749897) (lf 15637749897)) (node (lf 133605361361107) (lf 114361826410556) (lf 133605361361107) (lf 133605361361107)) (lf 16712130791)) (node (node (lf 114909770817677) (lf 9664593936) (lf 114909770817677) (lf 114909770817677)) (node (lf 64324987412501) (lf 12482773050) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555817045) (lf 129754720993336) (lf 53332555817045) (lf 53332555817045)) (lf 2105591)) (node (node (lf 13745439023113) (lf 917528) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399583387) (lf 6789032397843495747592) (lf 103916399583387) (lf 103916399583387)) (lf 7047274567) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 6509830173) (lf 117659019165736) (lf 6509830173) (lf 6509830173)) (node (lf 127556637982856) (lf 108862791794726) (lf 127556637982856) (lf 127556637982856)) (lf 13577380161132323242064)) (node (node (lf 9887652990688889487364) (lf 13826023502) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1053944579064422538) (lf 837769590141796404) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132995510293) (lf 120959567364166) (lf 51132995510293) (lf 51132995510293)) (lf 13872528070710259417144)) (node (node (lf 10403094675) (lf 85769423388696) (lf 10403094675) (lf 10403094675)) (node (lf 11437233557518980268054) (lf 1008908579434659898) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1008927827197329564) (lf 134153036005436) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8657838145)) (node (node (lf 6107127819) (lf 774704901304713244) (lf 6107127819) (lf 6107127819)) (node (lf 68723570860077) (lf 8560136001704948105224) (lf 68723570860077) (lf 68723570860077)) (lf 66528037642341) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 11544100996) (lf 94562295382060) (lf 11544100996) (lf 11544100996)) (node (lf 1695823) (lf 1392682) (lf 1695823) (lf 1695823)) (lf 16846315699)) (node (node (lf 1171471) (lf 79173158895632) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 136347495432244) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 1900648) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8389615731)) (node (node (lf 29138736029701) (lf 1116988373152940056) (lf 29138736029701) (lf 29138736029701)) (node (lf 66524279136309) (lf 8322416704) (lf 66524279136309) (lf 66524279136309)) (node (lf 876647) (lf 8117504252211544850506) (lf 876647) (lf 876647)) (lf 3293449)) (node (node (lf 33537050976269) (lf 85770228891676) (lf 33537050976269) (lf 33537050976269)) (node (lf 12684984476) (lf 6936804511016068513804) (lf 12684984476) (lf 12684984476)) (lf 7315742795) (lf 3178821))) (node (node (node (lf 9740061028098481635332) (lf 3408255) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127005875364007) (lf 11543740460) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412305) (lf 127555295051826) (lf 53331750412305) (lf 53331750412305)) (lf 1117027414004498644)) (node (node (lf 13892968591) (lf 79169132593168) (lf 13892968591) (lf 13892968591)) (node (lf 92487031301390908245950482) (lf 117655261069364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398278219) (lf 7453331383668640809016) (lf 51133398278219) (lf 51133398278219)) (lf 68727329366077)) (node (node (lf 116558702747780) (lf 100063880069144) (lf 116558702747780) (lf 116558702747780)) (node (lf 94300641405253634983526424) (lf 14630748250) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 7852597349) (lf 3326229)) (node (node (lf 121506840682645) (lf 85770228989980) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459221259480481796) (lf 1212436) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 68727060930661) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 1288047087359016974) (lf 92367298658344) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 14027382981) (lf 8117450179329202356244) (lf 14027382981) (lf 14027382981)) (lf 16040911055)) (node (node (lf 11476787339) (lf 11677319203) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 117659421818926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361344659) (lf 127555966140476) (lf 133605361344659) (lf 133605361344659)) (lf 16577880247)) (node (node (lf 936828446616682632) (lf 954842293356625936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325524299797) (lf 102262098100282) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398294557) (lf 7674728343549600366652) (lf 51133398294557) (lf 51133398294557)) (lf 2023663)) (node (node (lf 10330320810210796666888) (lf 1008922871206674456) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126003273486450858) (lf 6936723444023752441864) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 16040927463) (lf 3162411))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (node (lf 4362346513) (lf 136350717116456) (lf 4362346513) (lf 4362346513)) (node (lf 58829979639883) (lf 129753513033766) (lf 58829979639883) (lf 58829979639883)) (lf 7852679251)) (node (node (lf 86321394720907) (lf 1597552) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403964941) (lf 100063074762804) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206611) (lf 1654858) (lf 134705007206611) (lf 134705007206611)) (lf 136905775456441)) (node (node (lf 14161207443) (lf 837761893560287256) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 14630469696) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 114362363281476) (lf 1843297) (lf 1843297)) (lf 3187075)) (node (node (lf 10537361547) (lf 783712100559470620) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311925) (lf 81373255860236) (lf 68723839311925) (lf 68723839311925)) (lf 13282196226605860044840) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3473785) (lf 11208351879) (lf 11208351879)) (node (lf 15302230148) (lf 102266124582956) (lf 15302230148) (lf 15302230148)) (node (lf 114912858300615) (lf 8117414162626811232298) (lf 114912858300615) (lf 114912858300615)) (lf 68727597867123)) (node (node (lf 5301739535) (lf 85771570872336) (lf 5301739535) (lf 5301739535)) (node (lf 1360147563759845390) (lf 14362001460) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 47834326425623) (lf 134155183489116) (lf 47834326425623) (lf 47834326425623)) (lf 8255332443)) (node (node (lf 83418980732527781374738436) (lf 4295393304) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772715033) (lf 13825343566) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 120960238452816) (lf 1892581) (lf 1892581)) (lf 3244301)) (node (node (lf 85835946946058649289785356) (lf 837755296893321244) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1441222253865304096) (lf 127552744914956) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 16846266603) (lf 3293509))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 92918464454789) (lf 92918464454789)) (node (lf 1035927981128999046) (lf 837765192095268910) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027448465) (lf 108863999754296) (lf 14027448465) (lf 14027448465)) (lf 134706416615636)) (node (node (lf 44531361898509) (lf 79172353818640) (lf 44531361898509) (lf 44531361898509)) (node (lf 133602945163411) (lf 12214337590) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 8707709980683172020280) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672658288700)) (node (node (lf 3691192343) (lf 102262903357464) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475176) (lf 16643981424) (lf 136351858475176) (lf 136351858475176)) (lf 7852564549) (lf 3244315)) (node (node (lf 103914386137229) (lf 119857237147676) (lf 103914386137229) (lf 103914386137229)) (node (lf 14295801989) (lf 134150351650836) (lf 14295801989) (lf 14295801989)) (lf 13429788191944845590572) (lf 3490127))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 155653) (lf 155653)) (node (lf 8117288054694580748428) (lf 8265096193911231774748) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106338197510) (lf 7748461254658811691028) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906668716)) (node (node (lf 1812045835) (lf 1597464) (lf 1812045835) (lf 1812045835)) (node (lf 57728185999369) (lf 95665833541678) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618231379) (lf 120958627840056) (lf 50033618231379) (lf 50033618231379)) (lf 8121147447)) (node (node (lf 10035389081661512728584) (lf 1008885487811166224) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 133053390676114) (lf 116560447045686) (lf 133053390676114) (lf 133053390676114)) (node (lf 120410684874907) (lf 9002893914660080746552) (lf 120410684874907) (lf 120410684874907)) (lf 1056887)) (node (node (lf 5838921751) (lf 136347495432216) (lf 5838921751) (lf 5838921751)) (node (lf 67624059232299) (lf 1117005965608026190) (lf 67624059232299) (lf 67624059232299)) (lf 15906676933) (lf 3522845))) (node (node (node (lf 873778601320824964) (lf 3195235) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1269903) (lf 102265856147496) (lf 1269903) (lf 1269903)) (node (lf 15638077637) (lf 129752305074196) (lf 15638077637) (lf 15638077637)) (lf 62129856946257)) (node (node (lf 7453250302387237781643) (lf 548916) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 11677958190) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995625029) (lf 1605700) (lf 51132995625029) (lf 51132995625029)) (lf 2039929)) (node (node (lf 1543675923) (lf 783712100156669976) (lf 1543675923) (lf 1543675923)) (node (lf 11363716799950966136852) (lf 119859250413626) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 68725718556701) (lf 8117477222917199183932) (lf 68725718556701) (lf 68725718556701)) (lf 8658067553)) (node (node (lf 1269787) (lf 8322416664) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 108860778528776) (lf 35738222026805) (lf 35738222026805)) (lf 16040911015) (lf 3440943))) (node (node (node (lf 1613957) (lf 3457393) (lf 1613957) (lf 1613957)) (node (lf 15100813457) (lf 9150539916047970631720) (lf 15100813457) (lf 15100813457)) (node (lf 129206509461643) (lf 97867943788586) (lf 129206509461643) (lf 129206509461643)) (lf 16577896691)) (node (node (lf 95118293082253) (lf 702640708586242064) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059277) (lf 1008908577555300404) (lf 103915460059277) (lf 103915460059277)) (node (lf 134705007206597) (lf 120960238452816) (lf 134705007206597) (lf 134705007206597)) (lf 1153058410315284712)) (node (node (lf 1220629) (lf 1116985074618007576) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277862) (lf 113258019799104) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123709890896033) (lf 129755526299716) (lf 123709890896033) (lf 123709890896033)) (lf 3293443)) (node (node (lf 12550627467) (lf 819740897712701468) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 107761535320076) (lf 68723570810925) (lf 68723570810925)) (lf 16712016101) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 113261241024556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717255) (lf 103366038880306) (lf 131405532717255) (lf 131405532717255)) (lf 68727329169461)) (node (node (lf 9731956871) (lf 6420241635954756255760) (lf 9731956871) (lf 9731956871)) (node (lf 130853629149326) (lf 1015860) (lf 130853629149326) (lf 130853629149326)) (node (lf 118211661586583) (lf 103366038880306) (lf 118211661586583) (lf 118211661586583)) (lf 16846250203)) (node (node (lf 117108525670547) (lf 136347495333912) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023605) (lf 14227996756) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990887) (lf 134155183489116) (lf 1990887) (lf 1990887)) (lf 3408145)) (node (node (lf 86322065875085) (lf 837755300919853084) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 101165002326036) (lf 680003) (lf 680003)) (lf 16846250187) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3391835) (lf 286739) (lf 286739)) (node (lf 8117414157133615890572) (lf 94569274638376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893165191) (lf 7231970434992514236436) (lf 13893165191) (lf 13893165191)) (lf 7584211023)) (node (node (lf 2885902347) (lf 10469531676) (lf 2885902347) (lf 2885902347)) (node (lf 128105521160359) (lf 819750798014988334) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953392339) (lf 107764756545596) (lf 120410953392339) (lf 120410953392339)) (lf 7986798647)) (node (node (lf 114908697059465) (lf 116557896908816) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864371) (lf 12214829110) (lf 64325255864371) (lf 64325255864371)) (node (lf 1126020867820175514) (lf 9002956965054864048184) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 974959)) (node (node (lf 14429642887) (lf 14362001432) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 1117009263874408532) (lf 103916399648939) (lf 103916399648939)) (lf 1876165) (lf 3490079))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 2214830105) (lf 92367298756648) (lf 2214830105) (lf 2214830105)) (node (lf 127557309087940) (lf 97867675353126) (lf 127557309087940) (lf 127557309087940)) (lf 111225898279995991999184976)) (node (node (lf 15944059559941) (lf 524323) (lf 15944059559941) (lf 15944059559941)) (node (lf 837765199746654346) (lf 8265105211006091182126) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 46734814781461) (lf 134153572876356) (lf 46734814781461) (lf 46734814781461)) (lf 13872528070710259515496)) (node (node (lf 5570256915) (lf 85766202163224) (lf 5570256915) (lf 5570256915)) (node (lf 65424767508519) (lf 12483264570) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733455517) (lf 120958896275516) (lf 121510733455517) (lf 121510733455517)) (lf 8658034753)) (node (node (lf 6107144219) (lf 92369446043676) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504365) (lf 129751499767816) (lf 33539064504365) (lf 33539064504365)) (lf 9076870068535266164902) (lf 3227955))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 1116985074887098408) (lf 417827) (lf 417827)) (node (lf 1053955576127045770) (lf 108863060230186) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577880275)) (node (node (lf 774704907479523466) (lf 1008885487810838544) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 15906218125) (lf 116553870213172) (lf 15906218125) (lf 15906218125)) (node (lf 1098999269653364932) (lf 127557442535506) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1153058410315186360)) (node (node (lf 29139004465171) (lf 95661806960664) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 1117015860944044096) (lf 1515577) (lf 1515577)) (node (lf 140752589553824) (lf 9003056050843736145988) (lf 140752589553824) (lf 140752589553824)) (lf 3178761)) (node (node (lf 1286173) (lf 954848888547082268) (lf 1286173) (lf 1286173)) (node (lf 12685099180) (lf 127552744914956) (lf 12685099180) (lf 12685099180)) (lf 1117020816129425576) (lf 3506497))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (node (lf 100616656707719) (lf 123156845821996) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071970524325265550) (lf 115460666966066) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 112434676543674628493180980)) (node (node (lf 13892706443) (lf 95667175669776) (lf 13892706443) (lf 13892706443)) (node (lf 63225610018867) (lf 1008922871206674484) (lf 63225610018867) (lf 63225610018867)) (node (lf 135254360342678) (lf 120958225186866) (lf 135254360342678) (lf 135254360342678)) (lf 68727732084845)) (node (node (lf 116558702747794) (lf 954863182198259736) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524816023593) (lf 14362214486) (lf 66524816023593) (lf 66524816023593)) (lf 1089999768121016514) (lf 3522833)) (node (node (lf 121506572230797) (lf 1008892084880932892) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 111060607123476) (lf 1728707) (lf 1728707)) (lf 1941613) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 221207) (lf 837761893560385576) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 9002857866071852417044) (lf 127008023109831) (lf 127008023109831)) (lf 110620845065368920025317422)) (node (node (lf 10403029131) (lf 927848736896958504) (lf 10403029131) (lf 10403029131)) (node (lf 1044936279962468488) (lf 95665833639982) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 120410819158163) (lf 115461338054716) (lf 120410819158163) (lf 120410819158163)) (lf 16712130775)) (node (node (lf 114909770817673) (lf 9664692240) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538930286613) (lf 927843783054721082) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057755) (lf 8707854095871248138296) (lf 68725987057755) (lf 68725987057755)) (lf 2105583)) (node (node (lf 31337759301641) (lf 16643981336) (lf 31337759301641) (lf 31337759301641)) (node (lf 102816351084699) (lf 81372987424776) (lf 102816351084699) (lf 102816351084699)) (lf 7047274535) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 2214797329) (lf 119858042454056) (lf 2214797329) (lf 2214797329)) (node (lf 127557309087880) (lf 1359910) (lf 127557309087880) (lf 127557309087880)) (lf 13577380161132323209296)) (node (node (lf 9887652997286160605194) (lf 14227767331) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1417261) (lf 100059853537332) (lf 1417261) (lf 1417261)) (node (lf 64327672045589) (lf 127556637229126) (lf 64327672045589) (lf 64327672045589)) (lf 13872528070710125199416)) (node (node (lf 12013707411) (lf 85770228695064) (lf 12013707411) (lf 12013707411)) (node (lf 11437512781245968695318) (lf 13825065024) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123160135155868) (lf 8707854098070271393852) (lf 123160135155868) (lf 123160135155868)) (lf 17249018081)) (node (node (lf 6107389979) (lf 774704902110019612) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 9002857859474782650376) (lf 68723570860061) (lf 68723570860061)) (lf 66528037642281) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 15302230184) (lf 11543150636) (lf 15302230184) (lf 15302230184)) (node (lf 44535523139655) (lf 120957688315946) (lf 44535523139655) (lf 44535523139655)) (lf 16309182643)) (node (node (lf 1140973579) (lf 6420169578360718196752) (lf 1140973579) (lf 1140973579)) (node (lf 61026049777679) (lf 8322023476) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002017000365523092) (lf 1933420) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389615723)) (node (node (lf 46732801155093) (lf 95665833492504) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558569) (lf 136347764326464) (lf 35737953558569) (lf 35737953558569)) (node (lf 942183) (lf 120959835799626) (lf 942183) (lf 942183)) (lf 3326217)) (node (node (lf 51129237020685) (lf 819740898383806492) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441187618913452064) (lf 8117396131735627300876) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 7315742763) (lf 3195205))) (node (node (node (lf 92918464454791) (lf 3441023) (lf 92918464454791) (lf 92918464454791)) (node (lf 819750800968704134) (lf 9150539918246993887276) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 62127843434513) (lf 129754318340146) (lf 62127843434513) (lf 62127843434513)) (lf 136355885498596)) (node (node (lf 7600842263877932630150) (lf 9664102416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 92487031319405306755432466) (lf 123152819290164) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 67626206978131) (lf 7748479288848530505784) (lf 67626206978131) (lf 67626206978131)) (lf 68727329235005)) (node (node (lf 1237015) (lf 102258876825624) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 15033303136) (lf 136901614297257) (lf 136901614297257)) (lf 7047258181) (lf 3424537)) (node (node (lf 103914654638221) (lf 113260167282716) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940565910645915652) (lf 120956211920916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68727060930605) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 1319067) (lf 819747495453573160) (lf 1319067) (lf 1319067)) (node (lf 15637995717) (lf 9002893894868871446548) (lf 15637995717) (lf 15637995717)) (lf 16040911023)) (node (node (lf 13624270987) (lf 11677491246) (lf 13624270987) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 119858445107246) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929188018558074372242) (lf 129754989428796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577781975)) (node (node (lf 936836693155233932) (lf 1008885489690476560) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11363464596172608782356) (lf 1116994970222854202) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 68725718605853) (lf 107764756545596) (lf 68725718605853) (lf 68725718605853)) (lf 140754267586798)) (node (node (lf 10330428900450345598996) (lf 1117009263874179096) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126003273486450842) (lf 93467615510536) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16577798375) (lf 3195179))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 6509830161) (lf 11275305000) (lf 6509830161) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 134151559610406) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7852679219)) (node (node (lf 95117487743115) (lf 16644595832) (lf 95117487743115) (lf 95117487743115)) (node (lf 59927477723149) (lf 1116992771199516724) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510330785941) (lf 120959835799626) (lf 121510330785941) (lf 121510330785941)) (lf 141303956283625)) (node (node (lf 12013756563) (lf 92363272028184) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 15033172032) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585337444088905760) (lf 115461874925636) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3195139)) (node (node (lf 12550643867) (lf 6715398554930970476572) (lf 12550643867) (lf 12550643867)) (node (lf 35738221912093) (lf 6789068428839538032652) (lf 35738221912093) (lf 35738221912093)) (lf 13282196226605860028456) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 7822257251347178405932) (lf 1368103) (lf 1368103)) (node (lf 131405666967755) (lf 8117450191423830261802) (lf 131405666967755) (lf 131405666967755)) (lf 66528306159669)) (node (node (lf 5301723147) (lf 7822122127965194256400) (lf 5301723147) (lf 5301723147)) (node (lf 131403384971431) (lf 14630469684) (lf 131403384971431) (lf 131403384971431)) (node (lf 1540295949585891398) (lf 129757942218856) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 8255332411)) (node (node (lf 83418980840616371656237074) (lf 426008) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524279136297) (lf 13825441870) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 129756331606096) (lf 1925349) (lf 1925349)) (lf 3260685)) (node (node (lf 85837127663781805736280084) (lf 102265050841116) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1441222253865271328) (lf 129751768203276) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 15906726091) (lf 3342661))) (node (node (node (lf 9731907717) (lf 878294295977984016) (lf 9731907717) (lf 9731907717)) (node (lf 1035927981531652230) (lf 95661807009838) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123709085573265) (lf 111063023042616) (lf 123709085573265) (lf 123709085573265)) (lf 136355885383892)) (node (node (lf 18143082815497) (lf 79173159125008) (lf 18143082815497) (lf 18143082815497)) (node (lf 133603213598867) (lf 954863182198341686) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139091) (lf 9002857885863061717048) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792889672121417788)) (node (node (lf 5838675991) (lf 524312) (lf 5838675991) (lf 5838675991)) (node (lf 16644513960) (lf 1015920) (lf 16644513960) (lf 16644513960)) (lf 15906709733) (lf 3375389)) (node (node (lf 121506572181645) (lf 123155772080156) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 6936777493816350752788) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13429788193594314358828) (lf 3539279))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 8117414157133615939732) (lf 954848890426392604) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736550504384708614) (lf 101165002326036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1957999)) (node (node (lf 2885787659) (lf 85765396914204) (lf 2885787659) (lf 2885787659)) (node (lf 12416524455) (lf 100067235512366) (lf 12416524455) (lf 12416524455)) (node (lf 50033618214931) (lf 127555697705016) (lf 50033618214931) (lf 50033618214931)) (lf 7986896983)) (node (node (lf 10035389081661512712200) (lf 1116971880478670864) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1089973376620322962) (lf 123157516910646) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1126020867820241098) (lf 8117504242315940200504) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 1056879)) (node (node (lf 12282159251) (lf 8322023448) (lf 12282159251) (lf 12282159251)) (node (lf 11585104750433446281258) (lf 9150548947436481200212) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 1941733) (lf 3359007))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 1237135) (lf 11274813480) (lf 1237135) (lf 1237135)) (node (lf 14027366537) (lf 134150351650836) (lf 14027366537) (lf 14027366537)) (lf 62129856913489)) (node (node (lf 1155085) (lf 1597492) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 8265069182209072152622) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045651) (lf 120959433146436) (lf 64327672045651) (lf 64327672045651)) (lf 66528440393833)) (node (node (lf 1812111379) (lf 85765396856856) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 123157785346106) (lf 1499191) (lf 1499191)) (node (lf 12839492372788973043740) (lf 114361826410556) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8658067521)) (node (node (lf 1946378259) (lf 136347764326424) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026797) (lf 1114120) (lf 35738222026797) (lf 35738222026797)) (lf 16577781959) (lf 3506479))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 123156108116112) (lf 954855488301465640) (lf 123156108116112) (lf 123156108116112)) (node (lf 129207314768011) (lf 101166478721066) (lf 129207314768011) (lf 129207314768011)) (lf 16846332147)) (node (node (lf 95118293049477) (lf 79168327057424) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 102262098051124) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330671253) (lf 129756331606096) (lf 121510330671253) (lf 121510330671253)) (lf 9445854497302812360888)) (node (node (lf 15944596496403) (lf 92367298560024) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107986675685277846) (lf 1117009263874179136) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 140752589652176) (lf 134153572876356) (lf 140752589652176) (lf 140752589652176)) (lf 3318163)) (node (node (lf 14698111115) (lf 837755296490618908) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810909) (lf 114358605185036) (lf 68723570810909) (lf 68723570810909)) (lf 136904835899561) (lf 3408193))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 116559775957036) (lf 100617059377319) (lf 100617059377319)) (node (lf 936862535504150670) (lf 107764085456946) (lf 936862535504150670) (lf 936862535504150670)) (lf 112434676557187077582389332)) (node (node (lf 11745239183) (lf 94567664025616) (lf 11745239183) (lf 11745239183)) (node (lf 130853629116558) (lf 1008919572671742004) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804116164759) (lf 9002857882564526833714) (lf 135804116164759) (lf 135804116164759)) (lf 16846250171)) (node (node (lf 117108525670533) (lf 8321925144) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638497305) (lf 136353669906516) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990891) (lf 9003074085033454960744) (lf 1990891) (lf 1990891)) (lf 3440913)) (node (node (lf 103914386186389) (lf 10469507100) (lf 103914386186389) (lf 103914386186389)) (node (lf 1614019) (lf 103364025614356) (lf 1614019) (lf 1614019)) (lf 16846250155) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 270363) (lf 783718697629237288) (lf 270363) (lf 270363)) (node (lf 15503909063) (lf 7674692292762348781588) (lf 15503909063) (lf 15503909063)) (lf 7584210991)) (node (node (lf 5033385995) (lf 107213658423336) (lf 5033385995) (lf 5033385995)) (node (lf 12416524425) (lf 102266258800686) (lf 12416524425) (lf 12416524425)) (node (lf 133605092925651) (lf 108864268189756) (lf 133605092925651) (lf 133605092925651)) (lf 7986667575)) (node (node (lf 88520417976457) (lf 117657408552976) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538661834773) (lf 9150539923744552026166) (lf 33538661834773) (lf 33538661834773)) (node (lf 1126020317460381850) (lf 120958627840056) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1720445434587955310)) (node (node (lf 14429905047) (lf 14630469656) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 136347764326512) (lf 103916399648923) (lf 103916399648923)) (lf 7449944167) (lf 3522847))) (node (node (node (lf 1409392645) (lf 3260777) (lf 1409392645) (lf 1409392645)) (node (lf 2214830097) (lf 113260972589096) (lf 2214830097) (lf 2214830097)) (node (lf 114362498449544) (lf 101166210285606) (lf 114362498449544) (lf 114362498449544)) (lf 13577380161132323242088)) (node (node (lf 24740957921293) (lf 548928) (lf 24740957921293) (lf 24740957921293)) (node (lf 1053937981860438154) (lf 963865986091106350) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 64327135158293) (lf 115462009143366) (lf 64327135158293) (lf 64327135158293)) (lf 13872528070710259515448)) (node (node (lf 5570453523) (lf 10469212184) (lf 5570453523) (lf 5570453523)) (node (lf 65424767508503) (lf 954865383906115642) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709890928797) (lf 127555966140476) (lf 123709890928797) (lf 123709890928797)) (lf 8657969249)) (node (node (lf 3959644179) (lf 7822176177757792567324) (lf 3959644179) (lf 3959644179)) (node (lf 33539064504349) (lf 134149546344456) (lf 33539064504349) (lf 33539064504349)) (lf 1908841) (lf 3424565))) (node (node (node (lf 4764803079) (lf 3277173) (lf 4764803079) (lf 4764803079)) (node (lf 11611218053) (lf 95669054717996) (lf 11611218053) (lf 11611218053)) (node (lf 1053962173196812426) (lf 114360618450986) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577880243)) (node (node (lf 774704907278172292) (lf 79172353589264) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812884109) (lf 123151745286196) (lf 130304812884109) (lf 130304812884109)) (node (lf 990909030104334484) (lf 134154512400466) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153058410180968632)) (node (node (lf 29139004497941) (lf 11677319192) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558581) (lf 123153624596544) (lf 35737953558581) (lf 35737953558581)) (node (lf 843877) (lf 9003074065242245660740) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 15944730714125) (lf 1008892084880834588) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685099164) (lf 129751768203276) (lf 12685099164) (lf 12685099164)) (lf 1925227) (lf 3522881))) (node (node (node (lf 9739988966106397196292) (lf 3359103) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875314855) (lf 11543642156) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712209) (lf 1458226) (lf 1712209) (lf 1712209)) (lf 136905641320661)) (node (node (lf 11745222791) (lf 783705508321542160) (lf 11745222791) (lf 11745222791)) (node (lf 63225878454323) (lf 116555749425204) (lf 63225878454323) (lf 63225878454323)) (node (lf 135254360244374) (lf 134152364916786) (lf 135254360244374) (lf 135254360244374)) (lf 70926889558125)) (node (node (lf 116558232961156) (lf 100063074762776) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524816023577) (lf 14362312790) (lf 66524816023577) (lf 66524816023577)) (lf 1876069) (lf 3178773)) (node (node (lf 88521223348365) (lf 85769423683612) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221260487139394) (lf 114359142055956) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 68727060930667) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 221199) (lf 92363272126504) (lf 221199) (lf 221199)) (node (lf 127008023044231) (lf 7748515297854340235284) (lf 127008023044231) (lf 127008023044231)) (lf 16040943823)) (node (node (lf 11476770955) (lf 1008913530189774888) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 113261375242286) (lf 1400875) (lf 1400875)) (node (lf 133604958691475) (lf 1540156) (lf 133604958691475) (lf 133604958691475)) (lf 16712130743)) (node (node (lf 720655664502898824) (lf 7822347307946563190800) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524332597) (lf 954865381221597242) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555816989) (lf 9003002001051137835064) (lf 53332555816989) (lf 53332555816989)) (lf 2056439)) (node (node (lf 31337759285257) (lf 1015832) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 6936642379230459625480) (lf 138001260109995) (lf 138001260109995)) (lf 7986798631) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 4362346521) (lf 123156577386536) (lf 4362346521) (lf 4362346521)) (node (lf 127557309071496) (lf 120957419880486) (lf 127557309071496) (lf 127557309071496)) (lf 13577380161132188991568)) (node (node (lf 9887652997285959254020) (lf 14227767363) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538124898317) (lf 12214255668) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135043605) (lf 134153707094086) (lf 64327135043605) (lf 64327135043605)) (lf 136905775554793)) (node (node (lf 14161191059) (lf 92362466721816) (lf 14161191059) (lf 14161191059)) (node (lf 11437512781245968597014) (lf 14227767360) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 121510666338460) (lf 9003056046445689634876) (lf 121510666338460) (lf 121510666338460)) (lf 17249009888)) (node (node (lf 85232590957988797898440714) (lf 94568469331996) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738221977645) (lf 107761266884616) (lf 35738221977645) (lf 35738221977645)) (lf 13282160193960349040680) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 125355869667460) (lf 954857684640104492) (lf 125355869667460) (lf 125355869667460)) (node (lf 12322920481182758551566) (lf 127554758180906) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 9224480056519836713138)) (node (node (lf 1140973575) (lf 702640710196887568) (lf 1140973575) (lf 1140973575)) (node (lf 1360112928808026126) (lf 13825065012) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1098999269653250196) (lf 1998964) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8389615707)) (node (node (lf 46732801187861) (lf 100059182432280) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558553) (lf 116562057658446) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 115462680232016) (lf 942187) (lf 942187)) (lf 3178765)) (node (node (lf 51131384569877) (lf 100066027552796) (lf 51131384569877) (lf 51131384569877)) (node (lf 1441222253865304120) (lf 8707709956493916209164) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 7181262891) (lf 3227973))) (node (node (node (lf 9731907719) (lf 3473791) (lf 9731907719) (lf 9731907719)) (node (lf 1035927981531660455) (lf 954857687324721196) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 62128917192721) (lf 103366441533496) (lf 62128917192721) (lf 62128917192721)) (lf 136355885498580)) (node (node (lf 1187857) (lf 954842291477315600) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 123153624596532) (lf 102816619585683) (lf 102816619585683)) (node (lf 12765696388745191374874) (lf 8117414170323392626744) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 68726792364093)) (node (node (lf 1677910035) (lf 12482723864) (lf 1677910035) (lf 1677910035)) (node (lf 12416630952) (lf 136354475212896) (lf 12416630952) (lf 12416630952)) (lf 7852630117) (lf 3490073)) (node (node (lf 121506840682637) (lf 116558702215196) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940565910645915652) (lf 127553281785876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13429734148749317144620) (lf 3359055)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 1319063) (lf 100066832859176) (lf 1319063) (lf 1319063)) (node (lf 13356277897) (lf 115458653700116) (lf 13356277897) (lf 13356277897)) (lf 16040714415)) (node (node (lf 11476885643) (lf 13087653934) (lf 11476885643) (lf 11476885643)) (node (lf 102816082665643) (lf 123156980039726) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206032956583854226) (lf 134153036005436) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577781943)) (node (node (lf 936836693155233928) (lf 79173159616528) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11363716799950966136882) (lf 102262903406650) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725987057749) (lf 8117450201319434911804) (lf 68725987057749) (lf 68725987057749)) (lf 2105473)) (node (node (lf 10330428896601853558792) (lf 116556554731544) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126003273486385306) (lf 97865662087176) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 15638257863) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 6510092321) (lf 9150512894450206359592) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 101166210285606) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7986896947)) (node (node (lf 95118293049483) (lf 1015843) (lf 95118293049483) (lf 95118293049483)) (node (lf 12684992683) (lf 100063880069172) (lf 12684992683) (lf 12684992683)) (node (lf 134704470319301) (lf 134153975529546) (lf 134704470319301) (lf 134704470319301)) (lf 141303956283577)) (node (node (lf 14161240211) (lf 11274616856) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 917568) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976316379168) (lf 8117513256112264724548) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3219847)) (node (node (lf 14698127515) (lf 7600842270470639566876) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311917) (lf 97865930522636) (lf 68723839311917) (lf 68723839311917)) (lf 16712016103) (lf 3440955))) (node (node (node (lf 11208417415) (lf 3539321) (lf 11208417415) (lf 11208417415)) (node (lf 30239724199943) (lf 11543248940) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858300559) (lf 8117504234619358806058) (lf 114912858300559) (lf 114912858300559)) (lf 68727597867093)) (node (node (lf 5301723143) (lf 702640715028725776) (lf 5301723143) (lf 5301723143)) (node (lf 131403384938639) (lf 15033172020) (lf 131403384938639) (lf 131403384938639)) (node (lf 1540295949585891350) (lf 134155988795496) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 8255135803)) (node (node (lf 83418980840614172431630340) (lf 116553870114840) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136281) (lf 117661971955796) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 120960372670546) (lf 1990885) (lf 1990885)) (lf 3293453)) (node (node (lf 85837127663781805736280076) (lf 7822257242551085383708) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 91269397528596) (lf 565315) (lf 565315)) (lf 15906726059) (lf 3162439))) (node (node (node (lf 11342585993) (lf 107213658325016) (lf 11342585993) (lf 11342585993)) (node (lf 1384489) (lf 11677368366) (lf 1384489) (lf 1384489)) (node (lf 15101206673) (lf 114361557975096) (lf 15101206673) (lf 15101206673)) (lf 2023543)) (node (node (lf 44531361882121) (lf 100065222246416) (lf 44531361882121) (lf 44531361882121)) (node (lf 102266796662930) (lf 100063074844726) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510733439131) (lf 7748515317645549535288) (lf 121510733439131) (lf 121510733439131)) (lf 114852565098911132447113276)) (node (node (lf 3691175955) (lf 116553870213144) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 16644014200) (lf 1531963) (lf 1531963)) (lf 16443580645) (lf 3391773)) (node (node (lf 121508719730837) (lf 10469900316) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630279) (lf 97866467393556) (lf 1630279) (lf 1630279)) (lf 15906717924) (lf 3162451))))) (node (node (node (node (node (lf 155655) (lf 3490135) (lf 155655) (lf 155655)) (node (lf 8117414157133615939724) (lf 954848891231698972) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14430101703) (lf 8117396136133673811988) (lf 14430101703) (lf 14430101703)) (lf 7584211051)) (node (node (lf 5033271307) (lf 85766403686428) (lf 5033271307) (lf 5033271307)) (node (lf 11342766217) (lf 7896026214343152943150) (lf 11342766217) (lf 11342766217)) (node (lf 102158438002440724053245970) (lf 129754720993336) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7986896951)) (node (node (lf 79724190736521) (lf 79173159223312) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538930286643) (lf 12214730806) (lf 33538930286643) (lf 33538930286643)) (node (lf 990912328639266970) (lf 9002947957855609290808) (lf 990912328639266970) (lf 990912328639266970)) (lf 1007735)) (node (node (lf 14429642899) (lf 13825064984) (lf 14429642899) (lf 14429642899)) (node (lf 11585104750433446281242) (lf 1008922872280514644) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 16443547845) (lf 3408159))) (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 87971266216078) (lf 954855485616947240) (lf 87971266216078) (lf 87971266216078)) (node (lf 15637979273) (lf 9003001981259928535060) (lf 15637979273) (lf 15637979273)) (lf 70926084186217)) (node (node (lf 15944059559947) (lf 8321925155) (lf 15944059559947) (lf 15944059559947)) (node (lf 129204227498123) (lf 927837189072076846) (lf 129204227498123) (lf 129204227498123)) (node (lf 51132995624981) (lf 127556503011396) (lf 51132995624981) (lf 51132995624981)) (lf 66528440295481)) (node (node (lf 3422724115) (lf 819740897712504856) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 12483166266) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890978005) (lf 8117504244514963456060) (lf 123709890978005) (lf 123709890978005)) (lf 8658034801)) (node (node (lf 1946378251) (lf 756690502795198492) (lf 1946378251) (lf 1946378251)) (node (lf 35738222026781) (lf 120955406614536) (lf 35738222026781) (lf 35738222026781)) (lf 16577781927) (lf 3522863))) (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (node (lf 319523) (lf 963862687556223016) (lf 319523) (lf 319523)) (node (lf 1053962173398212802) (lf 103365502009386) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16443662547)) (node (node (lf 702640716170477700) (lf 79169132363792) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12684992653) (lf 102262903357492) (lf 12684992653) (lf 12684992653)) (node (lf 134705007206549) (lf 134154378182736) (lf 134705007206549) (lf 134705007206549)) (lf 1153058410315284664)) (node (node (lf 29138736029715) (lf 11543085080) (lf 29138736029715) (lf 29138736029715)) (node (lf 1107986675685179542) (lf 116556554731584) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709823778976) (lf 9003002007648207601732) (lf 123709823778976) (lf 123709823778976)) (lf 3326211)) (node (node (lf 14698373275) (lf 85766202359836) (lf 14698373275) (lf 14698373275)) (node (lf 68723570745373) (lf 1146892) (lf 68723570745373) (lf 68723570745373)) (lf 15638241449) (lf 3440961))) (node (node (node (lf 13745036271623) (lf 3441021) (lf 13745036271623) (lf 13745036271623)) (node (lf 96218610196615) (lf 117659287601196) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071971074416656526) (lf 111062620389426) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 112434676557187077582389300)) (node (node (lf 13892722831) (lf 774698309066784784) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 113257214492724) (lf 1466419) (lf 1466419)) (node (lf 135254360342726) (lf 8117450195821876772914) (lf 135254360342726) (lf 135254360342726)) (lf 16846119099)) (node (node (lf 85771907383428) (lf 100059853537304) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279119897) (lf 14228095060) (lf 66524279119897) (lf 66524279119897)) (lf 1925315) (lf 3457297)) (node (node (lf 121506572230805) (lf 927827290380304412) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630403) (lf 107762072190996) (lf 1630403) (lf 1630403)) (lf 15772246187) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (node (lf 270359) (lf 95668786282536) (lf 270359) (lf 270359)) (node (lf 14430036103) (lf 103364025614356) (lf 14430036103) (lf 14430036103)) (lf 7449927727)) (node (node (lf 5033517067) (lf 11274616867) (lf 5033517067) (lf 5033517067)) (node (lf 15637881001) (lf 11677466670) (lf 15637881001) (lf 15637881001)) (node (lf 118211795902611) (lf 111063291478076) (lf 118211795902611) (lf 118211795902611)) (lf 16712130803)) (node (node (lf 114908697043081) (lf 123154966773776) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325524299827) (lf 1116992771468492854) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810525) (lf 127555697705016) (lf 1810525) (lf 1810525)) (lf 2105595)) (node (node (lf 963870385950048390) (lf 15033171992) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001394393267) (lf 76974940848136) (lf 138001394393267) (lf 138001394393267)) (lf 7986815079) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 4362346525) (lf 116559507521576) (lf 4362346525) (lf 4362346525)) (node (lf 1044949476048404616) (lf 103365233573926) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 13577312605488510992464)) (node (node (lf 9887580933094851559428) (lf 1597504) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1053944578930204810) (lf 95665834033198) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327672045637) (lf 1622086) (lf 64327672045637) (lf 64327672045637)) (lf 13872496543863466164280)) (node (node (lf 10134659219) (lf 1008892084880637976) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 1008908578629353530) (lf 65424633258023) (lf 65424633258023)) (node (lf 123160135155924) (lf 129754989428796) (lf 123160135155924) (lf 123160135155924)) (lf 8657969217)) (node (node (lf 6107127827) (lf 756690507627036700) (lf 6107127827) (lf 6107127827)) (node (lf 68723570860085) (lf 6936804508817045258248) (lf 68723570860085) (lf 68723570860085)) (lf 66528037642343) (lf 3359031))) (node (node (node (lf 4765048839) (lf 3309941) (lf 4765048839) (lf 4765048839)) (node (lf 15369347241) (lf 819749693805723692) (lf 15369347241) (lf 15369347241)) (node (lf 8634058124478159274122) (lf 115460130095146) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846315731)) (node (node (lf 774704907479523460) (lf 1116971880478343184) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062952877763674252) (lf 7516717108) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098999269653364884) (lf 1802332) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056315)) (node (node (lf 46731190542357) (lf 1008901980485435416) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 136347495825472) (lf 31339772813337) (lf 31339772813337)) (node (lf 876645) (lf 114362765934666) (lf 876645) (lf 876645)) (lf 3227913)) (node (node (lf 18143888187405) (lf 85769423585308) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916332482716) (lf 134149814779916) (lf 103916332482716) (lf 103916332482716)) (lf 7449976939) (lf 3547567))) (node (node (node (lf 9740061023700435124228) (lf 3383707) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617059360903) (lf 136350985551916) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 120958225186866) (lf 62128917192783) (lf 62128917192783)) (lf 136905641205973)) (node (node (lf 13892706439) (lf 837748699420852240) (lf 13892706439) (lf 13892706439)) (node (lf 63225878437907) (lf 116556554731572) (lf 63225878437907) (lf 63225878437907)) (node (lf 1794139) (lf 7231970454783723536440) (lf 1794139) (lf 1794139)) (lf 68727329366109)) (node (node (lf 954848892909928580) (lf 1116992771199516696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279021593) (lf 123159932829786) (lf 66524279021593) (lf 66524279021593)) (lf 7315726437) (lf 3277077)) (node (node (lf 103914654638229) (lf 1116978477548437532) (lf 103914654638229) (lf 103914654638229)) (node (lf 1459212463387459588) (lf 115458653700116) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 62129722712109) (lf 3260747)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 188431) (lf 11274715176) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 107762072190996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040943791)) (node (node (lf 13624254603) (lf 107213658914856) (lf 13624254603) (lf 13624254603)) (node (lf 58827831894059) (lf 116559910174766) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410953375891) (lf 120958896275516) (lf 120410953375891) (lf 120410953375891)) (lf 16577880279)) (node (node (lf 7674566190327676371080) (lf 8265096187314162008080) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325255864341) (lf 1008908577555349562) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605909) (lf 9003074058645175894072) (lf 68725718605909) (lf 68725718605909)) (lf 2056431)) (node (node (lf 84626873552489231146975240) (lf 113258019799064) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 846779546229620890) (lf 81372987424776) (lf 846779546229620890) (lf 846779546229620890)) (lf 6912794663) (lf 3326247))) (node (node (node (lf 1122437) (lf 3342701) (lf 1122437) (lf 1122437)) (node (lf 6509830169) (lf 11275206696) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 127554489745446) (lf 1663051) (lf 1663051)) (lf 1990771)) (node (node (lf 9887652997286160605188) (lf 14362894422) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 59927477723179) (lf 954863182198259764) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330785989) (lf 114362765934666) (lf 121510330785989) (lf 121510330785989)) (lf 136905775554745)) (node (node (lf 12013723795) (lf 819747494782369816) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 14362001472) (lf 101717107957927) (lf 101717107957927)) (node (lf 123160135106716) (lf 8117477227315245695044) (lf 123160135106716) (lf 123160135106716)) (lf 3162371)) (node (node (lf 10537361555) (lf 774704906136551452) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977629) (lf 129751499767816) (lf 35738221977629) (lf 35738221977629)) (lf 13282196222757368004648) (lf 3178809))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 15302197380) (lf 94566321913900) (lf 15302197380) (lf 15302197380)) (node (lf 12322920481182758518798) (lf 134151828045866) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 2007157)) (node (node (lf 3154255887) (lf 702640711002193936) (lf 3154255887) (lf 3154255887)) (node (lf 1360147563759878158) (lf 14227767348) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1761367) (lf 129757136912476) (lf 1761367) (lf 1761367)) (lf 8389615675)) (node (node (lf 83417800140907063963435012) (lf 102258474123288) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023607) (lf 123159127523406) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 8117513262709334491216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195149)) (node (node (lf 51131384569869) (lf 819740902410338332) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664571351072) (lf 114358605185036) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 16040960235) (lf 3260741))) (node (node (node (lf 11342520455) (lf 3506559) (lf 11342520455) (lf 11342520455)) (node (lf 1035923583082487942) (lf 819750793317351470) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15101206735) (lf 107764488110136) (lf 15101206735) (lf 15101206735)) (lf 1117027414004498644)) (node (node (lf 9346855575561) (lf 1008885487811067920) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213631667) (lf 8322416692) (lf 133603213631667) (lf 133603213631667)) (node (lf 12765696388745191309338) (lf 8560136028093227171896) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 114852675792889672658419772)) (node (node (lf 1677910023) (lf 102262098051096) (lf 1677910023) (lf 1677910023)) (node (lf 16644513974) (lf 15033401440) (lf 16644513974) (lf 16644513974)) (lf 7315693637) (lf 3522841)) (node (node (lf 121508719763613) (lf 117658213859356) (lf 121508719763613) (lf 121508719763613)) (node (lf 15369674949) (lf 129752305074196) (lf 15369674949) (lf 15369674949)) (lf 13429788193594314407980) (lf 3457359)))) (node (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 1319055) (lf 9150404808059149271080) (lf 1319055) (lf 1319055)) (node (lf 15638077639) (lf 8117513229723985657876) (lf 15638077639) (lf 15638077639)) (lf 1076488969238724782)) (node (node (lf 13624369291) (lf 95665833492515) (lf 13624369291) (lf 13624369291)) (node (lf 96218878664843) (lf 11677859886) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206034056095482002) (lf 108864805060676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577650871)) (node (node (lf 936836693155217544) (lf 1116971880747565072) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93091568025198314593337364) (lf 113262180548666) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332555767837) (lf 9002893916859104002108) (lf 53332555767837) (lf 53332555767837)) (lf 8658067577)) (node (node (lf 10330428900450345598984) (lf 1117015860944044056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126002723126591642) (lf 101164197019656) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15638257831) (lf 3309867))) (node (node (node (lf 1220741) (lf 3408241) (lf 1220741) (lf 1220741)) (node (lf 10805813393) (lf 927833890537193512) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 7305757421183091310630) (lf 129207314800843) (lf 129207314800843)) (lf 8255332435)) (node (node (lf 86321394720901) (lf 1015875) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611234445) (lf 12482723892) (lf 11611234445) (lf 11611234445)) (node (lf 117112149942421) (lf 115462680232016) (lf 117112149942421) (lf 117112149942421)) (lf 136905641238713)) (node (node (lf 14161436819) (lf 954855485616750616) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 16643981376) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088807456) (lf 9002956971651933814852) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3227907)) (node (node (lf 12550627475) (lf 7822203199355556839452) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 101164465455116) (lf 68723839311901) (lf 68723839311901)) (lf 136904835915945) (lf 3506491))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 56628540203047) (lf 954857684640202796) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967751) (lf 120957688315946) (lf 131405666967751) (lf 131405666967751)) (lf 68727597867061)) (node (node (lf 5301985295) (lf 92368640737296) (lf 5301985295) (lf 5301985295)) (node (lf 96218677297294) (lf 917556) (lf 96218677297294) (lf 96218677297294)) (node (lf 1540295949585793046) (lf 134156257230956) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 16846315739)) (node (node (lf 83418980840616371454885892) (lf 123151745187864) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953542185) (lf 119860995244116) (lf 35737953542185) (lf 35737953542185)) (node (lf 1876163) (lf 134154512400466) (lf 1876163) (lf 1876163)) (lf 3326221)) (node (node (lf 85837127663780156267462668) (lf 8264979100320919928860) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 581699) (lf 93468420816916) (lf 581699) (lf 581699)) (lf 16040943819) (lf 3211591))) (node (node (node (lf 756683911430455428) (lf 286744) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57728185999399) (lf 954858784151732270) (lf 57728185999399) (lf 57728185999399)) (node (lf 123159329751184) (lf 115461069619256) (lf 123159329751184) (lf 123159329751184)) (lf 8121147507)) (node (node (lf 10035389073414974177288) (lf 102264245534736) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133053390700723) (lf 1116992771199598646) (lf 133053390700723) (lf 133053390700723)) (node (lf 138003542139083) (lf 107764488110136) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792886373586534460)) (node (node (lf 3691175943) (lf 123151745286168) (lf 3691175943) (lf 3691175943)) (node (lf 33539064487979) (lf 8265096221399022469198) (lf 33539064487979) (lf 33539064487979)) (lf 1908965) (lf 3473693)) (node (node (lf 121508719730829) (lf 136349911810076) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630687948871) (lf 6936804515414115024916) (lf 56630687948871) (lf 56630687948871)) (lf 130307833233580) (lf 3195219))))))
set_option maxRecDepth 524288 in
private def p26070 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfa4227444987d21122223c3e9088d127e1f5849e882f0f9c20b444b87d2112a226c3e9089912761f5849c9afb0fa46be4e6987ce39a212ac58504a93a262c48e088fe301043f84e878afa19ca742c11d00b209da741c19b1d03205c3b9c8570ee539fe13982790b460b8a73ecd8504f2167c21847878f0e086273dc5630ce5201e40e88068f63215c3d84e79853a0e5a73bc1bb040139d61398275001e156412b4e738cd20fcc3ec884e9ce3049c4a14e6f8b4e167c3624e6d8b060fea735c05500c210c216ec71b05ba089a734c0610b52105a733c0ed01d2008a1f9c3dd07e535d6398853a983b2fcc64b81d11791305e0e18d7495ff2bfc25684a9182d2bfe60e84b51a75126e1f5849a943706a40ed4967895a34f249dc1c501c2089a3c1c7cf0f0524de11e8afe90ab215c42a435b86b6259c49d8357126d259e1b6835d14350d6e1b7835b06d6259a732c59f0b95358602a803500fd351e6138d47095635824a1c3dd0062057471283f28937194c24d435986b2250a666ccab17f212ac666449b827e126a731c431086a116420b4aff8e6214ec6f183d8943f0fa42f3856a84ab00ec1658254930700dc02a807e86b30d641b48355143d0d66514835915fd25be02183fa928725bc4a183531305398609a849c9cbf006403f4e5d8b4e168c38d4e5b853a0e62178c24b05e139661f581350935395e4ff83a7165120be1f5849a8fd3164402685b700e21d4641788110ea11e863f487a0904f035c16c463d8b2a18f4197855704c61d244134e558376081a729c5e701420aba728c71f0cbe1be2727c23f0186046a726c58904b1392e4b18e429c9315cc2db4e4785c2391630d86170ad50fbe1ee83ee9c870924042829a9c6310d4218845f082d342615c8e3095a315cc1f94abb850a0d1413d49639b3a1d524aacd0912aa258c559836d1575258e1aa835d15a12556684896312aa0d5c4ac4e41807e059a71fc7150e1e1b2a71ec7210df138ee3228649073d38e601783f49c6f191432483989c6b0924047829a9c670b1c71443f58aee0fd2718c5770ba60f741248085005e0a6c3cc83f48fb320443ec4e2f8b16010c12b4e2d8b1219ca715c03b04a138a601d82589c4f16043394e258fb61dc63e087709c4715842b186e89b0b16a46c24e2181ce119a70fc60d01ae0b5a41fc86310ca20fa70ec723047a386e1de83d89c331c941eb4e178e5a11d429e4d6b818602f46b58059004538561ee857707e1384e5e182c7191537260428dc89c2315d437885f89c1f090c6f84e0d8d721b0438d4e0b811e0a623d4c85f0f51047e53585f316ed046608f821f0231382601f8256822f039c08b4e07827e127a702c74d0fa5380e2bf82549c0300ac1f84dff87ce016c078841685f3008c6c482f9068937f604b84489bf7062c01181b7044d242623a846f121137e63e18df790de1e826fac8650ef937ce31987e90fe937c6072811c819f177c30f40cb819600440674def842a04026f6c60d0c65369e0788da69bd7025c2264de98dbe12442844de7847a37846f2c53d1bc71f2c40dc81d1035378611e83da9bbf00e46d680229bbb1b740d983869bb714b42a44dd98dce1c6a6ebc257008600fc26a4dd58b7a1b0a6e9c653027e0c02105c6430ad61a4433b42098412086c10548318aae20c42fc4dd1862212d4093815e9b9f0da41ac8af89b9b165c02784048e9b21843a646cd8072059a364c6cd0e221b2261ec2811879372e37785f89b93009c07e80b09b8f1ce43e84dc58aae20c6418885f1041370e2e982b90be9153e378854e87230e441134dc187e236fe2fc8dbb8faa20d642888348f3336ec3cc47418e8221343354dbd8d3e06341a24dbb90be1f426dcc579006212d41fa4db7895a04a40af4db58d3e0634275476f90761dba35dc6b50d761c6a6d9c775103a216a6d7c21f043a0b9438c834682e315fc129416b82e2004c0b545fb87d236ba2fbc33d00bb017413c454f8bf6153c2fb4db19b5a059a6d7c5e70142112a3cbc6e50731001600280030f2d36b6098812f044d36ae14282509b531ea442f884a9b4f18742334da58c3a11aa6b5c1e303da02f4113812f018e008c0f181ed1ad5368e02f80228f2f18ec17847498e921e5a6d0c7950fcb20443f24d9f8e1a18cc43687e990de20f23eec85f0fd11ce639c87dc8fe30f943f84d9d90be1e623f5c7df0fd520063a0880090571644201473d8e7a20aa3efc73d0fbd366e2c582589b331d143cf4d978fd2217c4184d958e4218ca3c8c8610f21364e5e082c917991fc62c384c907f51d163a287f09b231e44430879a9b1f1c9c356478f90be1e3a3dbc78f10be1eda3d5c7ab0f3b21443ce4d8d8b2616da6c5c8190ecf21143b34603847e02fc101418b830e062c01146018c06156c3004d89831206140114d87837a14226c2c06104f1360e099830080e701cc03c80228cf70a7c17146758cf6157433a4d099a12360c1b3835112cd360e6848aff069e260a684c363069a0d844b743ab87562c5267fccff094634226c0c1330c920c026bfc21d0442081a6bec1b9037a11326bdc5710d5219920f8c1e703e2089a6bcc21f0446081a6bbc56305ee09ea6bac70f05460e726b9c133004615a41814d6f9ade0c1c6b8cc9b0c5232626b7cc730c5231c26b6c0591ad701741134d69807a0fea6b3c23d07ad) (q (ReplayFast.packedGroup 6 0x3cc63c68f309bdf08b43b487811bdd362e6c5810084df03b413782e49df308ec77c81029f3b122c2754f939f26070417e4f9b8096098a7c0c61d1f013e4e6e98f9305fd3e660a6822b03b53e5e36a86fa9ee33dc40ed4f958e2a1a6434f8e590a113e4e32885089f2306141a04f8f8fee20627c6c2e91bb93e2e09982fc9f1306342764f878a763a4674886f89f0b0ccc3da88389f07399c1724f8181e20b927bfc1bb04093df634683329ef7369c7298e969ef300640b34dc18e4208b42f980ad1b813dde3c287fa9eeb07041134f7380ca040a74cce9902053dc63c087be9edf183412d88269edb09dc1a34f6b8096164c6e5477d8a421df27b4c1ab09e93d9e39e85569ecb099417082df0e323d9278cc45708aa164478c843c9ecb08941a347578fbe1d5a7b1c1ad070d3a5e0788e969ec302c47afc75f0fb53d7614d804b1ddb1d0c3cf414b82963bb27adc73d0fa53d6601e8e6c9eaf1b94152839c9eab34c460784b51a353d4e748853a9ea3037c14a8f1e9e9f088c08e4f4d8ee61f1c1ed4eb5847a3ad27a5c13302d93d262ad85650ced094e2c482529e730a8c79c4f47900a205a7a2c80b10293d0e03581029e830f640ee8f3f8f021f2a79ec0d902013cee10f854a90131c5c4044f3985ea008a79bc1b7037201ca6fdc0bf1bf53c1e0d48f069e6b06dc0dc80229e0f0ecc7834f3382f2067a798c83d0c613cbe03284309e5b06dc0b182049e3b183406b87fb0fea1dac3d3883d1e393cae30680d7102620646fb876710863c7670f8f1d020120de3af88369e530a247444f278d2e1c6a792c61108a93c8e370839b1e43193438d4f1f8c220b5a78ec2b90c613c6e01f82589e331d143c44f17805e02d278ac5e505613c4e372839c9e230efc39283d89e1f035c0804f0d8a421c8c29e4f0b9032210c3b388131bee035c3068ded104e0a040814f098e2e0e72783c6d707113c1611e87310a7d3c0e1ec8f018df63bfe42687c49d473a8c3184e818a7e3a040cf4efd868e2552419c73d10653bee16f82e50c2e0aba77ccd8b0a7d01e603c80c102313bde1eb8ea1033d3bd66c483469de701f408c4ef181be115a777c6e70a193bb60d281da9dd7030405d80229dd31434285848b0a6d3b9e346818309bd3b9623a8eb49d67182c7594ee381ae3b7a770c039018d3b7e1ec8ebd02013b6e3708eda9dbb038c08e4edb837e0bec1cf486b81ca202614e82e28ef720243bd47879bea1e1a3c1c78310d53b66073811c8dbb06cc36e83889c9f03947274ed780aa09da6f7cdef03b93b562cf82769da705ec0cf4ed18482152a767c1bd0a153b3630584549d9706ac28d8ec98daa13da763c1c70dce142a382c14f03b518d638c84ec8c5f18d4382862e9d8b08bc75f4ec39d723b063e5881b0a7d3afe39783d89d7b1da43e54ebb81ca0b8a75cc73107b13ade01b82569d6b1cc46f283d89d67036422a4eb1908618ca757c09701993ab63e688489d57090c2a44ea9806e3802753c47d1d4b090c2a54ea39d3614fa750c7750f953a7e12085489d3b14f474dc81b108d3a663fa87609d2f18741714ccd8c220b6257fcaff19993a561638e2a9ad7040c6b586329d271b5427a4e91909a2052747ce171ce7362c0814e638f96206c6ba4e0b807e38062bf82569bab05ec0cd4dd1990e311463b8d09177d372e3a187889b9308644114dc1820218c46b5c76b10912b4600b807e957715e47394879880e13b243bc0d9020521d601b825090e71c8c290853a90e304fc329830290df029408c486d8df215d437d4865807235aa431c3e91cc5218655d827690bf16042fe485787ba370231ec2470c7921462ba8dca86b700ac568435986b60d621fac3dd07e921161ee8e0090571754705481d85723722408c3df105520360188dd08f9f1a446ea429b84920a6a14cc249053110161ef840484c7091c1314261848e098221dc3e108750bce12582f287e30f741f843ed87ba0fb2243c3e3090d100e1ef84028f0b1f3c3c247cd8f9e1f323dac7cf0f691e9e3e787a68eef1f3c3bb476b8f9e1daa10cc81d04311e0640e87808ff320743fc47c1903a20323b4c81d0ed11dd640e8774801b1f04006475f8f821d7a3a9c7c10ea51d0e40887428ebb20443ae4843908a210a3fbc8450fed1eb642b87ac900b215c402484d90ca218a405c86510151eee43287ba8f1b21bc3c6474790de1d1a404c86f1011200e43788028feb21bc3fa47b990de1ee23d7c86f0f5d20ee41d884c901f20ec40741b590a206d23f6c8510fd91d6642887588c272184309478b90be1e2a39bc85f0e6d1ff642f87fc8e1b21d4386483990f21c32412c8710e19208e43b870c904321cc386478d90da1c32309c8390c25155e41185568f1720842ab4789904a155a10cc78b04311e163c682188ef31e2410c47478f0a08620dac779036900363a3800c8e871d0c006473f8e7e003239dc73b00191cde39b800c8efb08c429e881510ca1df40d481db10c61b5c37c881310de1ee418883869d1b010426283fa887b0f8421e448987c61222736c3e51cd935d611e8d7493070a1c4c14d6987ca35a24b7c3e512dd39861f58e609c2f08ec70b4de18e62378271ac5d51c6937f61f48dfc9c0f194c7034deb87d237aa6dcc3dd1b71376e1208dda9b9b0f7c6e64dab807e36aa745c3e91ad10fee1f283fa889f) (ReplayFast.packedGroup 6 0x9244154d678e62359a701c0371c0544a610d82230235449e1e583d103760e7a892c57310893abe01e8eaea247162c7195121810a174c14c511f89f211320b4c03f02d13e2634f8f88a23b16642cd871aa22b14ac88a511b8d060cca88cc57f0525445e04a809105c544562458d869c070a4470151138482151a888c221043a080a887c5d70af615aa02dc05b044d44361358346a2173304884cba501fa2f1a883c3d31bf2209a882c23f01c6089a881c59304c13aa61488ea8a2033c8418150ff81ce089a87ec2350335230e1178239046a230a87dd0fb21fa2b2c0a6897ca1fb05540a78958a1f724ac4e3815313d143e61d183a713990c7e174831ea1ef18542b54d8b81ae11d46c58e169bcf1cc46f350f58be61c8431850f381b211cc30584568a03027c280844ca1e3114c5ac42f18c760bc2278c4f113f143be323849ea1db21543564b878c9219ca401c80310a52e062c4828504ad24665c08b8708e22462875c4ad0cd143a61438feea1cf0a14717494380620fcc3e887a9024e0bc47df8942a1cb025415647538ea61f9a844c4a3211141368268e40a04f09242b79026a1c70c041cf50e186c2437e0cd90dd9d420f5a86dcf5b1c9143663778664a1af3d6c1f8485187ba12bc4288dbb1c7105be00e816ea1ab00740b350d38fb61d7c81550d18266059a4b7c58b12dd3dde22990c49cc700d472f816c900308f43988e6307b51fbe7af83f08edf3ddc22a474588e2036477c400b89e20f843b787ef0e8a20043c4800b0911433e0208e6ca19b04cc18150cb851a3ada864c589006e0962863d0071ebe0fd2862c04f0b2e100a861c73f0fda41da860c2c721691d063a087d6a17f2b744e4851515b542f62c18e8c90a30ae442850bb8aca127a835d06b0fb542e6324830281bb11bc4c840db81b6037439b50b79dfe1bda85ac5891c5142ce1c583caa1630d241bb4f1f81be3c7a857c03f1c9942b674d853c82b338940ac50ab825218e46e550a98eb21d3a853c72f0c1608e423990a59d620f6a74dce9b0c65428e7af9080a1431d6439f509f8e5e0f52758ceb10f91427677f86f8a13720ec41650998b0a382284bc1331c81418631d812707e61f443ed87d70f521dc48304e0787d6381a84ac5851d6d424e16490918b0a3c6a847c7230dfd423637381c70739213e1df83b312e500162bc884b109e1ea43ec800507e53c0e39286d51e05422e7ad85b4a08f013c130476f810e411a3adc76f0eb542262788b5ea10f0acc30045ff8bba17fa2edc5db089542162b08276a107179c2265081810e02c283fc52f037a14da83ec52f0a6e06f4286507b9b6a0c0283cc591009a100a83bc0870ba210ea810c48920422042721c5d30572390a83ac33704f141ce2c98f9aa0e316442db506f8f221cea836c337060141ae3b8815ca0d3105c02b8434a0cf0a8c0e18396a0cb00e40b79063803a0332830c83b05e620341d9866aa0bf0074064505d9e221d1c3e14f41845e3d0280fd01f1045002600482f2a0b716047ff50598e561ab41ed90578f9a217282ac72b07b51d263a487daa0a71cdc3b650518ba617d2827c01701914136009801d018d412e2e985f9076638d2824c6a90cd121462e98850a08f13c421e504580de1d442da47eb8b2216d23cfc7eb08751d763cf875d200d410e01583f31c0a01ba820c7e50f111e663cc83f0a07f15842fe416983fa05a281ec5650bf940ee0bd8fb7207336cc0cd47a19fd21e844134e71896a39c281bc04d00e140d62b28672a067191c09a84c1105d40c625083f2a05f003c00c816ca05b006413d502b810a02c2814c5e701420ac27b3cf670b6d409e2e9878aa04b0a1470447ff8ffe2c22811c80709bd1ffe1aa835d167d121e24385b70e7a1ffa810c8010fc53ff67fe85b6a03f037c10c501d8fbe1cea80dc5a900c209ea80ccf3f03b5405e04785d50879405604380b4a027161c80946718c8e19c2809c4c31ad1404609f86530609403e2ed85fca01b192417f500b8b0a0b2c7145009874e2b1a803c0850169401626381fb02d5400e00e816ca00315f433b4fff8c8e19e24e2c9c7138a0ea44e84ffd8d460dda7fdc5911ff301342024ff78b2239227fac641025a121a7f9c4c11fe304d40b64fef806e3fb62c482569fd701541394fe98c1a18c27f3c3b91c313f9636b878c9fc71cbc76fc2391dbd3f863e688389e431944790467b8046399c33d4fdf85c60b9415082690ad53f7638884ec9fb7152c10f84669ee716b47b984309e4b037c7924fd98d0205ec26f4e918a261b5439182311e1a0f147484fd79c0a0fba6d1c2270272368a7eac1c70dce14227c3c7231f0d3f4e39986c69fa3038407180229f9f14b47e6c7331d3d3af675e83da9f9706a436b83869f931a741a44f3d847611c479e4fc78d1a060c19a4fc582f61a0426e4fc38a7e3efc3da881e8eff210c3bf4ddf812a377a7e0c09501993efe1ae81790d060cd208fc11f16e53ef625c850c9f7717cc37f4fb9846e067a7dbc6810d593ed60db8200827304f409c82269f67124c2994fb1932a14844964faf8e523a0611b8e808a2f1b5428b8e3c9f5708d47d54fad848214b42a34fab87721c941b083d69f5306ec1134fa783760e727d2c61d01e211a27bec1831ef93e8e0f78dac9d7308f475c4fa18c9219da7cfc2391c3e1cbc6fb87c307b5))) (q (q (ReplayFast.packedGroup 6 0x132a90dc6471c59486609b9184a42f0a8c0515215851a0a1c1a351a3a172468a4f5c9eb162e0ecc5a649dba42a28041d489daa42b46541d38b2aa42705e419852118b42105a907d20f0a191196073846496931ca43958b48a41f142c2498536a41b038c03151dba12e0f248664c41809a012c62049e193c2476a905c23d046208dc4955209847e030c08a5207803a0c0a8a8c21d22a14816071818900c547f62ac91fca407005c007826b1b12018a8edcb5113da0ecc58c50f999f62ffc1888ce085f3443417c49e387460edc1dc89e2a1bf08748ed49dfa1f22cc44ef83c5158524be11a822f047a24ba6acc97f045627aa6aac17b21bd353e6a78d391aaa42246ac4e319c6216842185201859e0e6c15851df8266477a8ffcb3d167611bc59951fd8ab6187a8efd1fd1fa115a628d8b6e83b308bc1db91df1e7e076224ac7170e3215a432a8495004547f62b48300a3f726e41df8a8293c327844e783a7158927861db83a313c127061db83b9138147e61cf83cca3ef177c22540938c9238b2048c0930122089a1c6c13b071a0bf2381c0930e0547d61748f7c813b027411351f39cba09ea8f8c5ad086147be497815512bd3d3e10d8f4ea3c70d748f151d9843a47628f6c36d1c3147ae0d58218a2bb039c03e915c8f071b5428d81ab0f0547a62898adaa367197c39491b2a38b05ec34083672389479e28d8b38a3c71c7c8f151e58be62b8a8f1c22b029e40e632e9038a2d705e4341916a902b147c40a5069a0d210aa8f0c7f90f95477e11783b707ad47762b185650c3d45f60a683b7045645f41eb4e19829e08d41df85231c3245f63e387cb0ee61e048be478383b61e0c728503982f21a0c81c51cf868a0d0c0c48276a2f71c8c0a691ce8ef345ec3bc51db844a04728ecc2250235475e24684eaa3ab139c25e8430a3a705ac60751d1880e139a8e7c521102947364388db4902b08ac29d8817102a1dcc6fa917da2fa066a8d9d1b30a753f2e7e583b303523dc287bc61921ed472e38f865d0d5947261b090de93670f144d951c788fa01f470750df846a437a8e2c1530cc240e28e1c26506e645fa86fc14d076e437a8e0c26506e60a4a1f5c3eb07ce139a8dfc3eb0ca615aa31ac21d0c6936be1328daea37b1724365470383d60332359c41708611abe35987030d5d46ee34086b0a373123427351b78ad612346da51b581e6089a8d9c817102a215442686ad0e0e39428d8c36115c1464e276919309cd46be04c82aca35b2df43308ae2a35728bc0a98a16a353054c0a789b8a34f1b540d586f90f06076a77bc17b1ded46963318ae0870b1b5c1c24e859dae3a128d1c87109a143b60a781a0a143428405a5039a0721ab2433d0ed10cd468600e801901e5423e0c683489ea73d4c84744dd8306137277dc1b51df5467e8d0919f139d46860a6814f15d9467e0a98a04a33b01347fd87538ea601ba3f2c7e5208d466e1bd8c80a333086c2844483890613728cbc23f21fd465629083bf1ae9464e0c3849ca3230ff47c44de580de1cee3a6873a9acf1cc46f28d669f871ca47e1518f9d4243f27e1c2371f854636396853ea3171ec419a47eb809a45343f551899b5a063a8c3c68306ba1ac286ec7311d01067611a814d076e43740ce51858276089a527c36106aa293a68ac6f50de234528c1c6eb0f1946060e381bf093936ce0cf8db30d5945fe0c68346a08f165c823516d843a152a405c22f077e3862106c80b0f8907860a6819683bf45b428541a183be08340f0419d8342083c0ce517d8426076a8bdc7b122351df6391877c9eb739a46ff82de9c9339247ad83ec95cf2b9c47c847115e545e64aa8c80a2ef07fc1e84ef7846a3bda8bac871069145ce1468874a2e32d8c2f98b66a2df17cc5a05157838e0e7a030c06104ed1dd602590a2836b03a48ab41518cbe3eda046c65f0e3e036411986ad10b6214c3ba87f904323f943c6819b033e1154092808d0daa05340a88067036a1cfa8b6c1c7037a0f3a8b5c7730f62215488d819b06221ab28b4c1530cc20c8a8b3c7130e321b2a8b2c71f0cbe1ab28b1c68302f237228b0c05500a60d228afc729046e14fa8aec4790239456e0bc8e80a077053481d47e58f2a1f946e6515983fa05aa8abc09505bd45560ff84d49d073a0c29f51538336084c0ec514f847a453a36cc6d90879454611281149aeb35d46f18d66a29f1cc47608d66a29b1d44037514b809a428a8a4c52d08fd451e09c849ea28b1c4c38c86c2816f0db44a340b38eb21e4a000c0b7000202ca851c02b228938e601790a31c7145160378e059c0a21125a7c0e505bd18ae40c88430c5526865a7914506c60d844d0514595c20db44b04b4f969e2b3c1b38980a28703948a0c23f023944fe04a80c8a27b29c452c83a914b944ee10d8223022944e611f8200a26f18ec55d51358c76049c179508ba1160fc2128c03f04a144ce11f811485e3049c178513190a61ab27efce451fbd0be62b482f890af15dc42b50498ae24122883c239220d43662ba90d88f4318343d04fbb8e423eea771c2391dc51df61d7877ca21f15dc1f645998b32443a6c5c23b1b1544be01783f29e1f08e47874ee584763b92890c2b9224144b625c905aa21b0624886512b87763b12839c28120e53f2e1d98fca9e2308bc7884f0d84623c3271cc3dd1c710d6e1ee835a9057) (ReplayFast.packedGroup 6 0x300c8cd52f5a2e229921bcc5610ab6172a1acc37906b232022b3c5670abe17f205bca5d016e29ba979cdb51b094bc67c4806122fd46160c2918520df1a541a24261a0de0982977cdad006a05b2465c2350472232a976c5d30bf12c4e5898bb903aa2f02975c9f516ce14845b052e98492021439b475b8eb60572027c247009d3d867b08844a5cf371c4084f538e463d4a972c129095a18e4244523f8b06403a3d7c35105d21a0c36b87af10a645923d7c7af0f7248fa971d28d1bc6497a970c1bd048214a410252df80723d2a7b4c5191ed14b7634984e6a5b7054c11b819aa5b319bc336856aa5af186c38d52c9847e030c10341c5838a4b2296ac5650cf14b4e1218546a5a33bfc1ec52cf829a2baa966c5371fa94b2e0e386e7073521e63498878a52f1c4c3889296a593070401150d580224352780c4e909ce089438c8468822f08fc08b43d79e020f5a963c4090c3211a2777c1c71ddd1b8e36f86e30ad54b16073846882df00440b752c38076095a960c7330a89412618b9048a5371ccc94d52bf8a52444a2a7c2bb0a9d4af602b842aa57712ec73052b98e723fea95bcd9d01160a6c0d68736887b174421e52b58f1e3e6a6cdc0431b353d1e8c68f4709bd4ace29083bf1dc94ac6396853ca55f3adc2ac8ed695cb11d42398ae49acf08f46b3503d8b0240f47134779824a048c0938778a55b1a5438d50838142420a82fc01320bd4aae6b6827a9ee33c8417f4f0783523dc478340ed81da09e28d2c65d23494aa6327864b0e354a9e5b38ad70cbe2d92952c2bd25470a3c0b85233845608b446450218c8a190c38d4ea184721cac91983da9c37162433c4ccd9bd61b942f3839c8c7f08e470d462582c6059473340df81be3332279c731047a0f6c3e388550d021ac43e5881b0a7e1ab40bd8ea106da1a04398823d08de189440083db0f8e1f0c3b988050f1a43f47ec8fc50c7e13cc094804d20413a861b68ea0a5431a44347856a8c63182c2398630a53f0b047b24ebd84723af294ec23901b21cbc30584731ad545d634f9174a5371a4c36152998d264a5e2038879044a11a294ac23900d63af675e81029d433ee47508de08d5b05ec340872b07b61f1c3b9880510aa43f47e284ad0d594a4e750925ea51b1cb49465291880e3e92947c70b0c654a3611d84750a7d4a2e1b68de0a5131a4c2765287893214320cec36103394a16399928388ee1512940c5a50e3549fe66a830f18d9002e31c800aa4fb1ccc2a4527b8046399c02a82e4a4f308e46e550ef89aa43bc2665277875e0ee458a4a5f84720f6252dcebd02011abe11c86ae87570eac52f8a550746296a52fc3b5074a2b021d5ca5f07562b2a93ad263194549ae9358ca519b212d45f952738b66429a7f1c4731fc5332e6658ca709562fd28e6d1cd1b7945d60c68f891b6a01848ba4ec18e1e1c543614161847a3b020adc7330a95000e0b0800302b52d0e2bd85610bb238342e54b1383a6075c5f24a218b0617f24f3c9e716260ecc5a149eb935228ac1d98a2093bf277c4f5522f846648ba8ebc69723ad2d263938b48a3871a548e151b98d2e46e2778c6111de1494e3998ea6a2ff1a7c8bf40618b5201827b9c6291ee5368e1f38da2a0970adc8254e31a4a638c2762cec52319300e6019271a4e649c459f527386d60dbc4bd50d3a1a60fc2938c369132549be5318a6b08de29b2281cea107a507261108508813f027c28181c8a4db2cd41dd89f4a26f00bc89b526ba4d62fe42578be6a4d712cc2588caaa4d308bc685526781ca045274ec72d1d3a18c2932c4b712dd342e685925e8c571cb4315853c987b2e7c61e8c84943b24f45128355143949762d0845f0c3d372e75f8d0b9d5a4972027c04f1b9530265b18b6108de2d52601c93d14720db45124c01980230242548c029a07168c13b4cfd99fa12d42558d0a99fb340c2568cfca4c7335425a8bf097df2fac5f98be721122fba831c01320c549862d986aea15b2e9466882811865118e39690ac819f118c0674abb806212d455d49058ca62412878ccd3195e33446608cb90c5243c260fc5e10c3d24be4978c1e9d8b1cb474d4eb18e5e3ac4762520b8a2a2d7a6acc23506da497a60fd20b1ab11abe39586af07b5306660f84a91831497e39783daa4bb1cbc318525b999e328c65c90891991496611a81989d833b046f052579902495666886a919a93a8e3968ea29d8708f43988ec28c5b1cbc31644db8d02136a929c3e707ca10c2928c3e707ca10b2927c13f09a1493614e81bb07920e72925c6d50356146c27a52498aba0c0a923c1350ca949167ce8532a41f070490752438a661352920c581170d116e2ef845b088d48fe88d8213070d3e1e32e851d1f0d48f62948e9ea4770ebc5885057876e303a357d0570d5d48e682b916491e3241c1e288f0811b0d9c340817b011948de027826296330ee458c47058a461c1291ac21d0a910eb61d683af13e13b3e2948ece8f070f143c151e7a3ce2d02919d0571f6d48c61bb8c04a45f08d411588d6a45b19d4612522b8bae17f2914c23d0a7d489e0dd83c907352c661d78b18a44b101c7c44905827e1272467d225119e24141b388c6919f0d841b188cea44b2b84478836d1189488e42a92218f1a1bac355521f88ea2cf246ec8dd07720efc46a48dd91ba0edc47d5153845605348a9521d826a)) (q (ReplayFast.packedGroup 6 0x210630688409d3311cc74c43ef805e0fba7f1c3bf1fc548a611e92e29aab1cac6aa51a7837e48a2897c579225d232e11e88caa2fb08e492f516b850e4aba0e0c1c1250d399e00a8e66a2d3146c8d3509f86a245aa6aac36d1aa91c16115870485f31a6417c4f9986c245f27adc36722d10eb61d183ac9d733a5c7ad4df99926128c645463d9d7237e416c43878a363e6214bc38707120a5c31e463f8e4a18fa75ec0d91d793ab63168ead213d4d5611a83691d414d4e06c9260a6a30dac2d98ea09d9f3b3c294870f1d3d224e11c8892a6170ea452f529586d24a52949c51b0abd065e119806b032d49863958ebca4a3090429682028dff1a541ba46fd8dfe1c0437e4b4f829e054c4e44a0994122d3a914c2f5073d001631d80050cd1488e3058ea0900746ec4018fd8a37b25842f98964a14b07ec04b8ee09cdb130c73641598062056284ec47511c9417634885aa82b305641f9501f8e4a42741ea4c1d87722802027c597009d2c4e5898c1ca0332b241d68b10a01314dc2834fab9f560ee41db8a069f572bbc1df89ca9f0f06545d24f4191860f4a750c72f21493a6e00a866d0cde3f7a741c235252643f2739c57907e5058639881609c0b17241494cfd8e6646f250dc1ab20b9278e34a83468cc319841b18ea08da71b4c368855691830dac93048bb8dae08f47c3473b8e7601c245cc23524bd22de11b8e82916308fc0619266915f08ec67e48a582f643f244ec23b1ce5225e1d98a1a912b184480f48938c164c2a078c64101e1220e277853290831cbc31947ab877e3e6479f8faa8acf406452f41db845e06ac0ed455f8daa1c9437c43e58d2a3f4a179c0ad1e8104b634a834281e304b41bf82f30f5638d2010c5790aea350a00dc1bb072d00562af80150036095a00fc2c71929006e07880210036007c00a888307ca2292078c0f1051a3202200d00913c50fae2998eef07990fa609683ef0fa21f743fe8737087610047fa43e7851209e21f2c361115d03c62af801501e209f412b40f1a4a20f9c1f2843107d222e42e485ad08da22ec078872707d6159c460863319a62104911883c81e31834305889d01e222c21f5c67d0d020fac45b488d8aee0ae42fa8dbb108921f6702807090f7197c66a43e987ce0f94218925107d222bc43e836111190fa62d68897115e0fa443d935104724b8c23b889487d3225c457872f08da0fa423e8893112a182c74d9228a6a3224c853887aa46f165c91b43e987ce0fa423c8464a69f07f42684f4384663d0a6b5c72701b211cc30585b31ad51e1e0bc87871f3146ce11b91b2a69b182c75140f18c3a0f9c1f480f108d54d2e110821d040935066ae8d410952358a9a4c21b0a9136960788da4a0130efc4e249e3938a278c80453478a4627ea7c3c3a91f0d491692285369cef0f2473b52178386485a9a2c4fb0dd14d0e121815aa683175c2ec871a9f7305e41ae8fb8a36b02448da519fa11a14ca81fc559207d27b633189ec9ea739142b585dd05c527b628e8f529263467c498815512c125de4f0897713d94cfe79a823f044e046c05c8d88a67b175c2ee8ebaa677369c9794f079f0247dc78350358ab640d28d5cf7b25e545ee09f8db49e0f17ec17049818e663b424b6c96d13020d541a78ace9def123c597c1872649026604c809b0bd125ce4c283af12e526064b0834d130128267c085fa93db24c44f68ef7141125de4bb8af716a245f44d149779e0e2b14597917b12ed2c761e28b1ca2ab46ac49e4afd891e134255cd0c122a925b655c896d06c22bf299cc2bd1c9916962d28693082d4cde1468feea66b14dc299933389f213427d9cfb30a6d483e9078532a63b159498e51b787ce10348db533180620fc2997c0e701c2112a845c5730b26422a0b7c0bd02dd49ee15f90e480130dfc004829aa22f445c93d532d8e664cae34986caa6530394172532782d62fca992c69309d5423e34f908ea1b7436c892475d8eba390a991c40708f24b12990c2a5263f1b941cf531d8542391a979d2f31cd14216226931921094c6e2f184ff08994c668418e97089147ae04d845d0891365e27c849c887b0364117925f214e1f2c8f587c910861f2c3fc87690e5e08e4318860b01b215bc22a81010ba202b405385f91b2e10f298bc3551a154b562ad92d49e670d5479949d9899205aa4e2c9c513c60eb44ec53158af617f2897c4af225d4c4e1858ae0a6233c84182530f894205ac935530d8aba17f2985c4731b954c2626a911f09a14c1e0e084930a0d4a3e2c383fa84233114630837f18e9041611f820481ff03fc10881048d631c9c3e387c910aa210c94786b0a60b05e43c25303931e037606e89869fc71c940d5851b1e813d1606c8fe29d3308e429ec0d91d3243ca27bc53d1e8a13da980c57320854bfe2ac85630cf11ebe1d787ae85570aac04ec09901394bf634a86caa54f1834795c72d251a11d474d4cfd8e5a4a3423a8f2a980333f460051cf8ac2159418191cea35b46b4570836f142d46b61b283671471469695391a52359220e4418022a5f74bec8d88992a5f70d8c1b6895a9e9b08d47a646ad846a1ab297cc97b15f20d3c56445c58b7e17142b55189a312089a52ccf5f015d0e961d28a71075229621d2c3bd074a2caa97bc3eb09d6089c09a8fd09acb15dc2b985791ac938560178e1486f315ec1bc85fca337) (ReplayFast.packedGroup 6 0x46cc5a054039b5a04e426853df8ac2105a822c28120893dde93a92eb199d1e7e0c58d890b35114e2ea808f08a61e7c7bb4c3f809a012c61f404f87be013a1c9c39327bd24ce64c8ba1050230ba350cc45190e0adc63a459b8b361a821d8c84f12650e9615983a516220ec45a05401a23e2bfa4f8c3b507820f0c4f853ff8ae615bc65453fd82c6452e7e8913298f3452c63c4b0996c2379c59a47ff96121ffa9fdc69906894fe634c8348a7ef446471953f5896a41aa9f9c4e10e354fc624784e8a3531b94370935a9dbb01d476e4923a352248c0aa8948922f0e7c37089168afb15f48108672a7df15fc78d53ed8b3e4aaa9f5d021255213429f4c57f1c651b1e38c87130d8d45ee8bd8dbca7cf437c27553e38dc20e7a1c8c71527c50aae1c882aaa7cb480c3614dfb817237ea9f1c5e90d314f866c48376a7bf089c09b8f20a2af1b9c8ab53dd8b121b229edc5ab0ad54f6604880cc8f0705343c153d79cd609ea8d9cac912f646cc59f53d1a7a23c829ead0211c5909ce6b68272a7a708fc10153d1867e0cec14953cf8e2a0e3c1a451df807e477a9e6c1110212089a13cd08f1f921aca02cc2e105c6016413c53cb927a26ac0a68a16a793483c0115063a0c61b3213cce5d04f11a5e6e98696a78f12c460a53c5982a12d46a353c38282008a9e0c5d90dc215aa793cf270d3615aa9dfc40d0b5527b611b89ec918f08dc46349178dca15aa48ac91508de245a611cc23176d4ef601d913ea77704e44174b0996120d7457c46998d3a1a642b553b98dc6071428546178c36185c95091448bc7178c38d53b78d6e1af438d53b58bba15aa47bc90911ed4e960a08e6683df3e8c0f781e527494ece146828f08694ec689d91389a430f7c1f08d20a75f16142ff4c23832a308a804ce69086114c68048530a75b089c6c492aa840b088c10f8204a7571c5438786c4a75307d40f582268a4b1bcc29253a79d2e11fa9d2c18f044d4e8e0998f2085f70bec2b553a188d611fa9cfc25b1f854e760098f20a08b012c2c99044a737024406453998266008a815c6ef0dea32727ffc587097a3ffa725ce4b20554e5e0e28508a72b028c0115393854a17a2282c6e30a094e462b082b0995b05041ce82fe87c70f7c1f18cac9ca74a84729538f999e4e363778cd49e433c84180538b8dc6142a840c8711d8e381a3adc02d0eb642029c4c1bf00454e1e2bd900e9fbb151c2a2821d1fb92c261aa836d1611378e8af8de325154dd68468904a28f08fc7d4481582a60d8439883b710293c2615481c31e120b8a712c7110a91363609f865320d9309e0159374984315c46c64c1b8566366a178c31105e1203625a880d1c4a39ca60cc4eb030e05b260acc19183630842578c149837128c2528c1a98333064613509b8316059488841e1845e0d840f04449889611242f185089bbf04446ef505b844e3cd46d850498982416a738d2a9228d394e90186c69b47078c6d846698ae219a484d85b6838f394c9ab85e7014200f46f58eaf227e17ec9978fd5038e08fc6d18fa482bf04940e6815e89e70db427945cb885a16742e54da98af239c2193c63b064e0bc46d49048a70b0afc872855b1c514e0e15f8e2aa703158c33b537f851e38ba9bec28f06f53de60078f78a18f0ae486347f38ee21fca738c3111ce14dee2bf82891c110f9e2cf83e6a6f3167420b5377806a059a9bac0fd1ec141ae6dc803120d5438611a90e096ff11cc5bf5373846a263a9b8d2fb167e25ec1b38ac88a272ce42898b40a6df203c2924b71a6de14742888b70a6df2d9c2898b5ea6db05ec45b520b8a42280428989f8a0832654289898c8a4314542908b709d5b08f46e549299252147c905492993f214444fa436b86d616cc756484f909e24a41d4892a89bb1a3426e4ad180222b42335c57f2081002631d85750de2174c335884b1b3a1ea4004536b8b163c6a9b4c4bf219d1a5e34b818709d13bbe6e98eeea3d347a456e53678eaa401a7fec78f0e7a41cc1928ffca1c305ec87053658daa146c80f438783560e1a9b1c23b02014d8626184349017146c4054fdb8e663f6a9afc7cb10364a328b2c68106ce45929aec14d17e1126636f84991b0d124e24981630999016e02f805aa6b7170c2de856aa6b302b476f53578142179c15640ef81de008a99fc217033d4c7605f91389d27031405e818a901706ac749820d101513de0d5823109ed3a3e23a823b1d1d41061478e088d2f139c7c486970601100e8208402891304a4244530b8e321c4c36252e3897639628c7c5270a9208747ce50a982a60d840bd918f07a516ee87a810302020134013808700e242a405a45b9808204d425f816c8a9b16ec2a685b8a503168494052399b42411a7a9c36324723f9a00ac0151ea54b6600a933e9f0700547c152af802a4c722e2c0150b894a8600a92d88dc7005437141c5802a0712312c0150c4937ee00a8dfa9e6b005479a5203802a4a8277ac0151de93ce600a8f389e6f005479b50f7802a480a7efc01521ed166600a85988cf7005433d4fd1802a3f4277fc0151fbd377e00a8dde9c8b00547224eeb802a3baa723c0151c8d219600a8864841700541054d89802a36220c5c015031501ce00a807280470054011456b802a15aa37ec3bf10163bfc37e5117802a01ec88b811aa1bb05ec86e52938e4a4c2a943c3bf2525)))) (q (q (ReplayFast.packedGroup 6 0x1084212842908fe114443a8eb716b24cdc2b6855b0aba0dd48a2869522c211ac8ed844d03e213bc8978525194e32cc61b8dc707d9149629283ed193e329465488110dea4dbc3f145258fa21f5c39c880f102232d42928cb0a25f32746458c99192e2f0464692e7225d3b5e8cd8ed7178544a67848c44a1af0d4c6404ff79b0e0f3276bd19b06ea015c2108f89069610942148e5f08da019401b933700fe4514a26927500a211fc2359017261213442b2843f093d39e65aa872f1d7939de91794489c9719d466a4be98ae63fdc01790d680af330402b92bd17d201ec5ac4be980ae50a25e1c03716b338045abd3dd1d6d0d7e1b2835f12f52b9e99984d4940b19e42f1d1dd2041177e2ef85e291b7281446d84751405276e2ad844a88e311c45ab40579d520dec02b93432579015e717805692ef2fa465a83191919046e5e18031005e2ee2058c5d31c95015e1ba837b257a476403d91290856015c34a834b0162019443a90951d6e4cdc2ad8ec10d864cbc38e811b25b208a45738143212e514c0b5834923f236d4265916b059e39e4287829512ee276c6b84ae7a4ea4cd426a898913ea4bac56b8ae5829a2fca484c62919a511c6484891108e22d62569ca2d146e11cc46f48f795aa2b7c2378adc8bef2b9c57288f688cb08fc73b4427a5aa217a20ed2d70bee0b72058d2bd01622b4c20e8465084e43c2569cad30162160c20e85fd0bba114a569c0b10b064af476b85fc878f0f1c1dd8ad281634af407a8bc71972021c7548ca3178e00bc668857307e21f6c3af80b1056621d2a29c13526ed51469b88c80a49f04cc92752bd806e380471792bc832f1dcc0cb544f8bca17849db544da28a1ccc3648ec1255a0dd2a25c35f06ca25f2a24c14d22d1511e464899108ea263aa22c69526814d6656f88f308ea2b7299ec6bd26b13b5e2b0933d1dad40a67839028a793071428580a32791510e5118a25075228ea95ed2bd00fd2d5e4878b5708e62dca84eca6d213a29aa814d083259640a2a20ca6f128e29746f18a6aa87f32545e38ca318da33545f881d11019371e6e390c4a87b325415d8bc69abf128c6af449189221412a1dcc8917c612d463b4a1d93c60d4e1a98a1ca873369423f543796c2242c23a8b62a26f335465184af199d27a65df8c8918ee44dc63049dd93ba281c1d489e896ff11d45bf4ca1952e2d8c59a8b03255e26225e2cbc519210b9672282e497872f0c0168be6978b2f145f681d1194150d64fe89f308de27ea137c26f0cf546564fe8b3d16e646545bd4ca1994231a4663880d17d950ce5b28a2f0b662d8a73fc0551fd6039473f54318d323bd2a17d0a713e54c362b2930c9cbf004c72f542d89aa1344293849ea77b01842d48eb8a75f325486eccd506322fc280bcb3516c22d7486e89889b3320ac6cc9016a6b31adc9a092a08bab17542015317843a08026efc1091bbd0c9e18b83268a2b0eec9ac44f78a2a13da004c30f0011286e1178a1aa0731c7c81c4ab983f22ae2957c235262d27c68f28a52936727c44d9480d806220320afc02d02bd124e2958492a18f156c9574f09805e431a439c2bf277908c611888729d670b049d740e981d23c2236fc4731d65070636f81c0a40f13e425b855b089a00742ae849c855f0e2c2ae82bd0ab6481c1574567845a159a3c3c22b0f0d10f6239843c84c3091c1304f6180563d8281cc35d207122362e9888ca62f183498b52b784924ada179c3bb05e524c625089308ebb0ae43ae4b438bae2d0aa15ca25127a0d8450b542998063202229ccaf18a2330465c8453186549c659f8b410cba2cd249fd271127d413e019904f00fd0bee0df82faa8333254694ccd318da33540048c509a33134426a852b093d30366948d19096a30326e7c64928310d4e6e783528f0708ac3c153c79b120d126b9c50d0a1612dc29b4d3f807e35ca253c4a7278e34fa49fca43144e0db449f51b3968e0f144f444fd8a6e14cc27e84d09f33469466a4b4996923e626bacd7523654b8e28692e32715509e28684b7271550961b38b44a8470d8c1b0899aa3f30af48fc542185460e7a17dc2fb0739276e4ed89dea83f2cfc32f8b4086a725ec1a98968a83b06fc9e653c58c92386a9ced39d04ad438e00e81c321c5406650b83b9147509fe617827f1931276e4ed9018a3632ddc4fd8e1916c10f5e39283d6963b3cfc0d042fb854a0bec1cd43ad875a2c722cdc59b0e353c9e0c584ea9c6f0afc71b8e1a9a8f08dc4bd4b2993fe2df43be8b2892cf351c9e289671829298629c8a6093d710044f54a61a5d6147428f8a0094a30db48d849b79e4e1c6a4d8ca57136229424d9c9b7136629829ecc11b25b24f62a0dd21905f950663238140a82f35b413b5415817202fc0115413a1be451a1c7c38f2201451e1e89147079550461e88c7493630efc4d8540f86d205824dbc3b9076e26da85bd0b707b10f5639583d4a81b29ac7618a5c84eb397413a540b8daa407a854c235215150262b8904485ef0bdc1ba4a598442028c6c443ef805e29641f7540793e2271c1de89d0a80b0e740df8f2107314fc66c48023044e04ec1a450418dfe1b0a5b7c301224d292e820898e92532cd47618b608a3324a45b78b610a3227ea523c51f145d291652589451456291452386ad86da1ab20c3c18727e14efe34d93bea69f14cc9a7852ea367) (q (ReplayFast.packedGroup 6 0x26dc25784a4936f357c6a2451195b6144456e43af95860ebc1dc83a31661256638889b692af255c4b283a912b12b0e5618acc9fef42344828399072e193c8c04e558c1a342a09ec2091caa433204fc13d013d3fae57189c907662afa69dcd3b1f570bfc8ee8f709a770e74a02822323ba32d25a1cb432629042e35b810a936f1c5438c89b6894b129469d4f87a6ea40421cac0a1072a0ac2548ca7b15220d9c4a54ce583da4e6a5a5c1f503d646d22facb4b0be92d164fa8ad716ce2d7c7488b60961b1b8c2864afb94ba0584535435186a233941b1834d161921f6015804b10f90d466728afb06a22d12791ca61268e2dda21fc43f0d3133965708acb06ae2ada5fdcce5062e0c2c5fd4ce598260c246724d6b9e4635ac4cd4c159782324407e8ba093373c8c60a42aba35e0aaa4bec99b12fa0d8c4ae4ee18afe38a222ec45d044d345e5a08b0b06aa2652527ca4f14b934565a0816116ed344e68a8d170de6344a76bc725216d39fe64e8c9b0dde325a73dcbb901fa2fb2731cbf717be0ae45dc4e5f814240a2478c1fb1dc1237691c90c491af237447888d6969736ec1f84a59a0322892523c22514b1267e10f86250405257e4af8a47133e25fa523c36706c22d2a4afcae1159a0db44af499f86c6267a1d2c3a5227929060b181e300b6008a513c3c3076a2d02270c4d109c613824d6c9ad144e29045238de69caf031405e8ef49b8f2b9c7034d97825a0d4a027c6390252013a6b5c2a50ad5213e01d8e008763455c29943a7909e0ec44c283a712f135863f88c5c94c729b45c58a629aaf26446a8c8c908e6261a697c9f5015a242a694c4d1285a46847384d259cba505a65ad219060132ce20f93a098bb32047c38bf0983b1a641a34c159e2615aa270c4d109aa138492245e58d320d0a036c02b00d917869ad85e10bca1aea5e1d16f16792e2e03582331ad52d665ac94289713164c86d4b8588f24a425acc17104a61b225abcd6d1da901766da8d8509ce13a42d3805c8c5f17cc3174b2b8c1a3a8a09dc13b073927ae90c83028b673c846e98133099d01d64f589e116ae16cc03a4b1ba4762d02561cac307522bd258bc3a307722caa03ac07516360ecc5a94b159f5646cc565410d8d7a408408649dd9faa3fda4dec9bd13ba2d1c1d98b14875f2c5c1d78b4c96af27ac4f085b31cad2b466978d2d0c5234924f7d1b1131d26f64ee83bf074e2cb249dc4731d7924d64808473166521d6237934c858b183430589bc83e7355c62e8d5101e233a20f4cb3516ce0ee456b41c782aa054c496410f80fe2b244e483bf15c5043637493b680ff01fc5a083c513c901fe1db8c1c80eb395c4f7405584424c5a01acea90069014690784cc806b00d45e1919a806b466c1ba869500a200d4083810d00ea0154019887501764fc2029c6e30a1101468cd8b57006a2b4401980c700fe466c029893500a2397c02a810f266e0afc7608fa706ea1a541a492491d6d06166488cc718d231340048cc4821f07cc0f4822680ab00d4019805500fe043408381851dd6466c08781c7230a3fac73f8d851f4a0b142fd8035021e43c20e3c37500aa00d4019807f030a3bac0868107027202ec087833d1eea42140e38e2f085517fe760920e838f4cec0304185a33600d4019805500fe043c0c2842b12761b248b390130b0e2d6473f81c70bfe00d4087810708d243c25acd19b00aa24ec8b38035006601fc0878107030a11a421592d90c023abc878493b806a00cc02a807f021e041c086893b06e90616083810d021e01540198d8500c22d6419e818522ce445a5acc0610122089c01181bf027a46aa594ccc1121233421c8c7190721290e2ac8e7a93d30c0c8ee910092cf2f9464e89458622318a4a0cd2919a60adc628493b867a4f6249ccbe5191632744068c62926b413c01a44a792ce305425984a692431ccc33a477d8e664bf2292c37b06ea1ccc1f7c6950d8501ee4a0807b1241044ea2792a080f724d449c877d1289015e1af8b58806b00d400e801100f605b4250937703962b4402b80f5084a0204089407b80f6435c1f7807b006a2b4402b847d084210a4212846d00ca3e247f7927524ae1b245c48b851716266c5708a430e5a05eca258e8087df01ec01a8ad100ae11f4214842501c211b41f78525094201ec01a8057084210a4212801d23720c047f792570d9227a48d689928a4b01ec02b803515a211f42108429084a03842368f8907df3fbc00e92570d92134426a8ae110ea3adc2ae8d19093e13e490b8b2916e901ee01a8ad100ae01ec00e801102da4ddc25080f5084a02040e58113978e0fbc651407b9fde01ea085d34110bd01ee1bd837500ae00d42108f8906962b4423e84290226109400e846d00ca49d443a8eb70aba01ec80b8ec11f12038400e80170022134426a849f266a24ec9e48339057a50fa03dd2751a32405a01ac52500ae01d403d80350226042c6d6802280f701ec212805680f73fbc03d4cb1a23e15946cb407ba4ea01ec8cd80570a4a11b40328429084211f4364834b06ea3e2480b49e98fc627a264fcbf519ba0c446384b5992b60da4564481189a2135498484f9217501ee292805700f601d408581131fde134409c8022901f14cc87747e397c632241888c608a4b3b5c01a807f00a2014c02290952336398c72f93771f9e072c2508d6100ae) (ReplayFast.packedGroup 6 0x32fc142837705960b24146930d15e6405c7d688d695e70c94579813d19c5440678987970436088c0e1833b00c64fc2878cc170045405e9d7901695e7106423f845115e5405e9ac8cc08cd319a431c863b18d53f7680b84b71fb9405e27384e90e2245b26c9cc3319a241cc5d24cbf92de001265cc4191f11002e0059098996f106480b847e801719ac0054c69a1a2440246bd10b11ae3252609cc1319710b6e13382da8cf7099c33d400b859200142c185fd0bba1764986804121e200142c185fd0bba1e5c02083fb050a173485e903f26d248fc282922b09420acc2f582cb196e002c1d68d791f9e4494233847118d2331a005cd93193232746178c971926323c2c98571001532de1bb8a4706921c4465b8ddb09e132de88f8d7909e131a66348cb7197e3134078c30f01e12bce5d28cd118662bcc657511fa23e449620c93a0a23f119c88bc471198144060b383cd02624c7a878d0d11f4e433283ad04d209f058c4324cb998a2325465c8c6d01e23322278cc9519722f1c6678cc903ae13c2821d14520b94066009906d0ac641d2801ce4705be088c9f14e498b2639227fbc08704c139262b98e489f6b514c2654fb3875a32527afc0eb08d134a626a84770a82150c2938d289b671a0c0bc8db2838b07145864f55853e2ff2002c0051b1b0a3401a49cf9b1a273a76dd2ef040101f603e80349cb31b341d64d8d9372271c49292af138534862658d21093d34d67238edb17f934c65c68473170519c625c8670948307b45204b439af235fc0314005800a2d0c14780049a43487426a4945928a34c4612830d19d92ff673382de85b70b6c33d494597fa0c644a24bfd97fa0c3c6074d19a8063462609d27f19292b0e9548ac2800b0b24002497395aa2b7c4798893159100164bc80048c6b2e8464c8c2f050225ca002c2cb000a18d2079cff715fd0016609824d0b0a3acc00285eb261a17f472385d919c63e9c0798d1f88fa046247acf5f224903ce09e834b086a11b423b80f311ea3252079d13724ea35140b68019025e03cc0f8413d84823f3c6ed852d0279338e0878c94987f135426581351c81304e4bc8c12895f12bc56b4c13800a0a142924c118486499a31ac5250009152e31a854a894733242518ca2981744ec8279138800b0b040024bb3959248a456e400585960012366c0390d9a4344098839692f34c3481f8979084d2ec6366904d025e04c49e64a81a77a2a025ccc03f204a3faa5cac03f1e952a0672385631d71271658a83ad1fee129a2eacd21193a32645d08c4718c630bc6468c8f0ae230fc124863b0b2617524b9cc991742322c5c48c2e8e931a6411440b38166401a13dc74920e508a684b8e41025e0d22085c27b06e609da002c10b084e0014164913b021608a49d88f991d820e741d68f550a6e4bac64b42298592161401f816b02da4b2409a8d3d0a5d042e085822909a2001416493b109aa14cc89d85850bfa3c4c2ec8fb3201e143c250915101ea27141a58871075a2a043518ce304fa09341428fd1279201145ca8b9912e6346a5cccbb31a6a4c0468f4973806215e473990430fa62e644b98bb0972b304c6058c11172a15c48214ce386ea1a546c68348950334c46078ce3062235d456e4229800a44ec2c2803f27fa042c0b38135099634f42994005800a109c1148005059249d49d78ad6845300142c2803f02da04c409a900f1a7a14bc92d4005800a042e81f930d12f1001600289c5059216142f5834b02164c342fe85d91f4e13440e58871127210d4218846d08fe101c68c8fb504522a02085c005086a10c423f840b20310016002810b0b0a490481a837b06ee403c34c824d050a400a2ffd03527f20dda002c5ff000a093426884d509fa3962002c4d109aa1284164837b06ea1a8c192919f075a21c464c8c8b193a318c4b38571000936362c28257001e13446c6833d207e21822ffc585007e409484b8167025e04d4265900f21e217fc1bb50f186921c5490749c58b0a27149158ebaa1770b7c11182252749271616490bb0b0a271481f930d002a43be111821f0401271612289c4a1771614812922b05c142de80d843088c310d423084309eef14dc7bb49c5938a10d2842c61705c1413e0b181652295042e35e810a9cb310d42188e5908fd40a6760839e91eb12bc47a4feb85c2391c16f87190e2e399c09992469c4f185c73382e28137026c2ed49e79a8a05b46c481330691271693393a692f34cf471342c58c1618344f382c5077e2a9a09ecd7f027a1c4485849738e7a3082200c97307460ee44bc43ad9fd6271420083ac9b0336046e984cca03305940b18f3508b1405e075846a9abf194c26548238c1a208a598c57916612a0668a8a811abd400e52383489cb33ecc22c4a8187722a02077cadd02c22b22075c0eb01dd39567bc84169b4348649884d5f967a2a3c5958b3a950305845404af3a0e6368483c4a8195e6395454045018e2616aa22ec50108b9351600890028c9f193c9a24ac3a57613ec9f98ac29a8308e46854d3da07e29fe8078b0c88b3102c2308459272923d647a8acb14fe2bb411c8e549a6f4c3423f88791cb1316e7c58d830ca23e9a5a3cd8906911ac635888b8966302146134b2d87320e5c3879348959b006483a4ac3a55239624dbcce718b634f40788d36894b12946a044afa4ee2d1c1d18b2c894b))) (q (q (ReplayFast.packedGroup 6 0x1e5c1d6813c80a3002c213800b207a25e403d85c90b0217f42ec930d207e4ed480784a10bd60b2c126805103963f3c02a8209154a06e409d90b90d2a5114804921502421c7412d8bbb08da09fc62e8c99191605645f2427f98ba10043d041b98b9209fc0dc93d700ee3812028c07b049a0b2c005903d0b9216042fe85d9261a40fc9da900f12f20fa409d8695288a4434878877d217221c402843e9a07a17242c0930d207e4ed42fe900f245617ac3cb83ad04fe4f5c702807707d24ee409ecd2b09c204f44b98c7517ca0c2463143e9a07a40fc2e48581201e4c349da827f27ae381403b85fd0f2e0eb42e6922b094244b40dc8cfd027a169468d811b18c6323c6498c8d1782092c04383e884ff1a5489242778992433a076d03d001501ee0058427001625e41608fef0b0238bc03d903d04ae003c13b92a10bae176435d80ed086909de2b18e4704e239f203dc00b0b02095c009800f1c5e38241658fef058225e481f82770b0248ac2fe903d084e176462e827f00f61ccca2290d684ff160402a8aa513c642e41a9821112e901ee35d8c5d086a10c4236847f080e203c84683ad00f609fc63a40eda61a40fc9da80ed1d2e1df423f41b98972071429980550372235a280c7110a0125e64bc800a96471b5c36a8b2295030d0c4aa49ef8b5210c246bcf35278517de1d68d2a89c3148490589fa874f0e5c833938884ab29844f78b3a82b71c6c2d586e280b32b246b38adc802b2e9466a8cd11946345432f90da8017331c2fb85bd0b9215ec00a82b3261a4c54915900f276a016400583a71f9e3f4c960815b027a1a5401a821b1e26095427090bd18ba3282270c03511ad0e9e2fb85c91c5e17dc2e490950bee172402c857b0b7a4c349da9315002a10b41d384d5001609542ec82b304ae004c27088d786a62cc2270c4d10d2a235c2708533150242348e748d780aa3e9c438906e874f172470540598bee4c542ec857b0b7a4c349da922b0b9200542118005074e3f4c39986930d2a01647058d28874f10a42bd85bd261a4ed480793150b92447c89c8223043e08945ab8f1313c60954705820118ba0e9c363c35318e917de00586c8802b002c00a44b395ba2b5c28e8ae2802b00543638b7f0d9215ec46b92c10bee3d6410484b28bef3adc2fb48d7884610a42fb46c796fe42622fbc31324ea31744ae4015a61a40fc00a8fd30e662dfc36486c70d2a15ec9c3813d01da4ed42fb88d71da200d429a8c5d211a32861d38d571921235e2f5846d084649d465045f796fe382c3644599a6f210b200ad03f261a14bc83f85371a6e44f4364857b0b9216649da8d3d196625bc12a90ef002a119c46b85f6996714dc986859919660b2c8774d37a0fe14bc81f930d227a1b242bd85991a7a38dc69b9299222d34de986911f044a34da89ed3870d91394e90186cb0b7a394a0acc57302b144e620f94389427284c50c83a9142943c617a90f0837343bc0dc5009948e278a5bfc5c90d9115a65bf90b48a4314842b4438f8e1e0e3a004c2b7001124d634d89348c9f176432743958bce0e52232c0c308c90fa61ef83e89aeb4dc46ba42978e0e0a5a7c3c71f24413d7e38893d09c6f1b8c971440387be100a6d1c6e3284d2dfe1638e3691b7086c6d1438f8e2e0e3a303c6070c121e2a46bc49b25e23e1a259c4b31626236c46b4919a0120a4a48ac91916fe24522e0c5c10ad5018e20f80628bef0c4c2fb4bbb8512260c21a4aa5a7823e9a4b1c40b1ebd075e3058aa483ab2ffc0eb81d517750a66042900712c60a62897c1b9178b05940b1802282770c0409d82fe8bef17dc5e24bff97fe33d40e98bd0966331dc5df8c45173e32245988c7ca24b291c1a2511f8b3232ca885d21f120143e64aa8377190114462888ad6998f331c300501784ca45fa733ce671c8a0b8a503ca0715c123165718ac907522afa3d0cc5d129225843d088c49fb7059c00e93c68b97172c21a49cfa7820e72189c313139d2fee5fd90f89a771c4491a4cc780165142661c30105f60bfa65bc431086a11dc20b4c1592aa31d2609c3ad18e92fe65238340958712ec561430f98ea32241878c6097db09b41a3431397da2fe41898c9c97db0c5418b8be4940f2a441b68948939f31d4644831917c515a62b48b76926b10342734669a102133a2eecb7b08e62d6a2eac9351679114e8f389e4832f1cbc1ed92950f8e085c0cb41b98372028a005c2c9001504f623b8fda8017114c2ea8733027a001400585830bd64b042a48fcd08da108c510821b043e48ac76085dd288a0e741718f71075a0b2c5898967139d175600285830bfa177491f813d08a6002c16582091c5e439c146896f051e0dcc2678dd30f2e0eb42ea8c151626259c46a45d588fe106422885d4827b114c00580050b0648ac2fe930d0bb217745038733288a0b2c1ba827d0e661a8c873896f24ca0a3c09e84a1280a0eb47b88c99193a30bc4b385930cd1281e503800b202d281e16580050b06114c2fe85dd0bb248ac91f800b056638bc8739265140e0dcc86387330a8611dc69d8c12940f44948778a0691af235c6484a078086483c65b40ed8bfa40fc98690c701da0052259cbf119aa12cc66748d797da331c66188d70966281a579cfdf08cd235e66386f31985114e1bd80050b0617f42ee88d70846106c91f828b08a5235e1bd80050016) (ReplayFast.packedGroup 6 0x89c00a843f26d64eca21fc22709f600540618285049e0afc2cd816b0866128401c90d11ef2437c1bb8229183e10fc29984e112e9166e75283770e2208a2113c015007204240888bb111b6089c05c93e089f7005423dc1f9058e418a20ad2cb0a65005614780148757125c29a43a589aa13449f5853309f6122c2cd42ad8486039c23d811c84ab32841e640cf819e3b1a0dec5830009033e2d080ce831f017c0c741058c524112079c4b707f501665be85f316f1005600a900b020a01646cd843480b304147a780f300b2005414280f50186093c15f81bd075a105464841bda11a33341cb839d0e1e1c5c753899b0a664efc33441b781c6039c9ef932e83170eb458d410581e6016400a803b050a09f40848111020a366c12c855d094203d458d83c7017213549d4818b1a31041600a8111021203cc02c82850186093c15f810508fa10647d980c3211a14cc26781391dd6481490683771ba608848a2905d122d041600a82bf018603cc2508059050a09f407a8b1b075a11f484680c3248503ce02c8015050a09f40db8f4f01e6041412a8d9b037909567a7810501ea0afc4b7870281e706dc02c801500760a1413e83ab1b3609642ad81bd0172450c1568255074a03cc0f4425581ea095460684159ae232645f28c2f174232740149408837b09f41e381bc8757029407a80c3057e14d44b7908d075a384c5f28b1b096a32720dec255181a35c44988be4836f016400a803b050a09f41a5896f082a243c12c855d037a24e408292e1036e06ec24e84a70756095249cc3c7261e095607a8b1a837b00ec12c855d0ab609540828d7d036e06f40dd849d094e0eac5dd4255878e0952487c96f050a09f407a80c3057e1c0e4e2926b1635105600a8059082a11f401d8703279a09642ae896f0222042429b852f039602e40c58d89277632d49658aff075624e220ac0c308fa14da02cc059002a448c9d9405980b2005489184d5002a0164719855d0ab6448c163803b022204241e89147079602e40c593bb1faa37ac92d4059802a0b1c8bb4015850a046489d8b09002a302c20a858500b211f420c900f207e243c6d184e1199d10565848015181644ec08c805919ca1052379c6f32056337a673ccd70de2336220acc0b0232454489d8479099e3254142858b0086366c1d682cf0bf61052672c58b050a11f423c8419121e17ec1678d9a882b0a940408dd321023ce48df84151f112dd62708d2a921f14cc25b8da31ae6140438a8b7481030e6c38a8ec12161016607a827d1612128414280151636302c0874015802a013e1648600802b2c2408c913b050a02049e980151b3612dc20c82bd009e2f1a00acb0901020a1413e834b023244ec9e992510a1e0e84236801500b102064878d9b161244ec040837319ca2f1c584890f1b360af425b811908320a14027ccc518a233545f88cd31866332465785d3010a15d40274ce5899e3b046e991f8998f0f7c0268de4998b009c0168b92996715d42b78cdc81030ddc1928285121e366c15e82b3008604648a88419241a0f341be93cf234e008c0408cd318a2364c2e98d910535243e08c847d1612134489d890f06e63b046e98cada3f20f42359c4790d65243e58484d50a1e243a5d1d23717452c2608c847d161132868148376961344ec650811912de4f4c287846d069649d4584425584aa34aa650cd1f194132a62ef932e887f10fc1c84ca192de3dda637d14d0b6d314e56e84b3189b3ad45644bd98c522f6260fd08f1f92105a2dec5bd183e383261cd2cb27222c32615cce91a0a0c1c0f949b79a0234746738307136d2f3e14282bf05bd2ef65f28c930956322a5ddcc93192e322c8448c8e96eb143438b815a969315649c047a18f422eaa598cd651662352c2ba8d48966315bc2b88d4c96372e84617804b19162e849808c98936715d42fc8dbb1b710f1e4d983c680db00ac7eb806c9363157469043c7878e26c23a0c5790e810aae2ae855b05562dba3cbd03f247e1e5a58bc71727b52a967758114920718848c143e991960fa4119890292ff32ac6248c65001232a20a0c225028203aa4bccc2b187230ec0048c2892eb325c66c8cd718de00246294973998a324462682b70309005600a8cd10b2630ca4b1cb171635243e0878d7515ba27ec5ba8b3b1692263a1f4c8cb07d225fa463c7230a7d203e4808801121d1e865cd8ba1175a00245ce47978a0a1382247c01d091e3c9a34bcf890d2d175e2e484348a0f09947c043c7878e501a278cbb9179e0c445de43e98476231a1ebc3bd07ad0ec682f805084ff30ec5ee8311185509de065803919c906e6224850682b3197c538413d8016180209dc00f0032258a005c2c9001503b6461892a80f70ec41e640559c760f32028c03902d9002e00580551ffe01ec076897900a24a7c160824d084e172474d866d1c4e132411182251c7e32b202ac07b01da25e4028800b0582093474b85c90b024c342138e471cce0a1c77b891880a3002c02882770016109c00580ed00a2131c01f82cb0582412403d89790b0240fc80780550d2a4434892813b212d015628285c900aa01dc278813b9af244ba090c4e10bed01569eb829280a30b2c005805100f609347368209058225e47ff923f0b0217ac986903f245617f481e85050bb2172402a8695288a44343be912509c243c42fb40559986)) (q (ReplayFast.packedGroup 6 0x7a2108c185057e3d944aa821113060a448b382e08423061415f8f6512aa38140c282bf1eca25543f880391fe63a5c7948865165e2462004cc45190e318463b8c7f095200220c2ce89057e0b2c16392c30aba06146c1904d03f630341ba83530db60c3c1088ac6862b1e844bf897900560fcc3e8878f20e60c520c2d2c30ab238bc74482bf05960b1c01c81850dd2300c3778861083a413c84b8fda90c300e438a833f073241340fd81e303da02f482786db1f2a505c7f893190c9e258c57146ef8dd2300c0c28325258615b47178e0b006a3a2415f82cb058e02948bf8c3d0dde2e7c6448c87190a30b463b86f120e600ac3ca87d920622912374c1851c163a24364441d80723d2c0b793c6830b061483a818506f61a547178e0b006a00e411480bd148210c20c2c37b0d2a4b0c2ae855b0ab238bc74482bf05960b1c15980391e9605ac0288ff102de40bc4f381fb03c607b400d812f10c23a5c0dc86e9083a1ccc252891508fe061218acc7119b631540048cdc860f0c3c183831519d91bbe5d08c751932327414186a9149228a44708d710e5e3b8c7a28a111d2e28f236dcd1319f633d43778cf885df1b6c1778f62989b2d1c1a480c122a130e6851804b18591a5e34b849a8b3703942cd44b197e212c46674b239646407a615cc4d15b930466328be7062232aa606c1bb18b60e5a605c07d176300541bd4b4b8ba637148284b0989d6105a04ac091012a0ce462d48099012396a57fc63921d5291e39783570d063f848be4391948e0e441a3442782d6030c21382ce959b0c5c9fa410581fa0412419c28f1c011d66042879d0eb220d472180b507664bb22dac56f0b6a20cc6e14a15851a00524d4c9a9078a0efc50a49a9934e0ee44d44a91850a0dea33bcf490cee082c3238f26940f030c08c4951940e2a441b1836112a1276e34a8e571afe278a4e2c0c3169525f64be89c5284650924e2cae106da2b2a4cdc07d24110fa6080936307d124ee8858b3a927330ac69348cb91960f6a062c0c507f524c66438bbf225231da41bc08705851226803883725d910e609480290b221ce43fe86070f1641e4244843901b6115207cc21501f20772494c01520820dea487c0b71901236e2ae8559159a41b23f7cdd31faa3e4a327ccf119e633d48448cee8a97152c3274797842e3be23a8c179069e4b6a3a4c36907b51c0e11a868106da416237dc06b006a2e92358c72f127519a634a8cfc8c9f11dc20392971e7611a22fcc36d0d61176e0b58bf08a9711dc20387130a95169677985a1806a04622cdc035023916662cc843489f712ec7f84495868619242b5405780ae50aa14dc5d30535104e6cb8c02858700bc3f78f1685830b049b98b3a858308f46a342ab9676263c1b08adc84f30d541b08ab484ab1c9437d422799fe3432103c07d1db1079e293848b231e152438a9198837b1c6c19d8f7083171bd42fc4141862244d2078c41309d90336111814080bf135432784d0802b005408c900b00bd02060618600802b017c00a8081201603348488c0b197d033600a805f0102402c86a8f79007e424416085851c82425c89d8005074e3a3409a847d08f206e4090408180be424c00a405f81e21724040805f0869020602f8119002a0204061936a8103017c21a805f023203c402f801502d64d0c2628ec10b7201040b381310a12138486890d506e60334040839b0bed0206161825480bf00540788081037a017c13c820703ce08fc8a890ff220a10c401f82590b4a4bdc0c542078102017c11f8227040d09e6113805f010203c400a85b91d82494c13c84c51d1a41f46a2847913b509e611f8207a276081a113c227010200540f2823f00be499c0de80f106e63b0401f825922a215641559105026a2cbc35942278102005411f805f24ce06f407880411d82089c1fd8f4b02da156c89391af1f45089e02093fc80df01bc3a8907080bf06f4040823f002a00e408488db017236b49e6802300be4dac21841bd810203c41b9801501864824458913b22a20384073859b037a093c11382cf259217ec01f91df1fe230e429742278102030c89d801522a2166c0de896f08da0e840fe803f1fe2129449441bda4a603c2040c0f1002a05ac7bc808108f24dac21885a5007e390412c848f031715643594081802a03c40b58bb11ef2435489d91510316089c14282cf007e093c7209097026a397c0de8c3904f2131404042799c8205ac760920f187d089e0788015176244ec760909723f1062e0788015176244ec0b584a11ef20dcc13e80f518221ccc3618eab1d821a4434784c523e6360c1278e4123f20bec0c541bd81ca4ca424a82e481e30054335822702323e640de84a101e2089c00a827d01ea0a149b58c0b078e2c6a0dec227002a44ec8a881bd220a13ec89941bd87a203c61138015056644ec13c81bd000a42f49b4804108fa11e416492c921aa43442ed82c10f2e34ac6a98d5d1ac633ac0788c5e84f3089c00a8279050a093c7cc8c0b1c82425c23e8c0b1ef245442d083771f92423c35945a1859e302c72f915122763a34983808189c234ac04083ac84f3089c8a8913b002a16840b58d45205e08fc1e490ff06ee0a144b78d3f04f1168600a8227227645442cd82bd049e0a1401f837718d21d222cdd105241213ee0708bc4844f089c3358014887f0e441a44227a016) (ReplayFast.packedGroup 6 0x42474487f127650c1e01d8fd10266109c1d383070ca50e9e072938500763f4409980e3215e430406183a71f65109e072938500763f4409980e3020e039c084821f04464dec21790af2182109c2648434885f10bc183c2c700a30c1c028442fa6f6366c7148559255636f420b842e8dd3041c084842f01ce45ec73446db896a011c1348c868d370acc34d86cd820e04247158d9b051210d234dc2b300763934329c1071c5638a42bf864f942a0a4a31bc2b31dc1184e94784348bff1d9c40c928c8beb021c2e88f6a8b9f3d3487e45cb87c2021c86140eda46648bc0764573809600ac2b9859318dd055e093815685c3174c17045c1a23a1b2a2c6c6a9050641c2134c19504d115a6061820b27a50e2696182ce80bb01749de42f1896a15e483040478aea18ec01485691b722aec37686eb0fa2011c3e942d3806212d42b4414180760afc7e040db807637f404b82ad018d011e4068da904561ea40a081a905e218ec093824b096a00c41ee80db0712174c3c580470b8216348b14047808e022439b40db8d0605e4093824b00620f743de87bf0f761ec442a8219104a250c8c380db0b1a18842e782d30c25170e140908a8b834c1442e91868b3724cc58d45698e8239ca037c04d00dd144ea00926a8a072f9415b8bde896f012c14090a28947172c2bf843488df11bc8af4491a3161e8a247c40d08610e3617e838d1f5604dc87f443f9c82425c097906e839f183416c41cd829a0edc1914123850e00d2024c0850aee309c1ee85d3039e0734013885705c221147b087210fa203dc6ce91210c1a18cc423821902460124974441da40e12dc1fd8011002632c2200c6bd0e690ec632384b90cf10ebe597907a8677166c7424339846a1d22190c013091d09de2b1827681e31a6c07841c38386508218acb870bfd0c3e1e28e7685f31c647af42e18aee17d2146c23f1bf509de2ae849084d30c5c83542638c0211f4005422792c62312108c52724f9082e79b913a83f71a4436541f98e3e1a0c38641ed8b8e17020f1c01506e907864d48a2b14320edc4d741d59aee15ac136830083a307545ff8bd303a2301a0dac0e505c9063e05487368317039477f4185846a0edc28181e082df19bc2e186c882bf0494829815e81930324397872516f5032659e872116810316026901d1ff502f62008956812b088c10f8202807339fc3798ce6801321cc00493ef1c5642bc01c828d0d92514201cc009215e402c82681fb03f207b478d856d27de38ac6cd803904ee417c06480bd050a02541d884a1099610c4271818f064a0c5464a40bd8012320485793ef0d924dc2028cc63193a0c2c63a4019891e1c5438c85e912b100260c2824f001219ac1468019017a05ac028902f03c607b4062812f1b5a11848da40eb8946333a05ec019030a0024142824f057e2f3c74b8b99218e391c0da8223043e191c2b1830f089e23c433a927d02d6031423f84711a9d0066165801919a501163e88ffd0fa50066004866b19a2007c0c28009051a19ac15f82cb058e00641a58377209a128401c81fb017a290462d8c0d1f9e0ebc2188433099212fc23689751d82361c0b08512803315bc14682850cd6093c13e82bf05960b1c1598039064a0dcc72c81fb03da02f47968bc5148243dc07580450032164c131816f0f262e6c5d388350ba6062a00ccd890ade12846148c31186a09242e983df0b221bd410580190bfe25e2105c637106105be16382bf1cb202f401c8a41064a15bc250866b048e164c83987950f221f641ad820b003218dc32983e302de155c2e98c4a8417128415f82cb007207ec0f180bd1b122d1c21f87110e3211249ea84bf12fd05be1ef83fd057e00e42b7866b058e425c00c86370aae174c628401986720cec8669101162e3e9a004d04d04160024462800900320afc163816e8417002400c82bf058e258c0b7c01b041615a2004c0190fe207ec32b8009058e00e40528c75192e322c0b782111fe64dc497c8df913b6413c59a4211858e0b2c63a818504fa02941b088c913221cbc1b0814314be1f1c3d6832105ce0844771894c8423326c2bb8d6f1d524dec5d0887d185d05be53e88f315be2b2406b872f1e8a3b7c56a846d26b24a147d6867480330b2c163801918ea326c64e816f18c60c2c82681fb192e40ac571416f830a093c15f82c700724b7c0b78133030a00e47c5830305f202f486a4019807200647a58019041704cc0c2803904163e2c18183ad017a0be2105c185049e0afc163803902df425c0f180bd18b6413c789943080330afc163801900361b3200cc2c705960afc00c84a1060e250200cc2c7060e00645608acb07522bba00cc185049e0eb40fd80c5226d002616382bf0012089c8264009857e3a5c1688185049e09f416382b3007200247f590c71c8e0b845fe81b50c8e082c2b1801902620c3c227816f188e323c617882b0f361e448238c8d1e4e48420b7c009057e061412780391a6a0eb415f8039030a093c1088fea8013061415f8f651d2e093c16582c700720a2414382691e9605ac0288ff102de07ec0f180c5025e11241878bbb083a255433a80091911107674b8431264a39a2187c6e30a1a4294284422783da07ec01c904f1e5a2ff2108c0391fe60afc74b82c703f6078c05e81b90fe21124108830f209e089a187c7f117fa058c113c64f044e))))) (q (q (q (ReplayFast.packedGroup 6 0xb7616e8d248a0b0dd464044e794a6251c5358a5d06c20582179c5911861079e28a821505e507260f38711039112462738d3b09d1072638781c882d304d40b444418b4a002a213c491104d0d461a8855687cf0bac3688f8486a318343ef873d1ff216dc6f98ef085cb0d4c8378c0285bf047c7618bc285b727c456f42699f5227aa133d17d23c243ca118c23914b504ee8c890f2817316b427a4073952e01cc01a80b908fa383a05cc0b901ca01cc01a920902d614dc975813b17e605064cc92cf140504ee975898902762cd41b48800827701cc51740b980e628bc532814116c22cd45328b63028202e439782df0f96206c09d826704d208c4554426988f23e9420582da84cf2cd45b1813b14ca0b7c3e5881b028230247868b6682772cd4532814102763024134413b96c601f45328b3501ce11e409d9141137d04ee23c82df028202e4397826702760b6a16fc72f067238744ce42db9f4a0ff46d38b8501ca01f43e387cb100a206c29d92eb16e22d7411f8117282a110477380bf1eea3624581426984d20ef47614269a81e2672133c0b90c0a1874604826722e23ab2133c3bd133a0da48b88d0a84171ba456b414180fa11f412180e982321a6c08e40b9847a08d44cc4073966a2a5c074807301720a1403e80e51f02471c2c490af05ca42d412c8d9b0c8e44cc89d8011141214c40dc886517dd02e6640807d216a499c1a58daf05b501ce0748a97166a099c2d28b35152e03a403e807320ca082c1338351002a01cc0a0826505be02e46048015170a3a5c6d38f7b09363abc1c58c0f18ea32746458c93174204a413440b98416099c1a8801500e6050413282df18123a5c6d38eb31d5e02e46308c8917c62e7c3f18c77024e1b6a16fc0b918f90506072814105bd0d46133807d1c1d0b6e213896b069a2572154c989051b0d8456b4267841611b403e91c7002a099c05c82651c0a25f2133d14f16c102e65bf835080e7082c072823f00e601f48e3915d226600548a180b9017e3bec236826504ce0a34a0a8f352312486409c82a903720b6c64187e30a210b6e5bf897c855308fca0a9219017e3cd414691890a1e07fc5fd8aeb12ba109c6b3407380e6099c13280e500fa44cc8a1828d07ce11e400a896f123101ce072807300fa44cc00a93f680e7039416f82a926521c5c0dd823f073648640399133002a02fc88c82588417082c1da83bd15dd082e53a83b914a903a654b82db074203a44de80e5047e22c4061820b1db50b6e54b879b05b5109e1b08355156d0b6e03e8a970a0a099c13283e710ba2a5c282828524a60b6c985853725d63aec15e8c9685b721749298a9701ca093c77f85650a0a0a14126896f02d6099c159885f0c8a1924323853725d64e5c16d81411c6637ac4db8c0f18b234cc6918031084d0b6e072824f1dfe19243228565049a454489d8dcf195a0b6c3c8450590ba2a5c4308505238e14da282d3290e263aac994861b00fa17243278a0912de093c32b8e1b0c8e10d4282846d168921960e389f490c31e6c54b485d952e2174132837712fa320242eca9726521bbc38c885d10c20dda42eca9701ca0b7c4be885c90c3093c1268a151f422d1a42ec2bd18e9184e309801490630d846404753a0f201343a946a9984a1aa45fa482b928e29bc53188e4904b23644f9847313f9203623a8ec283933e7424581c89013090c39a47bda3ba4aa23ddc2351e651ea67228eba8f4725ec0358a248f4308dc11589fa8f3703944cd4799a47a2ce2377c0110ddd1e4e0e391d28f230b3c12785fc860f0a14127824d060d08be117897a8eb701f40f140e981ca03a23a4c95b069a25a23a0c27925f11bce65682ce8ddf00747aa467b8cf63e0a1d5c65d02d619d45a78c2483b3072c0b581c7234a48b20e3c1cb03b226240e3895a83b305340a78ad6833b05341db91c9033a453c109806508da21bc0ec432186420eac27546eda5d24d9a375c1ab16711ba60bd873123910bd600982f5278d1b3688e8e5d05251ac68fd8a7a837f0eb40df83c680a30144570465395922b7c56a86b111e513d613e8035215911ee15d8e108893008c1518258885f0a1446d82568853406c6da8e68884f15dc3cc882a874f0a24732439d92ca0efc49240e9853a0b8c38b80e886770cec1ce8ab3077e2af21cec3c5076e2c0219dc9d313860ee44eb4307853a34d212ac1cb06c2053458e8f4083bb146c36a81ab045e1f2c3e287810f8221340ed81dd1d9213d412a8e51025217cc3ad415186ce05420f9cd2f14c906fe14e839704462022074c29d01d20e740df824d0046099c5fe40638852018a083c107218207cc00a8e9483e74304163803b1fa2039410f822327d2448c71986530ab21ba4955413388f607cc34d8307067604cc3668652826700ec7e88133044603949c2839703e61a6c183833b01ce042407080c302d60e9c9a18ea50e220eb49e38c14874f04cc9c288f7094225ca19dc03b1fa204d409980e70212038410f8223215e430406182bf02d6131c2a38449037242fc47b893883e70c1c01d8fd1026a04cc34d80e701ca0424070821f04464e1419d90af218240140618547089206e485f88f703e6325a19dc03b1fa204cc083810901c2087c19d430780763f4409981070212038410f8307074e0cee00a825104ae156419d837517621a5462643a7860e) (q (ReplayFast.packedGroup 6 0x4cb2181c4b9126a36d4287810f016a195c07982c906060d9c0a68c0f02420f44337866d264a0ebc2b5837984424c821b3cac915c6502c56d4303821e02d41e68c0f029a2b245918ae2859325ec4ca936513190b164bd899510162632131d3710ca605344bd899311924d4c4c341c9857a42ba090c955246103ce29381c881371cac3928b8c80eb2bb456789610d5a2bc2036c6ad15b1013e5bd847516ed001e300800b207e3acc03e8007007a0b2c2c282c92276403c4e7938b25920482003c601027a01f4003803d013614dc25d8533207e0b2c2c2913b14fd001e300809b027a01f401e80070b02403c299903f0a6e12e40278b0c80bf44749408430800f00f409e807d01361804299903f0a6e001c2c1923f1b46013e165913a800f00f404d85330a6e017c09e8eb3009e423423c860101e6143c23684fd266a483c77482cb09424c3401e892f1d6601f407a85eb0b0a48ac3d4826300ea303c0368007193a322c62e8acd18e901d64ef89e1058a18ac2d686c900e901b66458c5d00da2e82131cb7f1232093439a8303074a0e9c5fc405f8bb21b9c42f8a2100bd03ce300809b027a01f401e80050a6e130c079409b8c0204f481f80c3047e11e403e803d022a44ec07180e10136098c5e2852f0b0a00fc27d8b0c84c704f4061807d05924ec2079c0151c5d00f609e826300fa3a9c23e82430e221c4c219843525a6160c91f8a211c421584300807d02323b7401e80bb082e03cc793426384c63a9c09e42638af61ccc81f8601027a3acc986826310120de41b3818b00fa0ab408c8f4f21be3b744e282cd139e3eca1b3c13d04c64b4a1a8c223133d0cc6408882e865f1bbc78342eb85b6334a0a8c17b090502d605a89f705d627940a889fb13fa13cc496415193ca24b4175872b065e02d44fb82350d5a05ec38183db13ea173c32b87c7028620147e28481099e143c29389f9140227f436a8150865f0bac4968367139102d617580b511b20cbc4fd89e5125a0db491489fc865f279405a88c305d61cac496836d07b61f2442187cb0ff223642a589f301b2135c444888b13fa2094198860b0c623b3485390f3046217442d785b107fa3fec0438f890fc21f7c4ea87ed0aae1b6452340b585d61a8c4fe892d065e11b41a88713264650d49698a0113ca143c05a836d117205444da87c70e0e0eac42a91cb13e90d4619782eb13fa1c9c4968ea713f61e84a1a89e525161f1c4e4909f244a2752197c92d05d60cbc4fd8de313c90cbe197892d13fa0bac351854b13e6280430589e521ea02d44da432f925a27f417588490f9a35644f242eb925a100c46c832f069627f4175853913fe279445c81610f8e11b4a1a880500fa0d444d583730b92275421983fd080e0f5a1a8c40311b20cbc1a582eb13ca01f40b0846d13fe09f41a886bf087338bc21a435185d614e4197834b13ca0584a1a840311b20d444fb92250eb50d4613e82eb065e0d2c4f289fd11721f1c3b988010a1e22940a183511c5e13521a8c9e513fa0d444fa4403865e0d2c17589fd245227921ebcee713ed0d460bd8369169e3a0a197c9e513fe24b44fe82eb065e11b423a88d906a226ac1b48c8086a301f42e48b7f1ac210d2197c9e5125a0bac197816085d727fc4fd892d13fa2794397823505d60da419c87c70ee6494c46c806b0662152c76989f6866323644fe872f13e6209475e42eb93fe27ec92982ea865f0d844e442eb935627f44ff89fb13ca1cbc4968889111623641eb834b06e622e44ea87c70f961f240bc87b10ff2210c1758f7d06660cc44fb85950d0e152c4f98825214e1b7c87986311d7a17443f2856f06a10bae4d589ff13f60f5c4e4837313aa0bac49689fd13ca0d2c45c87cb0ff21f1c402877302f22364444888b1402043c23785f10bda10e43dd832f00ce100c87984df13e6152c4fb44038b2e3d9c853840288df24b44f28235112627cc2a5928513ee143c8548f0313ea149c4fc4439925a279445c87c70f6205e4444888b1f8e0cd44fb868b0a963d9ca1743d793fe26ac4fe85c9125a2794399888911164cac3be89f713aa0d5445c87c7100a1ec47be8a01027a343c26e8ee71a22164432085f10bda3d9a0a8c7270d4608d40a8836d016a26d42f983d6875727f42a589f313ca24b430585f3046a0ef44498dcb11b211b4969850f0a4e3c0c4fc4151846a0db492f87cb103627ec237915f0a76482c27989f308da29844fb840709163c0205ac9ff016a0eac4fa40b5846a27fc1b6925f0f961fe43e38855100a1dcc39088891116128441f85ad0b6202d44fb8ed30e0605ec7ec8fc500ca054432c85cf07fa10cc0148db708da10e43b640b5856608d492f87cb0ff21da426b854b13e61e6c46c882521e6036436f81011d7a021c0348ffb0eae02d23cdc07d1d4e090c23e879a907f08d41b6925f0f92210c3e388550e4246ec4fb854b13e6182c8538d9511b211b403e8ea704861e6e9698edd0232437c388832186423baa1e1d0f5078620fc7dd449b893645fc6e94797a5ba191c8c9479189964aa469046c58d8a4eac34a82748e531cac11844b18962328a374c28500c11b6e86394308d371d5480a469788ea1ca4035836f0f2e3eba30dc14d20ad033e09f88710d2e033c24e460586c2294a298c5c92001139e93784e68a2b4e649e340458b260112288d09d2881) (ReplayFast.packedGroup 6 0xefc0ae925324661bf47818663131a149c4c441dd932a083c05a897b1e221f2c3fc8769077e0574929923311921a8c4c88721130e355c0198ebd01b2224c85390f3015617c41fe87e91ee609f4717415d841e02d40ae84a103b105764c9820f016a26541f2897b1e221f1c3e588050f8207741b589870a96262c0ae85450a8e1c3c389821b043e119c234843707fa3b2c4c685090902136a0aec20f016a26241f281dd06d6261c2a5898b119226544bd8f110f961f043c083bf045e143c293898d058a0b247f181ab1d923c0c0ed84850cbe02ac83b87f302b9077610780b5132a26244bd83bf1e22264407a92d303ba149c4c6436b88a208bc4bd8995132221fc44088c91aae0daa1f2c20f016a26544c8887f110211b423e8477119248cc4c3897b06d7036430587211e223af4853926926a208c43e587c30b6216bc2f680ab0ff2115c81b874b0e9a1e2c369867f0f19083e4c8803d127a25ec10789891f5a3f3c23e84771326300c4649273130d083e2ec820f0b2a25ec4c8836b24a62604464846d1a810dae107859512f600f449e89951322264c2c1836a841f0f944bd803d127a26444ca87210e16182c3068987129a11dc2a58fa51302262c1fe8993180623047db820f2046216a2cac3e512f626544c885f3128e17642fa85950c1618343108987129a11dc72789810bc117d61f28995132217cc4a385d912f600f423686291302178406185a08bc3264c35788c88bb300f402b459593220f94250897b007a24f42ca85e1119208e49a889930bb2256a2f0d2530ce916564bd803d0b2a08e4464847d24a60dec683459592f600f449e8991132a1c849a8925f1d42264c3e685ad0e661b0c91e867d131a1b5441c43e592f600f44c889950e42195c32e89930e66494c4c088c908da11dc11c89870c160f948be8ea11a161f0c2abc5ad0b2a240a1f2c34b07c900f64bd8991132a1c842f089470be60ef42fa88c9047218fc44987c70f8a261c42a884d08ee152c4c08fad1316264c4c48681239619742ab86f7007a1c246e545f58bc2251c120807d08fa03a22f0c5e1119201f423e8a068bc309f411c81cb13222654390895b0772297c3e587c90ed21fe442185e11f5a11b423b89870c1643cc36f80d90b7517864ca895b047217644c9865f26e2264439083b914be1f1442689890cea198428b8c89131626341bb85291f124afc20c91368bb326541dc87331f9e3f3491e89890a1e2634331846e8b2b19f43614585932a160e1dc895a8abf02d40b5855e8a670bdc9f1403d81ea251c31494470a6602d406580ad007a2f32299c0f51aa2511c2a5898b12f608e42368981132626543408f5312b50feea2883d98a66108c21286c90b0e1fc41ec8e29058e31744ad899512f60ee464a43d98a66108c1ec877d07f50f66299842508461b243f886571c7e11b44b784c3097a0f647178d9b227615a462e8509016a256c4c789951d2226321ecc533084625bc36484bd09861fc471f83d90b06277410443d98a66108c4b786c909861fc41048533084a108c36487f108da0e846158c5d07b1160e29984230d921fc42128c5d14950f6606482c11322263c4ca88c912f60ee49af83d88b033914681457b9e464baa299ccc100f238bc6cd896f0b921b2426187f10a66172403e8c5d198204642b48991058e043c6b84533a582511c2998c808abf071c60245338a761df49ac82ab06c2442a290c5c90883015c64043fb8a76320203cc00700f10826589820901690b365378a6714ca2974356894680f3160c03c8601027a1684759807d01860b346b48f4f0a4101e63008583001601e4759807d07f611047a780c3059a148601e903f0bfa48fc05a8f131b46148429985f68aaf0db435589950cba262229dd2f90e821d2229cce2300bd13f633685e087cb300c1f2835289e711e4214843089db0a941cc44e9a28a185430c92a089cb08e423744e38f2602d2137cd8504de018224ec6951de912460bd8e82891b1ef424e448ba34204e2241c2250f150fc601585770f2a1f641f840478622011a1e3c3e1078d11be39292d10abd11767d683fa888f38ac85a8a14871b0e34072941a881b1c7c43386f8880717ec2f3845c87af459c82e43c7804e15bc2fa43ab8c8e386a13dc27b06b50e9e250926b1cc212921d2d0fb181d0de61e3941086cf1804175430397623202131c2d127090416013856f0209089633f86d10cb21c7c3c69130839315fc1d340a388fe1662019c97b132223247a289868033006423e8ea700fa151c38884b927cd0066019840d0032028c93e8fcf0cda4a841e884b9079a4c941d7837881474304079854b012638b481a91d7091a19142238221044a32b413183a5213607240514019803249f47e784c706050066079854b003240d422340198b1200cc207803d075621cc01d80090032008c04884e306ce0e9418143ab8756098c2c48673021e35fc8eb43ab812600cc1d5803d09ae12846318c8b1936443c3e887fd1fea486c64943ab898610642a3403380661244131c4c70a5a0c0a019c3d707563e248dc81870a96130425c84e50a8e152493e846d0e1e3a1c09091d500ca098c05a911126963a4c019913f16dd0f5e27484ed097238921d5c47d00fa3f74216436786ce151a1d2c52d1f5a0d9e248841909990c0e25c8db506060d2c1a993710b92))) (q (q (ReplayFast.packedGroup 6 0xd2c5b38fe70f961f1c3d880d704fa0b9c0198dd302f23df490983331926086412f86870256121a145d1a50cea327212acb3503e608e456b81e706962d9c7f387c30f721f1c3d887ad03d22c8412a82e71bba2d7c0e091a5063907065908ad703ce0d2c05c837316060bf417f91f5003a04dc2b281c116ba21e42254255966a07cc11c8ad703ce0d2c5b38fe70f861ee43e387b103d202fc00580b904fa22cc45a82550d4617241b98033160605e4174833318e60e14638858f0d0e174c2b78f6684ab2d9c36b8b3503e608e456b81e706963f9c3e18df703d2035c05f82b3017222d45b291a50cea1ebc76b8ced16060bb4019870316ba423c12d828b039e441c16a8cb30c1e104a0c2c32103ce0d2c59a81f304722b5c05a83b707a61f2c06b80bf00160acc05c827d116622d435185c906e600cc432816b16062fdc5fa8179043206140d481a7034a01a403387370e7e20a43ce854d05363e7a0f9c90b00e7079c05c807d002a19d405c80bf03ce01f403982d103e6494c2bd853710ca4c9a0f9c015241219d407386bd0bc6386a0f3c033166a0a3464040bf95ae2d8c05f890b03ce11b45328473286e2d542a58b5d055202d40f983c1166a09541b78b6484ab4b04019850f04a90dbe05a8d5500650aa605f81e7286e11b44c092f50c0219d48d28cde817f29945b18033017e2d9415480b506de029459a926d06da44ac3e387cb0ee61e048a98ad686df12ec0f342a980fa079c2368a65047e03a205fc07d03ce11b405c85c924a630241548117017e184c03e836f01710aa6532926d05510dbe1ec85d685530f4427141e785520dbc05a8b6314ca161492981f3166a494c48583bb0e5e079c7a2850f250a2d522c2c32106df2d8c53280b9166a0aa401e823516ce4bd41de85a11b950aa659a82a902c22d82154c2a91669082e2398876833b4acc05a40b9841606745178035006602e49298b3512160da41b7846d130216121b7ccc108ee39e45b140b9806600d41058a2f16c22cd41b487311bc21f24421836f03d21654039800716c618345d592f50186482425d80d11bda18f412d80b88b2b2d840199437281d0dbe29b857b174d082e59a819d145e00cc035890b24a62d845b1807300ca0ce43e4884306de02e4420846d1812437c7a7887904150dbe517803300d6242c5b183390f8637dc03982d1033a494c5b0806504b6018406f8b5508f2437c7a792890417465c5ae820b01690c860ec80b4833b2d945178b630e4e1654236832116c250dc604803521be3d3c019919706de02d459a819d15ad0c86a198321145e2d94019836f16c61c9c59a85d90f8e21548dd8b5d0bea152c5aa45f597163a9c4854595a8662d8c5b280330bf22cd2190ca2f16c650cc19085f516c22d940198697046e3b142ca890a8beb0c84a198b63145e2cd401993550b43182c2fa8b54864350cc5b187130e221c745b28a2f08da17f459a893f0bb200d401987c70f92215442191bb16ba2d8c517854b16aa182c5c5862d12164bd496985a10486437c76e80c3064117f6236943718124b1401983fd080e0dbc4018b5c8beb11dc660458590ca16120abc4f51471000e018877102ae31b42fa8771000612849e245f78b124b0a2fac7710006050c931400b800e002a2f0c34b1df9176619c80328b972dac486847516d1170e11f822301c2038c5e282028b831a3c32a413d800e04f22d2cf65053e1b6a2cac60d00e5001e003900b0b4913de3068dca885f10bc007901886bb0d746d9448d95d2272c5758aef0daa1c8c27b448b891612322c6c923152d16160b58b968b0703cc518420d9e22083476542d7904e3d7416b4573943a300a2b8c5710011142658c85088ae3030c2234557a44a11fa2a3c47f222d142656783a9158913b61db83b51369136e01c8a70832f0da40cb415d82ba38aa1e2c6e527250e1e1e28386897711b42d24489850215ca242c02b0b8511a62b8858c88cf1a442e0422f8dca13b204dc72f013505a625d8168845708ac11742f5803a0bd2099c13300110ce63978338875713041d543979f4e06ec3288396882709245a5415f8106057a1f2c07d0d650c3e0e5830e818b0f7c0624393857212221b5c2b70eb10b263138902832f08d40cb42c5872636820c2c361030908b61a5841281f308b407c40b1857202c2107c16f1ca5081e403882283bb02b448885f31225071e02c8a6e830311dc7d640dd9e220efc79f8704806700cc4c780dd1f6225ec4ca80b5077e24da0aec2c72706423206ec1810066057411f80dd12f600cc4c785851d8506064ca858312f50576464899112f620344c740dd8066263c236820701b900ce019805700660d2c0ae85c90efa14ea0aed3710065052e32b87210aad00ce4ca820f016a25ec78887c70f5a0efc4ad80331312071c33183228067083c0c083cd12b6265405a897b1e221f2c3fc8769077e0574929923311921a8c4c887210296261c6ab80331d7a036444990a721e61b7c05585f10b5a0ff43f484371ee609f41ec85250cae130c76382c88303256c4ca820f016a25ec1df84e303ba052e4ca820f016a25ec78887cb0f821e041df815d24a648cc464887f08a2152c942898b0a1e052c1628527131a3f8c0d58ec9030202ac06a85ca83033c443e587c11fc606ac7648a1b015606042e542c58a1e083c05a899512f6) (ReplayFast.packedGroup 6 0x420c0788bb103c6158c085812922a201bc23e846d036a08a41a482b1072a033c7ea40f18ac6042c03e8129227603c43f7813f036a09de15881d18dce32b4965413f80de0d4c01582b300fa03d42cf85a31cea21ac1e683ad1c12074413b40f1821601f40949151000e4fec1a3909704e20ac41c58384819f04fc836834b1bae033c93589ad1c1a13d200ec02b00aa158c0948007059e0f3400e915723b63f5409f87ef021601f48a880f10ce60a9c155c37317d90a9e12b8011028311e422540f19faa158c037807d0102095c008844b01e20cc2040c01517d9007602a810b089a435400e856305550076085844d0022095c86a801d00aa158c037807d0cf219cc04085bf091e127a040c06f099901560858007005604a403e913b0ad6020432380532106015416740818216001c01581290ad601f489d806f010237a484182cf079a245c8df909709a50206085812902d6001c015856b086e01f489d806f08fa11b40408141059e0f3448b91bf259a129c28c848d054e320a0a0c007005615ac040816b057a0e12040c07d227600ac003834b002a050415e8081075a1b8417b839a810305ac23e846d0102303a0a0c2cf0a660f32085c07d025244ec037847d08da15842ad856502820d2c16a85df0bce1cd435e86c10f5200546eb82571c12003c301926b021613d44d642d58aca156c2b0802b00fa44ec037847d27160b54990822705be48242e192d503e50b7e1e68b74832b00ac03e819485ab01f489d802b0ab615849c5856508fa11b416a90cd032b088c0ca42d5806615947ab83a10792476c05a82c189c22b94615414182521594015814100fa44ec9908f5723b6022a155c06f074e135403942a799b20c5c5f941418aca156c0158561000e04a403e913b00de050416783cd047e482410185c31c360cbc02981f3874e02e20a0c5650ab600ac0a0818b00fa04a489d847d054e179c78a850b044e0af49648b748283156c704855b025200ac03e822304ae05040cac3cd04110506009800f0aca156c2b0807d025244ec8a8802b054a4c843d48f6d060104a601582c70056030c671411580662e840ca8c74810315ec04040ef80de01f485b40818102359c87d40b18d2a435a057c06f1231022e62e8032811301f4181408185aa0502015c47d0056020404482ab069611f423680330a760b0402b937117862cf434a910d165613dc5474089805600cc1b08ae3005611f41558081077a11b47614081806600ac3028a5c805703bc23e846d0056289c57d402b800e01bc03e80f50112321c63b8b9f06f231d40158577039608fc04083cb08d204545df837d0fb60394058875f188a02bc9ab808718f502262718129079606ec223847d058201f423691512266465c072808909ce0394019847d08da03d416f850f0b86022c0f9408996762dcc08f808885bf11f4160846d1ace2f0c59e82df1d3904a600381291935138e01980ef00de01f407a83d1016a138c0a684a1181e4a8c6d5859a8ad315c483140ef88fa11b407744f7800e01f40728f651b5e308c6ef8114861b00ac1f942f1861a0bc226cc2a9002912fe5a78032897b2dcc0b08b3c88d338544228b9083af075c2de42df8c1a2a3a040c0810252321a13bccf7175e2f44677800191ea00020ebd1a91e2904a623e846d0b1d022e16f8c531d8627b45a0408989ee075c6e5406f8112022c4b78419000e108c03e80f5190212846698cd519a22e9465792570aea0a0c234806f105a00a441d8bf1098a12fc6678cc90c724362045ca151c5d022620c8007084601f407a87f119a602243518e2f04fa33445d28bf1195e15bc014806e811325bc07a807d0846001c20c8cd30fe211e423e846d098612f413b84370bf633445d28bf1199232bc628856f005204a41248e2f1b3609f42b487eb0ea6331c8ce86210112022c26c892f0edd09de3f884c3199e161c23e8e2f1b3615a4339827709c1165e019814d0169088e11f92090186088c10145958d261e5a2c7d40d05bf0acc16f4585973e31e463b44df8b9a3d9a25dc5a9165e37fc08544878fe21b22209cd950efe225a1c7c013071d0f860428eed22410f5e01f939887831b7c7c78e168777162c86583fa870b0c4c589803913a103360668af286df035c74743338fc60c5c1858be084db0dcc13683d6865f00fc7f842fda0222cbc17e432187c23fda17fc29d22ad0bb67d580e728350ba617489c7124a0d544e142e985d224ac1a6892685d30d841a789d2839f08643d281ce84bf2e1c81a825e85ab47bc0a78153139903ae07580b885531afc9be428d88fa0ab475292d3048610b486f87110ce23b74584428b807e36c212fc5e512a907a630581e884ab182c6f98ecc83d31c9c31941c1a35238fa0c2c7010e1218ca002c60100f2001205fc6890b2e137a05cc1e9030a2cd40f9823903ce0d2c1e987cb0ff202fc5b291a50cea0ddc54b81f3166a02e413e82650a0e00cc61d8b550e061f948798b62817f02fc0c28a9703ce02e45b3830703ce02e41b98b0300660d2c59a81f304720f4c3e187b90f8e1ec40c28a9715ae02fc1598b2105d23e341c2921316be366412d81c1065e319a0c2c1f3166a079c1a580bf030a09541e4825f00360a547cf8b6284bf06140f480bf001609541e48c9b01720a2c2e48c990ade079c1b98b030d462cd40f9823915ae)) (q (ReplayFast.packedGroup 6 0x4c38a871100c20054366864f00de018c03d808118ed022603e80130e2a1c4403080150d9a193c015824f0c9a0cfc17c818b2059020603e80130e2a1c4403080150d9a00ac127871901020e841d681bf1ad608bc1cc927b22750206009802b00c201f432787150e220054366806300f60204602806f000230040038089058e33ec67c8baf008e3382044c0130e2a01f489d8cad18e90206009802b049a093c030807d0c9e1c5438880150d9a018c03d909702ce04c465682fb182501ee03789550d3e09ac1f2406380fa018400a86c880c300ac1278001002601bc03e8643003a062c27982928003018401580010186004c32587190e2a1c4416382bf1c5a018c02a940502ba0e6434f8e0680c7004c38c802b00020afc75d864b058e018c03d8109022204e405d80c301821c54388800700fa1b3417c8293049e0e649d6856b013e17a2031c061000204240888139005602ec06080130c9601f44278289154a1e7c031407b80c2004c38c871100fa4f545d8406180261c4403e80610d6e1ae4494406180261c64015800101820424088813900c219ec38886931ce2192c9dd869501860a2c38a800700de01f415f824f240617a409f80ef0525018600980010e221a54351871500de01f407a837506a6018413a8c2d18ee2e7c244884f19090186000802b0186004c38c886b04510006009864b0e3200ac03e800101ca22c443582e326520f341d682a10b4e15ac2c4824f00aa1a540f186c680ab0eb41e6807d1762300c63a400180f6000460180548003000403e807b1762018400987150e2201bc14986cd01021a7c23c8918810301bc9eb407b80c20004039c07d00261a540f186c880c3004c03086950d72435c2e48061800e000403e8bb12852004c015913b22a2192c38c806f00aa255434f82890afe0d0460e849b1c0e21c41e28f5723b62b9a02ac0890003004c32580010d6a3a1a000c07d0026192c70d84c1005612e411180732276001c037801d000201541a986951805015638c87150e221b349ea85890d2a287c6c086f2803b1adc716400180fa004c3258e1b098212e401582b300de03d46028c77177e2e7c6428c8303a60002009c01d002616241d88007005604a402a807d1162482407080130b12065489d9151232e08fc0e5801d00de11f403084a1019e19cc03d84fd0b9224c45ab857280f701f40949151227600ac02a88b109d6465c0ca806f09e601ec640406188fa14bc97f92d50dc605042864013832a01f40158055025244ec458823f08fa004c39a808116fe01bc03e806116ae10c2040c47d00261cd40ca807d00560154904823f0396007409491510566001c03783471c0a0d4c0db840323d60b3c29584f922b230044984013832a01f401580552412072c09491510566001c0378ca9002602040da82e5036f322463d8c77190e2efc2ba8836836b065403e812922a23814057c5e11901020603e812922a20654009834500560154458823f2276001c03780f504e6406c95593ed04fa39bc59889550b09004e03e802b00aa4824654819501c204a489d9151220a465c458823f003a01bc23e83d7040211941c6887113d20d1c0098db5036a020405785c7038a4d3a057c12900aa01f489d819522a2465c05741b5805601f4458823f00de2d5c279419580fa00ac02a920901c204a489d9151220a465c4588007032a06d43ad8015176206dc38d81d103ae3b541678349071e38020e8c1b700fa06d449441b780fa06d45d880150eb600ac02a920901c204a489d9151220a465c458801d00de11f438786c10862018460f83d708ca21c48ba84d1036e41f20dac07d0056015490480e1025244ec8a89105232e007423e82a90b121004015807d116201bc5028bc50a5612e4218846509d614e420b419580fa04a489d915100aa44148cb802b11620074037871323fa065450282a9097213ac71841958e2e1c4c03e802b00aa48240708129227645448829197116208fc3ad801505ba0d241eb846523fa1c4c12b801313d104fe35d8ae6821744340ea40f1879a0eb460740eb93821ac2067c5e30cda1cd202ac46d08fa007402a850f021e02d4019935d185501ee1a589190ae5015600e81290056001c23e909700aa11e42fd807b059d0156015803f003a05ac25084fb02520acc003806f08fa03d408783eb1916326c5e08e39191d0076094802b0566001c037847d01ea007402a8073007e05ac0b384a1260e138465d8ca519ae38e45e44073816a043c019847d08da065476382c080ab00ac03e913b00de08fc90482030b860cbc075401d821600ac094807d2276454400e823f2412465c10192c9220a03842e1844f007e008c19784991c36277402a8bb10a2a45e202ace1b1d821714705401d82160074037814121aa13549358072803b1624085812900aa00740509083019e03c409f81b50fde0d4c0e88229879a304a0e8c07d227607420dac07d0252454403783470b3e27ba09fc5630cf212843399083014200ac03e806f01ea0aa435e8375027e13d415e81e10b3504fe2d182711bb20ac2078c5630ce6042c03e812922764544015818b055603c2067c01d2106028402a8563021601f4094913b22a200ac067818b010203c615887ef03a1033e00e908301420154085812900fa44ec07881e3019e0cdc1388276819f01f402a801d0142) (ReplayFast.packedGroup 6 0x9641588e8106a6063443c426b8ed602bc9828f4315f2470c51241a584b22cf40578b3b115622b4019806f8c1a035c11d918d051a22bc59592a70526204c40f806700d237dc70f88270ba60214037815fa56e057c9b3406fa60a1d1c839806f0f29057e06b81a4829f053c0c8814d02be1d1a0d2c1a9034a0b5a0bec17d0e7501c62e98085004e01c439d874b0e9e36743c5836b05de0a6a020c04105da1ccc8a283ef1d8249f410d8155159209ac17885b307360eb44b342f1962a0e92135c04105da0554135927d228a1ccc1f78ec1043625bc2d98cac80831ccc17686c30d2245141f78ec1253649f410d92c11ef24e8c1788cad1d820e6c02042f19ef205ac7da8cb680830eb402084531a550bb69608155084630fc59a4155816a2b240aa84a10bb50b961e492ca82ef0b940e583d10c3642bc0e583d10c360d840bb82ed27de1b220bbc14d039613b4287852714d206ac0ed87ab1bea05dc3e2917d14d90bb60e583d1000a136a020c4230b720104760939685cb072c0b583d10c350b565d6831917250a96956871b280a0a94901404785aa011a16fcd3101cd09b62df826c85bb0dcc33442d580620bc2140c00519a50116140804485831a1c1f3415f805a057a027c04f00290ac63d180ae855f006c20a41cd86c20732156c577096d0aae34c8494854f033c66042a186e6018a0e7c32b065a073a149c4750bfe4d8a028c6c924ae0142146c475113a4a320b6c03f02d90a2e1e683ad0c6909de27a8ca319a2392461942758dae1c32139c29d200509c606b878483ff1024280405b996e016c21841a39176068a084c27122462ae4891827103fe15c408441d183a23302138c2c7019509ae26a80b8800300042e54259800224ea12bc0010915091e000855683bb00040ee424580024682051c0010145090e0008510847f0004415422f8002355a076c00101d908b6000865284530004407400980020022111c00107d1080600088ca83e7000484e41e78002442a0f1c0010ba9075e000935883ab000456941d380020c3a0e8c00108e107260008872838b00047a041c38002233a0dfc0012291031e00080c68197000406541bd800209120dac0011199068e00088ee832b000447d418b8002237a0bbc00111cd057600088d282af00044714141800223a209fc00111d904e600088ea82670004468411d800223f208cc00111f1045e00088f281d3000446a40e78002247a06dc0011239033e000847e8187000447f40af8002240203ec001123500760008906802b000448940078a8e000606d800100fa0464003823f01860052003c0af000e01f400e84d9000a000408780cf15a102be00380db0696465200ec007003a022403e80010871005600a807d000202ba06dc00125a6494c003807d0002302c15493610ce9001e0678006815f437c7a780e921fe49ba003cc8101b601f400080af047e001c01980e9149d001e057823f02663204003807d00024dc408e869501ce045c8869185282904ce5ac80db803a030c06d411d802a045647b930306c247fa06dc0cf015f01f4087811518ea303c29d843f26e1001e03e8001023202bc03e8001085a02bc01d800724a6090c03e800125a63a9421a87110b3a15fc14690df023a0ab476e8fd10266166457e84eb092e38a40618534815f38bc929807d0002036c05781c9086502be929807d0002437c7528711015d036e2c5804300fa000422e811900023a9438992d3083601f41218df10b1649946b4852701b638842148292825312fc05c41119f7a142a084c4b10171041ea1d8930813f0af404f40f5990249d46688bf1186631b41938cd481df495c364815681cb148c876407b8286064403d40e383764942070c2c7019e032c06790c1058e00246cd81ff24d62ae40f340cf80fa000408c82c7020e01f400094128183091c1e340bb8bda120a00ec07d0039000e00187da809302142bb8049058502c657083571561027e1578258811300ec4194047896a011a040c285085d01ee05280f70406068c10c407381ae20e46e487a70652209a037c17502ee1d0a031c24d049e09942d240618352086202ac02f21a500ae32e8516803b000408c401580023302009c6b70d7a116c2ef810c8003004c00080150d721a542e490d6802b0004009871900fa1c442be8bb128a1000600987190e2a00ac003801500c2018c00e806f00aa000443581c3007e059c7048131025e50742ad8cad240101be039801d802a004c38c87110c864f5400e80b080c7005400987190e22018c9ea85890d2a4e72031c02b00c2425c00a80130e321c44003806f00fa03d459880010d2a078c1a98f7110d61b1463b8b9f09ea30e2000c061002a0004037847d06f6300c602855f191231dc63f84d31b721f443fe888325c9018600a80130e321c54388802b00fa08fc90488b101c2038c031806107ae119417681bd0d2a50a2031c0130e321c449ea869100c5018600a801300fa018437f8bb080c701f4015920901c6004c38c871100de4f5434983e480c308fc00a802b00fa22c400987110e2a030c89d8d25045a482407180e122a2072c000800700de018401f931d18020af4498406184ae235c2ad855d178a48040fe8d8703e5005600987150e2200ac037807d00c2005432786cd00c608fc0619209116244ec07392ab0d3e2462031c08900fa)))) (q (q (q (ReplayFast.packedGroup 6 0x260405a80ed075a03e40304083801a0b7457c809907f60d2c56480a902aa02e41fb80bf0f66020c59984771f4902fe00c8b371f8e3df48fa825b05ce09cc5884083815e03640068019166e026401980a9016a08cc59e82dd15f2060c3fc82190dbe10dc04140a99f9e25ba04cc00d167a006459b82dd15f21a340c185c90e6602bc215843108da11dc0328b330066036411981030eca1d8440287f50e8e1b7c21b8083016a3f3c91e80b902a22ce2041c00d05ba06a40d58b1116723bbc17f402d8b7e07ea00cc02d001a36d42408019016a00cc04180b901e62b2459c8b41070e1dec925408382aa0066016818d001a02bc019823300321ccc7e78f8913024c9491e83fd08da2414837837305624894599853d1679006600c92711c95006659f800d006602bc59e8019144a2e2c0694019801a00b40c691d70a5a090400c8265202e423c134862506a204241024019805a00347c483fd1f5a11b46ed87130e1e2cf42968b41167e1c7c0578033046609040c68a8f027a152c00c8cb9081e2ccc26a8ef102ca2f1478e905b0132297412791b6805b003445588ad015e2be401680bf151e035c09281cb007a2d0411981790a962ccc0f18b3d019218440868b3f12aa1a0c213825d018203cc06a8b390ec220f436a8101020643d48b18083004e02a485040c182f218440578b3f0d06109c1198b4101ae02e4938903923960d740a4822510b6214c42c87690ff21e3442181011e4a06140608630821b02fc547800d0a962ccc308812504822cf40f18b41005a1ccc7e786931f9a33f42e4923d0a1e4a6c12b8ac90cae16542f18a0525aa0ebc1e183fd23fa2974778810d07921fec00d87a71ea1049609280b5167206ac22980af017e2a3c06b8198817f2be4006812b0e662cfc5a0871d005a02fc59e82d109ae02bc2a58b3303c603640a28b3901e602e4938817d016a478c019417d95f22cfc341800d015e090401e852912aa08cc81c835d1b1e040403d885a828b182c341827d001a02bc36a81f9104220e43fb87b102fa43cc05a87e51f7e00f2095c00d005a02fc59e827d15f222ac45680af0256051459c854b1666078c06c86df0c161fec3fa883d02fa02d401e8b4104664c1487a820b020206c40d7802700ce42820bec0af01b222ac456822b0356082c0808785260a009c053817f02f905160068145247a02d20a2c00d01e602e40e58154825704ac0a28b39024b00340798124828b051409580b5015e2ccc06c84ef0356114c05a819995f22b240878787006504ae006854b015e00b4006803d046603245a082411bb6072c05f8b3d15f222ac4568b3303c60364105860b020201a40338087247a152459c850f0daa04ac2e4929b0cae165456483fd078643cc85087fb035e4c12095c0af046602e45a08af9115622b459f895524e21a0c81c8779081a3cc415d90a0817f1da442387670ec200b457c800d015e2cf405f803d16820324119817902561b540a28b3303c6036430587470c6643d40fc81b30b5a297459f8b11060e4cb20a2c54b001904ae00680bf167a1d843fa80af16723b3c21b86df01a502fe05f812582aa02e205fc76101aa02d4019800d01e62ce43b18df5017e2d0206ac00d01e62ce459e8af91f9e2cfc5a080c90d061b543c6860b01a7152c59940bf870e2b22016c3530a09003601681a5151e2cec59e872d015e079c11d853f1032207c3b380bf167e17240cd8215020601948e080af00662cec0f38b3d0e5a08ec29f88190ece00b440f80bf167e066c10a810300ce088c0418027001a2cdc40b87b1100a09f40d288ab115a2be477384dd07fa04ac3a18795208e3f1c1a583d9040502fe019800d166e05ec59d80af03ce2cf4396823b0a7e20643b388130fea205c3d888050ee600b413e81a50d463f640698af90ffe3f0c7dc911b26da012c05f88dd00d2049c79e83210dbd034e01681a5151e2cec0f38507054d003659d80af03ce2cf4396823b0a7e205c3b9800d017200b401981a5151e2cec0f38cc1019e141c57c87511591003601981a5151e2cec0f3800d167e330406782471f024e7c57c400d967602bc0f38b3d0e5a08ec29f88190ece207c01681a5151e17240cd8ef70c2e085408180d3001a2972069c24d0cf502a60d681af16222ce43739114801b1a8c5e18b41015e00cc13e8b3d1676079c11d813d118e21d475188171032207c38586090f621d9c421819b0c5e085486d8223015200341a583d91a85003610980af00d2019c13e81a5151e2cec59e872d03ce08ec45588ad116e049400682610fce0cd483c8af91e8e470c59b402d967602bc5128033167a1a5c59f81e7056208ec09e88ab115a463414688171032085c06a80d30ee61d9c0cf819901fe0d2c1ec8035005a2edc5ac8bb51c2a0acc2bb87d10586051439b419b83362cdc019829b04fa1a8c0578b3b04762cf412c918d10261fd43968b33019e0364305874521e60ffc9828ec521b62be469c837307b10a6e0d28a8f08a2141c13e819b166e02bc59d823b167a09648c68817100a1ed40d28af91dce2374135c53b1f8d080e2e48f2e83371ddc01981a5151e2cec59e872d04b202bc11d826b0d26085c06c8b330536470c57c8879080e17248e88221043a369429d8c8122b6066c0328143159210c40a6841d016a080c084934a853700cc59d8b3d0e5a) (ReplayFast.packedGroup 6 0xf445e081dd0169005e02a813d19a62f0c1da8363002e31d40188024802f012402a813d19a62f0c1da801700a6042464a405380a6325200bc055027a334c5e183b5192a015409e8cd317860ed41b183d50f8e1eb40a1831b05ce012435183d1079614b41208fad1bb607940b2837708ee1c44387839f0bf6005c0ef8bc5013a06346cd89b11e35015609e8cd314ba012402a81c71f9e26d40bb803280ab21ec5384049809201541a581f315f5015609e8cd3023e2f0c1da8ec3126e4e34027404980aa04f4669804906250156012813d19a6012612893ef16fe495c0e34025827a334c2508cd51b36038400883330d92007c0e3802506fa0f3c0e58107062e1aa2018d3ef24ad0046754804905ce004418980e1003e00c408d8cd50bd6320418b8be71726398c5dc805517bd00966e8831717ce2ee46848bde802349d400884d101710046024828f000a15fc95180250712004443883c90b2d009600892a3057a335418c8c9480233354140857525460acc419802500220124040808905ce3aa45f38b9317722f7470a87d10fae1f5439c883b106a01545ef82bd181e153c23d86f10aaa17342e8801517d62ee42d68cd501fa03dc73d841f0a2625dc33290c50e4e095202ace150faa20d43ed875f0fa236742ba885100aa390c80392ed01f63f2a024cea90b5a33544a28c1106664fa495283dd0af24a8c140811b09e20acc70a87d10fb61f546ce875f106a01245c98be117be2234125863b10a20154721900725da207430380fb082501261888b9d0092310a018c13d19a5007e15e90b28037007c0878009058e006c018801f011e0184067846d049e0afc052800d0192089c84683971f4e06ec7898ccd1fbe15ac38a870f03da10242d5846b050a0344102820f0a1e4bec1188228811f043c113852d04823dfa030c2c719c6330400d801f1f5a013c0eb83b904b100c62fb82c70596002466980c700620c4c427808109ea018464a86f1147501861638009062636340048e2f19560b1c18980811876213c66e8c9d258615b400d84a105aa01141ad40319c5e17dc00f82cb19a6006c25082bf00120acc0188c250de20242018c5f7018e007c1658cd300360afc16380d501be32ac01884a107ea1f5441a87d10fba36742bb8c570ba6018465e808f209610ec05a84510a5a06fc0e840618076018404b852d03ae3302069c57701a5037e65182b30596007c66986f101be26ca04bc097263601847d3852b03ea47ac6f59219275215946c4830481bf155416940d580121352069cdbf07e9031e16585f70036128415f82c700120acc4a29418818736241a0401b818e034c061801b0a6e07ac29785891c364bfc3238b0c81a702e400480d28187031c9e280b90036162415f82c700123a2c258850f0a5e0abc27c8bbd01aa037c061837f164d035606a8c4881bf037c63240c399460354061837f01bf31ac2558be0818710dc05280c281ab313c2558bde81872c9406183c11b162c7c74b8a8c81232f9c5ef857707da36ec976401b81220b1c06382bf278a007c06a801b095d03564de908d0a6a2cb2048c0090122034e4b784b08123031c01d8091106632047f6892101520a2429885c90e3219245404091818e404c06982bf086a150c2a084770b1200ec0048fed015202445c08e1b278a281432390ba8123320448c91670cee25540c6809081a716246c68123006a320414889210152459c4aa8f4916920aaa063c0b912de002493a40c1837a36c200bc0171ada2d1a05fc551256902be7cd8ba28153408470d409999a2328c5d28485186502362c982f281071f2c3e187f91bee3bc46e680de80c3025c063405387a2038c1e54041894a02e201ec033003302bc00686fb14490036057800d008202d401e8233005a006459f8b410e3e2cdc02980b9238a2b22029c019166e02bc59e8b41001a22ac4568fad08da11dc599860b011a2b22020c02d167e2d0438f8019166e2b24a0f822b00664dc481d402d801a02bc399813d0b9201042ac856127ca4bfc6ed80b5021e00b452e83d101962f0c0568bd4805b003439985c9008215642b093e5005a4bfc6ed80b5015e00cc1198b411592195c1a586910ac6006459b82dd15f21a340c188ab115a2cf406481d31672149c10892c1250a086c10f846d16663bfc06c860b151e0b0402986cf0dae1c6c0888b110bf6438c8fb40538c16208c44a8d9f1e621fe40d3856f0bda3c62020c019166e003416e8af90d1a1ccc0308a8f167a00cc0208fcf247a2d0406480b91672054436a8206808302bc0068061010600cc54780d705ba02d457c800d1592055405c80c9021e01042878098808300340aa80b9168202d4564814d0032010493e8657254219bc10d81d316721fbc0299321206603c204cc7870a4e1baa041c5c9167a020c5478b330c22297405780d700322cdc00682dd15f21a343998b3d03c60262030c019166e003416e8af90d1a172439980af167a018452e80831666078c06c860b01332d040648bc31b823cc405a86d50f31020e52e800d027a02bc23b8981016a032c0568bd717b22f6a030c00d167a006459b82dd15f21a340c180af01060ff475c829d162201843d980991666182c87987f71682032413a4099801a0b7457c8019166e3e0412d826a80c32c440068733015e1e043fc90f316664a0c23b850f1982)) (q (ReplayFast.packedGroup 6 0x11c1678059201a330c152850103fe1ccc028405993c63ce409b90cd2345011e00f82bd0a76005c7f790e905224cdc8b38e3f003e192400d8589077600dc804849d22fe1df4956804704da07fc028c421022a3302010c017006e00847f640478ad6110c067906880430a1c00b8589266e097c096853a803f432400bc01f002e45cc7019256802f008400f91731c061b2400b8ae08043007c8b98e030776008493a9137172a45640284021803e45cc70186c9000629ca00fc021003e0eec01dd27501710086091801f172a00dc6c680351a8a2dfc06190f8803f006c15983bb006e04f4032801f0042363475486c9006a01dc01d90d107ae072c15180a1053e21c426581b70a1e14b44d0895f03860dbc4a8403b8076007a010c01f004200ee15e8ea91b1a0142010c01f077600dc927803500ee093c22491a2803f363401083bb003600dc09e801f09a2374c01a8123049e45fc6e38390803f007c01083bb006e43448ed81fd1abd008600f813d0042363475486c900360eec01b812301de093c87c83911b7a0d0c7c880c30bca1c4438c8e41088a07f43c840219b1a048c1dd8ea901e9007e00d813d059d00261b080328007007c0048002803f000c0108109003d0086159900b19a6008460d803b17ce32ac645831905b500ee03e801f050a0acc8b98e290afe156c13e900b19a60084023803b17262fd45ee850300960fc41319102808f0acc5d68cdd1876327402583f122060adc16890e518ad00ee6dc87d30e7a1f441ee807d003e0a141598e290afe09f48058cd303920b6c18c8d2d185e311c2c98c210cb6409a00fc2b32016334c01d8021003e32240708c7506261a843788fc100f22bdc0ca8af524522b2200fd08719a60d2c00f802124aa1b2402c402180060acc85a401f8c6e000e159801f000642bc0488bf080070acc00f93ef0566007c70192a318ba2f1c6408cd517e2331484383fb00420c5c65192750112000c1f9401f85662f1c056908719a60ae4628801f006e45cc864809f19021b2492b8cd5262631b200fcbc7015a421c66982b918a233442b78ba5008e3204141801f07f6495c66a8ca321b638542a987d70fa620ec39e854d0be635ec33384a1226e12a493a830b172a05a4635401f856632048438cd3215e2fc462e801f237a0c246364047978e2e9401380ad210e334c15c8c5119a20acc6cd8ca3003e0f7470a8c6d0fa21f64125804719aa42bc1298bf1050a049c0408c32808f092c1598d9b19460f745d28cd10ade18ec0238bf11b5630cc04e8098815b2f1ca1e8c9519a60ad47598c50813b164c2f7878881370a140228bdc81230acc0a192a31c06022a044c0ad0112421c6694089826617cc0da4081855a012c0c7407d803638aa00ec01d16a6294400ec079003a2d341b08af4803b0d2c00e807d01022b241b28a2b0b922d4423a8cc1251a204c40c8df70ece02240328425084203fc6518cd117d232ba044c5c916a247047028f6f1525020603e8b01069e2b2403ec36906c20d5455e801d01122bdc09e8cd31152229c50c91e514ae0a840378a82803b007403e8080811301e402740819062065203ec07900fa036c396801d069608043e5881b046e013c8c64079810200f45be8033011201e4040809b046a0db41ed87c70ee63b4c5b6408980f202042a580891346261409989a5132e08bc3978e991d7a0ff41ab8f8912e102262a580790102006404d808901ce2e3416f8b831d323af41fe83551f122c3a044c54b00f20054040809b046a0db41ed87c70ee6177499f926080f302040e5809100f2334c5be803d0066005445f8b7b117a022411a836d00d63564034806716b617743e387cb0f86182c06c82672446330440287b10ff237dc22a87290b6216bc2e8808707263c7c04b8b6d0fca32e47df8b0a812f0db40bd87031f8a42ac741409180ca02045be803d006600545bd823506da02245ad85dd04ce488c1fe91f0811300cc23b854b1f5a2db435680b881033f3c4c0846d08ee02040448065007a00cc00a8b7b16b601ac51d85c905ba10c468b83fd04cd022609e8cd30d4600f401980b9002a0fec5bd8b5b046a01ac1a58267244616442b785b715c620a403092b88103260423b846d007a00540648b7b16b64a7475e85ad06961df468b406182a60d842484053946e1c840c580b514be49e42728eb102961f0a024cd8d0552014c024816b099210c2029d0af1d1200fc5c08d8d00920aa44ec8f7902ce04bc0298a4300c206f482d84610d460914183828a80c3012474480ed075605ac01f81670262131c86a81430cae0d2c03081b9016a03240068033021e07143e387ad039a2b8c8b48ada80c301240b584c700a64a145214053875601240b5803f02ce04bc0408f7913b23634154805300c2416a040d1d7165e38b2030c461082d014e024816b007e3de42c48167025e27647448b811b1a0c5477b85d7082e11dc0de40498092059426084c9055236345c0858900a63f3c1208a4306ee0c546da822100b5014e7448589009205945c08163098e13242b88053000e102c9d984091e6a116499c81131afe0c5202ac73527a9014e0248d8d09920aa421840498cea1adc35e902f0552363470d804920421fc47184049807e0eac60c403199ba1bc469640258036366a00bc13d009201546698bc3076a005c0e38fcf0196) (ReplayFast.packedGroup 6 0x2a8454f806b003300644a5406b88ea378c019401f84fa2a7c00f803d027208e4507803306d20ce403587c70f961dcc3b4820b152a152c7698a98803f2a7c01e8139141e2a7400f92288123182c6ca401180220072044c0890b924dc49bf8c8081134dfca14937f07b1020678887cb0f821e041df85230daa11bc0ed84ad1ed101de0068033097a3b0c39790e116d101be70a8845171d01b601190a6806f000c121800300da3eb400182cd0a9600da036c477006d01960ba80c480c7198c00ecac900ca2b7c39781170066018c00e917d14be0ce4528835503c20b7419d406580c602d43e58ae300ee00cc0378a5115c21f2442187f90f8e20143e1811715be01b403182391142228c0ec808115aa08b406c88931e8a43cc0f4806500d2019c2f885ed014e0ff42c885ad029e025c219843115b232e41fc818702ce0482040c01d00de00cc56f8ae314a22b843e388550f8604f4397806d08ee152c56c87030d0246ec1648d5a80ef018c087406f80c6043c5718063016a007439986a30f8a21343e587c10f021f1c3b987c315be1cbc08b806d1142228c037807715b61b5428d84e51f2e076c925886d029618e457f8eb10c0e212a037cadf022e0074036803300c608e4094819700de285c56a82dd0a9614ec6ea8ad880ef2b7c036801d0a4e4a140378ad480eb1a943c64063803a018c23b898115c206042a5807700e9018e00e807915aa0204570872500c6072c08b823901b22b7c036860b11263d1452f93510be61f2c3e187c90ed21fe4421820b1d9a43cc0f48027009a16ec80a85910eaa1ce4202868105921c0a040c01d130211b456a8adf00df1a8c00e806f069614ec334805680c72b5400e8079027a0bac1de83a1044e007412080630d461ccc4c0846d01020d2c0378ade810306ec7ab81c1249a489c7d384670c3e4ab47908245058901be08b872522fa429c75e88a1114600cc035802280c71c9408b80d9039608e45708adf00da182c9b8917d214e3af43948d0b0f96228445180330b6216bc03487f901761a6c766402381b2182c39782390f961f0c3e487690ff2210c10584570c62019c2c885f10bda3d9c2db86d110521e3439c86850809007e1b48032803b045c5648add004600749598ae2803b2b7411d802300da04f4048806f19a6018c0408089003e300c37a86a3003a2592048cac915ba008c396935f021e297a037c06f01032ecc011406380c629f2037c08100de2492040c08907420202044cac915ba2034011408180c629f456e823b004601b400f82270a1e0d2c040806315920d9c0dd8f5715c600cc9b8827923d20f640b7869513b60b94249810a8103020405c406f80c6008c0368add110e221403789b880c704f40118ac906ce0244669808915ba48a4406834b07421bd40318047157a0a741aa80bc81232b240118add00da015c0b04089827a0d9c56e802315923b941d08e17103e1f3404880891592008c5098339017902460488367004601b456e8ac91bce0d2c0314091956a2b740118e17103e1f340368ac91dca379c1aa896525260e841b3813d008e0a7455f40818006294c04c8091004601b456e8ac9047a4ac440f87cd013a02040a0895122f90206040813d013e0f24044409f813a2b845648add013e068c0ca409f813e0274570809915ba008c0368ac9047a4ac440f87cd22fa0d2c1ab8063157a22ec058409f95ba02745648099004601b46018de6813b045c04c8add004601b4564823d2562207c3e680911dca45f404e8a83075229e44a4833906aa283453b813d07421a541a582f5221a01f603e8046813b026456e802300da2b2411e92b1103e1f348be834b1dca0e8404086a3027a02740318047053a02f400e835507522ac204ec09915ba008c0368ac9047a4ac440f87cd22fa3b9404084a1013a284c1b480bc813b0d2c926870f0e2e02a48d493aa8103026456e802300da2b2411e92b1103e1f34048808101d226e4772917d06960e74174833900c6269a04cc4a10965024656e80910a3a0204011806d1592065406b823d0c1a3c141468f2b16560a4c40980270ade37dc1c98e1e8123008c040806d15ba2b2411e8de71d6a045c00fd2b1102637dc40d881f0c1a3a74231872d1b160dbc7858e1f104e009c3ae8381070609c4411801f03261a9c1b887b720e5022614e80468103072c56e851f004601b40878c2a8047075c0118ac880fb093c12684488047258456e8731023208ec0018a6d00fa2b8429f940f103e28dc0b087cd0e6204641a5896d0d2a443452f83a10b922bdc28482f50d96305c126802280fb378c56e4071a2fa1f2c3fc86df0ba2009c85382670b2201342b780d90f861ee41f082991b3201c40ba8a1b0879012e413804b010a009c0af4077998201b608b81d7159201dc5708ae300da02d42398ad50a962b6478887c710aa1a043e1813d19a618a43118f8680ef01b4239846d2582143c0198ae315aa02d4087854b1e222b643e387cb02f61dcc3c080f914362b6c293812900ee0682036c46d130211cc2368ae11f5a00cc56a80b90a9601b203bc0fd24b101ce94d8cb680b34f2c7e7915480a3182c516404780360b3a01bc23f1415008682a925f16f1007e30680d7039e01ca00bc017266e320400b80210126005c99b801f1fde0a4403b90e90c92006c2c483bb006e04f48b38e3f278a))) (q (q (ReplayFast.packedGroup 6 0x40bc4f38db50e2a1a744318cb720fa0102015c37b002e008400a800b19a619d46599275003d009e00b8b9317ea2ee45f3809b1c2900864b7801599020074250800b19a60acc1bb837b064a09f400b801b1522093c02a8049002a00840178cb3194e2f2c5d48c3700620fb401380d3017e1f42010c017009200ac0058cd31966006c15982bd00ae0084017cc33174a09ec651402b975a337461d827b195500866538bcb175230dc62a83dd005e1dd443e85d305c23c244288d090466215c36b81a90055005602483770016334c01985b9098a36d401e80c9046a00843e18df700b6011c01c8b7b002a01ac4b18c9480b701240a183a121c24e3c5b6405586f6093c548801b06ee019c0498315211e088410e818900c2290c00b8e3100b60152030c221098644440304067803a006c86e8a91002e0ddc19282b30066325415e8bc717e2364c5d28c51004e0534059406589860822030c675012638b42618645195a082202cc2d10dd10066842801880af2e6400c405385c60062028c5df2541013605c81530065004e35e86b707ee033c20c84e908d6056c009400d801a08a47cf84bc809702246684037866e00da008c2a9011219ac008403789ea008a015c3b301ae1834390806700561e943df886910460b64436829680571e0410c8191112d008e0198a37007a08d4032802b0316008c01b8a591d7e1f2442186a3146e2604447889108da11dc0548a2c806f019403c8023947628dc01e8033046a00ac0f08ebf0f8e1dcc01b80650e6602d4011846d03aa369c7d2861d086e101c960820d146228cc29384ff02524ab41a98dd48047000c01e8033046a062c0f08a0b016a22444478a371d7e1f2c3c087c70f5a1f0c01b80231bde012c03380f7029e076c44b8a3314460a748ab801d00ae0b9c18d404b807a00cc11a802b031628dc75f87cb0ed201943978103042a01642b34023807a00cc015818b03c202d403287330d46143c960888f146e11dc0288022806f078451d80b50056019409e8019031628dc01e8033046a3afc3e18df71c3e092401a860d0e661a8c01b80230a1e149c5198fe300a602948844023946e224411a8ebf0a8a4a0c2368023145900de51b818b1122006401e8033046a3afc3e18df71c3e334c2e98249052a1f2c3c080350c1a000c05c81290a46037404080e5112e28cc0258a2317262e548ab402b8316013403280370a5a01d42948a37006600f451c8d590f8a213405c8a3314b200aa01bca3700ca00cc01e8a3906da013401b8d590f92210c3e18df70f961da474f91130e1e11b423b806105a2493451d803d146e35643e488430f961fe43b487c306da08d43dc8a37007a1cbc0018891111e28b4a218a2301b2182c36f820b012218c47a28fe5010e17442d880710cfe1b7478c4061839600f439780030032387c7f48f0f00f217c4042837b058638bc63b404d947600cc01e8065147202d451b8d590f92210c3e587f90ed21f1c40282350e5e0efc8f68891111e02e403081d5145a182c36f90f3041602443188f4500da021c2e88591009a01a42d88a33012e160a030c13d00ca11dc0304075947200cc01e8a371ab21f2c3fc8065148a152c1ac813b147d01b63e2884d0f861b5403a928680cb019400e406b852a0a7470f801880cb00cc01e8361007a28dc0c592291469018e39c8d9d0f8637dc78f87cb0ff21f1c3d88f25010647d471a4061946e2ca40448ea90945007e6688ba519460a1418680451865006600c8061016a007c550813900c60904032801f0066294454f88b90f961da43e388550f5a08d400e8aa30cbe4594035806d152e3eb4296846d152a3d1443b807b064501b6032801f0066294454f88b90f8e1eb47ad801c80d7152c54c4065803a0ee45514063803e01ac54e4061803e01ac54e801f154200cc00e83b7003e294454f88b90f961fe43b482351aaa018409f889f155a152c55384731e8a10f48798877214e029c055806480c300cc00e8d550f0647b454b8a9901e62a6a011c0231d61007e551806300c2007c00e8a9f027208e41dc8ebf0f961e0454e8fcf006602d41c38a9a80c7018400f80631f9e2a72031ca9f027208e40758ebf00c2007c0368a9c803f007c030c1390132007200fc033153e2a5c00e806102a60d84031801f141e172409e872f1902173c1b9817302f22a2c5448a8707723864399869325364a242758ad1181e26ec74f92d524ba2b0a04cca9f101a48a41dc836112a5018e09c80a1152e0e8454f872f14be1f144268aa300c6027c1e48a8d003a1b5c3318e3d0a1e3f3404e8aa301422a5c031809f003a198c1e48a8d003e283c54f872f0742297c3e387ad0ee608e44a7836102a6375418f8aab01322a22031c0a1015a007c5078a971546018c54f82dd07422a1400e834d0e5e297c3e387ad0b1a0c8a056ca9d013b0e8454f880d0006055c0508a97013a0f240ae801d102a00ca050c0a1013a04e405683c9013d02b654f819d154502a6011809081430e8454f872f154604e454e8a5f1f9e02d40368a9b0a361cbc52f87cb0f0202d40ed8597003901b600f8a0f05ba2a1444d889902722a8c3518a9f0a4e00cc960928506aa11b40368a94813f000c526409d951a0274549809f0746007204fc09d15262abc406813e813b04e454f8a8d003211d41d48ec281330dcc8e6406b8272) (ReplayFast.packedGroup 5 0x366c004800b0ad201240008003001e00140ac8cdc800b00146698cb30019003e0008a6e801b00146698ca318662e94022806e8017334400080071b36005c142800519a615bc6518c3317e22e940229330801300046cd8017000e0a1413e8cd10d46328c6198b891749001e0008003000e172448740079902000400180b70d92005c857808a80030004003852128a1001e00880018002007400a8c81001a00240164001800e00fc0a18001003a00541a580491d82003c005832f02da40bc0b58f4b165e489c00b93b3002611b44b1807680273b04399805f00e5002e005800700020054351800f06e6007400b93b3009210c40098285007e033c230840b080e03040b181ef0c6a01f44b140138e663f3c94d84770f9e3952007c015000e01248a2803f0002008c01a83750a4a13d4218833d1cd609bc09a84bb018207c40b18040801b0d7c0114007800e005c0454007800e000400e80150016005c00d800d0d7a386c21884350c8e408422f800f09ea008c66980b919964ffc0268026801f0a14979400d800200ec003c001000e005c21a4007802a0004351800b002e10c4003800d008e044c24785a90812104431a808f0145003600a80070002005c218800b001a0a1425086a304ed003615e866d0cde1adc35e801b00463fb427a800f0b52016402e85812542014c25c85df078a02541e6400780161284000801d166243740068c950002005c21882bd000d003600b801e800f008c1ba852509ea091c9de4001802a0004243896f0016334c0008049002a131400392c119824e3c0274007806600f411a834b002a000426280c907b61f1c3d683f70016334c0248cb3004a00fc00e84250832012c00383a100fe258c023902502c62d0c22440078b720f8c0248ec10696050c351831b0646092c173863b0b8238bc812827d2086023426f856a800300541ec896f0002006c00e8065275d00064b783a121ce010c2c5801b0696007400a8033007a08d41e987c70f5a000432b86bd0d6e3ffc33684c3039a0c7405a82e707923f3c04a8007002603349638050800300f4019823506960e841e987c70f621eb400a82bd21ce006400d8017003a38bc1b9827d00160acc0068cc100420b9c6e9831b099e165c5e3850f03ee14b41e482fd283600040688f7d023a2c1458380fd1d1d00866698c9f09e209fc48481050b2616d45cd400d807a00cc11a83d30f8e1eb413e86a308da106465783df00420b9c6e9831b099e2e940148597178e05340a3850f0a5a3104376800c8043335464f827f011a308441487390f1e431403180ae802b4dc4640801500420ddc1bd80171522093401580491fe2)) (q (ReplayFast.packedGroup 1 0xc003800119aa00145f8831100120dd401b8c6c8013000c22040018002094a003c00104a1001600081708007000400392a3000200740038017050a) (ReplayFast.packedGroup 0 0x3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26070 : (runProg 6 (evenMask 217) (s26070,get4 s26070 0) p26070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h76 h82 h88 h90 h96 h100 h102 h108 h120 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s26070 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z718,(R (R (R Z5164 u38 38) u102 102) u126 126),Z718,Z718⟩,⟨Z1783,Z7108,Z1783,Z1783⟩,(R (R (R Z2803 u102 102) u120 120) u126 126)⟩,⟨⟨Z194,(R (R (R Z4087 u38 38) u76 76) u102 102),Z194,Z194⟩,⟨Z980,(R Z5427 u90 90),Z980,Z980⟩,⟨Z2083,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),Z2083,Z2083⟩,(R u63 Z3024 63)⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4850 u38 38) u96 96) u102 102),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5607 u96 96) u126 126),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2330,Z7648,Z2330,Z2330⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z530 15),(R (R (R Z5009 u76 76) u96 96) u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1455,(R Z5820 u120 120),Z1455,Z1455⟩,(R u113 Z2572 113),Z3456⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z747 79),(R Z5247 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1851 100),Z7162,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2860⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4385 u38 38) u90 90) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1053,(R (R Z5479 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2136,(R (R Z7524 u24 24) u88 88),Z2136,Z2136⟩,Z3068⟩,⟨⟨Z406,(R Z4904 u76 76),Z406,Z406⟩,⟨(R Z1313 u18 18),(R (R Z5673 u38 38) u102 102),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2364,Z7697,Z2364,Z2364⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z591 u44 44),(R (R Z5054 u76 76) u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1500,(R (R Z6795 u24 24) u88 88),Z1500,Z1500⟩,(R u113 Z2632 113),Z3536⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z788 79),Z5294,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1912,(R (R Z7365 u44 44) u108 108),Z1912,Z1912⟩,(R u49 Z2932 49)⟩,⟨⟨Z285,(R (R (R Z4620 u38 38) u102 102) u126 126),Z285,Z285⟩,⟨(R u82 Z1109 82),(R Z5525 u90 90),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2172,(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),Z2172,Z2172⟩,Z3115⟩,⟨⟨Z455,(R Z4933 u76 76),Z455,Z455⟩,⟨(R Z1388 u95 95),(R (R (R (R Z5724 u38 38) u96 96) u102 102) u126 126),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2494,(R (R Z7759 u44 44) u108 108),Z2494,Z2494⟩,Z3324⟩,⟨⟨(R u79 Z657 79),(R Z5101 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1517,(R (R Z6948 u24 24) u88 88),Z1517,Z1517⟩,(R u100 Z2683 100),Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z940,(R (R Z5372 u96 96) u126 126),Z940,Z940⟩,⟨Z2010,(R (R Z7489 u24 24) u88 88),Z2010,Z2010⟩,Z2981⟩,⟨⟨(R u79 Z328 79),Z4782,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R (R Z5557 u38 38) u90 90) u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2229,Z7567,Z2229,Z2229⟩,(R u127 Z3163 127)⟩,⟨⟨Z485,(R (R (R Z4976 u76 76) u90 90) u120 120),Z485,Z485⟩,⟨Z1406,(R (R Z5798 u38 38) u102 102),Z1406,Z1406⟩,⟨(R u113 Z2530 113),Z7839,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3392⟩,⟨⟨Z697,(R Z5135 u120 120),Z697,Z697⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7082 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2739 113),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z722,(R Z5180 u120 120),Z722,Z722⟩,⟨(R u100 Z1797 100),Z7117,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u63 Z2811 63)⟩,⟨⟨(R u1 Z206 1),(R (R Z4153 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u82 Z1000 82),Z5439,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2108,(R (R Z7511 u24 24) u88 88),Z2108,Z2108⟩,(R u63 Z3035 63)⟩,⟨⟨Z383,(R (R Z4868 u38 38) u102 102),Z383,Z383⟩,⟨Z1291,(R (R Z5623 u38 38) u102 102),Z1291,Z1291⟩,⟨(R Z2344 u111 111),(R (R Z7673 u44 44) u108 108),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1471 u31 31),Z5848,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u113 (R u82 Z2576 82) 113),Z3463⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z758,(R Z5266 u96 96),Z758,Z758⟩,⟨(R u100 Z1863 100),(R (R Z7293 u24 24) u88 88),(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2871⟩,⟨⟨Z250,(R (R Z4419 u90 90) u126 126),Z250,Z250⟩,⟨Z1063,(R Z5493 u126 126),Z1063,Z1063⟩,⟨Z2144,(R (R Z7529 u24 24) u88 88),Z2144,Z2144⟩,Z3086⟩,⟨⟨(R u1 Z415 1),(R Z4909 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1349,(R (R Z5678 u38 38) u102 102),Z1349,Z1349⟩,⟨Z2378,Z7717,Z2378,Z2378⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z621 15),(R Z5062 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,(R (R Z6803 u24 24) u88 88),Z1504,Z1504⟩,(R u113 Z2636 113),Z3553⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5310 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),(R (R Z7401 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u113 Z2947 113)⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4742 u38 38) u76 76) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u82 Z1120 82),(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2182,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z2182,Z2182⟩,(R Z3121 u108 108)⟩,⟨⟨Z463,(R (R Z4952 u76 76) u90 90),Z463,Z463⟩,⟨(R Z1393 u95 95),(R (R Z5747 u96 96) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2503 u108 108) u111 111),Z7766,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3328⟩,⟨⟨Z669,(R (R (R Z5106 u38 38) u90 90) u102 102),Z669,Z669⟩,⟨Z1534,(R (R Z6955 u24 24) u88 88),Z1534,Z1534⟩,(R u100 Z2693 100),Z3617⟩⟩,⟨⟨⟨Z152,Z3878,Z152,Z152⟩,⟨Z950,(R (R Z5385 u38 38) u102 102),Z950,Z950⟩,⟨(R Z2028 u111 111),(R (R Z7494 u24 24) u88 88),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z2989⟩,⟨⟨(R u79 Z340 79),(R Z4799 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1236,(R Z5567 u90 90),Z1236,Z1236⟩,⟨(R (R Z2237 u108 108) u111 111),Z7614,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R Z3175 u126 126)⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4982 u38 38) u76 76) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1411,(R (R Z5803 u38 38) u102 102),Z1411,Z1411⟩,(R u113 Z2537 113),Z3397⟩,⟨⟨Z705,(R Z5141 u96 96),Z705,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7086 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2750,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z728 15),Z5220,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1801 100),Z7125,(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u63 Z2826 63)⟩,⟨⟨(R u65 Z221 65),(R (R Z4219 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1012 82),(R Z5462 u96 96),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2115,(R (R Z7515 u24 24) u88 88),Z2115,Z2115⟩,(R u127 Z3049 127)⟩,⟨⟨Z394,(R (R (R Z4873 u38 38) u102 102) u120 120),Z394,Z394⟩,⟨Z1298,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1298,Z1298⟩,⟨Z2349,(R (R Z7680 u44 44) u108 108),Z2349,Z2349⟩,(R u127 Z3249 127)⟩,⟨⟨Z567,(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),Z567,Z567⟩,⟨Z1481,Z6719,Z1481,Z1481⟩,(R u49 Z2597 49),Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z762 15),(R (R Z5279 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z7311 u24 24) u88 88),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R Z2883 u24 24)⟩,⟨⟨(R Z270 u38 38),(R (R Z4592 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1075 u81 81),(R Z5509 u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2154,(R (R Z7535 u24 24) u88 88),Z2154,Z2154⟩,(R Z3096 u44 44)⟩,⟨⟨(R u65 Z437 65),(R (R Z4918 u76 76) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1362 u31 31),(R Z5704 u126 126),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2396 u102 102),(R (R Z7726 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z633 15),(R Z5074 u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1509,Z6836,Z1509,Z1509⟩,Z2658,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z5329 u90 90) u96 96),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1977,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),Z1977,Z1977⟩,(R u113 Z2956 113)⟩,⟨⟨Z300,(R (R Z4750 u76 76) u126 126),Z300,Z300⟩,⟨Z1129,(R (R Z5540 u90 90) u96 96),Z1129,Z1129⟩,⟨(R Z2186 u108 108),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u63 Z3125 63)⟩,⟨⟨Z473,(R Z4964 u76 76),Z473,Z473⟩,⟨Z1398,(R (R (R Z5751 u96 96) u120 120) u126 126),Z1398,Z1398⟩,⟨(R u49 Z2514 49),Z7799,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3357⟩,⟨⟨Z688,(R (R Z5114 u90 90) u126 126),Z688,Z688⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),Z6971,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,(R u49 Z2706 49),Z3632⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3882,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z961,(R (R (R Z5389 u38 38) u102 102) u126 126),Z961,Z961⟩,⟨Z2039,(R (R Z7498 u24 24) u88 88),Z2039,Z2039⟩,(R Z3012 u126 126)⟩,⟨⟨(R u79 Z346 79),(R (R Z4815 u90 90) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1259,(R (R Z5574 u90 90) u120 120),Z1259,Z1259⟩,⟨Z2300,Z7635,Z2300,Z2300⟩,Z3195⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4990 u76 76) u126 126),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1418,(R (R (R Z5810 u38 38) u102 102) u126 126),Z1418,Z1418⟩,(R u49 Z2543 49),Z3420⟩,⟨⟨Z710,(R (R Z5147 u96 96) u126 126),Z710,Z710⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2764,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z5234 u90 90) u126 126),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R u100 Z1845 100),Z7133,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u127 Z2849 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z4333 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1046,(R (R Z5475 u38 38) u102 102),Z1046,Z1046⟩,⟨Z2128,(R (R Z7519 u24 24) u88 88),Z2128,Z2128⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z402 u88 88),(R Z4886 u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1307,(R (R Z5660 u96 96) u120 120),Z1307,Z1307⟩,⟨Z2355,Z7690,Z2355,Z2355⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z587 u44 44),(R Z5038 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1495 u95 95),Z6768,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u113 Z2621 113),Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z766 15),(R (R Z5283 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1885,(R (R Z7318 u24 24) u88 88),Z1885,Z1885⟩,(R u49 Z2920 49)⟩,⟨⟨Z275,(R (R (R Z4612 u38 38) u102 102) u120 120),Z275,Z275⟩,⟨Z1086,(R (R Z5518 u90 90) u120 120),Z1086,Z1086⟩,⟨Z2168,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z2168,Z2168⟩,Z3106⟩,⟨⟨(R u65 Z447 65),(R Z4925 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1370,Z1370⟩,⟨Z2454,(R (R Z7749 u44 44) u108 108),Z2454,Z2454⟩,Z3318⟩,⟨⟨(R u79 Z646 79),(R Z5088 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1513,(R (R Z6887 u24 24) u88 88),Z1513,Z1513⟩,(R Z2672 u36 36),Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z5354 u38 38) u102 102),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z2004,Z7440,Z2004,Z2004⟩,Z2966⟩,⟨⟨(R u15 Z309 15),(R (R Z4759 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R (R Z5553 u38 38) u90 90) u102 102),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2204,(R (R Z7563 u24 24) u88 88),Z2204,Z2204⟩,(R u63 Z3136 63)⟩,⟨⟨Z481,(R (R (R Z4968 u76 76) u90 90) u96 96),Z481,Z481⟩,⟨Z1402,(R (R (R Z5793 u38 38) u102 102) u120 120),Z1402,Z1402⟩,⟨(R u113 Z2525 113),(R (R Z7823 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3375⟩,⟨⟨Z692,(R Z5127 u96 96),Z692,Z692⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z7028 u44 44) u108 108),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,(R u113 Z2731 113),Z3639⟩⟩,⟨⟨⟨Z179,Z3886,Z179,Z179⟩,⟨(R Z967 u81 81),(R Z5419 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u100 Z2063 100),(R (R Z7503 u24 24) u88 88),(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R (R Z3016 u90 90) u126 126)⟩,⟨⟨Z357,(R (R Z4823 u90 90) u120 120),Z357,Z357⟩,⟨Z1277,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1277,Z1277⟩,⟨Z2326,Z7641,Z2326,Z2326⟩,Z3200⟩,⟨⟨(R u15 Z518 15),(R (R Z5001 u76 76) u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R (R Z5814 u38 38) u102 102) u120 120),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u49 Z2549 49),Z3445⟩,⟨⟨Z714,(R (R Z5160 u38 38) u102 102),Z714,Z714⟩,⟨(R u100 Z1753 100),(R (R Z7094 u24 24) u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2778 u38 38),Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z719,Z5174,Z719,Z719⟩,⟨(R Z1788 u36 36),Z7112,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z2805 u102 102) u120 120) u126 126)⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z990,(R (R Z5430 u90 90) u126 126),Z990,Z990⟩,⟨Z2084,(R (R Z7508 u24 24) u88 88),Z2084,Z2084⟩,(R u63 Z3025 63)⟩,⟨⟨(R Z378 u24 24),(R Z4855 u96 96),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5618 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2339,Z7651,Z2339,Z2339⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5010 u76 76) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1456,(R Z5837 u126 126),Z1456,Z1456⟩,(R u113 Z2573 113),Z3458⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3767,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z748 79),(R (R Z5249 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1856 100),(R (R Z7165 u44 44) u108 108),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2862⟩,⟨⟨Z244,(R (R (R Z4387 u38 38) u90 90) u102 102),Z244,Z244⟩,⟨Z1057,(R (R (R Z5480 u38 38) u102 102) u126 126),Z1057,Z1057⟩,⟨Z2141,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z2141,Z2141⟩,Z3071⟩,⟨⟨(R u1 Z408 1),(R Z4906 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1314 u18 18),(R (R Z5675 u38 38) u102 102),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2367,Z7708,Z2367,Z2367⟩,(R u63 Z3267 63)⟩,⟨⟨Z618,(R (R (R Z5055 u76 76) u120 120) u126 126),Z618,Z618⟩,⟨Z1501,(R (R Z6797 u24 24) u88 88),Z1501,Z1501⟩,(R u113 Z2633 113),Z3539⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3829,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z793 79),Z5296,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1913,(R (R Z7398 u24 24) u88 88),Z1913,Z1913⟩,(R u113 Z2940 113)⟩,⟨⟨Z287,(R Z4733 u76 76),Z287,Z287⟩,⟨Z1110,(R Z5528 u90 90),Z1110,Z1110⟩,⟨Z2179,(R (R Z7548 u24 24) u88 88),Z2179,Z2179⟩,(R Z3118 u108 108)⟩,⟨⟨Z459,(R Z4935 u76 76),Z459,Z459⟩,⟨(R Z1389 u95 95),(R (R Z5731 u96 96) u126 126),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2495,(R (R Z7761 u44 44) u108 108),Z2495,Z2495⟩,Z3325⟩,⟨⟨(R u79 Z658 79),(R Z5102 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1518,(R (R Z6949 u24 24) u88 88),Z1518,Z1518⟩,(R u100 Z2687 100),Z3614⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,⟨Z941,(R (R Z5382 u38 38) u102 102),Z941,Z941⟩,⟨Z2015,(R (R Z7490 u24 24) u88 88),Z2015,Z2015⟩,Z2984⟩,⟨⟨(R u79 Z331 79),Z4784,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2230,(R (R Z7583 u44 44) u108 108),Z2230,Z2230⟩,(R u127 Z3164 127)⟩,⟨⟨Z492,(R (R Z4977 u76 76) u90 90),Z492,Z492⟩,⟨Z1407,(R (R (R Z5799 u38 38) u102 102) u120 120),Z1407,Z1407⟩,⟨(R u113 Z2531 113),(R (R Z7845 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3393⟩,⟨⟨Z702,(R Z5137 u126 126),Z702,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7083 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2743 113),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z723,(R (R Z5199 u38 38) u102 102),Z723,Z723⟩,⟨(R u100 Z1798 100),Z7118,(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u63 Z2814 63)⟩,⟨⟨(R u1 Z211 1),(R (R Z4155 u38 38) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1005,(R Z5442 u126 126),Z1005,Z1005⟩,⟨Z2110,(R (R Z7512 u24 24) u88 88),Z2110,Z2110⟩,(R u63 Z3036 63)⟩,⟨⟨Z386,(R (R Z4869 u38 38) u102 102),Z386,Z386⟩,⟨Z1292,(R (R (R Z5624 u38 38) u102 102) u126 126),Z1292,Z1292⟩,⟨(R Z2345 u111 111),Z7677,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,(R Z5850 u120 120),Z1478,Z1478⟩,(R u113 (R u82 Z2577 82) 113),Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z759 15),(R (R Z5267 u96 96) u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z7307 u24 24) u88 88),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,Z2880⟩,⟨⟨Z258,(R (R (R Z4517 u38 38) u96 96) u102 102),Z258,Z258⟩,⟨(R Z1070 u81 81),Z5495,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2145,(R (R Z7530 u24 24) u88 88),Z2145,Z2145⟩,(R Z3092 u44 44)⟩,⟨⟨(R u1 Z424 1),(R (R Z4910 u76 76) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1350,(R (R (R Z5679 u38 38) u102 102) u126 126),Z1350,Z1350⟩,⟨Z2381,(R (R Z7723 u44 44) u108 108),Z2381,Z2381⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5064 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1505,(R (R Z6804 u24 24) u88 88),Z1505,Z1505⟩,Z2645,Z3557⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5312 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1920 u102 102),(R (R Z7402 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u113 Z2952 113)⟩,⟨⟨(R Z297 u102 102),(R Z4747 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u82 Z1121 82),(R (R Z5535 u90 90) u96 96),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2183 u108 108),(R (R Z7554 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3122 u108 108)⟩,⟨⟨Z465,(R (R Z4955 u76 76) u96 96),Z465,Z465⟩,⟨Z1394,(R Z5748 u96 96),Z1394,Z1394⟩,⟨(R (R Z2505 u108 108) u111 111),Z7767,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3351⟩,⟨⟨Z671,(R Z5108 u90 90),Z671,Z671⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R Z6956 u24 24) u88 88),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,(R Z2695 u120 120),Z3618⟩⟩,⟨⟨⟨Z158,Z3879,Z158,Z158⟩,⟨Z951,(R (R Z5386 u38 38) u102 102),Z951,Z951⟩,⟨(R Z2029 u111 111),(R (R Z7495 u24 24) u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z2990⟩,⟨⟨(R u79 Z341 79),(R (R Z4804 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1239,(R Z5568 u90 90),Z1239,Z1239⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7623 u44 44) u108 108),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3182⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4984 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1412,(R (R (R Z5804 u38 38) u102 102) u120 120),Z1412,Z1412⟩,(R u113 (R Z2540 u81 81) 113),Z3399⟩,⟨⟨Z706,(R Z5144 u96 96),Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7087 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2753,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z731 15),(R Z5223 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,Z7127,Z1808,Z1808⟩,Z2829⟩,⟨⟨(R u65 Z225 65),Z4224,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1021 u88 88),(R (R Z5463 u96 96) u126 126),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2116,(R (R Z7516 u24 24) u88 88),Z2116,Z2116⟩,(R u127 Z3050 127)⟩,⟨⟨Z397,(R (R (R Z4875 u38 38) u102 102) u126 126),Z397,Z397⟩,⟨Z1300,(R Z5655 u96 96),Z1300,Z1300⟩,⟨Z2351,Z7683,Z2351,Z2351⟩,(R u127 Z3250 127)⟩,⟨⟨Z573,(R (R (R Z5027 u38 38) u76 76) u102 102),Z573,Z573⟩,⟨Z1490,(R (R Z6734 u24 24) u88 88),Z1490,Z1490⟩,(R u49 Z2598 49),Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z763 15),(R (R Z5280 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,(R Z2884 u24 24)⟩,⟨⟨(R Z271 u38 38),(R (R Z4593 u38 38) u102 102),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1076,(R (R Z5510 u90 90) u96 96),Z1076,Z1076⟩,⟨Z2155,(R (R Z7536 u24 24) u88 88),Z2155,Z2155⟩,(R Z3097 u44 44)⟩,⟨⟨(R u65 Z440 65),(R (R Z4920 u76 76) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1364 u31 31),(R (R (R Z5717 u38 38) u96 96) u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2398 u102 102) u126 126),Z7728,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z634 15),(R Z5077 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,Z6838,Z1510,Z1510⟩,Z2665,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R (R Z5331 u38 38) u90 90) u102 102),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z1978,(R (R Z7407 u24 24) u88 88),Z1978,Z1978⟩,(R u113 Z2958 113)⟩,⟨⟨(R u15 Z302 15),Z4753,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1148,(R (R (R Z5541 u90 90) u96 96) u126 126),Z1148,Z1148⟩,⟨Z2187,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z2187,Z2187⟩,(R u63 Z3126 63)⟩,⟨⟨Z475,(R (R Z4965 u76 76) u126 126),Z475,Z475⟩,⟨Z1399,(R (R Z5752 u96 96) u126 126),Z1399,Z1399⟩,⟨(R u49 Z2515 49),(R (R Z7808 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3359⟩,⟨⟨Z689,(R Z5116 u96 96),Z689,Z689⟩,⟨(R (R Z1627 u24 24) u31 31),Z6978,(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,(R u49 Z2707 49),Z3633⟩⟩,⟨⟨⟨Z173,Z3883,Z173,Z173⟩,⟨(R Z964 u81 81),Z5401,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2040,(R (R Z7499 u24 24) u88 88),Z2040,Z2040⟩,(R (R Z3013 u90 90) u126 126)⟩,⟨⟨Z349,(R (R (R Z4817 u38 38) u90 90) u102 102),Z349,Z349⟩,⟨Z1260,(R (R Z5581 u90 90) u120 120),Z1260,Z1260⟩,⟨Z2301,Z7637,Z2301,Z2301⟩,Z3196⟩,⟨⟨Z512,(R (R Z4991 u76 76) u96 96),Z512,Z512⟩,⟨Z1429,(R (R (R Z5811 u38 38) u102 102) u120 120),Z1429,Z1429⟩,(R u49 Z2544 49),Z3434⟩,⟨⟨Z711,(R (R Z5157 u38 38) u102 102),Z711,Z711⟩,⟨(R Z1736 u36 36),(R (R Z7091 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2768,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z742 79),(R Z5236 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1847 100),Z7136,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u127 Z2850 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z4335 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1048,(R (R Z5476 u38 38) u102 102),Z1048,Z1048⟩,⟨Z2133,(R (R Z7520 u24 24) u88 88),Z2133,Z2133⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z403 u88 88),(R Z4900 u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1309 u18 18),(R Z5661 u96 96),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2358,(R (R Z7692 u44 44) u108 108),Z2358,Z2358⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R Z588 u44 44),(R Z5040 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1496 u95 95),(R (R Z6779 u24 24) u88 88),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2622 113),Z3519⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3823,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z767 15),(R (R (R Z5284 u38 38) u102 102) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),(R (R Z7319 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u49 Z2921 49)⟩,⟨⟨Z276,(R (R Z4616 u38 38) u102 102),Z276,Z276⟩,⟨Z1096,(R Z5519 u90 90),Z1096,Z1096⟩,⟨Z2169,(R (R Z7542 u24 24) u88 88),Z2169,Z2169⟩,Z3108⟩,⟨⟨(R u65 Z449 65),(R (R Z4926 u76 76) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,(R (R (R Z5721 u38 38) u96 96) u102 102),Z1371,Z1371⟩,⟨(R (R Z2477 u44 44) u47 47),(R (R Z7754 u44 44) u108 108),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,Z3319⟩,⟨⟨(R u79 Z647 79),Z5089,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1514,Z6889,Z1514,Z1514⟩,(R Z2673 u36 36),Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z917,Z5356,Z917,Z917⟩,⟨Z2006,Z7449,Z2006,Z2006⟩,Z2969⟩,⟨⟨(R u15 Z315 15),Z4761,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1168,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1168,Z1168⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z7564 u24 24) u88 88),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R u63 Z3137 63)⟩,⟨⟨Z482,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z482,Z482⟩,⟨Z1403,(R (R (R Z5795 u38 38) u102 102) u126 126),Z1403,Z1403⟩,⟨(R u113 Z2526 113),(R (R Z7825 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3376⟩,⟨⟨Z694,(R (R Z5129 u38 38) u102 102),Z694,Z694⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z7029 u44 44) u108 108),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,(R u113 Z2732 113),Z3641⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3984,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z969 u81 81),(R (R Z5420 u90 90) u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2065,(R (R Z7504 u24 24) u88 88),Z2065,Z2065⟩,(R (R Z3017 u90 90) u126 126)⟩,⟨⟨Z364,(R (R Z4825 u90 90) u126 126),Z364,Z364⟩,⟨Z1280,(R Z5601 u96 96),Z1280,Z1280⟩,⟨Z2327,Z7642,Z2327,Z2327⟩,Z3201⟩,⟨⟨(R u15 Z519 15),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R (R Z5815 u38 38) u102 102) u120 120) u126 126),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u113 Z2568 113),Z3451⟩,⟨⟨Z715,(R (R Z5161 u38 38) u102 102),Z715,Z715⟩,⟨(R Z1763 u102 102),Z7096,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2779 u38 38),Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z720,(R Z5175 u120 120),Z720,Z720⟩,⟨(R Z1789 u36 36),(R (R Z7113 u44 44) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2806⟩,⟨⟨(R u1 Z200 1),(R Z4133 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u82 Z998 82),(R (R Z5434 u38 38) u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2096,(R (R Z7509 u24 24) u88 88),Z2096,Z2096⟩,(R u63 Z3030 63)⟩,⟨⟨(R Z379 u24 24),(R Z4857 u96 96),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1287 u81 81),(R (R Z5621 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2342 u111 111),Z7669,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5011 u76 76) u96 96) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1469 u31 31),Z5841,(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u113 (R u82 Z2574 82) 113),Z3460⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R u79 Z751 79),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1857 100),(R (R Z7166 u44 44) u108 108),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2865⟩,⟨⟨Z247,(R (R (R Z4388 u38 38) u90 90) u102 102),Z247,Z247⟩,⟨Z1058,Z5484,Z1058,Z1058⟩,⟨Z2142,(R (R Z7527 u24 24) u88 88),Z2142,Z2142⟩,Z3073⟩,⟨⟨(R u1 Z411 1),(R (R Z4907 u76 76) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1341,(R (R Z5676 u38 38) u102 102),Z1341,Z1341⟩,⟨(R Z2373 u38 38),(R (R Z7713 u44 44) u108 108),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z619 15),(R (R Z5056 u76 76) u126 126),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1502,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z1502,Z1502⟩,(R u113 Z2634 113),Z3542⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5297 u126 126),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1917,(R (R Z7399 u24 24) u88 88),Z1917,Z1917⟩,(R u113 Z2943 113)⟩,⟨⟨Z290,(R (R Z4737 u76 76) u90 90),Z290,Z290⟩,⟨Z1112,(R (R Z5529 u90 90) u120 120),Z1112,Z1112⟩,⟨Z2180,(R (R Z7550 u24 24) u88 88),Z2180,Z2180⟩,Z3119⟩,⟨⟨Z460,(R (R Z4936 u76 76) u126 126),Z460,Z460⟩,⟨(R Z1390 u95 95),(R Z5736 u96 96),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2501 u108 108) u111 111),(R (R Z7762 u44 44) u108 108),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3326⟩,⟨⟨(R u79 Z659 79),(R Z5103 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1519,(R (R Z6952 u24 24) u88 88),Z1519,Z1519⟩,Z2688,Z3615⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z948,(R (R Z5383 u38 38) u102 102),Z948,Z948⟩,⟨(R Z2025 u111 111),(R (R Z7491 u24 24) u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z2986⟩,⟨⟨(R u79 Z334 79),(R (R Z4790 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5562 u90 90),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2231,Z7587,Z2231,Z2231⟩,(R u127 Z3165 127)⟩,⟨⟨Z503,(R (R (R Z4978 u76 76) u90 90) u126 126),Z503,Z503⟩,⟨Z1408,(R (R Z5800 u38 38) u102 102),Z1408,Z1408⟩,⟨(R u113 Z2534 113),Z7852,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3394⟩,⟨⟨Z703,(R (R (R Z5139 u38 38) u96 96) u102 102),Z703,Z703⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7084 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2744 113),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z726 15),(R Z5208 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1799 100),Z7121,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u63 Z2815 63)⟩,⟨⟨(R u1 Z212 1),(R Z4200 u90 90),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u82 Z1010 82),(R (R Z5445 u38 38) u102 102),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2112,(R (R Z7513 u24 24) u88 88),Z2112,Z2112⟩,(R u63 Z3037 63)⟩,⟨⟨Z390,(R (R Z4870 u38 38) u102 102),Z390,Z390⟩,⟨Z1294,Z5636,Z1294,Z1294⟩,⟨(R Z2347 u111 111),(R (R Z7678 u44 44) u108 108),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,(R (R Z5872 u120 120) u126 126),Z1479,Z1479⟩,(R u49 Z2595 49),Z3467⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3797,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z760 15),(R (R Z5277 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z7308 u24 24) u88 88),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R Z2881 u24 24)⟩,⟨⟨Z261,(R (R (R Z4519 u38 38) u96 96) u102 102),Z261,Z261⟩,⟨(R Z1072 u81 81),(R Z5498 u126 126),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2146,(R (R Z7533 u24 24) u88 88),Z2146,Z2146⟩,(R Z3094 u44 44)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1351,(R Z5692 u126 126),Z1351,Z1351⟩,⟨Z2387,(R (R Z7724 u44 44) u108 108),Z2387,Z2387⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z630 15),Z5066,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1506,(R (R Z6805 u24 24) u88 88),Z1506,Z1506⟩,Z2647,Z3566⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z902 82),(R (R Z5318 u38 38) u102 102),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1922 u102 102),(R (R Z7404 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u113 Z2953 113)⟩,⟨⟨(R Z298 u102 102),(R (R Z4748 u76 76) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1122,(R (R Z5538 u90 90) u96 96),Z1122,Z1122⟩,⟨(R Z2184 u108 108),(R (R Z7556 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3123 u108 108)⟩,⟨⟨Z471,(R (R (R Z4957 u38 38) u76 76) u102 102),Z471,Z471⟩,⟨Z1395,(R (R Z5749 u96 96) u126 126),Z1395,Z1395⟩,⟨(R u49 Z2509 49),Z7768,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3352⟩,⟨⟨Z676,(R Z5111 u90 90),Z676,Z676⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R Z6957 u24 24) u88 88),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,Z2700,Z3619⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3880,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z952,(R (R (R Z5387 u38 38) u102 102) u120 120),Z952,Z952⟩,⟨Z2030,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z2030,Z2030⟩,Z2994⟩,⟨⟨(R u79 Z343 79),(R Z4812 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1242,(R (R Z5569 u90 90) u120 120),Z1242,Z1242⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7626 u44 44) u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3188⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4988 u76 76) u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1413,(R (R (R Z5806 u38 38) u102 102) u126 126),Z1413,Z1413⟩,Z2541,Z3412⟩,⟨⟨Z708,(R (R Z5145 u96 96) u120 120),Z708,Z708⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7088 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2755,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z732 15),(R (R Z5224 u90 90) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1811,Z7131,Z1811,Z1811⟩,(R u127 Z2846 127)⟩,⟨⟨(R u65 Z226 65),Z4240,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,(R (R Z5473 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2119,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z2119,Z2119⟩,(R u127 Z3051 127)⟩,⟨⟨(R Z400 u88 88),Z4876,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1301,(R Z5656 u96 96),Z1301,Z1301⟩,⟨Z2352,Z7684,Z2352,Z2352⟩,(R u127 Z3253 127)⟩,⟨⟨Z579,(R (R (R (R Z5028 u38 38) u76 76) u102 102) u126 126),Z579,Z579⟩,⟨Z1491,Z6737,Z1491,Z1491⟩,(R u49 Z2609 49),Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z764 15),(R (R Z5281 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z7316 u24 24) u88 88),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R Z2885 u24 24)⟩,⟨⟨(R Z272 u38 38),(R (R Z4595 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1084,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1084,Z1084⟩,⟨Z2156,(R (R Z7538 u24 24) u88 88),Z2156,Z2156⟩,Z3099⟩,⟨⟨(R u65 Z441 65),(R (R Z4923 u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1366 u31 31),(R (R (R Z5718 u38 38) u96 96) u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2399 u102 102) u126 126),Z7731,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨⟨Z643,(R (R Z5079 u38 38) u102 102),Z643,Z643⟩,⟨Z1511,(R (R Z6843 u44 44) u108 108),Z1511,Z1511⟩,(R Z2670 u36 36),Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 (R Z913 u81 81) 82),(R Z5333 u90 90),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R Z2001 u47 47),(R (R Z7408 u24 24) u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2961⟩,⟨⟨(R u15 Z305 15),(R Z4754 u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1150 u24 24) u31 31),(R (R (R Z5551 u38 38) u90 90) u102 102),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2188 u108 108),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u63 Z3127 63)⟩,⟨⟨Z478,(R (R Z4966 u76 76) u90 90),Z478,Z478⟩,⟨Z1400,(R (R Z5789 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u49 Z2518 49),(R (R Z7818 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3372⟩,⟨⟨Z690,(R (R Z5118 u38 38) u102 102),Z690,Z690⟩,⟨(R (R Z1628 u24 24) u31 31),Z6990,(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,(R u49 Z2719 49),Z3635⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3884,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z965 u81 81),(R Z5402 u126 126),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2050,(R (R Z7501 u24 24) u88 88),Z2050,Z2050⟩,(R (R Z3014 u90 90) u126 126)⟩,⟨⟨Z353,(R Z4819 u90 90),Z353,Z353⟩,⟨Z1273,(R (R Z5583 u90 90) u126 126),Z1273,Z1273⟩,⟨(R Z2318 u47 47),Z7639,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3197⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5812 u38 38) u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u49 Z2546 49),Z3437⟩,⟨⟨Z712,(R (R Z5158 u38 38) u102 102),Z712,Z712⟩,⟨(R Z1737 u38 38),(R (R Z7092 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2776 u38 38),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z743 79),(R (R Z5238 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1848 100),(R (R Z7158 u44 44) u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u127 Z2852 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z4336 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1051,(R (R Z5477 u38 38) u102 102),Z1051,Z1051⟩,⟨Z2134,(R (R Z7521 u24 24) u88 88),Z2134,Z2134⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z404 u88 88),(R (R Z4902 u120 120) u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1310 u18 18),(R (R Z5662 u96 96) u126 126),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2360,Z7693,Z2360,Z2360⟩,Z3264⟩,⟨⟨(R Z589 u44 44),(R (R Z5041 u76 76) u126 126),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1497 u95 95),(R (R Z6793 u24 24) u88 88),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2623 113),Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z768 15),Z5290,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),(R (R Z7338 u44 44) u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u49 Z2927 49)⟩,⟨⟨Z281,(R (R (R Z4617 u38 38) u102 102) u126 126),Z281,Z281⟩,⟨(R u82 Z1107 82),(R (R Z5520 u90 90) u126 126),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2170,(R (R Z7545 u24 24) u88 88),Z2170,Z2170⟩,Z3110⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),Z1375,Z1375⟩,⟨(R Z2478 u47 47),Z7755,(R Z2478 u47 47),(R Z2478 u47 47)⟩,Z3320⟩,⟨⟨(R u79 Z648 79),Z5094,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1515,(R (R Z6946 u24 24) u88 88),Z1515,Z1515⟩,(R u100 Z2681 100),Z3593⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z934,(R (R (R Z5364 u38 38) u96 96) u102 102),Z934,Z934⟩,⟨Z2007,Z7470,Z2007,Z2007⟩,Z2977⟩,⟨⟨(R u15 Z318 15),(R Z4767 u126 126),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1174,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1174,Z1174⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7565 u24 24) u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u63 Z3140 63)⟩,⟨⟨Z483,(R (R Z4972 u76 76) u90 90),Z483,Z483⟩,⟨Z1404,(R (R Z5796 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u113 Z2527 113),(R (R Z7833 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3378⟩,⟨⟨Z695,Z5131,Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7054 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2733 113),Z3642⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4056 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z970,(R (R (R Z5422 u38 38) u90 90) u102 102),Z970,Z970⟩,⟨(R u100 Z2074 100),(R (R Z7505 u24 24) u88 88),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3018⟩,⟨⟨Z366,(R (R Z4829 u38 38) u102 102),Z366,Z366⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5605 u96 96) u120 120),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2328,Z7646,Z2328,Z2328⟩,Z3202⟩,⟨⟨(R u15 Z524 15),(R (R Z5005 u76 76) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1447,(R (R (R Z5816 u38 38) u102 102) u126 126),Z1447,Z1447⟩,(R u113 Z2569 113),Z3452⟩,⟨⟨Z716,(R (R (R Z5162 u38 38) u102 102) u120 120),Z716,Z716⟩,⟨Z1765,(R (R Z7102 u44 44) u108 108),Z1765,Z1765⟩,(R (R (R Z2800 u102 102) u120 120) u126 126),Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z721,(R Z5177 u126 126),Z721,Z721⟩,⟨(R u100 Z1796 100),Z7114,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u63 Z2808 63)⟩,⟨⟨(R u1 Z201 1),(R Z4135 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z999 82),Z5437,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2107,(R (R Z7510 u24 24) u88 88),Z2107,Z2107⟩,(R u63 Z3031 63)⟩,⟨⟨Z380,(R (R Z4858 u96 96) u126 126),Z380,Z380⟩,⟨Z1289,(R (R (R Z5622 u38 38) u102 102) u120 120),Z1289,Z1289⟩,⟨(R Z2343 u111 111),Z7672,(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1470 u31 31),(R Z5847 u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u113 Z2575 113),Z3462⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5261 u96 96),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u100 Z1860 100),Z7169,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2870⟩,⟨⟨Z249,(R (R Z4417 u90 90) u126 126),Z249,Z249⟩,⟨Z1059,(R Z5487 u126 126),Z1059,Z1059⟩,⟨Z2143,(R (R Z7528 u24 24) u88 88),Z2143,Z2143⟩,Z3080⟩,⟨⟨(R u1 Z414 1),(R Z4908 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R (R (R Z5677 u38 38) u102 102) u120 120),Z1343,Z1343⟩,⟨Z2375,Z7714,Z2375,Z2375⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z620 15),(R Z5059 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1503,(R (R Z6802 u24 24) u88 88),Z1503,Z1503⟩,(R u113 Z2635 113),Z3543⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5302 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),(R (R Z7400 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u113 Z2946 113)⟩,⟨⟨(R Z295 u102 102),(R (R Z4740 u76 76) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u82 Z1119 82),(R (R Z5531 u90 90) u126 126),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2181,(R (R Z7551 u24 24) u88 88),Z2181,Z2181⟩,(R Z3120 u108 108)⟩,⟨⟨Z462,(R (R (R Z4943 u38 38) u76 76) u102 102),Z462,Z462⟩,⟨(R Z1392 u95 95),(R (R Z5737 u96 96) u126 126),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2502 u108 108) u111 111),Z7765,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3327⟩,⟨⟨(R u79 Z660 79),(R (R Z5104 u90 90) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1520,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z1520,Z1520⟩,(R u100 Z2689 100),Z3616⟩⟩,⟨⟨⟨Z146,Z3876,Z146,Z146⟩,⟨Z949,(R (R Z5384 u38 38) u102 102),Z949,Z949⟩,⟨(R Z2027 u111 111),(R (R Z7493 u24 24) u88 88),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z2987⟩,⟨⟨(R u79 Z335 79),(R Z4798 u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1235,(R (R Z5563 u90 90) u120 120),Z1235,Z1235⟩,⟨(R (R Z2236 u108 108) u111 111),Z7593,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4980 u76 76) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1410,(R (R (R Z5801 u38 38) u102 102) u126 126),Z1410,Z1410⟩,(R u113 Z2535 113),Z3395⟩,⟨⟨Z704,(R Z5140 u96 96),Z704,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7085 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2745 113),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z727 15),(R (R Z5213 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1800 100),(R (R Z7123 u44 44) u108 108),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u63 Z2824 63)⟩,⟨⟨(R u1 Z213 1),(R (R Z4217 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u82 Z1011 82),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2113,(R (R Z7514 u24 24) u88 88),Z2113,Z2113⟩,(R u127 Z3045 127)⟩,⟨⟨Z392,(R (R Z4872 u38 38) u102 102),Z392,Z392⟩,⟨Z1295,(R Z5652 u126 126),Z1295,Z1295⟩,⟨Z2348,(R (R Z7679 u44 44) u108 108),Z2348,Z2348⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5025 u38 38) u76 76) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1480,(R (R Z6717 u24 24) u88 88),Z1480,Z1480⟩,(R u49 Z2596 49),Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z761 15),(R (R Z5278 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1867 100),(R (R Z7309 u24 24) u88 88),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R Z2882 u24 24)⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4520 u38 38) u96 96) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1074 u81 81),(R (R Z5507 u120 120) u126 126),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2153,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z2153,Z2153⟩,(R Z3095 u44 44)⟩,⟨⟨(R u65 Z434 65),(R Z4917 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R Z5702 u120 120),Z1356,Z1356⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z7725 u44 44) u108 108),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z631 15),(R Z5072 u126 126),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1507,Z6818,Z1507,Z1507⟩,Z2652,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z903 82),(R Z5327 u90 90),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1923,(R (R Z7405 u24 24) u88 88),Z1923,Z1923⟩,(R u113 Z2955 113)⟩,⟨⟨(R Z299 u102 102),(R Z4749 u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1126 u88 88),(R (R (R Z5539 u90 90) u96 96) u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2185 u108 108),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3124⟩,⟨⟨Z472,(R Z4962 u76 76),Z472,Z472⟩,⟨Z1397,(R (R Z5750 u96 96) u120 120),Z1397,Z1397⟩,⟨(R u49 Z2510 49),(R (R Z7798 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3353⟩,⟨⟨Z682,(R (R Z5112 u90 90) u120 120),Z682,Z682⟩,⟨(R (R Z1551 u90 90) u126 126),(R (R Z6958 u24 24) u88 88),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,(R u49 Z2701 49),Z3620⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3881,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z960,(R (R Z5388 u38 38) u102 102),Z960,Z960⟩,⟨Z2038,(R (R Z7497 u24 24) u88 88),Z2038,Z2038⟩,Z3005⟩,⟨⟨(R u79 Z344 79),(R Z4814 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1254,(R (R Z5571 u90 90) u126 126),Z1254,Z1254⟩,⟨Z2295,Z7633,Z2295,Z2295⟩,Z3194⟩,⟨⟨(R Z510 u90 90),(R Z4989 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1414,(R (R Z5807 u38 38) u102 102),Z1414,Z1414⟩,(R u49 Z2542 49),Z3417⟩,⟨⟨Z709,(R Z5146 u96 96),Z709,Z709⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7089 u24 24) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2757,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z735 15),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,(R (R Z7132 u44 44) u108 108),Z1817,Z1817⟩,(R u127 Z2847 127)⟩,⟨⟨(R u65 Z227 65),(R Z4244 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1038,(R (R Z5474 u38 38) u102 102),Z1038,Z1038⟩,⟨Z2122,(R (R Z7518 u24 24) u88 88),Z2122,Z2122⟩,(R u127 Z3056 127)⟩,⟨⟨Z401,Z4885,Z401,Z401⟩,⟨Z1304,(R Z5659 u96 96),Z1304,Z1304⟩,⟨Z2354,Z7687,Z2354,Z2354⟩,(R u127 Z3254 127)⟩,⟨⟨Z586,(R (R Z5035 u76 76) u126 126),Z586,Z586⟩,⟨(R Z1494 u95 95),(R (R Z6743 u44 44) u108 108),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u49 Z2610 49),Z3506⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3817,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z765 15),(R (R (R Z5282 u38 38) u102 102) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R (R Z7317 u24 24) u88 88),Z1871,Z1871⟩,Z2912⟩,⟨⟨(R Z273 u38 38),(R (R Z4600 u38 38) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1085,(R Z5514 u90 90),Z1085,Z1085⟩,⟨Z2167,(R (R Z7539 u24 24) u88 88),Z2167,Z2167⟩,Z3101⟩,⟨⟨(R u65 Z446 65),(R Z4924 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1369,Z1369⟩,⟨(R (R Z2400 u102 102) u126 126),Z7744,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,Z3317⟩,⟨⟨(R u79 Z645 79),(R Z5087 u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1512,(R (R Z6876 u44 44) u108 108),Z1512,Z1512⟩,(R Z2671 u36 36),Z3581⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5339 u90 90) u126 126),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z2002 u47 47),(R (R Z7410 u24 24) u88 88),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z2965⟩,⟨⟨(R u15 Z308 15),(R Z4757 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R (R Z5552 u38 38) u90 90) u102 102),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2189,(R (R Z7562 u24 24) u88 88),Z2189,Z2189⟩,(R u63 Z3128 63)⟩,⟨⟨Z480,(R (R Z4967 u76 76) u90 90),Z480,Z480⟩,⟨Z1401,(R (R Z5792 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2524 49),Z7819,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3373⟩,⟨⟨Z691,(R Z5126 u126 126),Z691,Z691⟩,⟨(R Z1629 u31 31),(R (R Z7017 u44 44) u108 108),(R Z1629 u31 31),(R Z1629 u31 31)⟩,(R u113 Z2727 113),Z3637⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3885,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z966 u81 81),(R Z5418 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u100 Z2061 100),(R (R Z7502 u24 24) u88 88),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R Z3015 u90 90)⟩,⟨⟨Z354,(R Z4822 u90 90),Z354,Z354⟩,⟨Z1274,(R (R (R Z5585 u90 90) u120 120) u126 126),Z1274,Z1274⟩,⟨(R Z2319 u47 47),Z7640,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3199⟩,⟨⟨(R u15 Z517 15),(R (R Z4999 u76 76) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z5813 u38 38) u102 102) u126 126),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u49 Z2547 49),Z3439⟩,⟨⟨Z713,(R (R Z5159 u38 38) u102 102),Z713,Z713⟩,⟨(R u100 Z1752 100),(R (R Z7093 u24 24) u88 88),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2777 u38 38),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z744 79),Z5245,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1850 100),Z7159,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R Z2855 u120 120)⟩,⟨⟨(R u65 Z238 65),(R Z4365 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1052,(R (R (R Z5478 u38 38) u102 102) u120 120),Z1052,Z1052⟩,⟨Z2135,(R (R Z7522 u24 24) u88 88),Z2135,Z2135⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z405 u88 88),(R Z4903 u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1311,(R (R Z5672 u38 38) u102 102),Z1311,Z1311⟩,⟨Z2361,Z7696,Z2361,Z2361⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z590 u44 44),(R Z5052 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1499 u95 95),(R (R Z6794 u24 24) u88 88),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2624 113),Z3524⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3827,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z786 79),(R Z5291 u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,Z7344,Z1911,Z1911⟩,(R u49 Z2929 49)⟩,⟨⟨Z284,(R (R (R Z4619 u38 38) u102 102) u126 126),Z284,Z284⟩,⟨(R u82 Z1108 82),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2171,(R (R Z7546 u24 24) u88 88),Z2171,Z2171⟩,Z3112⟩,⟨⟨(R u65 Z452 65),(R Z4930 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R (R (R Z5723 u38 38) u96 96) u102 102),Z1382,Z1382⟩,⟨(R (R Z2479 u44 44) u47 47),Z7758,(R (R Z2479 u44 44) u47 47),(R (R Z2479 u44 44) u47 47)⟩,Z3321⟩,⟨⟨(R u79 Z656 79),Z5095,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,(R (R Z6947 u24 24) u88 88),Z1516,Z1516⟩,Z2682,Z3595⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z935,(R Z5366 u96 96),Z935,Z935⟩,⟨Z2009,(R (R Z7479 u44 44) u108 108),Z2009,Z2009⟩,Z2978⟩,⟨⟨(R u15 Z320 15),(R (R Z4775 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R (R Z5556 u38 38) u90 90) u102 102) u120 120),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7566 u24 24) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u127 Z3162 127)⟩,⟨⟨Z484,(R (R Z4975 u76 76) u90 90),Z484,Z484⟩,⟨Z1405,(R (R Z5797 u38 38) u102 102),Z1405,Z1405⟩,⟨(R u113 Z2528 113),(R (R Z7836 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3380⟩,⟨⟨Z696,Z5134,Z696,Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7068 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2738 113),Z3644⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z979,(R Z5424 u90 90),Z979,Z979⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z7506 u24 24) u88 88),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R u63 Z3019 63)⟩,⟨⟨(R Z376 u24 24),(R (R Z4840 u38 38) u102 102),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5606 u96 96),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2329,(R (R Z7647 u44 44) u108 108),Z2329,Z2329⟩,Z3203⟩,⟨⟨(R u15 Z529 15),(R (R Z5008 u76 76) u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1452,Z5819,Z1452,Z1452⟩,(R u113 (R u82 Z2571 82) 113),Z3455⟩,⟨⟨Z717,(R (R Z5163 u38 38) u102 102),Z717,Z717⟩,⟨Z1782,Z7107,Z1782,Z1782⟩,(R (R Z2802 u102 102) u120 120),Z3699⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26070 ok26070)
