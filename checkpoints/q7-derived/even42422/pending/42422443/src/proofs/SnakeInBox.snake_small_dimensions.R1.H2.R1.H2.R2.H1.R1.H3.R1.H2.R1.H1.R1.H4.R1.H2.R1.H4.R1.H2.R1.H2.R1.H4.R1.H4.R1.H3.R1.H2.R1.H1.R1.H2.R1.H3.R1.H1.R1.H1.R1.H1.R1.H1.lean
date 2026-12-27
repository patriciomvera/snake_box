import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 1062970465587003452) (lf 57349)) (node (lf 2214830097) (lf 138546787221528) (lf 2214830097) (lf 2214830097)) (node (lf 1053955576127045770) (lf 9127583752) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131957033582820) (lf 909801896485879816) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9740061028098951421958) (lf 3227993) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1044936279962468488) (lf 837761896110571560) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102157552558725185994768402) (lf 882810540257738772) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132188991568) (lf 8560090967907697573900) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10035389081661512728584) (lf 837759150552727568) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1499191) (lf 131948912312364) (lf 1499191) (lf 1499191)) (node (lf 5839167513) (lf 13288333382) (lf 5839167513) (lf 5839167513)) (node (lf 8121131065) (lf 11140382756) (lf 8121131065) (lf 8121131065))) (node (node (lf 3825410069) (lf 9664659472) (lf 3825410069) (lf 3825410069)) (node (lf 516143) (lf 16107044940) (lf 516143) (lf 516143)) (node (lf 942181) (lf 945864786217418822) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 7674728333653995716650) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597575) (lf 3522871) (lf 8117504252211544850506) (lf 1597575)) (node (lf 1368227) (lf 756690505747988508) (lf 1368227) (lf 1368227)) (node (lf 51132727140365) (lf 990866691188293640) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943787) (lf 97865662087176) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 92367030419496) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241820755) (lf 1564708) (lf 6241820755) (lf 6241820755)) (node (lf 8255348851) (lf 8707773006888699510796) (lf 8255348851) (lf 8255348851))) (node (node (lf 1543675923) (lf 92365419511843) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 105565330604086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 860288695843356722) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 15838576676) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 837761893560287256) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 138553095848026) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1098989372571549770) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 13153894460) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 864776898415689756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967751) (lf 860288693293219852) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016824868412175078228012) (lf 7453367386077380771848) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42334217805837) (lf 3342697) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 102259682132012) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 120952655151140) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306159701) (lf 101165002326036) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161240211) (lf 13826023502) (lf 14161240211) (lf 14161240211)) (node (lf 105565532897448) (lf 113262180548666) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555767885) (lf 990893079467360312) (lf 53332555767885) (lf 53332555767885)) (node (lf 139105067245789) (lf 1098989367538040868) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88521223348365) (lf 131948911886360) (lf 88521223348365) (lf 88521223348365)) (node (lf 125357547602052) (lf 8053850188) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906709733) (lf 1099005865245966440) (lf 15906709733) (lf 15906709733)) (node (lf 3293453) (lf 127556637229126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 1080949680529866780) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192781) (lf 1044940126306500620) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 882782497342259212) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3473785) (lf 5301985295) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 113254932774956) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1098995421161226388) (lf 891817740988891178) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147495) (lf 8117450179329202356244) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474325) (lf 9663873040) (lf 14295474325) (lf 14295474325)) (node (lf 35738222026781) (lf 12885884992) (lf 35738222026781) (lf 35738222026781)) (node (lf 138553297944788) (lf 891820491177246788) (lf 138553297944788) (lf 138553297944788)) (node (lf 1007711) (lf 127554489745446) (lf 1007711) (lf 1007711))) (node (node (lf 778255) (lf 1080969471201902616) (lf 778255) (lf 778255)) (node (lf 963883583311200390) (lf 1135039055815114848) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911047) (lf 6567707497755597504520) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 134155183489116) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 8117477227315245695044) (lf 155655)) (node (lf 4362346521) (lf 1080983764853276696) (lf 4362346521) (lf 4362346521)) (node (lf 59928820162635) (lf 828737104602660872) (lf 59928820162635) (lf 59928820162635)) (node (lf 131957033582760) (lf 1098953083654012936) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 756683911430455428) (lf 3391835) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267570048622626) (lf 864783492532666408) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 120410953392339) (lf 909832138022010900) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419347177) (lf 8707691942095406694412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 114908697059465) (lf 1080953530431176720) (lf 114908697059465) (lf 114908697059465)) (node (lf 93694038668630720082395158) (lf 138546787581996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120967253) (lf 13960208464) (lf 8120967253) (lf 8120967253)) (node (lf 8389615731) (lf 1044926379994693668) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946378259) (lf 79172891050000) (lf 1946378259) (lf 1946378259)) (node (lf 1564847) (lf 131955220676686) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 1044943972181000255) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 114361155321906) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 9003056057440805912656) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 85767007600668) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928551661581) (lf 1062954524547579912) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 111059801817096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3195235) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964941) (lf 963862685677174824) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995625029) (lf 101161445556260) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332403) (lf 9002956940865608237068) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422740499) (lf 1335340) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558569) (lf 116560447045686) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 909832140035276850) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 1044936275599491108) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 963862685005709336) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 16107110512) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1062963868517261392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 14764703804) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 127005338443943) (lf 10469769244) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125297862) (lf 882810539720867852) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399416036) (lf 8560199052099731406856) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720907) (lf 3408241) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 954868679756480556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206611) (lf 129749620613156) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936103172250681428) (lf 111060607123476) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 46731190542357) (lf 16107462768) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949035) (lf 102262635069498) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555702301) (lf 1062950674377728056) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224653533) (lf 1044950569250865188) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 720662262378037388) (lf 1135002771930857496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687948871) (lf 138546787582028) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676933) (lf 76974940848136) (lf 15906676933) (lf 15906676933)) (node (lf 3440913) (lf 127556905664586) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 864783491727196200) (lf 31338833158153) (lf 31338833158153)) (node (lf 12396716473473078771788) (lf 1098983321835044876) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16040943791) (lf 1098955282677268492) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 3391869) (lf 13892722831) (lf 13892722831)) (node (lf 12550824083) (lf 8053686316) (lf 12550824083) (lf 12550824083)) (node (lf 5839151175) (lf 936842187357421610) (lf 5839151175) (lf 5839151175)) (node (lf 16577880279) (lf 8560199058696801173524) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 9664036880) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860061) (lf 105561169952832) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553297895580) (lf 936856481008582724) (lf 138553297895580) (lf 138553297895580)) (node (lf 2105595) (lf 8560226090190170095654) (lf 2105595) (lf 2105595))) (node (node (lf 1319055) (lf 13825064984) (lf 1319055) (lf 1319055)) (node (lf 50033081294923) (lf 12818571300) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 7453151213295266594824) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 7674728338052042227762) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 8707800059272789360708) (lf 1106053)) (node (lf 6510092321) (lf 138546787385368) (lf 6510092321) (lf 6510092321)) (node (lf 42336231399437) (lf 891817738707189768) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 7674593206973476683784) (lf 7315742763) (lf 7315742763))) (node (node (lf 92368641532038) (lf 3277149) (lf 92368641532038) (lf 92368641532038)) (node (lf 129205167055019) (lf 117659019165736) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410819158163) (lf 945837291984273428) (lf 120410819158163) (lf 120410819158163)) (node (lf 9445818464107210014928) (lf 7453367388276404027404) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114909770817673) (lf 1597464) (lf 114909770817673) (lf 114909770817673)) (node (lf 101717107957911) (lf 11677564974) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248956272724) (lf 14765514844) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8255332411) (lf 12348489764) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107389979) (lf 864776894657298456) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 14227865684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876163) (lf 1062958370959122502) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 108863999754296) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 102265050841116) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 666609717040283660) (lf 1695823) (lf 1695823)) (node (lf 68726792478797) (lf 129751499767816) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624500363) (lf 3342691) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723149) (lf 1135002771930857516) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158293) (lf 108864469516324) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 9932406804) (lf 16443662547) (lf 16443662547))) (node (node (lf 82814444134824463330082835) (lf 100066497658934) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524279136281) (lf 12214796342) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 1098983324385181746) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 909834881834975268) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 100059182366744) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 1080980466318344268) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1062964973599031378) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 108864805060676) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 1006706695) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 954848888547278876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092016033906830) (lf 909832137485139980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554573168868) (lf 8707908112678497615880) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 79174300680324) (lf 3539313) (lf 79174300680324) (lf 79174300680324)) (node (lf 8781505959233624260750) (lf 622636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319253) (lf 945847187588923430) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 127553281785876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981044251920580612) (lf 981897979403911246) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 102816351084699) (lf 1135009369001230394) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718491165) (lf 108864469516348) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975708) (lf 1099008059235991588) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990878240020267148) (lf 12482723864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027664488512300269574) (lf 981901273442500692) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274567) (lf 8117197971152999383048) (lf 7047274567) (lf 7047274567)) (node (lf 3424531) (lf 127557308317776) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1122313) (lf 3162451) (lf 1122313) (lf 1122313)) (node (lf 10920940896786378440712) (lf 1080956277062205480) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16107839694) (lf 860280997248581652) (lf 16107839694) (lf 16107839694)) (node (lf 8855513644349823500462) (lf 9395732492) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 3359103) (lf 13892706439) (lf 13892706439)) (node (lf 12416606357) (lf 113257751363628) (lf 12416606357) (lf 12416606357)) (node (lf 135804116066455) (lf 1098983323848310826) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 8560226080294565445652) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 1080943082922672144) (lf 14429642899) (lf 14429642899)) (node (lf 68723570745373) (lf 1135012667535917120) (lf 68723570745373) (lf 68723570745373)) (node (lf 778327) (lf 1044942878508122180) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 107763548586026) (lf 2105535) (lf 2105535))) (node (node (lf 1564827) (lf 786456) (lf 1564827) (lf 1564827)) (node (lf 99739700883462732043010058) (lf 666607515869544456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642281) (lf 9002677715489687502856) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 8707773031077955321912) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 8707908145663846449220) (lf 1597573)) (node (lf 303139) (lf 756690502258327580) (lf 303139) (lf 303139)) (node (lf 51132727140421) (lf 936823495659749384) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846266603) (lf 7231889363602151653384) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033271307) (lf 3375457) (lf 5033271307) (lf 5033271307)) (node (lf 1053937981793255562) (lf 11275272232) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929188018558074372242) (lf 1044916484390510612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731804368) (lf 8707745985290935238668) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936836693155233932) (lf 10939727896) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 100617327796375) (lf 11677925422) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 15839256684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 13556596772) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 1080949679992307736) (lf 12550643867) (lf 12550643867)) (node (lf 140750441922744) (lf 131955757547606) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892547) (lf 990902975072010314) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 120958627840056) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199943) (lf 864776895462899740) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644900102929432590) (lf 765688908842614796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 909801896486076424) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42333143932939) (lf 3178857) (lf 42333143932939) (lf 42333143932939)) (node (lf 25841409253391) (lf 100063611633708) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852433477) (lf 114355585286180) (lf 7852433477) (lf 7852433477)) (node (lf 16846315731) (lf 1044916484390027284) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 12886237248) (lf 14161191059) (lf 14161191059)) (node (lf 66524279021593) (lf 105565599039546) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605909) (lf 909828286174543928) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 1044943972181000228) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736230924) (lf 5100634136) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 97926681115943859833552900) (lf 117655797940300) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1062970471157170268) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 127556503011396) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4765048839) (lf 3195211) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 9298113862040845713436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523155985) (lf 945832893937762316) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 8559955859918876213260) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3309941) (lf 1171471) (lf 1171471)) (node (lf 63225878437907) (lf 786476) (lf 63225878437907) (lf 63225878437907)) (node (lf 134704470204565) (lf 12819185706) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549861) (lf 1044916484390223892) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108525670547) (lf 117658683703382) (lf 117108525670547) (lf 117108525670547)) (node (lf 1126004372998078618) (lf 117660629778496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766869) (lf 120952655151164) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056891) (lf 107763280150566) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 1135009369000722456) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 117655798022230) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 666607514057605128) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 129756465823826) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79790579942186610048679940) (lf 3293523) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160329) (lf 100066832859176) (lf 128105521160329) (lf 128105521160329)) (node (lf 16107839632) (lf 801722103908155412) (lf 16107839632) (lf 16107839632)) (node (lf 13577380161132323242088) (lf 120955675049996) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 44531361882121) (lf 3506559) (lf 44531361882121) (lf 44531361882121)) (node (lf 12349489300) (lf 117654187327532) (lf 12349489300) (lf 12349489300)) (node (lf 1108007568553853078) (lf 1564732) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926621122665) (lf 8707854076080038838292) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 963870385950048390) (lf 113259361976336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 14227767372) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 1098986074036666436) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 127554758180906) (lf 2023663) (lf 2023663))) (node (node (lf 1564815) (lf 117653516156952) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 74773166325768) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044840) (lf 801715503818375176) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3424553) (lf 1062957271447273532) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 90117) (lf 3375405) (lf 1062977062656868412) (lf 90117)) (node (lf 4362346525) (lf 1080980466318344216) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173196812426) (lf 860285394489851912) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1080992019110461608) (lf 936823494652755976) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9740061028098951421956) (lf 3277145) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 127555698237576) (lf 837761897721184296) (lf 127555698237576) (lf 127555698237576)) (node (lf 102158438002440724053245970) (lf 882786897200971796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107241) (lf 7231952416195958210572) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389081661512712200) (lf 864780748316999696) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772796967) (lf 8053850156) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967255) (lf 13557555274) (lf 8120967255) (lf 8120967255)) (node (lf 8121032761) (lf 828753594659684388) (lf 8121032761) (lf 8121032761))) (node (node (lf 3825410057) (lf 79172890886160) (lf 3825410057) (lf 3825410057)) (node (lf 1581247) (lf 983116) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 945864779774967878) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 8560181056392919564330) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3359035) (lf 8707800062571324244042) (lf 1204363)) (node (lf 1400995) (lf 756690507358601244) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 1044909887320481800) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250187) (lf 101164197019656) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403029131) (lf 3514795) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964965) (lf 1134999473396219944) (lf 59926403964965) (lf 59926403964965)) (node (lf 5704933445) (lf 778276) (lf 5704933445) (lf 5704933445)) (node (lf 7852679251) (lf 8117504218126684389388) (lf 7852679251) (lf 7852679251))) (node (node (lf 1812111379) (lf 92369916264488) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 864791189114060854) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 882810542271004722) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 16375513124) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 11274616856) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 16107044960) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 945870277333106768) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 13288128572) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 9298023790048298139676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 131405532717255) (lf 828739303625916428) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091627) (lf 8707745983091911983112) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 81000833945388945089052676) (lf 3244397) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11142328850567594819598) (lf 102262634922028) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 127556167467044) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 9932603412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 14227767331) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 12483035194) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 1044940129259290680) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180253) (lf 945870276460675108) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682645) (lf 8053424152) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276495052932) (lf 138546787385420) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 1099008064269221996) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 129755660517446) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3490125) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 9298239962830412316700) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750395921) (lf 1044912086343999500) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194319) (lf 909804095509135372) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 12550856883) (lf 116553870311468) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 891806191083634730) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 8707745989688981749780) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 79171279847440) (lf 14295408773) (lf 14295408773)) (node (lf 68723839311931) (lf 138551351017536) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510666338460) (lf 891820484734795844) (lf 121510666338460) (lf 121510666338460)) (node (lf 974943) (lf 129753513033766) (lf 974943) (lf 974943))) (node (node (lf 86441664369572614215221262) (lf 105561169854488) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035941177349128326) (lf 138546787582048) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911015) (lf 6789068426640514777096) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 129757942218856) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3408175) (lf 8707773037675025088580) (lf 155659)) (node (lf 6509830169) (lf 1135026961187029016) (lf 6509830169) (lf 6509830169)) (node (lf 44535388921869) (lf 105012487749640) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957033566376) (lf 91268592222216) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 79174032212100) (lf 3490139) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 9298023796645367906344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605092925651) (lf 909808494965243924) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507057856721) (lf 990868890009960460) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88520417976457) (lf 92361661374488) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 105564793733166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510256153) (lf 13959422032) (lf 6510256153) (lf 6510256153)) (node (lf 8389615723) (lf 11408850980) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378251) (lf 1080943083460100112) (lf 1946378251) (lf 1946378251)) (node (lf 1581121) (lf 13825409102) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1044943978019749958) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 127555295051826) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3506491) (lf 9003002015344788996178) (lf 1089541)) (node (lf 10773096719422698307588) (lf 954848888547016732) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 59929625468941) (lf 1062924286098661384) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941613) (lf 114358336749576) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3228003) (lf 13624270987) (lf 13624270987)) (node (lf 33538124849165) (lf 981877084186689576) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045651) (lf 6375833636) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 8707854071681992327180) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422773267) (lf 1597484) (lf 3422773267) (lf 3422773267)) (node (lf 35737953558553) (lf 117659958689846) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675162) (lf 945860937054306354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019261) (lf 114354578489380) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537319477269) (lf 92365419511832) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630403) (lf 138554572243056) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 990907373118521426) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 15570108476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707719) (lf 131951865233436) (lf 100616656707719) (lf 100616656707719)) (node (lf 8191291231262545068174) (lf 882782499154460684) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957302051044) (lf 8707773004689676255240) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 86321394720901) (lf 3457393) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260774) (lf 105559559241772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330785941) (lf 134153237332004) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724918087124272316500) (lf 114359142055956) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182728842672787832836) (lf 983075) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94902964506261946789871642) (lf 1135009369000869946) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057693) (lf 1098983324787834936) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527069) (lf 1044956066809085988) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117288054694580748428) (lf 12214255640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630151012359) (lf 954876377143345230) (lf 56630151012359) (lf 56630151012359)) (node (lf 16443547845) (lf 7231754255613330292744) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 129755928952906) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999397) (lf 11274649640) (lf 57728185999397) (lf 57728185999397)) (node (lf 12396644407632502292496) (lf 105013292859412) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040911055) (lf 93467883945996) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 3416479) (lf 11745222795) (lf 11745222795)) (node (lf 16308986035) (lf 138546787221548) (lf 16308986035) (lf 16308986035)) (node (lf 135804116164807) (lf 1044940128319766570) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 8707773011286746021908) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 79169937834000) (lf 5838675991) (lf 5838675991)) (node (lf 35738221912093) (lf 1135012667535753280) (lf 35738221912093) (lf 35738221912093)) (node (lf 1826911) (lf 945863686705791044) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 8560235097389424853030) (lf 2105591) (lf 2105591))) (node (node (lf 1564833) (lf 14227767320) (lf 1564833) (lf 1564833)) (node (lf 58829174317131) (lf 108864469721158) (lf 58829174317131) (lf 58829174317131)) (node (lf 9076870068535266164902) (lf 7674512142180183867400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 7453367412465659838520) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 8117513256112264724548) (lf 1138821)) (node (lf 10805813393) (lf 131949449314328) (lf 10805813393) (lf 10805813393)) (node (lf 59929625469003) (lf 891787499385962504) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255266859) (lf 8560036922513145774088) (lf 8255266859) (lf 8255266859))) (node (node (lf 92368641532036) (lf 3293533) (lf 92368641532036) (lf 92368641532036)) (node (lf 129205167022219) (lf 119858042454056) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605361377491) (lf 990896931314827284) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837160) (lf 7674728317161321299980) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 720655664502898824) (lf 117658683621400) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669491) (lf 113261375242286) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549291054145634328) (lf 14764728412) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8255135803) (lf 491556) (lf 8255135803) (lf 8255135803))) (node (node (lf 85232590957988797898440714) (lf 10469212184) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11806492703664705601568) (lf 131955623329876) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876131) (lf 1098987173548294214) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 111063023042616) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 837755297698627612) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535523139655) (lf 105012755988492) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792478765) (lf 134149546344456) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7453250302387237781643) (lf 3424615) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532865973856059404) (lf 864791188308672556) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6241820741) (lf 108858027065380) (lf 6241820741) (lf 6241820741)) (node (lf 16443662515) (lf 891794094777729044) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 927843788759089210) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 100063611813942) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555817037) (lf 882810542673657912) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329235005) (lf 1044942872669356068) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569869) (lf 102258474057752) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565911115702338) (lf 116556286296140) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047258149) (lf 1062964968028889170) (lf 7047258149) (lf 7047258149)) (node (lf 3457287) (lf 111063828348996) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707362447522) (lf 85769960652828) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712209) (lf 909804096918732812) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 9003056017858387312648) (lf 1957999) (lf 1957999))) (node (node (lf 85771571798154) (lf 3178869) (lf 85771571798154) (lf 85771571798154)) (node (lf 1466419) (lf 13825065004) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 990883183862710310) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549875) (lf 129752305074196) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981046450943836164) (lf 113260637192270) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260109995) (lf 12885524544) (lf 138001260109995) (lf 138001260109995)) (node (lf 105181121531399715726983244) (lf 108858027065404) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153060609606910172) (lf 93469628776486) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990879889489035404) (lf 954865381221548056) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027736546106338197510) (lf 1135023662652194900) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274535) (lf 8559919828922833928200) (lf 7047274535) (lf 7047274535)) (node (lf 3490067) (lf 129756331606096) (lf 3490067) (lf 3490067)))) (node (node (node (lf 13745036271623) (lf 3195219) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716168335497) (lf 92367030157352) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027440272) (lf 765693306889125908) (lf 14027440272) (lf 14027440272)) (node (lf 1974385) (lf 107761535320076) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 3383707) (lf 13892968591) (lf 13892968591)) (node (lf 16443187379) (lf 981901273039798316) (lf 16443187379) (lf 16443187379)) (node (lf 1108007568553951430) (lf 12819251250) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1112522164304265398) (lf 8707800032884510294036) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12282159239) (lf 105562780467216) (lf 12282159239) (lf 12282159239)) (node (lf 11658630518499585654812) (lf 9298239982621621616704) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 778319) (lf 1044942872669577284) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 108863060230186) (lf 2056439) (lf 2056439))) (node (node (lf 1826971) (lf 16107044888) (lf 1826971) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 860268901815189512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860044900) (lf 747672307484622856) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 8707800052675719594040) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 9003056050843736145988) (lf 1138823)) (node (lf 319523) (lf 6862945485923151052828) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 945860934235734024) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 7305676339897124077576) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885902347) (lf 3408225) (lf 2885902347) (lf 2885902347)) (node (lf 1053944578863022218) (lf 138549740404776) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206032956583854226) (lf 1062954525352886292) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011597586640) (lf 8560181039900245147660) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 936836693155233928) (lf 927831143905607708) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135801968418983) (lf 138550143057966) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 15838576735) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 13959299108) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 85769960259608) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231119008) (lf 14362280022) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892515) (lf 1044946171204460618) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 127555697705016) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 7822284264148849655836) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300615) (lf 12818939916) (lf 114912858300615) (lf 114912858300615)) (node (lf 68726792233005) (lf 1044909887320457224) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957921293) (lf 3211625) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049810471) (lf 1135007169977434156) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704818709) (lf 115461539381284) (lf 5704818709) (lf 5704818709)) (node (lf 16846315699) (lf 1062930883167944724) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 105564055797824) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 864793388137316410) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605901) (lf 936849883938816056) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 1098987168514752548) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86322065875085) (lf 116553870049304) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 119853210615884) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564549) (lf 1062970465587028060) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 129755526299716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79187223900077411688054791) (lf 3244363) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1384489) (lf 963856088607408156) (lf 1384489) (lf 1384489)) (node (lf 62128917192783) (lf 990896930777956364) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 8707529812508821061644) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154255887) (lf 3342709) (lf 3154255887) (lf 3154255887)) (node (lf 11289668611578869858322) (lf 16107044908) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1098999269653364932) (lf 11409285162) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549845) (lf 1062930883168141332) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295408787) (lf 117658683899990) (lf 14295408787) (lf 14295408787)) (node (lf 1126004372998013082) (lf 119859653066816) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 121510733455517) (lf 127556167467068) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056879) (lf 108862791794726) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 12885426200) (lf 221199) (lf 221199)) (node (lf 118211393151111) (lf 1135024762163822678) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 6124985639985762959368) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 134154512400466) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9739988966106397196292) (lf 3342675) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166412513416) (lf 819747497601056808) (lf 101166412513416) (lf 101166412513416)) (node (lf 1728595) (lf 860288693830090772) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 127552744914956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10035172900632860393480) (lf 3539327) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16376070322) (lf 117655797940268) (lf 16376070322) (lf 16376070322)) (node (lf 9076798001593970114710) (lf 13154902084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034805) (lf 8707908119275567382548) (lf 8658034805) (lf 8658034805))) (node (node (lf 1677910037) (lf 116557896908816) (lf 1677910037) (lf 1677910037)) (node (lf 532543) (lf 14362001484) (lf 532543) (lf 532543)) (node (lf 6510321745) (lf 909835989198389318) (lf 6510321745) (lf 6510321745)) (node (lf 2023615) (lf 129753781469226) (lf 2023615) (lf 2023615))) (node (node (lf 8191210140627507527822) (lf 6443073560) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 747672311309844488) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282196226605860028456) (lf 828737101985251336) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162411) (lf 1098986069003108412) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 1099008059235991612) (lf 155653)) (node (lf 6509830173) (lf 117654187327512) (lf 6509830173) (lf 6509830173)) (node (lf 44535388921925) (lf 801715506838388744) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080992019110461608) (lf 1044909887320260616) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92918464454791) (lf 3293529) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 9297996775047603634216) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 891817739512496148) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192107217) (lf 7453313345080875483148) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 79724190736521) (lf 927831143100301328) (lf 79724190736521) (lf 79724190736521)) (node (lf 30239992635415) (lf 138546787385388) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272537) (lf 13556768842) (lf 6510272537) (lf 6510272537)) (node (lf 113643749955258445950943288) (lf 91263491948580) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84626873552489231146975240) (lf 963849491537641488) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564859) (lf 16912449612) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 990900782491205702) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 11945869362) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3391803) (lf 8707908148962381332554) (lf 1335435)) (node (lf 1466531) (lf 9297915703657241051164) (lf 1466531) (lf 1466531)) (node (lf 59929625468997) (lf 1044940126038065160) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 9127297032) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 3539297) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898317) (lf 7896161319033439420456) (lf 33538124898317) (lf 33538124898317)) (node (lf 7852433491) (lf 105015306240036) (lf 7852433491) (lf 7852433491)) (node (lf 7852679219) (lf 8707800028486463782924) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 92365419733032) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 9298023804341949300790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 882803389875388466) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 936846584397053988) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 92364077334552) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 983136) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 990906273606893648) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 13556596796) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 10469605404) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813078204559) (lf 105012756185100) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091621) (lf 8560181037701221892104) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 12885426220) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 127550328922148) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389332) (lf 107762072190996) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7748434236364146507923) (lf 1335392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 12483231802) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555767837) (lf 1044936275599810616) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719085) (lf 1044949469739221028) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506840682637) (lf 138546786959384) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276495052932) (lf 131949449314380) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 5460866824533992112136) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 114362765934666) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 1134992876326813724) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843418129) (lf 1062954524816015372) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 1044912086343516172) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 3219847) (lf 9731956871) (lf 9731956871)) (node (lf 12282388627) (lf 6443073580) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 909832139498405930) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147447) (lf 8707754996888236507156) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 85771570872336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064438813) (lf 105559559340096) (lf 33539064438813) (lf 33539064438813)) (node (lf 138553297944732) (lf 909834889686761540) (lf 138553297944732) (lf 138553297944732)) (node (lf 909407) (lf 8560118003799113007142) (lf 909407) (lf 909407))) (node (node (lf 1319067) (lf 1135012667535654936) (lf 1319067) (lf 1319067)) (node (lf 1035945575395639430) (lf 1135039055815180400) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 666607515668217864) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 134155988795496) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286739) (lf 3457327) (lf 7748569367438147846212) (lf 286739)) (node (lf 4362346513) (lf 131948912312344) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688581) (lf 882810539452432392) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925227) (lf 6789149491433807593480) (lf 1925227) (lf 1925227))) (node (node (lf 756683911430455428) (lf 3178845) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532266470469812234) (lf 11274911784) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 118211795902611) (lf 936853735786283028) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303419347153) (lf 1044912086343712780) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114908697043081) (lf 92363473354776) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 864786792409727022) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120868889) (lf 14094426194) (lf 8120868889) (lf 8120868889)) (node (lf 8389615707) (lf 936842186350477348) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 756690501989793816) (lf 3959660571) (lf 3959660571)) (node (lf 11806208975238779568160) (lf 138552290541646) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 1044943972181205062) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 12348522552) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3277117) (lf 9003056058540317540434) (lf 872488965)) (node (lf 10773348923201055662114) (lf 85769960390684) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 100344827939109294114947084) (lf 1098983321566609416) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722712141) (lf 120955406614536) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11476885643) (lf 3260771) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723173) (lf 1080956277599633448) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135158341) (lf 107764957872164) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 8707908114877520871436) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570256915) (lf 11678277678) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023607) (lf 12214599734) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 1044940128856637490) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889492541) (lf 127550328635428) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537050976269) (lf 1080956277062172696) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 16912449656) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1044950575089516626) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 15838576700) (lf 3293443) (lf 3293443)))) (node (node (node (lf 882786900221427845) (lf 3211591) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 127005875314855) (lf 10469965852) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297806) (lf 891817738975625228) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138554573168874) (lf 8560226073697495678984) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 702640716170477700) (lf 3482023) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 105561169854508) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319301) (lf 12819152934) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936101522781798484) (lf 115458653700116) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 83418980732527781374738436) (lf 1335416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 1080966172667281466) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556749) (lf 107764957872188) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445872513900345131228) (lf 1062977062656868388) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990879889489084564) (lf 100060658843672) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687883271) (lf 963883576398102606) (lf 56630687883271) (lf 56630687883271)) (node (lf 1099008067021611204) (lf 7305541231908302716936) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490065) (lf 115462680232016) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3293521) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 92364077367336) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716465226540220432) (lf 81370236092436) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16040911023) (lf 97865930522636) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 3473789) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 954876376337989676) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 1044928579018416170) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 9002920916466635718676) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659591) (lf 927820693310373904) (lf 5838659591) (lf 5838659591)) (node (lf 68723839311917) (lf 9298113881832055013440) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 945863680263340100) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 101166478721066) (lf 2105583) (lf 2105583))) (node (node (lf 1269911) (lf 14362001432) (lf 1269911) (lf 1269911)) (node (lf 50032947060747) (lf 860264503768612872) (lf 50032947060747) (lf 50032947060747)) (node (lf 1908841) (lf 8559955857719852957704) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 7674728341350577111096) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 9002956971651933814852) (lf 1204357)) (node (lf 12953329821) (lf 1135039055815114776) (lf 12953329821) (lf 12953329821)) (node (lf 51132458688525) (lf 909832137216704520) (lf 51132458688525) (lf 51132458688525)) (node (lf 7181262891) (lf 93467615510536) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3342685) (lf 1138699) (lf 1138699)) (node (lf 837765199679471754) (lf 11275075624) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056162730178) (lf 990873288258060308) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1085498367919587536) (lf 8117450174931155845132) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7674566190327676371080) (lf 117660831105048) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101717107859607) (lf 117659421818926) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 15570821224) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 13153894436) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 85767007469592) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 14228062292) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925351) (lf 936859779543466058) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 114361557975096) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 837755300651417628) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 76972189581324) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 8560117987306438590472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 3506535) (lf 1155085) (lf 1155085)) (node (lf 11068532865973856010252) (lf 100060658843692) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7852499029) (lf 111063492804644) (lf 7852499029) (lf 7852499029)) (node (lf 16577880275) (lf 909808493555646484) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 102265520914490) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023593) (lf 1080963973644025910) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057755) (lf 882806688410271800) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 1062957271447273508) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 105557411594264) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940561512599404548) (lf 1135023662652096588) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852630117) (lf 1098993770618060882) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 114362363281476) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 1134992876326453276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412365) (lf 936825694683004940) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211051) (lf 666609713080860684) (lf 7584211051) (lf 7584211051))) (node (node (lf 85771370446980) (lf 3195253) (lf 85771370446980) (lf 85771370446980)) (node (lf 63225878470707) (lf 14227767340) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510330671253) (lf 1044926379995160614) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662549) (lf 134150351650836) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182981046451145187332) (lf 1080977171206242382) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 855786745484361882) (lf 113262583201856) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105180088500219139439820828) (lf 114355585286204) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1139548161054703836) (lf 101166210285606) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 270363) (lf 1080966172666970136) (lf 270363) (lf 270363)) (node (lf 12027736550504384708614) (lf 9298239993616737894484) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 8707493781512778776584) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 134154378182736) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541129293831) (lf 3227987) (lf 22541129293831) (lf 22541129293831)) (node (lf 128105521160359) (lf 1134999473395957800) (lf 128105521160359) (lf 128105521160359)) (node (lf 131955422773392) (lf 12819005460) (lf 131955422773392) (lf 131955422773392)) (node (lf 62129856946281) (lf 111060070252556) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443138197) (lf 116554675683372) (lf 16443138197) (lf 16443138197)) (node (lf 999917328870719638) (lf 12819300408) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440393833) (lf 9002947938064399990804) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642887) (lf 864770299735310352) (lf 14429642887) (lf 14429642887)) (node (lf 11658900736126696767532) (lf 1135012667536113728) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1827035) (lf 1062957277017636932) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 111062083518506) (lf 2056431) (lf 2056431))) (node (node (lf 1237135) (lf 983064) (lf 1237135) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 666607518017028104) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282160193960349040680) (lf 765686706262540296) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326245) (lf 936856480001851452) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 8707908146763358076998) (lf 1204359)) (node (lf 352291) (lf 7084306414808068325404) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 945830694914506760) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 8560054936911655288840) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033517067) (lf 3440993) (lf 5033517067) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 92365419806760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 1062930883168428052) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 7674755338759085572108) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155217544) (lf 92369915838504) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7010591510958326464662) (lf 1135002771931463726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 16376127604) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 14764703780) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 1134992876326060056) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922720) (lf 14630518874) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990891) (lf 1062960575552520266) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 129754720993336) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 56628003266567) (lf 864776896805077020) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405666967755) (lf 9396019212) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630630956) (lf 1062924286098374664) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 42333143965709) (lf 3260777) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142112669538808283150) (lf 864793387331960876) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852433429) (lf 115455096930340) (lf 7852433429) (lf 7852433429)) (node (lf 16309182643) (lf 1098959680723779604) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 1335372) (lf 14161207443) (lf 14161207443)) (node (lf 12416639145) (lf 864793391090106426) (lf 12416639145) (lf 12416639145)) (node (lf 51133398229021) (lf 945860937456959544) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792886373586534460) (lf 936859778536783908) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230805) (lf 117653515894808) (lf 121506572230805) (lf 121506572230805)) (node (lf 125358554259650) (lf 119854821228620) (lf 125358554259650) (lf 125358554259650)) (node (lf 7852564517) (lf 1062977068226936936) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 134153572876356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3260747) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 1080949679992864796) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750412305) (lf 990868890211549196) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 9002677717688710758412) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 3252619) (lf 5301739535) (lf 5301739535)) (node (lf 11289920815357227327522) (lf 983084) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 990909030104334484) (lf 882810541734133802) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443547861) (lf 1098959680723976212) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537312389) (lf 131952334995552) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 12885688384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 127550328922172) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 111061815083046) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 105558217064472) (lf 778267) (lf 778267)) (node (lf 127007486173319) (lf 1080983764853325914) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257863) (lf 6272559592575707807752) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 127558113624156) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740061023700435124228) (lf 3178841) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127555698237606) (lf 7084387486198430908456) (lf 127555698237606) (lf 127555698237606)) (node (lf 63227757764691) (lf 828743701672427540) (lf 63227757764691) (lf 63227757764691)) (node (lf 13577380161132323242064) (lf 129751768203276) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389073414974177288) (lf 756694357259911184) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16376021140) (lf 119853210615852) (lf 16376021140) (lf 16376021140)) (node (lf 6510272597) (lf 13154115652) (lf 6510272597) (lf 6510272597)) (node (lf 8121131113) (lf 9003056024455457079316) (lf 8121131113) (lf 8121131113))) (node (node (lf 31337759285257) (lf 9664462864) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 14630469708) (lf 516155) (lf 516155)) (node (lf 106390194929471084095471648) (lf 909835982755938374) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958111) (lf 134151828045866) (lf 1958111) (lf 1958111))) (node (node (lf 1318945) (lf 131948912148504) (lf 1318945) (lf 1318945)) (node (lf 1053962173398212802) (lf 860280996443275272) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132506789404841) (lf 74770817515528) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244331) (lf 1062958370958917692) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 7674755369545411149892) (lf 90119)) (node (lf 2214797329) (lf 117655797940248) (lf 2214797329) (lf 2214797329)) (node (lf 51132727140427) (lf 860288693024784392) (lf 51132727140427) (lf 51132727140427)) (node (lf 128108541542568) (lf 1062924286098178056) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 92918464454789) (lf 3342681) (lf 92918464454789) (lf 92918464454789)) (node (lf 32438747504683) (lf 105564391079976) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222074355730) (lf 891794096455729172) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507192074449) (lf 7674674273965792755724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697059469) (lf 89619862126608) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633258023) (lf 131949449314348) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120885273) (lf 13959299135) (lf 8120885273) (lf 8120885273)) (node (lf 2056315) (lf 936839987327189028) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 981863890047156240) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 13825212494) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 990900776048754758) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 107764085456946) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3440955) (lf 8560235120479169036368) (lf 1597579)) (node (lf 24741763391493) (lf 10469343260) (lf 24741763391493) (lf 24741763391493)) (node (lf 51132458639373) (lf 1044909887320743944) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 107761266884616) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3162467) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723179) (lf 954855486422417448) (lf 59927477723179) (lf 59927477723179)) (node (lf 5704933397) (lf 105015708942372) (lf 5704933397) (lf 5704933397)) (node (lf 7986896947) (lf 8560235083095773691916) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570207763) (lf 102265520603180) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 12214435894) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 891817741525762098) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 936849882931986468) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 954855485616750616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 16912449632) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 1044949469739343952) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 13959299132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 10000375941) (lf 10000375941)) (node (lf 96218610196615) (lf 116558702215196) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532684431) (lf 76972189777932) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399416036) (lf 8707754990291166740488) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 81000834017453136196747268) (lf 3375473) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403384971431) (lf 105558217064492) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330785989) (lf 129755190755364) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936103172250681444) (lf 108861583835156) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1220629) (lf 1597536) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 138550948364346) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057741) (lf 1062954527768805432) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224719069) (lf 1098992666072973348) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572181645) (lf 11677319192) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 1135039055815114828) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 630578717038575624) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 120959835799626) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 837761893560320040) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192721) (lf 1062926485121916940) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943823) (lf 1062926485121433612) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 3375485) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 131948912148524) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 909820589593149482) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 9002902902068126203924) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 92368640737296) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 1080969471202000960) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135028616763703452) (lf 909834883244310596) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138689183988937637950) (lf 1044926379994873894) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319063) (lf 622616) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 105012756471820) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 7305577260705321746440) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 134156257230956) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 8117504248913009967172) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 8053850136) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710789) (lf 882780300131205128) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 747672308961034248) (lf 7315742795) (lf 7315742795))) (node (node (lf 92368171745412) (lf 3244381) (lf 92368171745412) (lf 92368171745412)) (node (lf 102816082649227) (lf 113260972589096) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361361107) (lf 936830092729516052) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303419314385) (lf 1062926485121630220) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114909770817677) (lf 1335320) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717107957927) (lf 9298023799943902789678) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967193) (lf 14093639762) (lf 8120967193) (lf 8120967193)) (node (lf 8389615675) (lf 11945787428) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 837755296490422296) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601592) (lf 117661971955796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 1062958376529264710) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 107764488110136) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 9003074085033454960744) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 819740902141902876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114897932) (lf 860268902083624972) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722712109) (lf 127552476479496) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624369291) (lf 3309923) (lf 13624369291) (lf 13624369291)) (node (lf 59926403915789) (lf 9298239969427482083368) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734814781461) (lf 107758515421220) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 9003056020057410568204) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 927841589735833654) (lf 5570453523) (lf 5570453523)) (node (lf 31339772715033) (lf 131953610063926) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 1062947375842844722) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 129749620326436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 1134999473395925016) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 116554675683404) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1044950569250971730) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 16375513148) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 138548935098396) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125265038) (lf 891789698409218060) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554371817700) (lf 8560235080896750436360) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 702640716170477700) (lf 3506545) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 1135012667535654956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 882796792805621798) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936103172250566740) (lf 120956211920916) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981046451145187346) (lf 1597560) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 94905178124558541550600218) (lf 102262635233338) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51132995575837) (lf 107758515421244) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153060609606975724) (lf 1099005860212703268) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990879889489084556) (lf 864793387331960856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736550504854511682) (lf 963886874932985940) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892455) (lf 7453115184498247565320) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 120960238452816) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3342673) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 92365419544616) (lf 57728185999369) (lf 57728185999369)) (node (lf 132505178595473) (lf 747678908379611156) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040714415) (lf 101164465455116) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 3539325) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 113256140750892) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164759) (lf 1062942977796333610) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 8117504222524730900500) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 79171280011280) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 1080969471202164800) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 990899676537126980) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 11408998442) (lf 2105567) (lf 2105567))) (node (node (lf 1269903) (lf 14630469656) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385855918146) (lf 630578720997998600) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66527500754985) (lf 8707529810309797806088) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227941) (lf 7674755362948341383224) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 9003002007648207601732) (lf 1335429)) (node (lf 12953329809) (lf 138546787581976) (lf 12953329809) (lf 12953329809)) (node (lf 59928551710733) (lf 909801897895477256) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 765686707470549000) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3318163) (lf 2885787659) (lf 2885787659)) (node (lf 1053944579064422562) (lf 131952670539816) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8043744303020015894674) (lf 1044940126843371540) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837136) (lf 8560172032700990390284) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 936828446616682632) (lf 10939531288) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802102669479) (lf 11677728814) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 15570108511) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 13288128548) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 85768349646872) (lf 10537361547) (lf 10537361547)) (node (lf 106115624272032) (lf 14362083414) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990887) (lf 945866978798223434) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 115461069619256) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 105563585773596) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 860280996711710732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 891787497708158984) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 15944059559947) (lf 3539303) (lf 15944059559947) (lf 15944059559947)) (node (lf 1433647) (lf 100062001020972) (lf 1433647) (lf 1433647)) (node (lf 6241820693) (lf 111057050353700) (lf 6241820693) (lf 6241820693)) (node (lf 16577880243) (lf 936830091722522644) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 1080966176089964602) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 100063611977782) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555816989) (lf 891813887665029176) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 1098986069003108388) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663780156267462668) (lf 360472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940565910645915652) (lf 117654187327564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 1044956066809110620) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 120959433146436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 954848889352650780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434573) (lf 945860934504169484) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 81373255860236) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771571798148) (lf 3277173) (lf 85771571798148) (lf 85771571798148)) (node (lf 63225610002451) (lf 14630469676) (lf 63225610002451) (lf 63225610002451)) (node (lf 134705007206549) (lf 1062940778773078054) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 882786895388966932) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537312403) (lf 1135020366734786638) (lf 10537312403) (lf 10537312403)) (node (lf 1126004372998078634) (lf 116561118134336) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 105181121531399715726983196) (lf 115455096930364) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1153060609204256988) (lf 11140562982) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 270351) (lf 102262634922008) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 1080981565830070358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118569510) (lf 9002641686692668473352) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3277077) (lf 127557442535506) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541666230281) (lf 3277139) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402121) (lf 95668786282536) (lf 128104447402121) (lf 128104447402121)) (node (lf 131955422773392) (lf 9932890132) (lf 131955422773392) (lf 131955422773392)) (node (lf 62129722695761) (lf 114358605185036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 16443187349) (lf 1135023662652096556) (lf 16443187349) (lf 16443187349)) (node (lf 1108007568553951382) (lf 12348809272) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440295481) (lf 8117513229723985657876) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429905047) (lf 9664299024) (lf 14429905047) (lf 14429905047)) (node (lf 11658900734477227884572) (lf 13825065036) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1827031) (lf 1062957271447494724) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 114360618450986) (lf 2056383) (lf 2056383))) (node (node (lf 1564823) (lf 16912449560) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 105012487553032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196222757368004648) (lf 9127100424) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162407) (lf 990899676335603772) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 9003056051943247773766) (lf 1335431)) (node (lf 417827) (lf 92369446043676) (lf 417827) (lf 417827)) (node (lf 59929625501773) (lf 990896930509520904) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943819) (lf 8707628889501600137224) (lf 16040943819) (lf 16040943819))) (node (node (lf 80396297311661228071944203) (lf 3473761) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 33538124898341) (lf 1080956277062467624) (lf 33538124898341) (lf 33538124898341)) (node (lf 1744981) (lf 105014769303588) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 8117477196528920117260) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 864783498371137576) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 837769591349788726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139091) (lf 16375513183) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 15570108452) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 92361929850904) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231119008) (lf 14630715482) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925315) (lf 1062960569982378058) (lf 1925315) (lf 1925315)) (node (lf 141304157569216) (lf 134152767569976) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 8855301932278463594524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300559) (lf 860285394758287372) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016382146554406048989228) (lf 1098953083654209544) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217707533) (lf 3309929) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567594852390) (lf 12482723884) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045637) (lf 120959097602084) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 91269397528596) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 1597516) (lf 12013756563) (lf 12013756563)) (node (lf 12953526441) (lf 12482871354) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605853) (lf 945857083193573432) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 1062960569982205988) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572230797) (lf 6442811416) (lf 121506572230797) (lf 121506572230797)) (node (lf 116561454579844) (lf 131948912312396) (lf 116561454579844) (lf 116561454579844)) (node (lf 6778560549) (lf 1062977062656868447) (lf 6778560549) (lf 6778560549)) (node (lf 3440907) (lf 114362497499206) (lf 3440907) (lf 3440907)))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 85769960816668) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434513) (lf 1044912086343737356) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194347) (lf 9395535884) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154239495) (lf 3449251) (lf 3154239495) (lf 3154239495)) (node (lf 11289920813158002606098) (lf 16912449580) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098999269653364884) (lf 882798991828877354) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513980628) (lf 7748515297854340235284) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108525670533) (lf 10939727968) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738222026797) (lf 131954281152576) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 129749620613180) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007727) (lf 114360350015526) (lf 1007727) (lf 1007727))) (node (node (lf 778263) (lf 105559559241752) (lf 778263) (lf 778263)) (node (lf 1035945575865442498) (lf 131949449314400) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257831) (lf 81372987424776) (lf 15638257831) (lf 15638257831)) (node (lf 3277083) (lf 129757136912476) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740061028098481635332) (lf 3211609) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127554691580040) (lf 102265856147496) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020456222141603906) (lf 81370236289044) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323209296) (lf 134149814779916) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512728588) (lf 89619861700624) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16376070292) (lf 119854821228588) (lf 16376070292) (lf 16376070292)) (node (lf 8120885333) (lf 13289119814) (lf 8120885333) (lf 8120885333)) (node (lf 66528306077753) (lf 9003074038853966594068) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677893641) (lf 131951059927056) (lf 1677893641) (lf 1677893641)) (node (lf 516151) (lf 786508) (lf 516151) (lf 516151)) (node (lf 843877) (lf 936857580520210502) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 1044928579018129450) (lf 1958079) (lf 1958079))) (node (node (lf 2214830105) (lf 8053686296) (lf 2214830105) (lf 2214830105)) (node (lf 981897982089117834) (lf 12818907144) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132506789388457) (lf 891787497707962376) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260715) (lf 1044949469739221052) (lf 3260715) (lf 3260715)))))))
set_option maxRecDepth 524288 in
private def p30022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15d4297452b8aea14aa294c5750a5114b62ba852ca08f0eb482345a784464482010c5a7004145e610a90fca10f15dc8435097870e425a8bbc04920c51a6e110869aa0cb012c83251758cca1a628b9c11b00ca09523eec89d11be1f72166c25104ae178c1665171859203bc0738088a2df00f41db516da20a0eda3fcc8df0ff1207646f881ca2cf459c365516b8d9645a61db9167908e23628b2c1252289458e10a839ca2c31f6446c515f8b920f128aec6430c8a16a28adc1a301254566112871b0e2a0bba8abc0ef01d600a21dbc3a1076d29e67678fa9035a39e2197c4a5097a12e476f4329865e0ca44d1832b14f10ca61998328a2ab1c642ae8750865f276c590832f150d12661d78498a2a70e24073907ea2a3068c07181faa29f170430347e5907a1f928a6c71b06ad0f0e02283c2a297177c3034a058a1a142427f8a04a293198432f85a8a28f177c3015145874200f40a89105076d126635e8498a26b44d45208a3506be28b27edcfbd1daa12bc7ed4499828612628a1c799218e44dc2d449e393c60d844eb5141875a189c2d45135a26a2b341b08ac280431664010825686b30e141ac513f8272126a89ed137227144ee1778029051e06841ad513980c2095a89bc5e70bc61e0216fc21f05bd44d61b2836b167944ce1588e5ea2630ebc09c8498a25f1c6c1ac50c78f32431a1cdc79b073544b61d784988653272c19489daa257174402b85f700fe44a645f87bb912e1eea893c173011d41c611085df04a52026838880886b70e141ad5125870a1c6c1ad51238332073a890c62701620a6a167c389059d447e1c18215072d44762d885f6a2370b2c88cc66d0cd216a288bc21d012e0a3288ac977148a02ec56851138a0e14145d251118b620eda804c421083a102c804510f9d8205fc711510d843a0274146510b8b6e0ee2423c897108d4426093803b09624224883d08302a11f6644b87d8a20b21243edc82f0fb5408e2f49022a20717042ef90dca20323a447588c8a1ff039c08c50fd8f360e721c9c78906f608441b68392a1f7196431b867ca1f31e2c1c850f7842e0e7287ac3a1083616dc1da50bd8b6a00c485e50f38b72184410e809721320a2c878c7fb0fd52f0e0bf84bd02a12c1604e828a9023238c408411d823a18dc31c8bc2823b2b9431a8b04822f04740f4811686170dfc18550ef8f6e2102866c37b219943b601983b4a1d70c3c81150e9814e0ffa873c19b032e0ffa872c5770ca200a40ca81faa1c720c4870c8f31011437e0f581f902291f8647587e0a1bb1c5c38a85a8a1b7085c86bc0e70235035e78d8f5f04be38aa069c0d30026035a12ac22104a9415e0538400a047088482b50119fa6103c7e24ea59d4a404486b90069d4b408c208840f1d49408e81184291d390e7e1c1839ea1b3170c30150d7882e103c749444d8af203cc22650d5814e100a869c5c10c36192a868c56d042243342be90cf9072228645188a0a19b08441ca50cb808e41ec01450c9870a1c8c863c65f0f010f0602583c083a7039c10b811283a307440f281d2846316cc11850c58baa01641ea50c380fa43063f687b791ca1eda85fc6650d2d42f610c90bb855a08ca85cc10d019d42de0d48566a16b08643f58230a1671c6c3c050b18f321d32857c219046142ae21190aaa15b230c3f750ab81f219dc23650a984da410a853c02d084603e406250a58f4620fa851c5910b160f8a84cc219006e4262850c219053e08ca84fc0cd037607040fd48c391ba230a84ec10b0199426e39886cc8f571eac46b86cca1330abc11950978de205dc190485790ae238c41f50958ce611d2849c85711c61faa117c039043a0a842df822ea123006c009908f821a022a2d1c5a30b1e0f12846c6890d061e02845c4b1024e054a844c5bd0465421e378817709ed42160a990838fe21f5e46287d6a10301241e0507f8cca0b3a049c7190a550246049801101211ebe1d687ae8d37177c13a831500d2095a34ac6950eda1a6a3d7c627016210023d3c5af0f6e1eec3d387af11aa22fc36585850bed41f63918356a0f704d409981faa0f30ea42e483c0889b19bc226507787120b323abc5790cde11423aac7550ed21d5a83ac5790899214e44b8852a0e71d9c33f88f120e323cc463484b91c6215a3d1c7a3109541961d490648ff7238c3fd506f909a2162836c4131f6d41ae45c88d320cd21de3d58876a0d317441e948bb8f4e22ea833c5f70b0a1b1240ac7ab102921363d3884ca0cb172c26c83c4a0c70ea42e283c085930e24164506187520f023fbc8e30fed204e40987fd91ba1ff282fc89f0f9723343e5465182e205d4014464d8ca21634326505d82e605bc014439d87060e7282dc719033614aa82cc6970b821a6282bc06d04ad41561bd8392a0a702140438028a0a339ac1578f7aa09f397c79082a91e15413611082c50529412e1578e7e940f142c28484fd140d41264ff8bc10a0a2ee2823c1970336100a822c1e903de073a745ce8b1d1e109c8004e8b885210947455043843208ba820c7710ed206641ac503da07a40ec81fcb7f08ce25da81ecb8112ff2e8c231897ea077118422b8b86a0731dc43b7903780ca01a40fd503580920f1277bc4a309663bda72ad035206e00b40188e54a06f40d46ec80371b8940d601780350076371a819c2a7055a3c2a818c2110721) (ReplayFast.packedGroup 6 0x474e3748780a3a30fa432e8436a39f1c7c1ac86b78d6e1e028e6c21523971e741ce51c98cba0b028e3c5f7238b22ec3f651c38072031a8e0c063011546fe8df8427082a3eca8dfcfb708223f1a8dec18d06c206d28ddc36f0f16415289dd13b01fd46e62a587890af946de3ba835aa36b187414b51b38b960f128d8c78b235f41548d6c739235722cc41951a980920efa44cc7951131469e16482cf0cd20a6a8d2c7f51091146e38983e90a35468e82e8322a34314bc29684890ad1467e2339182a33b011c067519ba0aa462c07f48ef8cb222668c7886591a219f23f2c73908731f9447743cb83221c4c1a741898f1208142a5857d113622cc43087e111322194060863b232e10bc0da81b9085a1cf43af870b0e1a1c240ed81890316131436588d310961f4c3d083f7079610e28ccc06104a9465e3c485470c76440e881857ca32b177c12a51938b920ef28c8c19b0a59450e2f483e4a15b063c29f870d0a3523ce856864090471c3c4798659050e1d6e46390e11046450c16046818ef213e233dc6810eb619ea8c7c203231b1e5482a518b8f9a20e28c4c0e720ed461e3cb9054a30b039c89951838f2e4154867d0cf0af9460645a867ea2ff3edc20e8e78a2fb01048bdc0a701a9454620d8e7291a320ec468514383b60d3a89ec57d1142233a89dc8650f8944ce3329076a23719bc83b4fdb8bba181a197c32f1fb5444671384b91c65442e2e283bca21321dc4225101a2021ce2881c7391166226a87dc2671e3d43e6229857ca1e7211c3df50ed842a0e7a868c05d00be07ea863c5c10c0542d60f188aa8f9f03fc33e87cf11a14286331844ea13f16ec8b55089916a19f2835c665059541a61109142a0cf089489d50318b7642d25e1c047213d2c162d79066859b088416648fb8712446a47cc221227923de2d7906a91eb00bc5e148f38f0e43ea478c5bd213523ae1bd90d091d315d48a848e58066444238bc717218d238e156913291bf088488148dd86f643e246bc219221123361d0910a91970abc87948c5874243b245bc6151609228e1d19068912f00ec844488b8b7a4282118c21904610b6e10f82da84570864115439586f60e52160c38105810a2610e8288851b0874146428b843a0a2a1fbc3a507ed15f62b6857c879f0e8c1e743d587460f52186c37f0619090610d8240847f086c11f42438436090a161c38105850af61c082bc87e70e941f9430986fe0c2215fc381057d08b610c822c8467086411942e1843e0b8216ec21f05b920f61bd903087230dec1c8438f86f60e3a1c6c37b07190ed61d083b487670e841d943b987420ee2241c3a709050f461d183d087a70e8c1e943d787460f5a23fc3a708fd121e1d3848689030e9c240451b8ade146a21bc573086d20ee41e883a904320f4410480f907a203a3e7c83d0f9d078e45181e28263228c09847e391461f8a431c8a310c520be451888a8f9b228c3e6400f905e003a3fac82f0fe91f0e41787c28f7b20bc3de4817905e205a3d6c8970f59224e44b8892910b225c442486d912e21b23e0c8970f8121e644b887880b7233402d48b5919a232a406c8cd1019201e4668806914f237c45347b191be1ec2459c8eb11d12226475888890c323ac430482591d62092402c8eb100922a647988a890cb23cc432482391e6208a40cc8f31031064e46281929163231446b4891918a2242441c8c5110520b6462882c911f2374447486b91ba21aa42dc8dd10b521fe472887e90d3239443447d391c61f4a3d0c8e30f4121c647188708ecf23dc3b348af91f61d9a456c8f50ecd22ae47c8766915323c43b345d7916e175a453c8b30bad1fa645a85d68b1322b42c447e7915616223efc8a90b111f4e45385888fa322c42c447bf915e16220f1c7e903c51ece3f381e283271f7c0c941318fa604c23d8c7d10261027e3df809e80b71ecc02d400f8f62003a3d6c7ad001d1ea63d4800e8f4b1e9400747a18f42003a85dc2190b6a42ea8afc04b09aa0f121a5c37d06950d361be834c869f0df41a745198ade146221cc57308710fc61d283f087eb0e941fa43ef874a0fba242c3a709093bde25d8ef687530ea48af515b8aea456a8a6c38522990f0e1d483c2812715d4049439b87060e6a89cc221227140d61d49034a283088c8a0512f870a44ba89fc3af227d43ae2f490eaa19b1e5c866510d8c2a4432890c21721fd439e1d690e6a1d30eb487450d5875a435284cc5b92131428e03190a2a0af0eb482b50c5874643122d1c0490b450f061d483c0a1030ea4840507f871241fa83ec38520f9416e2ae905a85970e2416542d187120b42228c57908a10a5611182948533088c14c429784460a5a293c5750a4d0efe1d483be878b0ea41e243bd87520ef21ffc3ad07fd0ff61d683fc889715e422544498af21122227c579089d0c7e1c3831e86470e1c1914325870e0c9224ac3af09290d761c2835c86af0e141ab4355870a0d5212bc22104ad094e110825284b3088412c429b84460a6a826c0a9209912761d7849c892f0ebc24b4251844209421f2c3ab07c913ee2bb84fa89f315dc27c44f78aee13da18ec38706390c861c3832085df0894177429d84460a721f1c3ab07c50f7e1d583de87c30eac1f04401875a1002201c3ad0805126e1d7849a89e715dc27944f58aee13d21ccc38307310e5e1c183968a5f)) (q (ReplayFast.packedGroup 6 0xda43f24189a3d64964287924f0416085c0738167014a494c91c80b524822d241848189053616542c6861d228e288c1b88a531505288e5118a539f3a3c847f1833b04da44e4718418986122d2492091eb0a1e493c105821701ce059c929923921fa0e5c19d8a53014a06245118a2d81aa193400880411e42095c718826d0bbe3f8a0c4c789014a02d41b8889d002200ac020804904ae193486d8f2f1ff2177c8018e3d08a608642df83a104da0624550489d8042085c1ce822301ce0e0c4e98187033a06d401487e100c2226c87c90da86132d2492091eb24b2143c92787890416085c073816724a60b1c11a9239016a2c1c516854b155a0e741cb87690676408c55c816915d2152c9108461113a226c40e8861085a0f9c228830915e20b4c1f48359034a2bfa556cac315592d2692091eb0a1e493c10b80e702ce0294929923921fa0e0c065911f0c9a0e7419d87690ede274c92b819b033206fc86d845324b62d2429a8bbca4b7151c7ef5241a3d6143c9279241160e18ec5e24ac395860da45165259842e0c9c1cb4aad95861f945164a838f1229cc5418a23155a152c31b87e49d17388c7cd826d1e21274e010876f0ed240e40fd82571d16274a92bc0210446018489c80290b2a065414d8e8b03f5495619d8396a4a70b3c928c76d0739493e87e9246a49b194427c524b84ae004406a52478a1e2eb2865c0a50446432a922c0a501a919262c68600823b192408e8b00a473085c91c523f8c020a0a8f0c20523c1059e10b816724730cfc1cb5217866205a4372830c82cf085c0b38396a02339ec1578f1e953b39bc1578f108c9304745f0863b177d074e5df91231539059e0b381d321ee1e74073876d059e1da43b58217247e43f43244e8b84460a3c808835897c7141c2868bce8c930cec89c85950b16408c3048061011e004c021829b0c9248e48898ad909f207b41ac82f31d162f8c37e8ba71492485c5d14be397be2f8c52f863706e23eb290bc3710c6e400a889c9f122262e5a7fbcff713e9448631b873ca09705dc27d4e8b9e46412c7f34bb397662e6c28789ec9767140c28289f493a7165414d49bb8a1e41220a0c141027a07ea474c6390c6a2c220cbc045011d059e0b381d301ce43dc3b682cf00c21e743b787690ed6085c91f912121fa0e0c1cb833b2272408c2ca88e9137606144e98196937715944dd48e991d206940fd8359027605e450bc48909e523a62d3829b004602b447492170a5d26ee07382cf2272165c2ca9023004201844dd80e7051e285c0fd835902760bc41799067008a139250bc1a508061e0a4e9c199030926ee2d3878388a211c20c2c1610391059e87b879d21fa193489081d30c12039c3b682cf0ede1da43c18217247e01c422983831766447c193833b2272165474585310ac2066c0e481fb028e0bc40b38359030a1f743268a171376238c4e98367142a26bc891c5f11fc5274e28489d2942f193450b89bb8a1226ea50bcfad1427275c50a89fd8c7228024ebc63b0c6e27f23eeca13142e270c4eb863706ce3eb20c2c20b0afa1f740c24b4995d22f145a489ff179218dc38783670416440a745c1cf2246065e0cb829a9767074c8fd90f70f3a43f43268569248a2ecc2a08e8b248e49262858b94a48f266c50b8371138549162878ff78a1227aa745ce8b1fed15062a385490a8229625d9cbb30a1627fa921c0130036023a920c6370c6a2ba291fd07705921db4336839f067e0cec89c523d867e1db41cf51d99606085c394837123962f7c31b91d8a477004400d80d4a47306640e45237870a06640fd523583320d6a391c7690e3e1c8c82c85a8a3f30a6433391f8a46719bc079844ea4630a84650522f9e2639c41508f6ea30f0d3c91790548e270a1c1af87130322461c1a7922f904a20ca916c0a52457187414c48038cb20d7c14382b31006201c87088370582075c8c6520d93122ea25c5c45517152f06108918693172e945c1897988aa118c4bc498988c22e0a4c1cbc11312262c230898297832f04231846717892f065ef8465178147860c687130a6e0d3c90681b4a113154431a8787040a11848dc90892205182e45491e08c1318242c5860aa45346e482fd05f01fd47c63c9820f23e11f2e3e580fea44f01040665225891213da90ac66f2429488e16481f50649488610284612371487e386873894a7294c52f85511781294e2a5854714a54876021808a82df05bc18e521b82ee13e290cc61d1f59440e3c49102a42f12240bc521581e60b3a909c1990399484622685a72235483e3b5876d241110e621c81b4a41b1f8c41547e5831a1c3c3f281b4a113227c3af9088a41722ec3ef5209848a0b3c0fa8322a40f1224843511b81e6446a902c8bb1081480e3bb8752a40301241d451cf870a473a8ffc04321a200a28fec1ef023547ee02283bea3f3189c83a51f78bca0f928c1c7e1036944ee1089182a02304ec0144e4da0223ed221bd13b086d38467268e0304c238428fad055036a1f8c41c51f3a34a0eda8f8c65701ba1f3a8f7cfd3055a3c6a8f6c24f05da00a28f5c79d21ed47a60ca819720a5479e06590e4a3cb06540cb8028a3c706740fd50fd842e43f23e5c7cb0f65219e4448866a3c3231c33e51df833244928eec19502b207328edc76b0ee61d4a8ecc64d1f59475e73c8e73081a39d28eac4111f75) (ReplayFast.packedGroup 6 0x2ee43bd8ccd24ca07dc27c850f176d08ae66690df077a08ac8304c898b5e3222934c87710a1471e2d991c70461499e0188230a12b16f48574d2ba18201fa672d0c1208532361c38383068131c6092807f0f721f5c0a84c4d82fe01fa508c125142108ae24f9265070a0e1c1c4801100260054015804b008a0124128825904b616542cb85cf0bbe0a741778c4d0456362c6708c11190a32c469385b305420494821849d8fe61f640bf815084570e141c4829d0456325c6468bf318d631c42d980570542410c3f587f30fda1e8c3dd88bb07a601f42fa843101ee4252115c385070e0bbc1c4829d093e12745fb8bfd184a300c15085b3024a08ac3f987f10fb222c40a981af183e134c6168c898d4a40e224ec3a3070a0e1c1778389053a015c93384031912105404c92690432015c1d18385070e0bbc67287a30f420f54093812509ce12746955269998632fc269926aa4cf127c933926d24d2330c935d26b199549b66968d3124d705fc37e89f4a4d3086409280b9046242bc2de8dc081731fac3f987a10fb202e40a94c4d870a0e2414e8c61189a2fb4619926b00ae100411884310fd635ee3d188a29a5321e43f94ce58f6a1fac03e80bf103d32266448d7b19ca305465a8d2907460874150809700ae0494934881ea4d731846178c4d187e31445f68c33186e0e8c10f812500ae027411892698f5a1fca86fc45303f21dfc932844f20c2011402490df12f325e45c3845912f9499e3bb81f1099a134c2955265870e0e24931c5e900da09626a1cd430e061c046e04d439a861bf46a55261870e0e241fe83ff24bf165400d8258a4bb186c86a525b8b8a0f0292cc5c90781495e04592558036033a929c18300fd494601f85bf2441493e2e2915ea49702643f987c1018d490602584d5077d48868f98232a43317441e751d980960efa8cdc51d21a9465e03183e4a317172c1de51238fe61f6485050f98b9626ba850c18102a140e637e84bd0d953fe637e86ca969b172c5a64abd86d22af255cc04915712ef626983bc969f1ac436f4b4d89a640d25a4c6cb166b141c2414aff870a0e1c578c1430d7a0bba561c5c5135d2ae62e09060901f203c4574aad88de046a555c73116112a0e1c2838914592a06566832b157129ee1c283892369297e313829c945b029414a4a21807628460a890830461282e2e8805707a9282601d8151210642ba500c5d1223927f62ee83e493af1aac097848293ab08cc4e9c6cb138322c43f849af808a41824d6c5cb078526862e283c293331ac489f4995870e0e240308250931b11bc850492586fa1c3c4544819903220c2490c795121b08348cd490ba34a410a44ec22304420b2a35bc6bb0d6d207e01d822a9037172c84047dd8c3a191a3b7c1ed0a5d1c263b587790d250c2601882690b7a074e03f818ba18242ba0c4c0e301ca00a20c3d18b0729059e05c818b0369008610b80e70042494483b4021804206248f590fd0239008687e8167042e47ac0c4802101ce0294929823524720a1405a838317be2f845068b0114a60cec59a9217103620140c3839d05660dc44858a5c830f2c0414280b5169a0d9c15940218fba294c19d8189042e039c0b380a524a648e41c1802116060e748ec8a8314be242c5a74021842e039c0b380a524a648e418487dd0f0e294c19d818923d608d405a90fd07060e743b7890d124224945378a7b242e207c40d87e310c62094459802121b6114c326898d113a265412b85cf030e274c01580cb03a628842a883710e7210bc39e8f2f20061c2438585b10fa640c20c3c187033206945108aab03fe0dc429f81b4932b1dbc0088069246e03524c6ca6f050a0a6c54085950e1e0d9c12b834f030e40e2010c021014a088c02080612272274c0148595033a0a6a486c167042e029491c80e724a647ac529833b073a1dbc2f889d50536227487e864d2245227607382170d3648dc4ca47dd831243f45d34309831243f4508821724aa0c2410b91eb01ce059c0529253247243f444e890d053618743ee490d8312085c0738167014a494c91c8383073a265c485c0cb0332274a44ec3090312085c0738167014a494c91c81a9132a283c4df85f106e23eaa184c189247226aa0c4c21723d6039c0b380a524a648e405a90fd0312294c19d898d035208144cc89af135a243448587890a96270418489a1133e26541b8889d002200ac0248257134a19347fc85cf08c2465c8018f2f0b621c2438582310fea1f424e0c635134926660c490fd133227044eb89fd1389275e31b8a08938347ac0c490fd142a275c4e04999931a06a4529833b042e47ac0738167014a494c91c90fd145926562ef924a8fbb029414d87dd0b1a17c44cc498d94a60cec10b818923d6039c0b39253247243f44c68995073927562c6861d1333451c7f14995814a039c10b8383132a267450a80cb140219344e989c5033606fc31c8a0b0a663f7a4cac0a5042e0e0c4ea8999132a28b2541c34306ce486414d49958c6a26524eac0a501ce032c32689d3033606640df829b0fba16348a389d513ae2704504c635137127567f185f11382275450483670a6a40024c6ca530676085c0c491eb01ce059c0529253247243f41c189af135a263406589a50c9a0e744cf85470c6a274c0cc81bf13420d9c8004a53842e0e5a511c2691e3d1f962df83b68613))) (q (q (ReplayFast.packedGroup 6 0x42bc3f987f1108e20b41db83b5043e364c53d8ce108fa321417a87bf1a4e35446c28345053e153c2a6837688fb171c25784c11b023614358847c843f328401f90af0fe6211c1db85d10bea12ec666822b040e32841f585d1007e42bc3f98847076a0edc3dd87eb0f46252c4fc8bf3043e1c0c63d49f993f2087c17b8c2c93f319cc1c3838913f2018412c8c1f8b16306e2ca864a982b0e141c38bed826e0bba4fccc2d0f7e307c20682831735252e02b82d70a020f523efc61b20ad1efe2e3838707120bdc3a586df0b2e094c12c8061050518c62e3847d8e961b7a21bc4c522c90fae01f83eb215d0b5e02b807e843f09cc4ca420799f6081c23e87bf1a2a0b5c663803f043e30a44ca827304b6351c85786ff07d71fb445d8a00843f00fc2e886a5043e0e8402b826d1a6210dc3d187d3076e0ed41e984bf095a10c41f58db91b62367428e926085af345465086a5070a0e1c1c482d704b609b41288253132a1f7c00d85950c220a745fe447d840e11f46618d2d007e2bfc16c8dad04b6252a23ec3a124ca11f46588d271b1e086401f8aff05b2360412d86a3095a42bc3f587f30fe2211c45888e5119a1b3458f86310fa511f66798aff05b2096c23e8cc71b6200fc4a5c4ad0c5b47cc857447d85b2096c57f85d107420e141c3838905ae32ec35184ad08fa09642ca859705de008c09b829d18d6327c01e821d0c2243cc1db447d87420e141c38389009e006c00e806105de2fdc2ce88e5053a20fc64f821d12950b661c2838707120944129801d21bd0b5e01f82190ba20e8485790310fe61fb442388bb076e0ed450085f50d8218b43e94207a4ca0e141c3838905ae305467982d9003a018417785970d66094c6bc8d93185a332c6e1825b0066081c85742d999e633ec1c28387071209642cb82ef026e094412d8aff24ca27e416c8cb11b0211f464249f9998e36c464d847d807e08c425791f285b30e141c3838904b2165c17780230b9e1654128825b19420e8410c803f04621fac3f987ed040e1e8c42388bb05b227e41db83b50bea340c316840117da1f4c218847d079d30566b88cc31b8236f4696803f15fe0bd46d68c971ab612bc156922085af0b5c68a4a5f814a0a7216bc2d7194233ec932803f14be30a46c7899504e6096c6a382310fda22ec3818a0094bf297c6818cf1182a184466c4c1594be340c3ef869d0d5600fc1c3838917da096c1288253132a2e6c00d859518361e8c201883f0a3a0ed42128c1e97db33c401f8387071230545fe8c1b0546410c3f98847076a0edc2128429093e307c6c58bec982b00fc1c3838900c209642ca82d920861fcc4238d0d076a10942148d11233630ea3efca5f007e0e8458f821f0fbe1f4442687f51736096c1184b9ba4ca0e1c1c4825104a62654027801b0b2a304460a84010862228a52fc3e714be27e258fd265070e0e242e785d104b201846084a5f8eee0e143bf838707120b642ca862904b2006c14a49f9881e00fc11986758fe6211c1da42d9870a0e24151829719b10b5e10f9265070a0e1c1c4867504b609b41288253195a32c46658cc7009e006c2ca85970b9e0e84019829d193e184416b8cb5080210c445187a3109a20fc3ef88c50d5632fc65d42d78c220e8410f8385070e103c04e83b5107e1f4c3d082d905ae2c7a33ad26514be19d43dfd26519fd19d633a8cad198e27e43df8cb493f300cc2e88057081e0ed441f884910821e8c3de89f88f7f00cc2e880570746087c6788c9f0c222e6c45f87bf0bee1a743558cbb197e0ed441f88490f461ef46d0c3d50a0e01fa65fc387071210942148cbf186613246c5c51d014e126c201801d19d7165412c4b9b8066174402b88530f76211c1ea807f0a020eda103c0330fe6211c46290f50852103c10346758ba2015c0188b9b046110de0188cea840f174402b87eb0fe61fb43d187bb1176228c03f807d0bea081c06e8675086d34c601887eb046133c61c283891927189c058829c94bf0e141c48d791b26332c6e1803f192633c467588c50852103c6348da1014e297a675d26f1091324e2e880570546410c5cdc7eb0fe61fb43d187bb13f322ec1ea807f0a0e17da4a5c5d1074627e2115cccd045616ac2e285cb0b920e241c3858b04a6096403083850b1a006c2c7801d05de013c008894b077d27e63d187d3114618543088431080236724a5c38507120a7412d9265129630b46148c11184a2fdc5fe8c030c220e8c2e886fd04321a9490585f6929749944fc877b03ee13e424f838507120a7412d877f0ee2362c4a5869317361bf468e4c71a38a17d25cdccc31b8236f46758d2d00620a8c35290430fe61fc43dd88b100fe1b3428386351731252e24f8385070e2e6c4a58b45166213a46498cc31b5a34b401884cf192e05fc6384c9387460e141c4829d0ba217dc45c87a3114610c42008c931a62370c67882d50c221f4a649c5d10bee22f44589271197632d46638ca5099e131c2098c89192549c62e885f711821fd49334d8b9b1632c46938d9300621a944fdc6fd0d96270411849f98ef607dc27c89bb93f62edc4dd89f8977318541f9422b845627ec5dc49ff93fe2da65b48b32a4df1fd411850498a0a2dfa4fdc4e72092140c28389faa4db16542004b6986560cc45b4526b8022418286fc59705dd2ee6115877b199a49940fb84f913f2) (ReplayFast.packedGroup 6 0x20443f9884704360b541bb8c3719e22fcc42587f702521ddc0f88c41060609741bc82df0b0e161434e86ab0482315c003913f0a2a14b41fa840f0c6231921bcc2230252002c004812f0482315c2c185cf0ba60ebc358913f18c214542e183f50b52103c30e8c6486ef0d148868c510966128c62d8c570d620dce28e913e85ab00fc2df81ab24410ae601f87e48437127c26884d70772315c62d86ab025e1034170834517e5026e650862d0136127c67d803f0b7e0bf415c8c3f185e31140d5812504661fac3f987ef0fea20443ec88c302a606c410d8c5b05c213243558c56857333e424f8c9e853b1e5c2be42898b7a1a9485782df10221faa11dc20323e908e61dc88490fea08ca095c5bf007e08ca04dccf9194218b40958c49187e30bc01f85bf024a06ac11987eb0fe61fc43f787f510221f64423882d11860be417e823905c21a7404d8c650b8e18c436f8c5b0e5206c41bb409b90221fec5f3809b17e6103c25d83b88473049410d84bb02a5086e1a28bf3186e04941d0838707120e0c0d8836906c2316c11c8c650e962c9458782d5043508e6207860f0c81086e094821b070a0e2411d82390fa21e843068095053906ae14f82ad186e29ec632412b99420dcc67d409b905a0c9c092812906f20d1430881ab05c20b6c144828d0e5a1cac353830505760ae404d88ab194a078c0ff812a835704940948379068a1844144828d05c20dd41bb82db0c7a0aec15c809b0d4e1aa43ca81ab060a42d21b9cc9f097631d20c9c61b0c9d04ae1a2882d06e608243c58395107220c40f188a90256026c3868192994b0e141c1814b06de273a64fcc9b1506336264dc5bf007e0a7c9104c978b020eda642c7910729320621288cc966b10ec053851d07fd207e8b486cc8c5b18b465047b9966a0542316caff025218b42df85bd0b7231246b58d791aea0bcc17a8a5f1a6635346408cdd04ba00ec3dc829f103e1fcc3ec84a7214131ee011801501a131ae020808b185b006c0684c298082495a60ac0150046033a316c62d18ea305467d862d185212ec3dc8129007e097489190ae8f73047c3dc4c298d7e0c9c17f4c1599f618b460a46c18b821b0260acc751876305468e82f319e9305601f8aff185208cc60a8d0c98532a0c66c829f19f1305635184b1024e30463f587f30fe221c43ec88b10906054428386ca8ceb12c4351909a8c5b33ec1788129007e18b446d87f5215e097467a462d85e20bd43168d1d0e0233d2316caff05ea304401f81290cea09743164c119a3a12b4686467585e2305434e82d30cea1b2c1788aff05a619d42568d3c981b47cc1184c0b89760eda52fc3850712187452f4c03855e410a5fec07d225217d25f9cc3719e231425f5c5d10be92e6e83783f28deb430440f46759a960bd4690422b8cea42ba094cccd070e0e24115812920e209dc37a8cfb173600fc0198bf6973732842df83870712177c12c804f20e2096c13b90af0fe61eec9298bfe96432c841988b608df3167414e42d78df21bd416b8cfa8f73049c5cd42d7870e0e2483882770bbe096400e804f04b649943dc85bf007e2fac5f98c85215e1fcc3dd818305ad2fae01f85bf215e1fcc3ec87bb097606040a88125024e2e6c03f8c0297370e141c38aff05de1acc6da4b1f81ee033a3dcc387071241c413b825b24ca32c45fb8c6b006605f416b87b90fae2c7c25d8150963f04940938ca515fe32ea559d0ef076d1be637c8cfa93f3186c457c5c10d16192a37cc387071241c412d82750df222ba4a5c033129522be4578ca092970edc877807c915f16ec3dfc03f0c591be635f84ad05f62bfc68646f5870e0e24838827519e91b0634586008cab1ef403f461386620cdc55943eb8b2a193a16cc385070e0e2414b925f0529087e3dd82d6825308ac094821f0b6616c4656421f9ae216fc661412982523452103c5950c8d04a6666822b19420864103821f0f7e0e8401f82d9215e1fac3f987ed0f4620443dd884711760fac47284c5095a252c4fc911d0bea1bd437c86c10fa6195409480571b4104a61938ccd24ca0de45f58a7b190a338417886131a4e3544457834510420b8416e8129061927e693285d119fd252e35f9265129617446c08aff05f5252e35f8d4322390fae1038ca1007e0b6485787ed11760e1c1c48b1f07d6018412c858b0b2a17d4339864a87d7499460886fd07d50b6601f83a104320e141c3838904b609b41288253132a0b6458f801b0b2a300c14e86a517fa252c3f587a30fa618545cd494b870a0e2414e8bfd1116302a3dfc22b19f511f617f8c1505f5087e666822b1942081c1c38389043e127c23e803f076e21243fa90af04b609b412989950b16165461686db0c9d11f61158ccd1af2171c36d847d04b609b44ca8c0c88fb3334932822b1ac2174423e87ed117617d4339864c88fb0e1c1c490af00623034327806119d5087e666822b1942081c23e821f11821fd4857822d007e29ec66e829f1a9911f61c3838304b609ac13689950682301a10fcccd0456499410f8d610ba217d4666822b1942081c6bc85c70ce611f4369874b1a9a192c9328d61074608643bb838503e20e1c1c485950c36187412c8d650a5a3374027801d00c2027414f849b05de30341168d6b1a4600c43f5812f0f4111f62e386df0b3a191a10fcccd045632841039265007e)) (q (ReplayFast.packedGroup 6 0x441d3860d0b2a016c05c800d0016049c6ec8de90b7a037c3f587f110961f4c45886cd0d961ca437e87011bda378c30382751bb617546f383e3086218cc1f98def08162e3c6f540df8b7a037a05cc94317ce016c351849f008a012c0158011017237646f482190b7a02640b687eb01bd05b62ca860d074e21c43e987a10906139c1e68b0e81bf42641198def054218746ee40b997ce250c24f80450056037c0b6823d0b7a1a9c05c87f5112e38f4150861d1c2d02e611e85bd008a037c0b6805b0b2a1834351849f018a00ac00883a710f6236c3e884830d96139c1f282a90ba20f341e480b9112e42bc150825b0c0e394430e8e1c817316543f580b90f422ddc04c86670892392c3608e48855300442ca84e707ca0114723861d1c360a8428388d6847b01142ca86a3005608f443d87db102a37f211ec49f008a00443f3848282db086410e8e070c3a37d206fc045005616d433a80df043237f206fc5b50c1a1a8c1d3816d01be1f4a0b6c02b0b6a19d402287eb1bfa04b6157889681bf00ac2da867500b61654351849f008a00441d388710906139c1f280df0f420f3471b40df813238e202dc045009600ac30d805b1bb2381c2da86751bf9016e06f82d30056012c022849f0c4e186c30686a3074e08642de805b0b12049c09687eb0fe22fd45f88def1bba1fec3e988b1055e23c446591170d9a1b2c32d870f0f0a1b8445688250699037e022804b0552016c09781271bc1016e24f85bd002200ac02286a30c36189c2c487f111621b2c3668785043218341d387eb0fa621c42ca8485090615bc273870d07ca1eb402d84e91c35016e3738219012e232c3d083810cb605b406f823d079a016c3b347ad9c3e391c04b83cd0f41162684c82330542387a154c0110056012c022849f0c4e186c2ca860d0d460e9c6ec8e071bea37e409385b50552087404b87ad05160adc3f3848310f621dc40b800f0b120b7c11e830104b237ca3f3c4e709d22fca3d6c5950c1a0e9c40087fd10f21eb43f3848309ce0f345f9c3e51bfd2f9e0228e32971f1a2c32385950d812d262ee83e28d4f0aac35347d582a6121443887d4961f0f946f349fb855608ca4a1c0c5077921b637e8510902b06b484547e58c3a193a396c61d0c951aa637685a88d4f06b484282328c83186c200463fa1321f943f587f110e222c45a445ef8532165412a45838c4e100a29cd1c5208512763fa9098818b0124022804b0056004c00885cb0b920eec2e2849d094e1a9c06284a51be103162c685ab0b16160c0628539094a3af4776826d055e100482184310fd61fcc3d1886d164a3b9c21d90ab1de915862b0819b0ad1159e2b08569033614ba29cceff1d763bac351826d018e100c20087eb0fe6145421887a310e21eec5928ee507ca10ec2738ef3090e03e4004807c818b03142528efe818f09b493340c5818a129475e40c5882e183c04c826d055e410c3f587f30fde212c3e088c30c660fd485380c5018e18fc32084310a2a14e407b81a90ce61ca423a85671ddd160e2528e5c893b00ac0098583093a17bc72b85ab0d523bfc75d826d0d4627ea354c58d0b561cb43548ebd1d6e250c75982d5102a3ad24a1c6a316f2105c75a8403080214542188b2510a221dc274847e8d531cb413682af20861fac3d186a91dea20547768401087610c45928ee68d531a8c13682af20861fc44588ff88c67026430786a88bdf37bc6ec8df11b8a1a8c84c87f1116223c46f2449d8b1a16ac2c5802b00260044093849d0d46250c2f78e071b8e18cc43888d3161d18ce24285150806205470045ef8d46049c1d38219171e37542f78483090a139c28a83e5080637346e785d10c1e145c2c48dd111621f5c366908b0e5242da2f7c21910f621dc43887f511a608c444b86cd0d9617bc3198588971f08645c7887b0fb61fd4845889701822de25c7cb8f0d46049c24184e707ca13a47234b8f8d4642643f888b12071250e2d58942964b174402b83d292871a8c4a188d92071250e09389428ceb19d40d688d90fb2422a587c6a32071250e3ec88f491570c3c12b47ff8fb623d224ec5ab00561ffc24e8dd6914717442fb449d824e39a4136849d215d1ffe3ff8f5115aa0aac80247ff80561ffc0938e0921321fcc3ec8153035a38fa3ffc1270b5600ac00987ff055e09b482187f30fb21eec0bf8b79010602f40a64815882e2de23ffc72d024e16345bc8f47082e3d04201840105aa14542188f3b09d2015c451926909011cb62118b788d53105c1f945838b1a162c01580130022160c77d8efd1d72396435190990fe222c44788ed88b07160c1f284e70ffe1aa4728872d205d1ffe7578dd30e5b05fc39646a9824e1ffc0bf8e530d5238123ffc1270e5a3d3c3f2d10721311cb609386a309061cae43d87db02a1160e2c18e9b1e72407480f8e45055e05fc46b46a98d46086415784831a52225a2c1c4e908f6250c5bc8b8f13d605fc7288e531c0a374c20b82af0b061fcc44b458389d213cc27a877903ea160c20089eb1dd205fc72446a7894e129477e458390f2214c218845107a20f3c20180090b0a145424343798db21d3a057c0af01620d6a1bbc6f120950b562c6858b08760f8c00d8400851b00ec1a28125051a1ffc3fd88150fd60b842c082328437008c06a41ab987e311417b81ab007e16fc11987eb0ff6) (ReplayFast.packedGroup 6 0x11544f450a18022006c10980d4a13711545aa508b846a09f2842c1271959416e56c8ad308aa2b42825c9b70a1e2b62824d19922e540e628789b88a9b1e14361854c829305240db5031867a4092577c55d232125b64b6896b08aa25ba570c66308e511665708aef08b22b92817c0bd144d2b8622e846315c140961719096a03f05dc192501d9bf2469a808c24504f9401602b8a0b186e01f27fcd1790c993fde10985789ea3157c3a84f47867a0bfa7a0c17109353cfe122833d04f91ede171912e86170b8c89781ed064905a60b4830a8f4b01f43db87a49e7715245e2483d8f2e433c41e4f3996c22d7428789da9e632b644db850f15b9237646e91ab243d062e19f8de680f3062c03c4eff807e0ee26f4c0571bd22faa77ec35103f515362a6873c8ceb00c433a4efb827e07ea2eac5d507ad3bd620788cc9de705dc1914eef8fea410a776c03f215d3bae00e808a9dd31b642e64ee5807e3b9270cc031007e38620b6c5d502d92be657c8afa9d5b4094756841120313b9e2388116911322244194ee59216358221cc18f0872487a0dcd09307e906de0db81d503710de63ba876d06f13b66537899f0a1e29ca75ec3e301de0b2275dce5100da19bc6904eb580020ed2759c9e716a60cdc5c14df18b1a162c87f8df09d3706748294df19be20462734c0a701a1399e022808a9cc73cd473384111e7d2ec65d886371769398631b8b6a9cbb18dc31c8b8497572eac31d8b809ca301b412a4e47a1de020a704c0691c112a8e31b8639154539164f98e3f9752143c5d14df981d637e240cc7910412206271ccd751fed38de33784709c3f084c238811a9c371a6c0fd4e1780224952581c9bf0a0626f257cc50f0a0e2be257dc9c31606141457d4e09862a095a703c44100da0f8a6e1c0131b85380602b894a9bff2b7419b8ac49033485c40c839093630cb44d84df9814a0b226f2cde51beb07d40894df181d219c26f4d12900f9379e10b839e9bcb16342c5877f1b7a044c2bc80e70ce137760198ddc9bc7018c5a44de195b62b7c31a8ad09bbb01f487788c49bb706641ac4dd981ce0b226ebca6914ea0d8c5334dd181ce3736109811a9b8f371c79884171cc1371e214840f1cc5371605280d09b87006c0454dbd83ca07bc0894db986b648d40d080d49b6b043402080d0955f084c0e44a7194e22a7c31d8aae9b63018c1f140df81be0ed26d0c0e71b3b084c08947238eea1c8a6c9c22523d906ae31681aa981b16c460646a7806e1a9a508c03b1421363e8088fe29b171e1c890499588be47c2477c79511dd208e1b3882291f3265447c4d858972352a11cc5bf0471300e01b8c029b0300ec85747e780721f9a6bcc5b122dd08fe1c2823e825b086409640c58ba6031240ac03510291f4601c87d09aeb143c924451b81c247420c8c1910a3535c6107919e9ac316fc6b04cf182e633c25f9c03117e535ae10191ba9acb08148dc48e58742239244bc219112d20f63cb883c933313444cc498d81d226322bac57520b5358601f83b49ab707940f781189aa3005c00c91489a9b01248bd47b989621ee26a5c5bb076d351e28e84029a87469c14a4d3d8de2486a699c5d90bb61e02696c55b1a590c2e372830a9a63029405090769a5b12242954d298046005408781c5019d14ae0cd852a9a4f01ac1f04d2383da079c0e54d218bc20f8a67fc06703f533c61258322944709bc5114c49842603940fd41ab835631224afc12904be2ffa2bcc57901d207ea48ac221075617a486e4913922624542d4495b92b614144af4bd98ada15c45ec4a07940e14045ec4ceb8c4e02c42ae840299c31a6413f866104b1337633385a8999b1dd483a48eb8f2e23aa665c6370f0e19f2359c6b30dbd08e601f8238998f029414d4cbf840646f2507c32d0656283a3dcc03b0f7132ee35282de93af13a44eb4cb580c2022a658c1c90ac932b601d9085215d329600083b6916f086444b90f1116d327e42987f298cb172c81a4c618082029485c4c5b89621b2a628c6fd0afe16146284c5780760542606c03f1819314601f916a988b16742c7864e9883029414c4c378f7a21520e9c05503a51b1637e86c4985f22e43d190c4982305840694b0f85562c3a43cc43310f1232e465884097e716cc8544bf18b66410a5f3c61d05352f8e0218273171f018404743a980960ea2587c5b3006e08ca46bc26b0461232e45d85f29157143c5f1487980b217541e947b98d461ee484547ab8f5621121f5c58b07d520062e490808ffb17248af47e788220ee23e8c42707711ee68b086cc8f5b03848e4414da20a05323b3c5130dcf21fc42046e18f2a195c106845f072a460441b467599ca020a32dc61b07f918fe03183e08b131c940d2835a879b0dbc1b489ce87931e2c38691ae874f46fc8eb434d844209f2154c06d228508fe3cc90b281bf48142fa40c58b621c0c13285f6801b00340228df680b716bc81c400d97ce250c02d80df001a16f4351849f005618fa006c02b00b62f9c2de8943093e037c10c86a3001a304444b400d8056016c5f385bd1286127c06f86a7001a1a8c0628045047e16f446c86cd0e52193c71e423f8d46127c3ec88790906422c0a880c1209108f63ec88790f7105b602c823e81bf01140258dde8173177c455405b809601140938dde801b2f9c3518943093e0314022804b0056)))) (q (q (q (ReplayFast.packedGroup 6 0x281c5ca4af38db64a0a530d03b174528be5248cbf168527366ff89b6831708241018992804f185c01386650316192c10980e7215219bc33287750eda164436c875108e2387c87f8085010e03240e39273005124fe3ca83948cdb16fc772418b8ef2009c332866f0cda062c7738db108e224fa4cbc45b16ed253e19683371399251e73d86ff1cfd062e0c58af3004d122e3ca867c8317009c332876d0316185c24580870c961994315825b0b92170406a8f3f1bf23ce4139838d250628bc24f8f9b1f1e3034788448b8c2e009c33291990916192a41bc94f0a1e251a245c66f0ef2170413f9205243d009e24583e9106e1a1433186610ef2265c6d88027127f464490f43e98eea1db47a840278eea122c30b88370cc6415c57786450d0a265c3308db1135e0214109877f0efa1db43bc868103da009c3a881cd14c21b4c17a815705ee24fc7a09069063e05e2013c8370d0a122c3ba86170cc6415c57780c90c8a265c08289af0426009c3a581c705fa0fa41128efb127e414a4cbc6850d061dfc3be876d237a46646248ce0891720dc34286630cc2265c6d8848b23221a02245c837132e021c2454a619f8a3ed47e7840d141b38e45bf448b8c8a035401286630cc236c4506848b176528363ba876d0032191406a802522921b4c3a880a30c2e198c82b85630a5e124c92b43e99eee3e9c7ea8f1b1f8a3ed4765829f098a0fa24cbc8370d061a1471f46818d022eca41bc837132e185c3ba876d0ef2192c2c786710db211048aa87510abe497a4cbc617106e192c10985990efe1dd43be876d0b2619c436c8df101d21d4406481bf038e046c0fd905302760bf20b2c13702c920de41b876d03163ce241bc6170c9617042e486d90eda062c31586530ef21c341c68791132e49dc13e91bb046a26cc418883721c222d45308a0d0cfa11845688b1117be2cfa530cb1715b2298415f4bdf850e0afa4cbc38d0f221c3412d8653064e0e5441b88b5132e283433e84612501265e3c88395106e22d44198805132e2f7c4f88ad916fe29241b580c10a1a0ad437e8c0d1f7938fe13f8283022e0cf491d91c493671e441ca9055066e26cc4c94a0d8a1e27ca4cbce3f14190e3638686530ef2265c1c64bdf8f2a19e25e0c8d12319298658b8287168528be19b832d1395283e8a6919f225d04560f381f50229265e41b88b5132e2e943cb8a0f131219f2507cf3b14c10e36386838d064e283c8dd9135178246345ef4a0f945e283c5e0836b0c26270a4cbc83911422e943cb920d0af90e361c683950f2a265a28dc51b138d4a0e71c8d7513e126ce1b5836113654a0628789e6932f29841b58b068e1b082c1048203132d1466386818f0a7e1462517ca2f0656266a5a8c6d322312cde9128564941f283c59b4a3596a20d8c1b78a3496a329941b08b50a4ff10447f749418ab2250293ec30f050549ee0b081d0a4f31b4c17e5277850609f403091c48287050c24d527592f225da2eac0590ba947d6020808aa2e71a0c8fa4ce599ca01fa6bace391aea14345c849418eea1db48b9448b8ef213cc540848a927f251c49f8940a14f1dd43bc90a693d327a44f8527385fa3bee3bf877d02763bea74dc1a11d3549c61908273064949a60bb8bb2a4cf143c4a25265844a04fc829526189ee2eca92fcf41176516661d58598a4af1dd4297852d249a12643a582fd24ab04e40b2524d8eea1db42ac86db0ea116661d68599249303a4225522380d24712910cb5f17520cdc4f9420b842208141058990a43f13e45d949ed93d627b427f89f4a43734f45d951218b8a4482905c5e107bd37d60f38df48ce3162c338520580da34828fec9f1066e2e92889d1fd17672ecc88951fd950249328ccc1e72331277e4ef81ff14792c562818b14a3eb170489046718b1a19c249fc455127d47ce207859f8b6e37722ccc5990b3d47163bf87750efa1db48e251f18c3e10028f6c0e908e1478605180a103f5033602480cca3af019c1f150b3814642ca8e8c6210531472605681faa38b44dc12c51bf83760352670c283067a33828dec1e523f946ee171912f03da0c828dcc61f20ad46be91d82589aeb35d45d2509b96ba426c5a940278cbe0a5c14c80ad004d46ae0118164a34f07bc1ae519183ce464286fc01b07c5122e24591489c6f188414b4af38cca38da175c2eb1bb524ae1118221044a488a334c77902ee19a41bb83ab2232088411283248cd319a43368779075e437c88c8221064924a649589290b512bb62f08e0695c7088413d43e995da2b8c1f48af29ea31b6c7a8519f83420a628ccc1f5023546460fa8118a303122c27b40278cbe1dd41ac835b044a0bac14c80272291024e0f680928b3f167c33851738da21d328b5c19905c60d628b0c221044a0c7a8a1c6211881448e3ba876d0e9d44862ec860097e700c48618bf2a22f185c3254cdd8cd63372883c2eb06b1006600c802701a92aee1958abaa20b2b744db850d15a943ce0cc912ea1e3011c0b250ef89ee13cc0ba83e295030ebc1d584f28c27184c54050df844a0ebc35e85a8a19f0cfc1cf50b9867e0e6285bc011003642ce0df80d4a157010404750a9844608846ec49ef81ea07ea28dc9e71326274428d89ee9e8313e47a084f2971b02a414c4867970a11545c6451b850e03048f041918322219c28d50a78a5e07b427d49e993ce) (ReplayFast.packedGroup 6 0x154c80cc88f10853a762068e9c845716fc01f822a9e9b16ec01e84c522d21b3a65fccbf1f5537fe21084271f6937ce6f98ed5097e3b126f9c4c309823ef265fcf1304c23d5a1bcc01902161dfc3be80270082023c86887750eda42dc3a84019804e1de400c83791e9a47ac6fa8df3197e19943308ebb2436278a6f9c37923d600641bc8f091e9a19943108dff0a620c9c3308027068237cc7b2cebb243537ce08b894d08a637ca7a6c687022d3c2634281169be73d346f94f078eea1db43bc874f1c6f3d941a049e38bc6094a4cdc9e313351e4e3c9913d0cf9268e5438a99066e268a245c48b127d2aa6171914c8a03140455443799e0e0de4013860914450de687e8f071e12009c3048e3706f237fc1938019129a406479684530a6240ee56288eb15b1406616386209ef72a1c4758a949e0f009c7838e379e120de400c80270c1238dc07b8f211c623f8c7b38fc308823b9a7b3c5b300ae41a27b2c2f30649267e534899f066e29ca7a6d0fd0e1a3cb682782a320a138de1bc8e079bca3f8a6f9d0fd1cfa3c847bd82a10e1918863ba876d0c4238dc81d8a0e9bcb38c41368f208e1b29a44758a6e86f30de40138f090e1a26cc6f98f6891331394941470d8ef200642f18e070e190de600c8379042637921bcd0fd06f23a2478480270ef23cb4185834086f32264784802713660de4796c0270ef2178c7048e07243d226678480270c563cb42298653113137966f291169e5b2a1c535836b143d265e245918c91a3265c5c0448b91a2122a5dcc09d17713ca68ad86409e13006408b439b842e0e6a709c5c9222d2a867098340951316ec7a749a5934a2a8419b8a889c1709a47054f05825646946b0416585fe059417d4ee985fe384e18782fc9c0300c403d90c1046537ee2de8fe69be73ba47008e051be609946fd4e019c0209ac12e8e129c03380471a4ee99dd209bc13182691e113c0e1318f009dd33ba478182671e513ba6136825f1ec93a2e2db85b11e99383e2d985b90b7e4062146c29f051938362f182549c0309847064dfd8ba609848e34df984be467a6eec6a50d992d467de84bd1d892d0602384cb24a925365a08e2f129a37da5a0cb4121f63c025a0c26d04be3d82511ce8b144638bc1358df695a73c5c7008f148437005410d494d84da098470543f38d461b321bcc3791c7637f41308e0e86f30de479682671e090de612f826d1ecd07f642b83f2803307f400c83790d0e466434041fd83fa49cc1bc494194ee2a1c5358a9514fe1c4c549437983fa00642ec802706f218123a6cfd305463dda2ccc1a5225d00660fe80190e9a1662494c4f317651d3633291430cc2197c012c6d90da600922ccc1fd2245006600c81fd22460de436984710cde199c3359143004b387c49440198e9a25342cc81fd004e0064109811b01ce450c0128e1f20b500663a6894d0b3246f40fe90fd003100967e98e2b1e363f441368f068033009400c877516a2450c70f835b15b62b445698e8908ae3e9a2ccd199237a07f43bf8579042619bc2cc8e11004a3ba466e8941250525363bf85e124ee084c4a6923b1a4125363bf85e124ee084c1d581fd004a37e23a6d19903fa1dd43b68779103646a43a684c724c107f60fe86830d0a19148408775237a1994916835b0c2e198c82b8661004e43f407b877f23a2084c93b9049129a3e9c7d28e251f423c4c7d5904b080a16c41368ddc929b253484d905b06be2d0459f84551685253678d8f77053e25328e8c6650cc61984012923b00323a2412a8d21240a3ebc7128f131f563d5c2d7904b04be41a20fec027136607f265fc32307d122665438a971132287a4d9c5d9218d146e136906883fb07f42388441004e43f428d46719ef23eac14f8f1e8a37486c1f4c32906820e367458f6883fb1dd43b692830db61d44298924d07d246f401390fd222e48ec2c5867103fa0e3469091d0871b0fa431580b50eea19bc916835b1e720e344d988390fc632fc28d8a2e8ce346648de877f023615e40738670a4ef46648de811b0af2475a5f9c4051e3125367158f1b1fa225348258bf2a4e7198c1d58d21003e495a933cb83066a2d4a902c6d92409495e3ba876d0e9e0de4902c6d3229129865308b7e95232a6454a850315213c1e5468a970c7229aa708c66721aa4922589cb4115a60a1c589494d9e0e3842487c94d24ce243a8e8c7750eda1b6c3a88779176643bc69e84cb06820bfa8ddc45517113da654c8a950a1e268a783cf6904ce09b47834f699e8a097c7b4519f80aa41a28aac2c723a1430e2dc90698062430c8574e47918a00cc723504b80ae01547ad503b85e61d3a479c2af11e5050e35e8142a07316e485750339e360abc73b4ff19df63d4633b8b8096a31dd43b6874f06f22d4270fce391c3d3cee78f8f7905463f8a77dc40908363eca013c0271dcb2bcc8914e89997e28dc5628365167138fe1f492829c7340cc7bd829f1e410a3604e828c8e1b37d490f420b8e1a082a70fcf6f1f5a0a8c7894df98eea1db43a783791bf1184e30989b49bff1dd43b687529bf31b4c66e4df196be2d4c670c46116b932fe65f836b06c22afa65fca2706be28c24d8c6131362270a606ce8908163fc24efd03915d1082e10589de96770d841b58ac0940f0d9459d4025802e009406a451ba096143c28d49ed850e1eb2455c9ed1156)) (q (ReplayFast.packedGroup 6 0xe842c787650ec607740ef830900fe096c12f88a7025618bc3e986a50f62003c04a87c90f8e1fe662c816918a51f266438c7d18f243ac63747c7838e46723e2c8490fea35721b9c6a505b909c62d582710066231495090f5253509c66158bf9007e43d20dac4b9108a224468d841b02a6344a07dc84511064a12044cd1f0112106c2c785ab0ae615c40da804f00c612e41d9883f108a1e8c425887111220f441f7929d02a6360c6be8d8702d203ea121c4cb227d06d6044841b0b5606d441f84b9076506d684e921d01f505a6265837281f703ec65141538ade15b494840fb8112106c877879b007e358442487f52176211444888b10fb61fdc03885ab0eca15bc0ee81d903c215b467780fb0f921f143e387f9103a43843f08d5d05824a6431b822b18ee13147a685530d9a06d42c286a502a6053c0b480090672090c13852999ac221243fa889718ed3576151812a99df04b463b4089a13a01c42d5876503b207843ae9299007e4a8494d90ef1ac21e6c41f884910961fd43d18d5d0b8236cc9518089193a225c33c88cf0f9a03ec1558d5e8113164c2c885730ade010c09c8029012a0fc46cf80a70162319c677822f04b60222951c5730ae2013c03183d11b21357694c8d61107e1e8c42487f500e215cc2b88d5d19324a8c027806307a23632951c0430112096c1154d5d8eca07640f0875d112e19e446787cd01f60aac6ae529b88324a6a950c4ad2545427625c909ca537107420292a0a13b03dc2d5909d083a106420d840525364a84951c3b722124a72950c58d253e17046318db71b36466c6d7529f9b76319c6cf919b1b654a762b785710d4611fa94dc03f2533345c2e08cc8a13b15cc2b6846b10860eca290c04121aa11140538521213a07ea94bcd2521d6333a94ac0a700514a4e8f0810b23e94a3e0528028919b15bc2b884ad0d464a3c46652918e5e154a947d10908fd4a362b8856d02fe129c289920b251721c443e528991062142943c0a1014e41d21f7c5730ade183c1f7528582fe144a437c07d0f7a21ba90cc5730ae24862940c8830a2549d61358d80a4e702641f85267893e0efa926c1af0aa9482e2b78571024e1202446c84b1119481609c8028a3a3015c1e850ef8ae615b46b0884308d51e6e2b9856d21dd0e663cd8398895312a411c519f8c1e0fd231ec7310b6a18f241ec2111079463693a897916fe11745bb45838162160a83fc46f01ce41fc8c3c06d230d40de81b8258a05f02fc81751878bd20f8a8c0c6ed09f1449e332907f224e0b2a8b4c5950b1a181a4eac5bd13a9386e70d907e8d731ae435a8780a2b703ac83b514d898e464a893c0eb053543be6b0884308d141465a485dd23ae01b483f504f8bbe095a421c86b1085402e35786ad0f013de613a914a9ecb0db482a4f4182b2057c8ab4f2d82ae05748ab4f078b8218020c3c75f0e6d04061068077030e0402779c21308de03a408c8ef308de03a44c6866320ea1e6434b869924ba177438c91971a5a4a0a779c46f1dcb03a46e64ebb839602d404d408389da01ac1f24081810600040404ea58b8a0f1248bc58b0b1e43bc7a0849b003a0f8a012c917004a09ac1328f009d4317943c04e379c6e182274cc2a9059e19bc905480f913a00a48ab8061059d202611082d08587196433e8809058519762b983810cba203c16140ff830e03fa745c03b215e052e841814a9ca31ac424a4e3784f6177c3004e138b2e18026c2c59723ad35466f98fb71fc2131476742078b16081a490c45f1241245e7cd89171e2121961f2806720e9188e31183fc90171dd43b4838f0d2507561af82870f2a19640ea82c103ae076c8c341d5901643844128831069e07548c6438f8bfa17fc86e41558f2a21941c7414f82aa00140a74c0b8b8216543014a1b86c6286a601c1af151706cc7614a7d943a2a2c1b48a7c968313149284b03974e2d741b78a4895f739ec1508f7895f300bc60547b98b7a1ee2389c2110e252bbe3428e12936716fc74549a5838e2d024adc6e9230125663cd90b882d30cc40b449198066361247cc5b918050bae38f82ea8efb1c6457745e38de23bca11ec5e91ca1009e093823c8033006477240259ec2097478f4019804a009c00c839b12321de43be85e306523bcc5d945e38652178c7b2477d8eea1df43b68f111f362ecc7b482611eaa23e42f18ebb1a7911062208d2092331a0c4d9491784c23d52340c42308123a12334cafb15f22c0a32fd1a52131188693389a486f31c043818fe4804b0de433486610cca197c31080250d011b4e00a801d011d1a063ba876d0e9e0de63348019004e199483491eb0ef219141bc86d31aa238dc893834086f319a434283792322198400c86631b621a02489c91312b62462489c913122e141c4ac49138a1e140c4894b518832101c7d949419d4a3bec74c46d9a09e3cb482882a11cf919a65a880191282009c87e86db11561b4c36c834102ee19a48348f0696a31dd43b689410e9d2cee5a884b909763b5230fc61f07f928a65638b3b14513a6674c840b083a402a74cce99080a3a8289eca97152a1184546401f802e007c0474e3f80c634824a0d0fd1c7e0064013913d0cde41a43bc89b306820c2c1059283249a250289ed1170032162c6d8802721f7486c1a050c18b82192a4a0c9411d1232fa85bc5c9135d41a60308e0ca097) (ReplayFast.packedGroup 6 0x346a361c00f0b8e172c3618d9f080a35da38bc779109e13dc22180948d87102420d8d668927165c2cd83d902290f6e25e8c9884e3127c2aa402b833e00a2007c5730ada2e1c413800f1a3e15b4229802b075e0f9c2448493128a2e4466e811509d60f642d483f920ea07e4074897d04e22e8c2328b7e84e315ac2b68717174e1b0c5d2411599ba112422783f903ea46042d4402b8ae215b40158b96812b07b40fa8ccd0a5d00ae4138453109e00ac3bc877508861dbc27b402b88a6213c1ec83ab104e003c2b6802b128a1c72015c82708a622040fa907507f605c442783db075602540078d1f114e36bc138929d10ee211408a80951a3e15b46b989450b760edc0158028914f114c427888109e215ac0fb8781104e07d483a83fb02e20f6c1ec83ab001e347c2b6888d005204543008799174a2e9c3618b9102c6138208ac56d16fe27c41de83c1210226bc6968115149225f405e8c3102fe2fba446c56d12892206229884f07b20eac413800f0ada13dc3b986e910d641d443fc3f9128a16a2435c1ef088a14ba427c4f509e607d43bc844e872346b41c848278ade15b45ce4821935e045a138c49f04e11fe60f7852e8fd326946cb47c9a14e112238ec71d0e4216a23d3c66320e912ae2de84ab0e660fca2ebc0e9089d155602583c488d316ec95043e78ae215b45cb430d802646aa184c5db0dd216a2138cdaf077a12b46b940959a3e025413886770ae615c42b685550612175c186841f0dfa12d423483e70a210c262b8856d1ada1bf425283090a21175e2aa800f1a3e175c25e84a522be32422ebcd1f0dfa025433b85af0a42220c43f88bd11aa17cc2c286ca861b36ac252830c8aab11ac04a86770c5e347c138841f084615546b38d6f189614748cd859d0486320c3e48cae8aab0254211841f001e155462e84c707791556007908084e316bc13840038ae615bc00143f1896a35ba0dac075035e21744488554812b347c2d7800f012a346c0da83f1078a48041d4802b008a30d46188bef04da1bf425e817f0f4e01fc0048a0887e30fc42eb46a98782137a2ebcd1f093e148444387f5001e42045f780c7186906d604a81b507e3003c4d741b5812a003c1e081b487cf21ac440430d8d5236aa184d28b253906d604a8d1b1a3e06d4186849f0612148424f887d110e21c43fa929d07ce131c0638cc087cf031c65e4309893e308429084c710fa0c2460e430d812a464c68d41b58a6210848c9809f09bd04c630d85a8813f15bc2b883f0812b347c2d78cfd036a33f404f8d1f18ce0254256929d10e621fc2eb40958b5e02540988d9e812b16bc18683e71b6616bc6dd929f0a3a16741218c9d007a0252354d29d10e621fc290409f9a3e003c04f841d0832101461e86a90b5e025401f8cb68d5316bc2b583ad0c36497482b864b0c9e1fa400b802b008e4a8404d86a90ff2466c68947f98ae215b46d58c910ab213145e747e9a2f6029c82b8ef301a1027e68f85af013d1f4e2b9856f013a18541fb46a98c96193c33187990e321e0437486a88f9316bc25e803b0a4221f4443887f0f461fd446a921924ea42bc6448d631a6a096c13092968f8f34941788d348f8b0fbc44681528f631fd4063462f8ae615b420483ef08d20e864348858801f003c2e285c908a61a5400783a10c5e19dc2b68ba28ec3018c047462f8b92346a2ebc521096a129425e8dbb0b2336cc4d28c9c8a4315c42b6886c88d715b45bf43f196f612245be43a1801e171468b4373a17a353a095d09307ed003e0078cfc8113327c90c400f9a3e003c044812a861b106404f430990e24a72138c41b013d077e20c8dba83bb15cc2b6841b0cee11a2095c5ab02561064660803f012b15c42b684b90dfa02541db4089801e347c2d58089036b107404f40898112003c68f85ab186a06d425692a1253a00ac019803d10e621dc426884524320ecc20285930b2216342b58be917f231b46598cb700c6071c0539057005204cc29041b59a3e003c0448c350b1a16ac65e919b196e04c6202809e8007213c3d1885b107e0fc400183b4825716ac04fc5710ada12e437e83b3012b1b9c2884089801e17b468f85cd0112025420285ab007e4a842c78d05013e3164623851d0486160c6188c39098a326a04fc5ab007e4a842c6919b1a1d0256877879b01ee19cc326809501a630f204ac56f0ada15745dd40898b5600fc950841d076a20fc424884b0fea2c3c03a8d050ade355c28e8b7c80eb15cc2b79272801f347c2c7858d0112345c2e08271107e21240da884b0fea003c6158bf908360fbc01f88cd182e307428e919b04862fbc0968bf4801f2104434883f109616342d585730ada00cc9508d1b08360fbc235846901f2003c61a8cbd233632da007c00f00ea08aa007c845110615c42b6800f098a08ac03b8512801f15c441f87a30ae60f4407b884b07de16ac01992a110921ef42c7800f012a0c2403f825b04be027c35287c50f921fe43e380a7014a339a04fc8270ae21e8c2b983d10fea42ec10c8811074216ac3b287630ec207740ef809f02560a8c317834f0fa60dcc2eb88210619027e2b887a30ae60f443fa884b07de16ac95083a1025608643b2876303ba077c0f082a30c5e027c3e987a102621fa2007c0f7001e025603b822a801f15c43d1857307a2086442583ef0b5600cc95087f50f7a))) (q (q (ReplayFast.packedGroup 6 0x3f147e7840d1f69404e25c84a5202529e625a84b3094240522b5c56b14f125d61028203040225d2956c22504461c941ae47d5835a1f52955ce751f6610a47e549638b82191a46ac96311a94aa64258bb8a54f1dd43a84bb59fbe2a247e3453d8ee61d420c7c18f0a7a0dac5da44558cb241ca0c8c45503214a9600c8e84a547198c34952a19eda3c441518f9ca53f3db478882a11cdd43b63bc84509dc31e748764edf9dee3b842539012979f195c5e7491189423b7a41bc83712214a6e35582e0a53311c423c929781d2114294ac5f120e544363ca867e9ddb09a43df423b817608ea0f9c1f30f01204e2df8eec85c304bc1a282e1102644323d5c7ab0765121e2b8856f090d4a4600c9188a51f16fc821528ba14a0eda0c8c53303214a062af927f8db61d5293ac31704ad49ce3b4839ca4a707b40f381cca40b198c224475781e61d5a8f8d04122c5478e0ca81570399398e81192149b8f371c7314d21a42a348416751ab8f02148c8d551d38e921d0c3c04b37966e15a28e4c5c721d5210e421846ca35b10ec32051ab8d72126a8b6c2e30649457e2378694a27f1e641f551198a96081488151078e7e191a71fc6631c7d185e30b86190f0127be8f089ee921716fc48550f58cca3f6a877c2c523c62f9a875d1190b52187483b4efd8c362d2c2e381310da2193a18cc3191df942f68f2821303f60464064905ca14f1cfc3a184e49ff71d143a484e49e6b185c30e91889dbb48548f88edc93bf277c5724edd8f5e0b2a707c6b1093526ce70789b31e6a16b4799490b807e242c1db4ed79ff63b5c25c8edc9ff712ec25e8ffaa13b48543d7509385320a543128358a0db107401c83b48757088c03183ab00824a3a817c51d09c13bce30e8ef2886f16ec21b501f85ca425a359c6b305f1100607480e308013fae2d885d301bd3f6e3cc86989e9b34c406a417b8ed61de434c412182f6048462b4027894e009a779cbe7052e02a416747bf8b7e1efa754cfd509723ed2742c0e7059d250e4a183be9d0703a4331846f20e9388e31c84610a921e4a705c61d198d35768b6814e91c7238c79082ab1cf93566535896900ee26da6abc6f1203d33be02a826324a533368178968986713246194c9f8876461a1ffc58322360ffa64dd28110a110fe055843f07fd31fe2cb858f0c0131be16a843b20c20044009926d07c51cae21d83e2890b1cac242421f843e1fca619c6b10a7f147424d448b8656122a21cc53f0871300e0e68b4d03911f4625f87d097d314744cc4bd98aee474a5eac6b705dd2f3e22f8996976b030411d434b831a0d2a5a5c4e51a8e13824fdc5bd13f52c3e13b9173059d2c1e10981cc8fab049c35385810fa9040e021920481fb03f40eb8102958312dc25a8ed4924303744904a89881e41b2540c71f220d2946060863b056928163ce8de693630a5405491c892c7097412f8e2291ab382c7aa48bd8c36100a0d5c1ab1865229e2d085930c9d22064408e831d0e1014742488191023fb42058fea9103107493f487f90fe2bac1b18ac090ff0db41af8b4a8d5f050c4cc82fa8c271abc309486b8b622a22427c4a309723aa2404c6390c762f523e4c8e9160e18ec5f246038b2a163430141878866061a324c5950c911e6e11188088e2f34f411e85e28dbb17147ed46d5a3ca0722361c43b1bc51abe1c589b08d5b082410689628ad7300c72b81b11ce113ee5288bb50a962eba0fec0a51b69061e20281fd1ac105563c58637030e0552249c12709621216351848488871e7434943afa2921a621d6c5dd07bd068e269918a8057068c01541df80824a52007c56d0ae6003c5c341dd9ab2353c2608c7e812b1c74098852c801f003c22980950b8e170c34a8095001e170c2e385cb104e15b45d181dd16fe1e6c38b83ac83bb077404ac0950ed60f9c5408453104e077c3b6856d09260ebc4a285a907f241d407486c2875f114c04a876b07ce2a04413849303be1db43b4800f0ada0ebc244887f02290ebe3cc86de83bf003c36a9282822b11244359074812b003c22983e7022a1ac435681df104e025427b41df801e045435883e70ad6114c3b78443109d0456007811503be15b41d6c6dd1721045622983e7104e0eb42b5856d128a04521d6c3af075a0eac3e4411599ba124c08a871d0b520fe483a81f909f61e02295c71d0b520fe429644478d5e1ac429541df83be28142234869834a1c941ac46919b6612bc6bb444783be2f62222c5dd232d077e41381df03f215ac0078447201615b4229844509f611241d689450d220452361cb7f12fa11945d144fb8ee613ac435444583f207d42b584530f0213ec1d583d9088a15b44a2871d0d862dfa27dc4fb0a461122223c1df03ea1de422384f88c5f170c36f41df83be209a098c3ad0b8e04c20efc00f0ad6114c0ef9075089e0eb41fc83d90d2218bc3b7d00b0d621ab40fb84f68d23003c2b684530b96171c2e186910e2e1dbc6b9867717451dbe00785cb0b8e1c5c20d846a8e2f35dc25184b31b6614746dd41df801e15b422986630e2e1dbc2e585c70b86077428e8ba316fe1e6c0ef8d768f37106c33b8d728edf003c22987170d621de454086670cd618be44685a883bb003c2e585c30d861dbc0ee8d671ae619dc31741dd83ba0fbc6cd8cb70cee1e6a0eec84b107e216443481dd1ac233123b7c00f0b8e) (ReplayFast.packedGroup 6 0x1de42f2839d07c533fe70986de845b16e411645778aee33fa2f0c5770bc142862bb92aea11b15dc87749ef8aee27ba30bc5770c2d41ee2bb91aaa0cf15dc8e943198aee0c6262ac57718a926c62bb89b097ab15dc5ea505f8aee4a4a70dc5771c3541762bb91e08d7315dc35c500b8aee402a81bc577206d31262bb8c489a6715dc699423f8aee08fa35bc5770d6d414e2bb9236929315dc4a441418aee050249dc57712752f0e2bb91ce954f15dc8684aa58aee2f0a4d5c577226d26a62bb908c934f15dc86447818aee41ea282c5770f0107ee2bb81fa8a03269c2808aa70a0a2a92280c50b0a01269e4d389a909fa26aa0c8ca8f151a29dc54a8a7f03222a4a437c43300ae21bc23650398aee33fc1f1501380822e3a595c06104ee465258acb2d046e2c5a281c503162a08dc595481f8d46207a7b3c031238d074e018825f03a53a6e3de8c4c8aef15dc5d94c37986e3a6a7a0c2af085219b2796c4d313593aee018805504be01fa05cc27501713a86011829a9d3713a486249d5806e27526eec5bd1bb939ae40985bf234a3bfa170c6ab05c1388e2dd91671dfd0b8614f82e0985b1b8c3c69294811b0104616808c9c2316742c7864a9637172432547b18f6223024c8c0111859263e58b854716350f362a388ea86c70f344c78363132136a682490a104a920f62a3883c940b0c9c50283289b4f09f4048481f8b7e00fc256881e9b4b16241774b05908a210445888bb1609368e3f590389b2b02ec9144d9388563eea6bfc4630a8e44ea6b4c48909e935760f881eb1d7533fe0358cfe891f1b4424784da921b02ec48646278162189c14c4d5583322c1a69dc0f1005134ae1b5913a91bb48ec08941518f1618ec1b688dc81271224912855901250006000800902a1342e01f82691a56204a674c04719bb028c8df4cb9840a388a647c4cb2261280635884cd225917ee0198a0b00ae21543d187bd117201fc2868a008bf317ec2bf85f8989b00bc62645e18bc23a8241bc83721d5315641b90bc983320dc8e44103906e040a04ac8370129077e41b81de8a5720dc295471d906e1c72184c837061100ae41b802a8dab20dc36a43af906e0eba407c837101d202e41b880a979f20dc7a049fb906e479a4cac83723c90e3e41b838e92bf20dc796495d906e468a4abc83724ad255641b8e9a92a720dc8f44951906e33720c4c8370311252641b90ca8e4720dc391493d906e364a49dc83723fd24e641b915c926f20dc8a44935906e419a47dc83711f5237e41b88de926720dc8724931906e4372497c83720b9194641b86508c3f20dc8294029906e00a22d4c8370b510ffe3d783ff0c3e456a496cd57068124ae3ba869883e707c40f94927896a404a491c65922191dbe2bb876e924300fc947491f92be328248dc03713f51f462dd87d090d716fc43549138f3a42fa356c2110d5924260078c8e920f003c6854905801e35a2481c00f183124060078da691ff003c6d248fd801e34ea44ec00f19d120660078cb88f9f003c62a479b801e36a23acc00f1b291d360078da28caf003c6bf4653906e0adc18291568b4b38442eb45a184da3d9a2bec32b103114d646a8f011e22098c6fb445d8e9a3c6a22dc4bb1ab90e76074907486ff39ac14f8e5e86bb119405f86390f9d0d560078d548693118c1a3d05f0af90d1612f8e24860b24b411082231bb20c12183c2250442355c2d285930b42166c4894305860a24b49568d7108ed0c164968307060a42a422d835508ba35c44844305860e24144968305044a088411190a9113a41ac16488fd0ca61db43ba890903de07a41ae90cf1202088c481821111fe0d7c7bb8f1b0546265a182c305120a24b41108223113a0b243b681e9068a0e7448f4345925a0c1449c889d0446088416481e924790c16183820f01ee15b449692ad0442088c1a3837f068a1e6c1a4889d05921de432980d912560c144974345868e08941118f89068a3dda1bfcd7112910d1e4968307068e08941108223113a41ac1648775234e24da1aad2ad0442088c8358954868f083c9568225068e44ec1a489330eb2254429b8535123643cc4ab434992422f3c215893c868f4ab41aa8933124e088c1a38995054e0ab4786434784460a941558f0c860f24b49568953120a248c6b8895d0cae15cc1128221044642a444e82c9120e116c3bc876d0eea03640f781e912560d744988935060a433c49d430586fe089411082230f2a08347c48f771ebe0d1c1a48305060e42d26b8c221044641aa482c92d0442088c835892d255a42a46b8890508b6242422e8954920b0884496822304b6005c4824d71925a42a412d82210446005c4ae845b120b45c406b445b925a4ab4482845b120d241649692ad08ce117c4a9479b9ae244ec22dc45b12090d5e2a5913a86ab0894111835506ae07bc3ba879a82030ccc08052ad81e619bc3cd4a1182fe2842939c46124e3152489d526586aa079493983568eb30694956473d906e03a41c381770de249c42bc92650146046239dc73d0eb21cea3adc2870cb21d6c33c52bb8b7e37e295cc5df04ee44e295bc35906aa4ad63128c40955b03a455652b3838e4ac6053919ca55f1a14346900a8bef174c2d982610bed40562df85b11e3d053601e814c9f8f2b04767496b88ce11844b5414d829a0eda5a8d01516a23f1c2028fb6a02b)) (q (ReplayFast.packedGroup 6 0xd4c0bc82fd021a13cc48b84cb260d02ce3b9929504e6043447186850d160424088846f23d6243c32289310e361c642f58ef30cb618fc91780b31d111ba68f5929504e6454c08688e3216e1a3434281090222141437492db258e4a0c9178e89030b0444086890f12a6061296dc505010a243c30e92cb236a193c0fd83590b8e456c27782f125911ba608688e3121e2ecc37686e8a52b0434471868d0d0a1a2c0848111010e0214487827d046a04a496d91851e6a0924122923d2642193c2c782ff05f64a543c0835317a94c8e7c68e6f05563c4294ac2ff252a0bea990c68d0d0a243c49c86b705f54b6e08688e30d1609f42379187216e1a34342808523d6486c96d531f8c86191449892a8a5b708d40948259234e162c2f383eb0e361c6495e91b50cb60e9c198929e91c7238c7898e71055e3eb26d0cda125b51c4e5be8b1116fe2d4c3898b3ea63b2d446fd531b96a22de20c3c09d0c2a061a989c79900321a621d7c7990c8a0eba590d31316412e2e84d89e9066e3acc5c58ba4a46333649188c3aa633439420e84051ce94c5e13c929f0bfa1b048868de324364c5684d89e926270cac19b8b30a62306246ce40b3810e02144a980b312654c3e596850f16614c3601e8eb0a60f0e9c6fdc9e716fe143c5c14b6982c24a0a4ffc259227e469a4eec321260e1dac3bc9058929f16e46fd433193fe0cc44a789dc86630cc45b452fb82164bea985c1810306377a984c5fd0d061a2c2e0890f0b52463430d9074a60f1bac190530583ea1a6c167530389d61412980d2f904f54bfe24684f4a1b334cc86c52fd954e42aa97dc1050f02187a97cc5df206d4bde30b864aa5eb310422e42c7858e09ea979c5dd23014bc618486f104b20a448c252ef8f32178428248a78192229c4fd4e9f880a3a7a976c0c913f54bae02080a703be19440a084f68e4f185c39352e98f321a4a973d05d01a917862f083e50dd31ba449c52e583d607e408952e3929a3da2970c76b243d24ae3b4892a834f4b7c82e81a6a5b30b640f492d8a5bf043c08381faa5bb0cf414152db85b236f46ce821325b32e342ca9036a5af16cc74552a98dd6141222dc0cb25510c1601e845a84af0adc18283890a0a0b3c37585e704ad37be15b8305071219943228def224d2d2e5a59282a25b26ac12b4def8a0a26ac37582568e3f186438f85a896672f6437685a89647060c0c08dee8ddf0504896433196660cc459146eb8dde1bac2d452d58536167417752d380924912165cef305954b4630e85a8a59f1a3c083810f0a0a0354379865120a543ae03590eaa59b07ac0fc811aa59707b44aa89b0a593138494152c7921e25541ad52c5806616c46f447158c9e1c542d4487f90fe2d4a961c11304263a224b2c0c1017e2592960c0bb146d4afe0ab8188a57b185c833864ea55f36f455752ad814a4adc14a52758bce49d218dc23502521adc18d86170b514aa612b8995125e07ea421c5b70836210c46251e783de07a40e6508da2b60bf274dce9b23ce28da74dc36d06d6293a66ec1c5037e07ea52cc90f01ce337441b4a3b94760db41b58a5899bb19948c291bd1786382a5b6c0d11e6a2c6a552c10f19b924f60738389019606648799053127a4344328915a94772db41b88a3a829b12ec0bf8af9029a21240048e9a901f0294552919c833b19946988041101e0e244878e0b211a0674497813b25720d643b48698a52b1e0449a5293a0164a3e35b82fca513010c17f5257823e32b266ec047215233748684aa5814a2a940e08069129148f62e391950c9d3b5e0238ed69bc3170430e868b04ee3784921829aa32b19143cc90a10e7e46522fcc9190dfa17e44204ed79dae1efa582c6fd09722c1448c47b18b661ec45f540d1809203428fbcb4923ee40e2391c90f0e4548de0248dc4a4532a9c04551ff84b240dc8fbc199247547a613f8a9ea3cf0dc45b140df8b62037a8b8c6832456187477980ad22e123062e985b30bea23043fa8812a3cb09fc8f0c3eb04b1474e12a85e7047e0faa8e7c21702313ff62d08ffca3930cf49314bfd80aa174c5fe51c78d0645c2585c04100c20bb662080a50b2a0bb414a486f880a21ba4e3cb0b138e0cdc58c51bf806601f43da8405255146de202822a8e471c8c1ad51ab8b82306e60d8600a34f26ac12c51a5a0ba03428d1c71b135624e28cac9ab0b5145c648785fd0b821a245e185a885db243c0148259033a0bb495b516f814a0a544878041010a255495b82e90051459e09b802892db1cbc39a8fae88b311644b65033a0663f4a8b2cf1b1cee0aac7d3515d83d607e408c515b827605e26c0c5bd1b012a7654e8f9ca2af194427a5149a512144289bc8830a2106e630781b8a21b39dc78d82a11eed17e645d85f8a1df43f48928e88a1d713c48fb50e7899a462a599c32b066e2cca624cc49247543967398fb508163eca410c8210d2a45dc5618116904320042e488209c9b393477dcefb1f9610147dd4bdf8cb22f7a3fcc58902851c861fc87210ff211420d0c28f034246dc83b50dd8b9220da77fc5bf1dfd4346034806503f5411e0f790e7208e199c22750cf84da1efa865c35103f543262df9164a17b13143df4e5d8b7645ba58ac389070e2c540944de18bbe4ae434487230b521bac2824bab9bc239745d550b59e463f967f2826d1c6542a608789489c27) (q (ReplayFast.packedGroup 6 0x1a063408c0c93d3045c8b488a693bb3e3478882ad1f390abe61d8d19055e32824e5d1871a7924f65d9921b230e355a384cb7f170a29142a583e996fe44ec5a9437f9c3e47ac1bf41879e263eac712826d030d0dfe49e8709118211bc01683e924d2486c83f918722da0dfa49ec8e3127a387a4d3c4ef09c124f60169169020e043c5418c41198e454c8a58aa50b860bfc17e83511c35245e553808e9183043447148a7a4860a6243fc46f20fe0dfa437c3631339219e05982ed06b120866dc80b28f63382c30e922d014a193c7a6893d22a51d4e126931e86ff0a5c14a859521bd02ce0598b6306ce2ce20bec7990e9d02ce1b6835f168d02be14f8e150b423dca016c75302fa0dfc057827f046a04a401691eb01ee19cc12d8801016646f48cc892b0f620d6c744859f042617a493b47b1925647ac4878e0b245a0d6487a82ec816700b40be837f10021d4c057827f01ee19cc12d846f230e02cc2cfc6710b3e0a7c3d840b3815e05f4016837f04fe1a3408781070d0a1d4c11a8129016647ac487861d1c1648b4552833d247a091c4108249121e4a3c49c4821814a08d4094890f1d36032c499908d20a51ec63388e191ee638542d98de88ea7096c057802d02fa09fc1bf8f130ce603dc0c3872380da08d4094890f1002461c7d0866308de3a0c55692871256186c10992ef0c9e03542e38ed686ff02bc13f802d121e03dc339825b0d2a457c70f8107021e461c05291550d26061c1bf90810092163406a8c41198e091c8299041027600a21bfc37f1e3e167e6fb8f17258a3c521bfc2ad1c623f8c3d88fc2830f3c4c7d58e251f4616cc0188de882fb02cc01680af23d603dc339825b0bfa09d48a9817d0d16200491691bd259a1c8c0c386e91d12084c55692770fbe0dfc7808df71e163c5c78c8f1500aa10cc8df437f853e3dd47b88f731c2a386443741879e263d5c71292bb1f4105f6059827522a600b405791eb121e096c70f91430c4e28b40be91bd23321a5c9568799030e0bb674d82e90426032c0c49052830f03dc7d38f571f5a38947d280550812167c8bb8fa082fb02cc13a91531c3e189c741802d188218942ce9143145a029454185fd015e03dc12d810f22ee1a3c8fb89a702fa061c3788bb2830f1a3c8f5890f0de64b3c0658e9b0ea61d3c17992b703da06942b184c909e905f67ab8fad1c4a3e847d2805523e502ce01680af23d6243c12d828304f617fc2fe8235025202cc34588010d121a0c52c91bd233248b4391817d030e0c6c98f89dd0c363a6c43f82f9038e2d420c3c1871d1105f634591990d1229643418801121e3e9c7898fa102fa0c6c4ee861b122d05f60c391ae816702bc14185ff04f600b48f5825b1c3e02948aa80b30d2e1e640be837f0496091417680cb1d350dfe0be8e1f014a455434b879923d63a6c0c3d1bd046a04a41098dd125f105f67d38f131f5a42047d0841b045502ce057827b08de461c90d80af005a0a0c8bb827b08de096c07b8e1f0f5e08d40948107154a02cc2fe85ff046a04a40838aa50d1e043c052915523d6243c17f82f9201616a431285050de605f44fd80cb003a4b3c177417da4764bc474440b39e263e347d68fa51c4a3e8476185b902fa103c723402d815e045c471868b05060cf405782a511c6045c345827f1b42096c33980f7015e045c471868b08de09fc8c3802d25ca1a346de91eb121e3a2474d8a81234500b67898e711f563e8c71285b3005a37a2057c087010a096c05980af06fe061c139869522a648b4338880123d619cc9898821161e1ba434a83eb10ce0414085898d1d06465c453917a90cf426c1b68867174d20867898f5711823e820c3c0af01660dfc34a8801125604140858087010a47ac487827d046a04a40ce92c7104231548bd8e83230e3a247d38f131f423dbc7d281871f4520868c2823502521a5449589fe833b06745854445964227d44e5832d13b50dfe0578105021602cc043808523d6243c12d85ff0bfa09e413b915306fe48b44008445070e3154184917b25ce07b43918b8b0dd2208489a89e9066e426a5c5cfa71e263e8448bd1b71f4911161bf80af04ee454c91682790bfe02cc042825b088a1ba44108917161f336414f8ca0922f47ac2ff8085121e0c2498a48219e220a7c7b646e99e360a7c7bb44459002243c7d38cf91e263d5c7d088130fd61e8c1848de30fbe3e8c43c8fa486130414085898d1d060c24975844486ff09dc8a980af22de387a057c0af067a02cc8b288e3054a0dfc05791eb264609f412286271d062e2a1bfc27722a645c2057c2a5016602bc13c82730dd10a96917837f05560a9478546e9a2a64c4c471861d0c4e2e3408c821323d6208474d8fa7263237ea057c0b322ba238c48780af0ed21dd430c892b20b217f42d4900b0d771aec17d40afa64602cc6ad88e3121e1ba407390ff161e084c48b8e83242202bc1ac82e90c3d245e8f59313262a1c9674d8fa68dd302cc47180850e4a1ba4059915d11c647ac48785ff13524c5c184c98d1d06111430d83088e4b02cc6ad88e3010a18748da91c70dd309f498991e0816704344719295030a0cf4059418594f648c2059d1eb252a09cc8a9810d08de1ba40598725250648bc0c28e9a8e4b043447186190c9e171c1f58db10ee642dc0848111010a243c9658627245646d40fd80230e4a) (ReplayFast.packedGroup 6 0x15046e7840f1ba9150621484111c9508de58c8237166111be2a084fb0a86151452a445b8a8e152452140af815e402474f44058c8a1e6449c893117b10fa64e585e28743044408481fa87271e6411a812904421d4a1c6cb330a090dfe7928f431e7a3c3494d8f2a86ef235478843459e260d147ab43398cca278a19acf031bed0cce06480cb00510bb60cd82ec861727142a389b88613055c0ae802885db07c40f981990e4d098e56f836f144d095e2e4864f20c21c6400988bc805b00b47984229825208a4131825d17ed08a60948c0704be329a0cec19d159a0ccc4e1419d866a0ce44da4187825226aa06fcd57047a0dda061c87913b60cd44fa40afa01e402474a402d86fe00b433980f7121e47ac06182290c86191406f8801030e02bc345859f229e48b42ef85dd06161ba2057c18701be0dfc11486450c861e6406191eb121e00b407b82ed08de1a1408781070fbe02bc8c28cc70f621c6c0088256815f1a1440086450f32243c9168671161e06744a6823d015e3c5478c83090bce26ac11f92bd0e321c4c2068f1c86131e6498f8252833b2a1c54a8a8d06be1e5c5498a7e830f030c1bf880101be08a43cc802d19f2061c345859f229e48b42ef85dd1a660e4c4c687190c45061e06f802d0ce603dc7d581870719037e1bf82290c8a190c06191eb121e00b433980f7021a037c8c28801033a2c3c37483a116560c24185c98d0fbe10145a98a8106be27ec59f86eb06150e86374880100821e6434c892b0cc641a471f8db90fbe3a24202877d0e25067606180df230a043402082290f3200b41f48699125641a40ce42eda62608a606191eb121e0dfc114868b08b646f48cc859f245a0e8405982ed256d167e34485c10d16454c2ef8a588743116c061837f10023e84114868b1f4e3c4c016867301ee46147b7859f131a3e8c3ef83a11f49167e71280f7047a4aec7ab4405880a0a7c78a8f171e32210c78044059ee210147ba445b805a47ac061822907d2037c587810b0f5a4bf21f4c0df230a2cac061837f15721a2c67c8309131a1f7c1c9430986fe1704061890f1bc6018c18443939ede3e847d38f571f46210c7d24229818647ac487837f005a08a41f48a7b245a02940739153030e0e4c08783eb1d361eb4868845a830f454c061837f0ce603dc7898e251f56061c136872287d3030c1bf8801045247ac016867301ee4614338838d072611bc08783eb0ce20e345878a9b0f5a094c81c894d0b3d0e4e061822923d6243c49591bd2332219a1c6cf131c4a061c2d98031047a099c7ab422981be08a4061810d125601048f588208453030c06f9185021a24ac020802d033a0184590419d9ede32fc53b82871b7229fa06fc0c3021a042c1bf922d033a454a061d1eb06fe19cc07b82a50186045c784868b0452061c06f8ef3209a4b0a06fc37f01be191406181170d160a9430e8f0923d6243c016823f0dd60e32114c0df06fe030c08b868d1e120614152890f20fe21fc915823f0e36006c2f040df818636f46fa91eb0be6030c08b837f054a1a2c237828523d600b433980f71e2638947d5818704da41fc1c940c386fe0a940c2890f005a037c114837f0c8a1e6406182a50c3a47ac01689e90d0a044408483e900c21ebc38d825723a51ebe3cc861d236a37bc3a182271d110fa6152837f005a454c48b4229818647ac01683e9022208a21f4c0c323d646446ad85f281870dfc1528185121e00b406180df8d161f0a061c37f018642dc7d087991e2639c401b82a50c3a06148f5890f0ce63eac4f4845308de1ebc7d28411114e3e8c2e880df07d232fc1358531096648f49918b790ea22f8c85348a786fe1874016907f114d27a61bf802d22ea245e921922a8f871a0c6f0915313d1030e7898e71006e0dfc152861d23d600b433980f70c9e0fac2e385c90b823ebc7d08fab0f86459423790a30f5e3e8c7d285d10822026406f870903521bf406147c39f5639c4789841d151a32fc135913926462f8c77445f3921e3a6c0598213155e414c0ae92be84531eb474d80b3155e0e140ae8916844f243c0e781d100862652061c2270452358442488410f8622ec06185f31d1928ce1af836b14652a6e3d680b305c64ada549d1df0b12287c0c78a928cbb2a6c1b68a86835706ac04d442181c219721d0c4050741101e210840708323a42590c37f005a38346d4913f0d31281680586de871b0d040168a05071927ee54689fb16211d8602287608bd71bb42f54b0b82e24bfa3d5c86b0f552ab673f8f2305423df2012c34100492a3e78d8f5f04ba3e52540cf5d1eb60e847a947259ce63c541508f7086ff0dfc392869480f300c403c49138f02050427047ad9d360664059446d925e0d021c9ca8f14ee2a1c54a83931535099e1338bfc8867162c2cb86de87271eb48718392874310cc23683a1177121e619c833316c1210e20286158c2a02742198b9b10f11c9670f802d22d2238c620872506fe42fc3cc8913005a238c8a990131ba23a6c7d64725805a238c8b48c4122a6452c2e2872506fe42fc3cc89132026374474d867301ee2a0455690510862210c7d04aad805a238c8b48c4122a60dfc80991bd23322a0c624921b209d2a0601688e322d231048a9901315011c961bf90bf0f32244c01688e322a6404c6e88724950337dc4ffce31055a38924fdc237164d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c4f28367139d1b4636886d70b51276617d8bed05fd21be2e2855490cb21941d6436386c621bc4f2836113b126d651a89b495cb1d2c3264acd882e3fba564d1411786169a560c5c917792ae62068fca953713bc3774a93838e034a191d18706452a1e875845092cf00b48c648d5805a11ca407cdf724a2389a012c0251e611eb678d8e2b04d23e5238bcd330b510f7e2e291468647178c1ef8d270bca0c8a168c66f05a114d6546896708c62a521bbc02d01a50b4607982d0866b25f405d8a48804b00943d642c5a616443a114c7bf1bed009611480250b86452a114c5351ed1009601283771ed20cd42ef914f11c500961bb88d5176600b47b48229066a177c38b8665004a0b1440782fe804b41dc88d81f500ca475c01243779ed20ddc4ee85c122950d7e1b6835f13b1235630487ac866b235419a4a85806601ea540ce6116cd29fe09d82ee94fb1b6c32646cf908a1bf489b46c98d9e1604364493f841224fa38bc71720e10556866883311660db40aa857b1b15295e0738b8c94832a8c53849b594822cf41b48b7492233bdc76f84b71221101e5c28b5306de29121d0d1590ea102be0578407136a0e82369c6390da528ee56488eb15e90bb617681c8945728ec57b8ac906de28aa520ca3514810b9e1739278936b109c74e46d381820aca00fc01f070e0e0c3698c8d003d1c4e4da8f9a803f1c4c00f90ab00be018c91d92e122c51c4e048801f2156042c553805f00c604140868041171e490c85980d520a6066c823901d1a861c4c4008a559c3e3cc2389cb5102df1c4c568413f870e05bc09dc13b027d294687e89fb805a19324d5c9ab0c9926d633b8f9c90ff00b4528864c8ec30e1c369c32919e917c65358add0be22b6a325c5c70c2e441a29fcd470b3a14fa31fc5d31eb515e62bc8e731b263eda2bcc579084a109c73e45799fbe10a473c454f94aa4aaa29cc5df1d09125e7c784bb1d81110681784e4884703a48e7440b8a3a125a1d0ce93082a401a1ccc5f70b6614e20cbc63f232e19ac1ce408f9f6a3c6c7ea8b411d95009690f921b0ed61dcc896401f8122023c3b0854f003e065c92189af0b1a017c8fd8025080635a45d940258212011423890ed10fd007e048808f008a1d84561801f0da62e3c90d8f6913f600921bcc39907420de473e43a18846102473a43999cee3f1420b8fd286f3102c7e543078a92293a0cec75f2361023e50d854f0c12023c0ce8453060e19341cc83a10c36192c2e3837901862e945b08f8f1cde109c47543a18186267a047c08f1435098e1318ac4811f153c048808f0c9a43f487d408f833a490c183808f14aa4aac0f9c43b24da36c2047c19d248646b4031808f008606742208091060e153c1d3864d21fa1d2c3a4874305fa0d041888313070e07cc1d0419d860e26d4048919122ba490c3ef87af0c82356c2bc82170a9e06724dac0912322457492183070fbe1ebc3208d5b0af2085c1a0921b012246448ae9243060e1f7c3d786411ab615e410b83410a9e018c0478043136917ce0f484508b330e1c954419d8b3217cc058819c8b3319343ef85f30c8222f42cc922b033b0a940ce459994ae4844171859894b33b7450e4a5594aa475473e4a55881e295252bce632465294600c9066936b193400c8387136a3a1452883a70e96295a528c64d070e186c313864b054a171c5288a5785fa0c4c8334a55882e39ca528cb3b09ca15ac0e88a2a936b19341c3927513691be61a886f905dd290e88d85a70ead268e01f89a28a8b18942a2829a860f0c1c512c8e315a11cd6575873511d5288e573896b15c928762c188691925286e4718f3082e313e42798171186527ee0c491ce93d3189c36c48d191a22dfa4e5cac11f8e12f47f0484398164302183c307012243f4421437986f23e6c37e8f9e9387254422749b99cf63c7c1558faa934700e472f40c38186268a1acc2e306b21dcc8b649b59dd226ae2e3874525ed210e2a7864c8c433e547c78f551f223db44218f92860f42dc18386211f1e3c449918f04860f0d04048854f13be26ac2a7864d00320e1c18389bb1a7a421c37880630ec2419c9219283020613924d5c5c70e5a0a92465c5b111960eda4cfcf931cde10447c7480f85b2203a4c6c90f21b9257608390a892af09b47b3490d86d624320a8c53b02a120de48788369273243c60c448b8412122a36ac90f0da902be22980ae84af186c12b48fb858a4b62247c559091d202e1b88a508e4335c44054667921e23ea0d0c6670e4103ae07581a0922f1474263858d0806008c2c7849a914f1914321890f0b51061e11a818690ff243c889448b8cb2122a0aac36d02a921e600d905e90cf00b4773423b86d608ea18cc38706311f5601d87d49043243c4ab454f805a0242237c46f0a9e295a3efd31921ca3f142088e7681eb03d40fd419d833a267a30acf171e323c0478d86151e151f0e2128fce8f632dac2a58a38880f02bc8108ea30822403a057c407015d1ebe3d78e7d22a239da3d7c7af1f6a10a47e947af884610747dd47ad94463da23a9cf2712163fb2393d16112b91c8e5d689f7066e2d8a09fc13f03f51bae68c8429187519c648781888c47152c5c245f39f2a17867c7841d1cdd167e2cf8a7d06de0d84542459f944a286c50e454f8a9e15445e943918f160e422a2c35305f9150e32884f68a83) (ReplayFast.packedGroup 6 0x1ad627585e50d6a1bca5f1d1bd183119c63388a3895ab00b407b8bab04c62b5479748f38b7223cc47c4b9396ae23ac5c845638ac61e7a2a0c54117d52ca64258099233d2b7e980828295af15ac5234ad59c7a3ff4801432d96ae2ca41968b94956708840368028952f172c2aa45638ac61d52546cb7915aa18e45c9435180ae342a056c0ad02760d4496a4a8581de2f8a525ca4b149211845224a778ee2480a1a2cf131f420d143df4a4197563eb2518ca4114d5077e0869197032e166c0ef4503950a00cc559436984fe48543248c4086cb0da41b28a4f06ce28c21b4c36915bd08de2818236943f2a3453b8a1f152e2a5456b8a6a9b9700b46e581168c971dcc3b4864a8d8b16bc362494f9c5e3f8c8618f1e8b5b253c79085ad1e3d063e5248b5d031e2e726e5d1ed022536a63268e110e5a36a256bc65919711be60fd813b0df114ee5688ad70a762b7a617c797031d0c967dd87bf1e4103d6487892f01ea0c925f9c4191f752fae7218e41082e372a45fce611f69214e80a8f150b663ee22fac853117e204c3f587ed0f4622ec2fa8fc1218a3d8245fcc2f1e3d214e7d88f59218a214c45f8beb1f712bee3df8bf28a872bec78f448d804612342a14c2f9e2e30bc7804e7d9e3e1efc7dc4e799f7a1efc7914c2f985e2faa31fca0f054917d62fa8beb0c7d071606981c523492c3e5878cf89c4f091490a4a758b620eca4dfd21120790c2e18589be87230db41c84a6f86da46c22fcc5f904510a367d0828d1ee1137626e82f709b508a61148e26907b29a453a883d14dd39d64a68ed89cc7171c50240f181e21142730c4bb1d952f362b685710ae62f32725cfd11e3609ac7ca4b4f830e0962219c433169e14ba07cc0f91f9d270e0bf8eba8d671acc17f40ab8156270a638c2310b6631c2723c4d30c6138b63dd800900fd37be1c38dee8f97190c3e54d3b9c2e34ea37cc0ad0df10abe3c58f64830b061415748fb83de23ea70dc33d003d08961129166954b088c96841a7821e069a16cc2d9154938661c291fe985b15c46164c55870e31526f7c799263d37a601693088f9708848ca431b844a0c6a04ac5c701290ebe1d7869481bb03743e547ab9bd23c5238fc71f24690aae3d58def055626e2165c2cf059607bc89742ab84da37241558e249c1b3c6c1158fb49bdf1eac1158de99f420aac73947ab9e263c547918f1d1e1e1ccc25f86a50f5528a64ca81ce82b3057c0ac8028903f207c78d4a07940e28a2507c61d141e46d26f0d159126937565f1886914852c0663d80d323be0bba511c71d0a0911962328a2292e3023c374c6e91f4d25be7918faf055639fa4b5d09d0c4d1196232896b08c625c2232c96f08ca2c026e7c2450bc51fe63b587f89b5344941774da185de03ac12c451f8996147a225d075089619ac1f247b98f723f324f1d0230eae278a18ac44d047a0c526cac0ed12a241d26c9cfd50e663f3a6c5cecb1faa38ac78d8f5f0b7a05fc0e940f99c5a03e473c4d85a30e11343d84d719f561bf47d74b53802a3baa435cb5310d63cdc2d78f329aaf00dc7774d4781da113a384c49f0e1100ae015852e851b3c547d98ec5051a3e1a69dc90f182a077a693c4b919f533361f09262979f09d48a343e1a2362f3a077ce9901de03cc1f04bcf979e461c2c58ebc997f13245a7481f9faa3ed440f8fcc994f4bcc7834c8d8e7e1d1486c4783820e1e0a624c55f2505306681b827e970b05640af8b2a92ff2e144bf846508c225f2606cbcf0479301e8c08bb28a3f1ae428f4bfd85e221a25fbce711f4210447d24beda42a3a1423a4be3a236160c3ab46c78dfa1b1a530cf151f7209b471340f181e20962468ca6111a211848dd470985fa1c241974bd3a39208f23d8c2a9210e498a22dc45b0f610c56225844901e2383207ad0d1062a03d25e7d11b230e199c6c282c897872f0c8bf8fce978737fc73984191ced2ef611a812897733c6c7e8826d1c552a6637e8a9893c708f412889e3175b01942284b9b870e185a076c0ed1a7527064e086c89717019422745eb92a217aa5c2d03f17012dd622780ed11792dae3b692a68a7b1dac29e4b479e52196a2f5c3d90bd529e63fc84f69473070c0de81fa9217176c833451f8486147c9818a7886ff2d1c1bf890b147124b6178892c96a721ac2de85b320352d1e79592511fe929e635c913089f729e427d4af18ed62bc2493c341210e22aa27dc927202e128c815446f88de13ea578c7730ef20e3251ccf811fd2401c94d900c8ff31dcc3bc877b07191c263fc8af0880f101c38449ef81a605740e091a4837f07140df89ee86cb0d941b88b46946728cc34a471d8c4a0d4c7508bd48a5f1c742974a33a54611ca503ca33140e28e255dc20f1b290cd655d913b06692cf67ce8f8f1e223d047374b338c761b32598cc411c3d2cae2bb81fb207203b401448218f32208434b496592ca445232ec65d14d5098e74d826292cb259466643ad875a0f9400d80f1117a41d255fc38f21612aee9608972956b271455d8ace86572b1c1958ab4956f26fc565832b156d0da65138369157d2c9e7d78fad0e5e3ea235dc6bb13b129667158f1b1fa2433c7da40b181622962570c69515c2110a590d1fd16b92bde4c0833712c12b9e4c98a490a1e293251ac1e9179e072a4f2d15b2195273e5d6850f174d1b5e13d802486bf)) (q (ReplayFast.packedGroup 6 0xe9c17984790f96167c4a6883c874f094423c90a10d1a171c179850108a60c9c1f5864f08e62a9483e861722360a94407894d1bae0e9a280c33b121e0fac23981310e1911061ec84f8859b421c5d94295852a38ba128c50104a20cf43c04251859a140423c84730d0a1a34400899105fa4a4c128827f0882187491680a5144617e45a587568bf31ad496444419322446c58091e084a34a4c17e844124ea288c1284441900248549168709088109464f1911b24ba094400e8da48bcf3e2c710826d1e1d11064a68e79153239f2166c4790d0a1a3428084410bf20cfc19d91cb03d20bf494985c920f2004497182cd154a179c51145f9888211e4342868d0a020bf42e485f906821e0677492e28bf3243c19e8f31054a187451187f91765110623c86730a0211048e6886a888311e428083270bf2114c2398781167614c481d8b931ef60a94220894d1dd2278a2fcc67304b63cc43d5896f13722cec2fc486b9caa2cec4b28e7f1cbe39ec73986fd18a2232a41ec2a514d5203e18b82528f0307442728d5115ad1c364f192e28a031c340238dc513de034c73481f508f21a148e6913302c207d4239845117a609fc4a6892d0a011c3638682f10f023cc2386c25b08f219cc92c870d1e611e064b789b90dfa496443587810f5625bc25c89a3076e427c42486a50fea3e14736891b1e1d1e066ac9111101d17c66ac85f11c5d1c363d5896f137212e42fc459f88e6190c3228685121e283c2cf921500da2454977459f88e6167c6ea8b8c8b3f11cc2a0c4511baa2872056ca810c7602b2089cdf50226039c4d843a7907a29b21b0c361255e243c1b0821302b6032c08380c90a8224bc96f9053132a013c12789b101ee3ba470f894d074e253a127c24f203915061b080c9020e032c487821302b600b41a0916300421da43b68541246a47c482982e90c4e19440bc87828a830d840ad83410042041c1098a2d05fa387c09d82ef0b2e094c73a43a7805a17c21b0c15b074e150419d859f1b7a1edc17e830f11c625345338a6914e628641b08d708b3f150419d815b0b3e0e9c3aa853108a60c9c17e82e3061e28b44a68e1f0e19167e2a083a700323ba47424541874e056c87e8340874f1504010833b02b6085c1d3825125c515060ad8341005a0bf477482e3129a167c7d68fab14e22a8c2f843a781ca23721b4c54104da371a14ac17f1da108a603e91291145056e0ad802d235622f20b1c299052a18946ed415b86d2243c3c0815b02ae0574988415b917a0da41788781005a3cc4326815b061a18fc00c8f35231236f4897829a82b700b445e8f310c9a0da417887810c7e056c48781630312127c016864d0e52307c708825b131a25bc4dc87ab160a08a2155c3a7055519c610981cf02ae057433848bd94361e060168781235622f2404c56315a11e063c08369121e269c1098808934f0da4023833d117a00b43268019005a307c13f8f4d235d22f61b48781121e011c404821301aa029452a4809808e466408d92bf25cd1e061b4802d0f0220248d5827e9013043c083833d005a33a416c864d183e4a4481b47818f0209d4404478186d2041c0878781067a243c023802d04fe33a416c92df21a200a40538471199a446c911845086d3008c01691ab06d2286a43fc0e9242a086a1b4c023005a19248608275101221fc1b488d11b1521fe016864921822952404c02d08e20da452a479f805a27cc23089f088df4ab40cc8a2c843702948fc4023867a0bf42378023005a084c62491e324261d5470882ee8047008c08b82fd00461e7c91d821b005a307c708833d04b603dc13f91bd1b4209646d48f3516da16ac59d8ad3230e2d2c226479f88de0bf419e8023043645643a7876b0032096c13f91990f3e2f4c90f479f805a3d348c4804916760c9452c8a8d1bf6110477d45cd96ba0dac52445a196ae0dac523456395b6118456c446f867e008c2378563042609fc19e8bd32332301c5f1456380460cfc237833f04fe2f4c2d0446f805a193413f8117237a37443cf82490ac617342b489cb08de28ac7d445cda30e466408b802d01ee01345d988d11ad216922d0c02d0c9a2b522b1c44d223619bc6a685cd159105e6035817881d720245d840ad8c722dca026cfd11e3638ac2d08fbe804703ac0168c1f1c2209fc2b1801905fa0cf4238802317a6096494b801b003a22f43138da4804703ac0168e1104fe2bb42b1801905fa0cf41239189015a01346f0802305d22f9a056c5630032462413f8247005a11c407480eb15da0bf419f833d08a60c9c0878e0b015a279496f8c9f0a6221fc4d38bea993f158c0758019231234c42a28aed178b1d447fd928295db0bf419e80eb005a172458d8619005a1cb460f8e1104fe3cd412c8011003a0bbc6d48db91b79158e4fd80ea8a5f1f245e48637178903ae19f827f1436041c087833d1c322f4c17e813b01d617340368221021e041c09d83330bd200b466680ef193e2bb405692df09da43ac29784e10ac6288a70cc25b01ee16b470e8a1b021e041c17e813b067a09fc075c049210208842c78e1905de091c07580289c3b2cec569ce7d04522b4c3df85a11f6138662c5858f1c320bba6f6ce1d1c0a39246f688b71ca538f68c086689a1700b4468496d8e6625b47f34c199fbe1cc47f044418882160a3d2c3a300ae1e925f5cb3b1725) (ReplayFast.packedGroup 6 0x96c27a8509221a3efc7ca8f1b1f6a38ac4f7930b06a1142656e8ad90c2614243a944f5a5721ba43098620873f170427a81ed03ce07d40ba883715be2b0c8fa86e90c81020e0fc802d121e17040c885fd046e26a4578861d0d121a0c24784eb0d16020c13d8ac31bc6018c83a81e9073e47d43ef8331253e2b42247c5c1032207e43418689121e17f430d85a90d72402c38a868b046e193c1c683ad091e22aa1d6c3ad16ea196a38ac61b078241848c9864f0026137c2ac840289d7243c34181910bfa37bc0fc868b0b8208dc32789a90c361bc4432921a87c32bc4279431b846e1d4432742378c321c520c8c68b0b8245a432781f9046e237c38d91270d063bcc016914f0bba1c6404883a124ba48148c680d7032108de34485c11a66181a0fcc1f9025207dc1c38389229e4bcc5488237162907e634581f703f229ec6848de9161e19a44ad910481070f8434486830b82177460687b10552333413a808309d60c6c1904073801201cc7454741898a397238bc273003d1be625b81b1029d09a62de803104d242ba13bc277003d185660892008a8314742c1430582fe0c1223ed083029d022e944808a88db448c97443538f6e0d0218bc7470e82402c38b42aba0320ee20e7c27d003d04ce09992de82cb00dc9258614826f07d45434023804621aa088c9d905f60ba41a9893481532a6c0fd40238b8202a43e5883d00461932084cacb16ca030451e40238152171c2e0802302b62ef413f40238152008c41e85c1021225349528a1e821343f400c83270152008c2e485c70b26162c22981090a7a0c5c93a880f0a62408c00d80e524764a444338541252e0bc477e8bea821308d4094858b1c12006405485c90b8e1704833921f21fa0d04774830f046a04a416a8bd300da4a444ae82ab1e6102a600f8085010e0424088810d004617242e385c10b1e162c0e7816504fa04dc17d847d1226368479f80a90741073e41e864d003e09cc70d80850212044408685c90b8e006495283a114f63bcc50786270e360bc44f286f90f564a5c27890671789008e011886b0b26228c01188cb10d6084c0e74023919622f4435883d0b8e17042c9864d021a032c06487cb004633a40ca87710eee1d420cac10d02b611b496f40238b8221ac08687cb119622f42e485c70b1e13946ae8023160e066c0ca849b124d232e41e8c490c9922f641e8ff8914736f44a9801e90d711e441ec02d0b8220f43e5886b008621fe00f8cb504f921ae2e382ff107b00b412847cb8506009218cc74b1cc502a68da80a906311eae46a8470857b08d415e423f87121e64282823f126209248934781811a1a4a3abc01f00491cae00f81168e4b007c08d432987060e1c194471f9816258a2a7cbc11245108e20e866c826f243c17f82fb026e187a0b6cac3005a192400f8277010a096c860854f08460adc90a80e71a4223447df8fd31e363d7c7da816d007e1fdc6d144238a9e00b432490c11586007c13b808504f23cc438f88d11c3e03a4313887f0896250454e84230bc60cc238fd2f52065153e016864921822b0c00f8277021a11c490a871f0a9e27a4798471f803e09dc016810d0c92430413c871f13be2a7419885e313751c7e00f827914a51c360168baa8e130cdc56746df8b8633fa32ec091004913062ee872a85df09e400f42ed8982109473542d7828230ca146c5fd0d16243c2e38aa50262197434485fd114e42e42e3890f0b52186434581310dbe2a94341871f02c20b5c146861703d6026c05a82ec85af17f445385c70dbe2a94487868b0d1204c4341802d05ae09ec5a982ef121e0a9437480411b2a4632177c5fd114e171c36f8161154a243c38f86890b521a0c01682f905ae09ec5a9870917360bba384cb530ef62f542f1866885af058417c8aa5121e1c7c2d482d70636185c3798bd5199a2c2a146c161121e16a4306825b067a09d417986f30cce34b40b78f31093e1ba457d828c8cbb00b406982a5005a034c320c7df15a1185601b90428beb00c4672445f81de1d5a026c251009a25fc147d1651e61013622f8251067e0cf412d8327121e09fc02686630d321e641f58c450bea446c908844d0c3a160c147813117fa2d2a2fad26317160962026d18d230e39dc706804d1bfe02fc81d445f8bea09cc6e1825112fe117c90a922b0bf34434798445f9b86096c12886410fbe117a2fac67304e6370c12d82510bf243d43cc922b0bea1a622fccdc304a2243c1f585f900c648749418dfb1dfa1f7a2fccc4507d609446e18b53121e17e433192051a8e186c0988043169517e66e1825b04a2463432087df1c19117e5bb8e0d12ee117c5c045f58cc638fc42985f50c821f7c5688b830c2a1c9427f87be84a30e9c046c2510bf2297c32e808d17fe2c3c6ac465d8bf226441288129046a47d413f45f984a2167e0c28f3084a309441d3c68b235509461288c6b074d1406152856b144d0e9e1288dc308e60244139921524560e861528f30868b0e8417e4251874e26440698251103611e434690a10d0a0d1423c868504a24284346833d04fe1f2c2804345a39a171c48783450e7e190c2cc8340868b171c32786170dbe49d424f894d0cba0d121d3c3a704a209fc2cf87cb08f1167e1d3825104fe0cf423c868d21421a14280c5c7121e0fac3278473154a04c430c911b199a2eb48d343a784a2))) (q (q (ReplayFast.packedGroup 6 0x19ae24187ff10f512c62da86a30962124c43d88710fea234c5998896834b131c8d440278fe222c43f9803b0d46009c0d24667812a4bea146c28d209119860198cee8cb702544f7448d802a123227dc76909f50ff60f383fc8c8302544ae462f812a21e2310c0951291186602291c0826f1de409b44418dda11022fccdc503cb00b40f24575876239322b3c21325d90b6608382d88acb243c51445438106329a29dc5af0d8d13ee3ba871c87fb07d454d43e9867a0fa21a9c69901061a5a147c7810d3102ae20180ab07f907961a985090c9a079400f827312d613ec9168019073a234414744fb803e09cc95241e58c9a0e6c1a98509044614ec27d81e503de2554392453ba16e05b430e82971c16169c5f392432022111429d44fb9c22307c326835302da13ec00f81cf010e02143db811104b10d4e28483528a7722046fd43538c3a43043268a7b09f646f408b81f90f9648b470590db06a51426011872c89f7171c39641918322210a27bc25b003d13d619f801e832717240c94467806200ec6f543dd93e2258423389f281f303e433584490bba17a413f83dc89df13bc3c7879116b913be5d2879716c10f7607c866b089217742f4894d0cd611241ec8a9081f319ac22483d907ba0e7422684ef23ea03e2278cda7050113be33585950c4e2e3483a443fa33614742ce843f093634a40a0426f84de1c0c0c1912a89c3010473443318d16210a183c3070aa2151c5244307860e2e9a078c3eb188a193c552861b199a446c07842078b8245cc300890b040d0c6e2e98c70811b13840168083011a127c18d804d00be0cc4069855b24ba11348c68a5880bf47d4614805d00be337218dc77106350cc62708083005a13bc0268331046a04a470b806500d23372277c08304fd13862e489af158245340168083011a09fc0bd8bb30b9213cc38a8d8486630cf404191e5030f061c32289af010600b41418251135e09fc141906100221e6434c90f50cc64714187893c830f00b404184e1030e1d2c2af855912b21e64321864509de094448787430d0a16644b28e6f1ce2251c30983310b9a29345cf8c2f16c113be01686990cc646344b28e76830f061c2708351810600b4026431b8efe1a620c3c08306361a140c3873f0e3609f41c986ba830f0c6c34286450c861e64041890f04fa08d40c38129114e1b4435c835086371914321879901061a64330831a89d7150c37e8aac89c300b4069855f1002138436d84e489c300b4608431b921e1b4418d44dd83a2289a26dd02505520c7a247c1bb008e070404a922888c72c9c4b68c1882e705cc18e439f884a2ae20fbc1c70ea9025604a8d1d03ee0e7c69341f79942025468e80b5073e18b46798463038e0e7c67d803f03ee1dec1d690950fe222c46ee8729166e2eca231c0b5073e18b467d8095075a328401f8d1d19e6344425f90950fe222c46ee873319f10eb612d801f123d0e7e02383bf03ee1dec267926087330bdc67a4095812a0bdc1c18760812b0e7c1cc890f03ee1dfc3b881f10ef622ac3b784f725e618bc4cc89a5012a29da1cfc1f70ef61344930439985ee422c094437fa3ea01840e74367805a284c4db42cba55e36f46fa8670851b039c392423f897612cc76740ef81de48ca0fcc15b0505070e53c81f7071900de01b8261073106fe3408ff3159a3a1a0dec823001e18dc3c6865906ce1c3c0de86f70eb506f6387878d124a231c47386790dfe1cda0d2c6a318b504561c486430c8a243c342823f15e203bc346911b242a2a1422f8a430492069456440af92f62de42318b90810702bc30e85c10c9e06442fe86830d1207e455286b7141e0644057861d0b82193c0fc85fd010609d43418689154a1adc16540af83220454400808304ea41ac05784eb0bfa07e434586890d061704016890f046e264406989a913fa1bcc35c86b720163114394857521e645e41d6816f240a25e440f4115815e03e61528668815f0644041827509d617f40fc868b0d121a0c2e0802d121e02bc07c86b90b522a94333861b0c2e1ad42779205022a46342fc4115932206fc06940f9815e1a0c016890f032217f40fc84050d16170407c85a9154a186c30c8115240a159c8c685f910022a4c14684e0822b243c2e081910bfa03e42d486190c3602bc34181f9080a1a2c0de8801078241840088b4920ea04540f781e9196106f634481f9005a243c2e081910bfa03e42d4861709e2186430d8083154a02bc34184050d160a342b3849f04b6243c27082f1152606f42b28115231a0a941bf41bd838606f45c240f98d06243c0c885fd03f2101462240af8d161a0c016890f032217f40fc8405010609e427586890b820e7c35c85a9154a186c30b86b509de48148c6848f015e1ba488240af891202bc400910d12d214ec07c40af89ca27bc057910d15a1123e34186890d72439c146439f8d0606442fe81f901061a242e0839f06a2402c26e8aa510020e821cfc68b0d06243c0c885fd03f2101434485c12326281427d864f0c364c6a1a8c6a909b5020e27581910bfa07e434586890d061704016890f091e08dc4d480830de6219435c86b7201631149028729231a207c2e083c105f1020e0fc802d121e17040c885fd046e26a424784eb0d161a243418af117b218740419205231a0e7c27784f506a220042fc44f5805a3b8406985f886a3) (ReplayFast.packedGroup 6 0x48e14692dd11f503167f182ad1f55026e12d85ef1299025e07b851a812b16e40e940378252328401b8261018a345201bc09b1a3a00dc650812302ca34542d9809518ea025c67a82f319e6049467c81ab0a1a32b435381b1030906ae67c809b1a3a00dc650809518ea025c67a82f319e600ec0b28d1504621fcc3ec85b3024a3a2c37c81ab030b34445a68c3a82cb026c68e809518ea00dc1c281eb03e20e0c67c8c0315862ffc0bf83630db6167c9008b4d14ed048e04a8c750136347401b838503d607c41c1812319f2300c4da86db13422ffc1c2838302fe266a091c09518ea328401d81291bfa345204dcca1012a31d42de809719ea0e1c1c1809b1a2a03146c087f3004e1f646868aff19e6049447a8bff04f20d02062c0371586247a04dcca1012a31d42de803b0252098411887f1004e22c46868c8915fe33ca04ac09b012a347204dc097073102566508095030a026c68a8c3b012e33d41788cf3006e1a9437e89d5096a4904688409ba4b600da04bc327012e34541948037025208d4561827a812f04a42f68327046a09f419440378252025c01b8cf504ca048c67d8039016a025c094803719ea0994650818517e21fb445d80c4806f33ec04b85b1025232840b2803f04c208c461d87f3108e10d4684803725ca0ed412886ea806f33ec04b8165187604a46508261007e08c43f98847086a342401b82511e82346201bc01f010e021404d8d1d02ca061461d8ca1012e04a437e8036813705940c28c3b03d60bdc36a8294812f025c04d8d1505620f1461d42b199f6104420e8d0313f2342204dc09b02cb02d41e2409b812e1bac67d4097812e33ec1c2838919f233646498d03236a2a0c14b8d19187618342db82b1070a0e0c1d68ca102ca23cc1b78abc812f025c14281eb03e2026c5878454812f0a1467d8383012a0eb45878ca11876248404b87f30f82470c0d4837488ab02d40e48295944e06ae14a8c74824704a42e98cfb0c5a06ac650809b007e08c404a87eb18d230fc3fb8303024510d62d8906c835706ac1e2c095013506ce1e28edb1cb606cc77c43ed9dc605fc72143d5907e1d021e9c02d0c120d821e2c3c5036206b475543c59d1e06bc80043a5824e12121bec1ad1ced0dd61c28a0719f10d96069835085ab098c9328364852b06b467c422980ae08a2144c58310d2169a12fc409153d09062338eb7005e380a0d2cccb0c6e1e1c88041238512002412041218dfa048c76284b91d620ae442088bb0bee3afc09090cf1bbd048e2e48ed30b963b54758825f02463b3c39789cb0dfa164c2c681a50856107c2098e571d963b2402491a9014e435482b82d509be12442188ec70052013c6bd88f684bf096c136801f1bbd06962e58ed50dfa2e0a091c5c91da63ac42c78123077e250c8d480151d9a395c48b849b11f23b2428a87eb082e2ca2091c5cb1daa172476985ed0dfa048c7658695028719dc5d441238b963b542638ecd0d461bf424f85ab0d963ac42e48ed318ea236c3fa88f91cae19e40638dde82433ac401f83b10d7e2cec15c88490fea235c38b8ec081bb245c26383c50026005429f405f8b7221ec43887f511a6097c11940018c56017c6c78fc9081e105c02f8e970d1219ac2dc84090c1e00049208e58800300040d18eae8003317c6318897097a009c3f587f31d4e212c3ec8885098e04848fd8dd302fe23d4000800b0246049474084990286139c28a83f70a26380410780dc80bf3f242078fb91f9210243448b4d00be40a433585b9235213542638ef1204e00ec01390bb1ffd01e601d8d81141238b43f9405f8d1219ac2dc805f169a49048d48ed5098e01e4816407b826643c203ccb4d00f2394c0bf84a7024e01e45048b4d1fc901e65a68dc10cf1017e344866b0d5201e48fd89af098e162c02f8483074a139c8cb405f821a36b402f40798d5212f4335803b0c561a249208079074a0fb444b87f30fe21f643dd88b1034a1b24380829501ee0dd40bf800100f50dd65a68c2506c238d20d2c73106ea06947274375897a225c3f987d902fe00043dd803b00f603dc25842959f92102433586890d5201e41f688970fde230c3f888b1097a16e49208049169a183c258873111e218f42c286a10d3e0a5444b87f1116212f436486fb0e0220b43f987bb0fb21fac3d1803b0002053c0d480cf014a0df41ba8c27184611546f6437d9b1a36247c190730cb222da1bac5f500f60f541e984350dc230b41be8374896312f444b87f30fb2034c0d48e3b07e705fc0a743ed8d5201e41d284bd0cd61a24920863905460ab41f692371efd0fb601682951fae131c50143a58cd6120c2748fc080f31aa425e866b0076012434485b904323f241d290812352162c263856905520f94027801b00ce01ac03c84b1024e009c1f687a9112e22c412fc63b07e501e66d68e4f1ed633740bf825f019e03dc03c45698d1246a426386a90cd6139c7eb8483897a16e409386a3004e120c44b88710c76234c2b446a98d1249047684671a3f6043433846899f92104c7ee466b9f92104c7a58fc9081e19ac7dc46838abe15740a146818352034a335cfc908123d147e484171cca19ac7028cc30cf3043402f466ba4823f2475c84171cca2d347a791a9098e3d243518127097a2ecc273866a8ad312941f941358e8e15a2099c13502663052338c1611851)) (q (ReplayFast.packedGroup 6 0xfcc3e98c39044618742e943f38ae615c442c884b109a20fc1d3cca507a10e263e7807512090d566b18075189d08be0068cfd0662008c14d8d1f01a2003400b803506aa12141c285e500ea3164427929d045e21d4394885b188a1f4c5528c3886ab320c03a8c3086631a343a4864c85371a1488b422f9a3e12e406886a3253a21dc438884511a624643628bef0ad6318a03ac5bb097217ba01ac5ab0eb2347c0688c53001a359c01a8d99007212e40da8d9b0d16081a01ac0390fa2109c25f883f0f4600d46be85690b4e305c6cd82ef0bd900d62fb8cb7097e1f4442487f50e5200e43ac8023036a366c34585dd0c0a1f7412d822f19cd005e00685ab01a2347c03a8c3d006a005c6b384c5036b15c42b68508802f347c06885ab001a30f403a85af002e33f203ac075053606d2150cc390e521f7214dc4bd05360e9c6cd429b853616ec2f7429b874e35ca03ac7cf0eb224142dd8017898a17ba006c5ab01a2347c2b785c9001a005c14d82a10eb201d447f914d23261d3424f88190faa0d52150cd1f01a200342d5801705420e9c66242a18542360412d83311a2d0a86150868b1a2d0a863f5884b0b922c6c39686491b361f4c676429b8f9e06d61d38c62802f005c92c8c30802f17242b9856f0782242464c8c8b18da1a2c4578331013216f4396860d04b631cc1fb82a11aae217a006d25918ee347c06885ab0c2e464c24f9079002e004c00885c9135e2bbc2b7856d001a0a6c1f98389196e06d466043f38ade15b460b8c21036b10540da4389893e031c3f987d9071236640d783f2871315bc3f587f11162212c2b9809907ee161c02d429b8ae6314c61a8bef018e1fac3d1884b164a1f4c6278c390c3a1cb414d864f0e360e22006cd1f01a2464c24f90790b9226bc2d7914d001a30d462c84c317dd003668f800d092618b62d78cbd04da05fc03c44938ade124c43d87db0fea20540638caa8c2f16bc2e487cf0eb242dc481807511fe1ff48a689090e9a2064261c027018d01d62b7856d082a01d442e88771122185c48484c32499185e2aa84cf093e4a743a645ab8b56241a2fbc56f0ada1f4421384bf209516ae30d88af1a3e345c37e85aa8beb15bc2b68afc801b003460e45ef882201d442b87e68bdb15c42b685bb00720ee441f88451096220c03a8d390e0214422e9c56f0ae215b45ce8b91172e1fe450b45ab8ada2e922d3cd4b0b3f429490c45098d9e352a0fec69d02d107e6449855683b31fd444a40d1920e03440fe90d303b215b408681f91802345c651826d152903464008cfd1a0a0764284810d1a3e03446008cdb0fa6212c41f89188aef15bc2b6877d17a114264008759120a347c28484bf095a131447f874d134a2422284c0d1113a1f4c42e889110ee217c3fa8d1f03fa1934394929d0e9a142447f89a506aa242401e888b103114262b7856d081a154a0ecc1fd0c9a034c0ec877d0aba200473484e121a6344c67e80471802345c6f990cf194507f6483802d1a3e1a2c68b856d04a233dc37f8ba481a3347c284890703ca029406881fd0d1617e467e8c011946345c0238c77098a433a284c509120d15ae0b6868b08f10d7690c906f0fa507663b2856f03b207843ae856d17762bf44c3835d17b915a62b9857123a1159e20783ee8a7f043427042a78d1e1a1c13290eb03ea1eac22885ff0d160a9c0f68ac914a9052e01d814b046503fe10680fe8a3f35d44f5451b8c6e0db44cb450d805a05b40ad86088a0b18dc3c942c781ce091419e8f3f1d0a0b240b682c689ff2d3c13f421f818e00c410f443f84fe2f4c1414037806e10fa27dc0370cf10f4e01b83d2826700dc09944e9806e29fa26ec0371fed07e601b81f8859700dc1654207806e081a054c0370151065601b8194862f00dc18b4319806e0c621f0c03707c1056e01b815a85af00dc16b4113806e044a1b0c03706c1135601b8ade838b00dc0e244b1806e398a07ac03701e9124601b8c8c890b00dc28f4483806e28e223ec03719b9119e01b8b2a88ab00dc27d43fd806e0ff209dc037027510d601b8566883b00dc3254405806e1bba1e2c03713550ed601b8404871b00dc1c643ad806e28120d3c037034d0e6601b92de871300dc9774387806e43421c2c03725790e0e01b861686eb00dc83d4363806e26c2194c03717a90bb601b905c856300dc35c42a7806e34ca14ac0370d6d050601b8140851b00dc49d4279806e2a9a133c0371265099601b850483f700dc0fd425f80862e3a11cc03703760c240e0857684533b0c7d48fa11e260bb47d641f18b1a170459888e283d7259c468407b806e01ea0e9c0230c9d06c68ba8083217d06ae3cc8a32830b238c2b584dc82cb109411c414584b6007c4a64137835a11f448d412182423b42094c1450a5a3942090c1211da9048e25187be818b00dc02081c509c204dc3d5409ba00a08a427f894a812f3e741538f6c80ab00b470f8a570c92387c52b859501ce189c0728105020e038c0f481ef0136015478d8f211e323c7c33b84092126025c146927d11f5025e082802d23d1015604b810500aa27fa04bc5b90b663f8a02ace1f14ae1654082810703d20314094809700aa048c7b14097812e0312094c105020e03dc0b281291bf23d7a0b2c03101ee19dc13380e301ce039404d8627005a04a413f825f1eb904a652b859503d2) (ReplayFast.packedGroup 6 0x30746d98daf1416360c637924123b2365c6d5849f02a5005e68f805f002e00d41f8407588260fba01ac035002f005c03a805f001a347c0a38033045e03ec0da81fd03b2367c20681a083b3011c73441b580be051c00b8033045e01d407d8047001a36ec05e8e691b31068668f85bb07722114448800d0ade15b40fe85530e66357a07dc05f028e005c0198d1f01f6003468f8c9503fa32720a3c09f1896347c0068d7700be35bc39780750ade15b40a386810aad051e68f800d1aee005c44a87f506e5005e03a805f013e003468f8017189635dc6b78c0f028e054c2708d6682a7104c3e24147802e017c15840179a3e12e40a38075121e017c00680171b7630840a98c95198200fc05e8d99014e4ac40dd81c102ae0a320a9c00d00be36ec4838d1f007a02f46cc80a703e6361c2d38db704ee334c1c487a307a9005e483800d1a3e054c6158cc9007e06d46df827705de005c66b8d491b2209743618e6b081a367a0a9cd1f0b7610940a98891108a0eca0a3cd1f00be027c62e84bf045e00fc61a407580be347c0a381a103b20aac25f807485570aac4834075813e003468f8c6717de10940b6807518c50766483809f18ba04346104147828e017c0ec8c83074e00346bb8d1f00be35bc39785b50776236c3fa800d1aee347c1b9c373195d0eee36686c90d4a1c043e343a780be0764158c3f11a3d07660ec82b083fb16ec0fe41d99a3e12e40198d1f123207640da8845030622440a98d410a1a36da0a9c42502a50aae0868c00845f347c2dd809f001a319c62e81fd884a0aac0a94147828e017c2b68d5109ca2e420d0c907013e312c0868c0e80bf017c67e40d197ea32746458569081e000a02fc0d100be347c0d081fd045e011c0e389a522f6305c6cb803308d108be0fe8d1f053608bc60b80fb19150a6e019803d17e908be0168d1f097215c42b681b508d2352c42288830a221c0414d80fb045e324463e919b02b6180a0d0c0d100be07f40d08c1725660a6e5fa8d1f097200f40da8c27120e15c42b6874108d220fc4228c1d0f46220c28e919b0a2243a42c687010876302460983891ef22fea0d0c9071a3e00cc48c80fb107e11a43d1856903420a6c6458b3519210a6e95987e883fb347c25c800d180200cc07d80bd08d216420ecc4b90ae215b43b38918834335f49598c86825b15cc2b8856d0a2621f444187a3108a0e9a068c90709f6017e04f800d1a3e319c625805f186200f426280bd18a603442a08c39186a0a8c5a040fb898a15c42b680fb1231034604f8d1f189630c401e846918b102f62b388571de9017e04f8c35013e00fc0068c671a3e017c5f7891910921fd485d8c4680bf027c68f803f097206d4631805f18b2003463385b505de310c38080bd107e211442588b10ace1b2c0fe8c52817b347c25c82b880bf00fc04f800d18ce347c256929d00be233204fc09f1a3e00343cd80bd11fe206425a80d0817b027c68f800d0f36206405e8905097200e42da84290cbe0ee205ec0bd0e9a03743ac83db103102f6252929d10f61fd484c8818813f347c158809f007210a44668d0f07e6027c68f82b10b6a10a42f780bd034204b464584cb16f1068601c85b508520ee44228891053621243fa9099198102f668f82b107e602f404f412d8ade15b40d040bd807216d421483b910921fd4096884511220a6c2b7856d017a33040d0c51d177502f601c85b508520ee442487f5025a17bc65b409f817a33f41fe83f30562347c0d08355013e31b464a80d18536127444a409f9a3e0ac41f983fd19fa02f40d0835503b211ec04f80d1025a1fac3d18c6f1b0e15cc2b883311b6e2b0c8e88c20813f0fcc158856d0856027a0ecccb71b32322c14d81d902590d5626791d8834311ec2b8856d0a62490406e84c701a2322c885812d1b361fcc442886c817b33f41fe83f30562347c05e8d97253a21ec43a87f5111e0a6c6cc9241191604b465b40bd99fa0ff41f982b11a3e15c42b68c6f090a209c1aa87ab07f606845db842b017a361c68f84df24b6122205ec5710ada156c2ac80bc83431eac0d08355121e0f841dd915686ab15c488591fb128636bc1aa8c1c89130cc46db448590aa21443fa887711224a7414d80d11b5604b49208c90817b2f6c52d8635017a2f5c0168984813f027c5d744178ae615b45e6848917950ff61f98d1f056233f42b9863310ba21dc94e885f0fea105c1fe9099197a131c5bc43fd882e15cc319885d1122054c66083db8ae60f6a1f9c49f25050f6e319849d10bd0e262b985710ba90d7620b84291acd0d565058d82866315c42b686fd22924862158c00d1a350a862678554802f003468f80171b7e12e42b8856d1a9620fc42287a3110615a42888c2b0e020bbc6a4429b8856054a117c5710ada32641ed928481a332dc66080dd197900d625c8d1e802f12e40da400d806a00340688d1f0712008c00b8cfd0b7612e42f78c5d081a01d4631868b045e3bfc61a422f8ade15b441f8845109622443e982a10aa501d62b8856d0dfa14443738a74802f347c068800d006a0e2401180170b560cc4117829b070a0d5403a8c4b19060fcc24f84a51ada0ac464783fd0dda150c5528d7306ba337a1f9c5730ae20fcc66f87d310b2213490c83cf1ae6173c36043f383ca18744b2864f0abe15da03ac3550712008c2dd80750972)))) (q (q (q (ReplayFast.packedGroup 6 0x2a60a0849b005a1de40548525025b4a5c2384101801a0bdc00187cb013f000c00280170ae615c4020809f020236bc4808c990272243c09683d1009e4244014412d8006005c080809f198a32640028daf01f61e8c41f82b9134a12cc6db410181f648643d188b90ba2027c002800d02a6324465e812d0201054e07d921910a2220c04f815302d231dc00b85710ada32a44d28703198212cc2884169801a0bdc636415389ee03ec90c803f03e504b6381826b2239027e07d8003097600bc66280fb097600bc00185bf057204b441f81810f4635141c4871719a9000e001807d810646aa001c0031a3500de25d805a800700dc0d0807d120a000c3ac801702da138203ec03702da370c6da8016806f0684002800d00fa00dc24f809f1ada303c268805b1905027e2db809f084a11aa04fc49f000a003404f829b076e20fc3d18569183a1324610409f801a135c2688daa80fb0684002800d120a1d3448185b700061ac42b487590f4620fc4628af9084a24240b488fe806f18ac002800d08d603ec20784250b6e00dc2b4807d10aa1e8c3de883f013e334457c86611922040617b8d3e813f001401b80330ad21e8c41f83b710aa1ef403e800d15f2034464a8cd305ee198404f4037802e30746108037182d01f600685c3006615a402b88550f7a040407b802d00fa096c8a341018ad21e8c41f8005002e04046cb8dab15f24acc64841018ad21e8c41f801715f203446cc81d91929034600b8037134a034207dc1a119f9000e2b985710b6e103c2b3800310960f4441f8eb4800b00140068171093e129c08080fb00be054a0b8c005002e05c4439884d071203ec0d089051906333c02d8c0f0082043465a41a1801a172c840801681f721cc4268005001a419490c80fb1ae505c600285730ade15c4905805f090211fc004858507ae21444418017001a15c42b6851102e206846418c7922ee326438181fc8343003426c82f51a4905c6006810102a70bd48328d248203005c0068c65190500162b9856f0ae2128c0a9848108fe001408041538ae615c44398877109a21141e783d10afe3292080c0090b024a2c1e84039897612cc64a40178ada2dfc61e8017018215b456c401782a600e40e8856f0ada2e7400680170342241c2ad8ae50e96171c34686630759005e2b688270ab62dfc01c8017076230f42b684110852367c64e851d0d222e4201cc171007211ac080800d187a005c20884291b3e1d2c2b088270e96171c4878432836b48741414171904e00e400685710ada135c26881010a4e14a43b981ed244a2eda080c017187a10442138d98813f12cc6a040398072040404f846a8203241c00685c70c360404268890f07ce0f8421d87aa82030034483861b02e2171c08086b122622664291890f071a24dc88b4101801a241c30d810102e3171c3a2868d0c8d0406483800d0072040421e83e70c36171c0b8873f121e0e320b8c907001a00e4080843d0c36171c323868d0961040630d85c7168e193a01cc5710ada2e5c48381a1087610f40068be909ae040400b8c3d02e21dac3b98319121e00e42148a0c8073241c21e8017001a15bc2b68db30072170c25181c307f22f420d0c7ab120d00e661e8017007236cc6978dbf00be128c884803482030bd4006409f802e30f421484271b750226031921c802f15c42b68b97002e027c0d08c83187a15b452481ad1a9d005e04f81a1190630f42b7856d002e2e745bf855b172200342538d6d0d6214741ae86311aed005e0d08017187a15cc2b68d6f01122e1c21d8d67082a2dfa044c1a11ac6027c6918c3d001a003c2b9856f03c21d742b68b9d170e2514223819b09ba072c4f8897d042a2d7408081b50b8e170c6bb8d73195e022447c41b5888214aa0d0c017013e00342b9856f0ae215b42e581b5034214c41178b9d170e2e5c4a28447033614ac4a881cb07b217ca117cc6f036a14c4691800d0b9615bc2b8856d077a2e746b48b968343027c00681a3192a00342e589af1842439c0d041b5836a30f20fec2f318f907e625b805a83e749bc42a41b5801a172c4d781a321ce054c0da8a8b192906d60d78c2103434a346d541538ada292200bc09f187a15b4482890902a6005c47f81af1491054e00681a303a1051e8328d6281f70e242b48ccf04ee303a04fccfd20ca003203ad2190ad2309a02fc6ab025e121a01ac5b1076d00be2cf8d78802f068c006c09f187a005c0249267002e01241df8017005e131c01a805f1a3e148444387f510fa212c00b8907001a031c07d8c6f196e332403a8cc081f7347c29088870fea031c1988cb280bf347c00b802f098e00d419886fd00be005c01784c7120e003468f8c6f01f6308460b8153185503ee00b8907021a186202fc907001a347c2b7856d1826361c6c8810d0e5e054c6be8d3b0d9206a40fc88d8806b00d4483801722ee003468f8dbf193236dc0a98d9b18de363402d853f184d016e2b8856d02fe326c2b4402f806a005c8bb8d1f0ade016c02f8c991b5e00bc0bf83a480bf00d468f852110fa21c494e862d1921016e01a84df120e016c27d8c1c80b7241c68f929d10e2234c27d8d1f0d4600d400b9177184e016c5fa403580be127c01a405fa352005a01ac05f002e347c290887d0f4621c494e803480bf005c8bb8d16806b0d5448380170ce245dc0068d1f0ae2) (ReplayFast.packedGroup 6 0xbe3ab802b005e071c02381f70c2a39a4128931c805f386c01582fd05ce3ba418882e3203a11f4516875504a200ac487802f01060eba017c97f10861ba42f8402b842600bc065803523c600dc583819b00560bfc36d8e0f2366244428f402b805e00ac086803d15e6056a01ec0350426478c01b8b0703363554017890f066600ac08391790682093c01e86db05e6383c06f88aa807b00b48bc8035006e1d545508c1f218e00e60a28f68806f00bc487802b0192032c8bc81bb006e0bdc0ca4037805e243c01581bb042600d48f18333070e043436b4035805600bc2af80c90196243c083847d0ca222aa017cc49005e41146ce402f8426007c0428226805700ac6ad8aaf042600ac08c80e301ce1cac08b80871ab609e48c8802f044a43cc01a855f06c644348824035842600ac8228118805700d407380cb121e06240158a2d05d243ca015c035019600bc015890f0312047c08280e501ce45e48ef803720c62d2401c877d005a03dc7bb8fbf1f6a38ac10e80331f8a05bc04e8e4d0f4a096c4214039805a19242004037806a0394015802d006e0f8c2f4858b0b2a307c0a280552102100401c8e4d14d900e6082827e806f00d4082802f006e206c8d488010abe1d5201bcfd11f7e3ed4715803704da3c6a01bc0330b62015c07b809a806b084c392811b010a0324065890f04ce254c3338b070abe22aa015c213005500be10980171a1600ae07487250236021407480c90196084c487866712a6099c583844b0aba43542d28595232d005e08c80e91a1500364ba83351a562d8c4b98d651576226c0ed918280170c1c5bf83070c460c1c5224005974e25f45248b5d15b21e2c48681db0475000e00b802f198a003400185dd0b8600bc005800501f612ec01e85710ada20645fc86c102fe181c015851304b6013c32a8886805f002c600800501f612ec0bf807a802f002c002801702fe300200bc00501f612ec01e85710ada1d9c01a400b920e005c001810d001500ae001800501f612ec01e88191992130405e8cb68007000c6804005802e0034002802b1036320a015c005002e00ac0e08039002e0704017800c8057001400b800d006e029c05180a50072071c015852920ca32bc66f8d4f053e17d201cc017014a029c023800d061a00e426c82f51ada359c66f8d25195e0b846a74037801a00dc017d065001a005c02380391ada0bd417b8d25005e34d201cc4d124a900be482802f002e011c09786ab00be21ec40b82df060604cc5598cce806f00bc00b890f047100be0018147001900ae00686b109a244c4001801705da13b40a34005800a31dc00b800d09a21ac4898800f005e00ac0f3865a805f005c006890f027226640238003014203b4014841700ce12cc4d28d868057005c00684d10d6244c400780470056028c0dd80ce8057005c00684d10d6244c4001856d03f605d427689a50c4232cc6c38ce30966354c14f8af4801f04e40239255121e06ec0e08333031205d40fd400b80c647d2002cc770006003435f87630eba15c42b6805b006e00140448183013e170c01782b9107e211442588711106144438288e1005622d40168039001603446c1400b8006003c3b285730ade1d742b8848108fe002c2c383f71a02341433f843b171100e601c800c80570224017800d000a060c01c890f001a027c2e180050112060c01b8017008e000c2b7856d057220fc42588710202360c2ee806b098200ac5ce41018006005c2b9856f0ae2120423f800b0b0e0fdc0808d371a72177403584c082030bdc006409f800a02240c1805b001a0bdc6a2408980b600dc080809f09460222080c101002e05b40868900820300b4001800d184e304c2e180d18bba180204fc03f0006005c04f8c271206304c2ee806b0982305c05e8c2b0153020c783406b803601aa04fc003243a018c04f865680d7243c8ce806b003a011c0dd81c108cd027e00b9091091e489a044c0031b0630746d7807582da0222002c037007e005c03a874d00f6127c259800480f715c42b68767057101d62b8856d094601d42894037903215c42b68cbd094601ec5fc803300ea144c0c1803680eb15bc2b8887d110621c44228c9708fd016e02d8075103201ee0018017021a0224659407580b6005c023807509ee048a03ac0031b061d34031908f002d016e006805b183a128c5fc82b9107e21c402f82f51809016e2d885710ada00cc01783b7108a220c2898183219e00de00682f7195100be00b849f094612cc3a680059b56071c03d40038ae2001400180fb013e01d43d1883f005e30746d788e50bf609b465e402f8006027c07d800d006e2404481802f0b6200cc137890900730bdc47e402f813e03ec00184bb00b600bc61340378202027c07d8003007216c464c8037184d00e608080a9007204b404f80fb0536000c03a87a3107e0edc25d8bf519320344137825118f900e604f80fb0536000c03a87a3107e043c2d88039076d043e04f8003021d02a6080812d111a02a2096c09f01f60a6c00180750f4620fc006849f09920edc2d8810f9932309c0fc8db6815300343588017020e043c20283c70342000c04f8075015213e40ba81ed0282126c01680fb02020a6c3d1883f086a0f140a9812d0ed204d429687cb13660bcc1db828903ba43bc16a412d828200b41ba812c82a700b400c8bab1a35)) (q (ReplayFast.packedGroup 6 0x48e42487f521763e9a08dc4cb023621bc7da411b82323f5478d84cb02720ec425c811b0aea1ebc205800f2565046e735825b003e1eb208ccf1b0232419408a8fb482331ac42658630822b2fa47e28fd30c1e15d44cc85151ac220fc42583f50132269473b405f80be2f0a089c62f0ccd04464ca8213155e032400e410f8bba02aa081c04d101a0b02080c9d722120ae207fc4f51c8a0c9c79c816d003e096c941849f1cfa1c5c08080ff03ca0c9431c86771182383207fc16d093e39f46ec80ff0db20c94086867708b90406941849f13e227d437e8e7902aa1b6c4fb40ff9c364c3c31580ff16322e944c4848a81ff05b424f8e7d0dfa29f473c40fb871a2eca07bc79f13cd007630f81050275005607b801d2572413c12d80151d82047c7888f9f0b7a0b145044015893e0054752849681eb03dc07a869b05fd03de2e185df015503d634d80f504be009207ac25b0d3607d40f385df01ea171405540f59e223e3c3df84b301ea08ac25c8f991f3e269416b899e81eb3c447cb81231f1d015602a8e7681e3007c71540ed8b2a1634055407d8a7202aa009c07d0b8a0f048bb80130346061203fc03b0dea01fa02cc059186e3132072c0290c99038e2e082828157181c02d860080d32b0c01240138b8a004c0418c1a802701a48bb85c5002619cc02d8ac32296238c6ac8e331c6237dc7128dc921321fbc461863d0c1e1844714896b1c29004e8bb85c52242182430080130bbe17740714013a2ee016c2e2860101ca418c471804b1e8e0bf400a80130bba31fc324890f05323694055837915a103962e2805b0c0217742ef8c7f0c92448403491771636496c830847517da0bf47a38013002a0a646d2840308a207d45c686d91c79038e16781f511c638f2034c5c5005a05b430486010bbe01a201ec18d007a20ac1a740df83de28d2022c04510fd0366516811281a319345204023804603c2062c59d03da07d432884e905260d6a05ec95f106d02861258172813f084c8ee890f066607440af8564813b016c34a409b8c6e29ba044cfbb15123eca03dc1e5231101e62d7826d00f101ae02d827e80d3056c13d4067847e12dc7624065805a0ce41a0879d051d016e02d8dfa80c3113c0fa84f880b7016c0418a1a80b74a0c0168c6b005a243c1bb89910bfe420479880831c3e02940ac8bb300b6494c0bb855b0b0639343d582a708aa018202dc02d121e0ddc4c885ff21023cc40418e1f014a05648e68f3918f62ecc02d80b50bfa256c2d491410c4a393477d868f0f560994378806106520a445a786d7064e0bcc272853108fa23ac06c897d09de03fa030c16305f209d490a405f891e30a202dc0830eda1a1c33186972372393202ac1af1d95013e487893680532bcc01440038006182a026c0030f6500f600181e2806f000c4564035800622a2017c02f261a3c52017c03f00763b12015c02b1fa62fcc7ef402b80563ed420f8fb68057106c3e14029989200bc17f875516d600d401e802f005200ac01b807d009e013400d81b4809f113c22481d920890136487827d0506498c154806d0206421a01bc02b006e11e201ec161006e0ea4015917908ee40f47ea8fcf1f6a12fc0178f9500520cb41f48bb2806f00d40178029121e1e6401b803d16d61e64349827d05060e4c03086bb169d00f60418abe806f1c6c3a84035805e00a401a8b6b0a7a4824015890f05fe0bec4af815702ba456416790770ea2092412381110f320c242c78dc3247d00d60158037006a00a201bc0370abe1574017802b0e52113401e903d009a448c17f86af0ffa207a026c037089a00ac014803d207a00bc487917905fe01340e38749241e45944ef8613037d013617f82fb12be05742418295059e41dc0348245022100f63cc81b0806f1574675911b07fd00d623c87ab022a1c840be402f806a00bc4718b6903a2157c882402f806a2da40e8855f005200ac017820723260132017c0830c8600d45b4802b04a200ba01acb69005200ac19e8037007a00d201bcb6905fa00a419e802b00aa01240278037250101566248b691131013e0248dc50b462c0201ec03d0052061c900802b1322020c32186450f322da4487855d0e8643540278353070a0e342cc80c508e6117c27f404f8cc61a143329143231a25c201ec7990052243c236838f0e9d00a63ab804f032200f4027802b04a20bc40b0802900b601543cc90f5051e18fc331905a80b745948824055807a013c015825100520bc48798465137e18fa027c03d0052238c0b09104807b0c9c014917903a20bf4298855f0d0600f402788e308da20848858453065e28ea027c03d005200ac1288643010600be3cc82fd03a21a0c015890f0e5206a434c83af21ea198c1758297005e0a9422c403d85fa00a40e8868300561ca40d4803d04a2210c017903d227a11940a282a5061e33ac4f1403d85fa00a40e8868300561ca40d488e308ca11e401740378bf2384458040358f3231ec1a2402f9e363b2c3dc8fd480531d5c0149179068100a6015890f005e07bc0f481f5006a00a401b81c5039900de05081c7061214f40328726805300d401780a103d207bc015890f0052071c0ab82f112be14f407680f4805300d401780a103d207bc48782fd05ce073418982e50aba157c014806724bd00d601781e903de45e402382fd039a0bfc341855f124d) (ReplayFast.packedGroup 6 0x414016825b00823f2c7ae8fb303ca193401f82c91eea035400c80a3063608ac1ce912508ae2c4a025c10d005a010c7f880268087007c021805301a600b4086804b08123d42029c0530c3242042c58db1100200b4086839d1f3a002400c826301a1014e614810d2492043400f8d0b0095010e02188011f950146031804118c202941d580cf1c261232021c041248a007c069802d021a3dd4151804b0cee2b6a01ec02d01c900ee2eb8d0a8073114c4bf9205231900c628789c4801f294c004cf31001200b419f800f0c120cec0108c410b2a094c01c400f80120794471400994a2387a003c03d00623f4401380091faa003c7658f1b0b66001c01d849f099a3f3409382f31c96282201ec04b001e3b2c0bf80f0807700247ea80270b960f0c0188fd11c56003c765817f17723c6c2d980091faa009c2e590351f4e459473b807f0cea06b403940079e36012c0188fd100123f5401385cb001e3b2c6838f89024a00ec7af822100ae01547158bb9008605fc06392d7094e087c3f587f31f9a3efc3fd88110f7640d435885e9047a408c62680811cee16a415b8301000e014c0288201017606b4306828b05b60b7c388803c80ab3e2402a80578096127c00f80439e3600c47e8800f1d9638ac5dc8a10807700c47e882610086003c76580311fa200ec13082310fe61eec02a89c31c55012e025825b00623f440048fd5004e172c0078ecb1e3600ec2d980571c5605fc7d382310fe61eec626808100e640d41be4057809601560048fd5135a009a025c04b0062003c7658e2b02fe00247ea8027099a3f34093849f04b63f445108f1a809700247ea90f9004d010e0188fd10b66003c76580091faa009c2668fcd09a63f3c24f85cb210a420402a4031804e00c45618e2a8063010c02d803100123f5401385cb00e238da021c03100d2009a018c02700123f540078ecb15863c6c7158241043205fc01886dd1f7e0e8c02b804307be0bcc0418f891fa604942dc812d0466052c70087eb0fe61e843ec80b718ae39dc25b8b4d1f9d010e0138ac31c5600247ea8031001e3b2c0bf8f1b1ebe02547e9808309221c7a018c00f1d96009c5618e2b02fe00247ea8f1b0b96096c13a805b1ebe3aec04a87b51fa61e8c869841d021e3efc862805909ce3f3435884cd1402391c24c8495033e04f40944027804e003c45f8fb51e3613dc3df4027801e3b2c715817f117e3ed40048fd51e3643247c482f31dda3e52004c00f1d961afc25e8f1b0b7a009c7da80310086012c7158a5901ae05fc182808f086e45140d48f89001202e4281801100362c7c8b2404b89ee010e0138fb5001e3b2c85e8f1a8063009c7da8f1b001e3b2c25e87bf001e3b2c7ca8f1b097a009c7da8eed09ee38aa013c0271c5600c47d340279e3616f40078ecb0086096c6c080271f9a1fc445884bd0d7e2b0c7e886fd0d923e9c3988d93229a3f4a021cfa701e200c60078ecb1e3612f40bf80311fa245dc09b8e76806305fc25e8078801f012c92c80431fa2017c7ea86fd1fa600c40078f1b1f4e47bc39889c10459017e832804b801e3ed478d80430f7e00c612d801f1771003e78d800f1f6a3aa425984a31f9e3f3408a800f1d523ed42518fcd0d6212cc7e7849f0c61003e24f804b001e3f3c25a91b31fa9003e02f8fcd008600c4725849f1e361ff406e82710b1e090c647851500ea071c00780d280eb3f147e98e7706f223e404c81b880bf12948328fd4806300c4715805f1f9a12842528fcf1e5a3f5202fc04b093e010c7e882f724aa3f5401486fd096a3e9c7e787fd1fa647bc555403180863f4478d805f1faa1bf425a8fcf0ffa3f4c4ab8fa70b0a00c4398853a80bf127c54b404382323f3402184a30942046c7da404382323f3478d805f1f2a010c7ea86a30b7a1c0409186cb1c562364561884705723ed2021cf1b00be3e5408c8fcd05ea3e240218fb502023efc77680751c55010e0218fcf09ae170c2aa411ba49e3f3a02fc0431f9e3c6c02f825b0f7e493c7da405f9f4e3c6c0218fcf05ee3f5408c8fcd0d460bbc715803111e206447e940319e3616f401888d911b6211c3fa891904663ed43fe91ee808704647e68f1b24b63ed4021805f057220fc43885c305e63e244eb810f1f7d017e78d925b1f6a3e5402f8eed1c55017e0b6925b1f6a04647e68f1b00be046c096d1ef1f4d046e04190d30235017e298805f0951046e04180430b86496c7da85311e362d4408d8e6a80873c6c92d8fb50a6204647e68fd50d4604b47ca87010246388c7158bc316a2010c0b68e68825b0bbc08c925b1faa3ed47e68f1b1c56246442288b109563e9a091c5bd0e02274c13441199e3604647e781231fa604b47ca812f1faa12d4380872f0d922364423813502663ed209ac03f190104be08c8fcf09a2170c09a84b3025d04d62e184d11e36048c7e981191f9e3e9c8f78165025f15547da412d8246046478d82f71faa04cc1778e2b00623f3c7e984b5025a3ed2091c1191f9e3c6c2e08083025e0bdc7ea84b505de0a845e781231f6904be0978133899e21ba097c1191f9e3ed425980830b823c6c3df811b84b6451c5474119899604647ea811b0ffa3aa40978f950e022e52097c0830ffa17047548fb51e360bbc5e7812381ae1efa08dc1191faa3c6c7e9811b249e3ed401f82ef1c56048c48c412d8572))) (q (q (ReplayFast.packedGroup 6 0x54005845300ae289c131803d06ae2b1202bc637007b00549238366802b00b408e400b805a002c0148367023a143c02b400b802a004400581a90026013c7908e311f762da42df814d1da5005600a80290016013c88f89fb007a01bc04f807500fe02241858fde8113005488f802913f600f404f807f009e002c03786130192032c01489fb009e24bc1cc8ce9164501fe0168adb00520d9c4ef88e90c6a1c2203ac0c90196041c0168adb0052071c23e8651125e2ad403a83670c6a0caa03acab7005227ec00581a9002601d44de8fbb1da613f403f4075809e2c8a037cae3123900f602782cb005200b401e8075223e00540278e310306004c7dd806f0446032406581070052002c10981a913ce0d7c17590530ca2025c76981c705b225ac044409780fe127c25784051fb101fe0a787d70fe2204c7904075802a38e4037cfad0052013c016811d06ce142c985816101d500f608e83670a1e14ba00ac01500de3e3401e809680df447c01e802d15b600a400984531f3a3e3c08e8f8d00de1cd4563406f8c6a10944758ace802b088c109804f002a03643138199059611bc1cc810701964ad48a18c4102760b8c062817900fd0056014807503ca002c027802d01ce36747ce8a31058e09ec0658223042603d416c8247002a01ba03ac04f05060794005802901323e72005c04f04b6009403a800b0a1901d6008804f005a00a403a409f8426013c6e54099805a28c202fc04f21fa017a009c0990022004c027809f01560d848ec84cf059902ae04c80111036068c8328184813f02640048011009e017c40d82f70346462c36d927b0e1a06cc5734099809e004c3e5400186d20004756407d809e00441e940759756381a038c04f004901be329899503f501ae8de90d709a9019e0168adb14c60dac5b9404f9e62043402782a480a3004436c404f83ca043450d403180622c22020ce1f0cd1002e48785c301da02ac2ed85dd0bb2002c0208075197e13cc4dd404180820bdc0278011019a182412d833f00a21b6c88280670b4208a2028c0cd0c120cfc12d804105ee013c00882630451010679885c3009e02ac2ec80ed0022238c70f8c4100fa0102005c5c3015617742ed800b21ce24a2005c2f30b8602ac2ec8f7901da0044066800b1c3e238c1448c4117da3932005c06b01da004400585c30156176c2ec85dd01da243c028406b819a0bcc2e180ab0bb217747bc801114aa02c494c844880a301d465f84f30cd1013e06680290dbe170c05585d90bba176c1778f7905ee00a4028804f24a6479c003806f013e11e2027ccbf125100fe107834680731e242a383488067026428c8517079100460278801007200a41f5803300e200b4008803f067a0d448fa825900d500fe038802d1322013a019c03300720044038805b005a09441a8892b16d2001c01f80c701e6446c226921101de187486a82eb1a5a24e407880ae807f01c40168251007d00ce0088071007200a406b802d04a2016c00385c9121e0fac62287e5017a26340f781e91002072c0d1905b0066443206bc5c90fca446a046c61d0c4e2e343d3404f802201c41a885c924d601c4008802d06a2399c03585c9067a00e4014890f07d631148c987e504b2013c04680df20ed034e3d5803e818f092490a4039802201c40168039030e464c1b2403980e200b41288071005a034c038801106a2004419e81930b9201c401690b70fca01ac6668039000d01c606380710085031e23c807180e22bcc32640718022056c85b80ff1e6101962cb824d00e1012e1c181d28023035c00880c6806713ac4c5401181ae25fc04180dd03d6035c4bf84530096039462283eb2506127c06b80910cc6243c0a2885314c20c54032803302620c0418783b7216a179c41f86a510220b7465d8343023e484411e82550022351a078cd510a820cba072c0d712fe07ac33184531fb5012e06b897f03d6198c229890f0b92012c3cc864301f6172411b825701f1012e06e81eb08a6064c02540d783ca00b406b83a081bb14d4016913c81af00f44218c1f247619340f280d72522095206bc1e51bb2051450f400d8b8a043a005c08920ae15e2002c2630016001481d800d11d628da068ce370505019e11f80671f6d02260448bb4810305b44bf8081000d02261cf8088819f080c29b829c813302646b540cd81063cc44718e1f01da31043329305198e0294016805b01a6196c8e68199068245ac1ac85450b863de2063c251000d02a62ed80a881772ea419b8b5e817319644cb40b7805a391202bc7c900ad026644490ac812b106c7f5403f83d6001a019c033007e37da047c46315d500ee229803a810305b423c401788a6005a038c59b00e101fe016878280f30b8c26d40758b860c5a039c06303bd01c62c585ea80d30b8c18e405f82b60d0202cc54b1489015e2978ae880ab06744cb405386e208142a586370a0a1d7c88c405188a607ac2eb897e80970c540a2404392fe001a020c0a50199009e020917b01a6009c020802d02da04340218197009620041df90811fa2164c0288f3b1011012e086801f02da009c12d8fb91fa246dc7e44043804e0434924816d005a23447e8402781a6010c0258053004e0434016801f04b601543268019073a234202ad1b71f75009e086802680a7043402180270096007c021805304e63e4a029c10d003e) (ReplayFast.packedGroup 6 0x85c00b401d803a085c0b68001000e007c6f3834d010a1db45d98d0b002e03a41ce84351a9900760b6800b005a000c0208801003e042c7ce8f9b1e22073c1a68677046a2b6c5d489f316be4a84156857d014a141c597801d212e2e62020c00302da002c01690b700821c4c56d4041800600fe94f81e51539008e01f802d0122096c02d837f008a008a01fc02d012200de02d802115c1008e01080391679004e01086948007004c22283270186271c4e6804b0cb200dc0018723005200fc020804d0046062c381854e809b276c51b81ff16720a1c0c6804d05a60d2c414880d057e08d42f18052809b0a1c84b80a116b205ac0268b55009e036c4b980010032175c15483e50bca0c7a027c381020501361c080e113da2034026403f80061c8c222832705c644bc0f6803f05f1000e0258013139a00dc4e38003088a0c9c0de804f13b62ce481280538a0e2d62027c04b0c6e004c01b89c7037a1114011833706da23bc4e8916b132500de4e3804b0cb22d844fa8023041200dc28d8722806f2d84011804b138e00a4526836b11de18e475940038026111419387730e0e1dd44e389cd006e4094171871b00f20c8418f872303ea08d4025863700062d844fa802304120db405c404b80724882001c7850c6e000c011836d0586075c05c40038cb20e045ac86e30842000c5aa8453089d00de4e38381139a1c1c01c8445064e012c020804f01760cdc32c878d16720a1c0de87230e322d6c1e58829104a203401b8bdf0dc608d42f18b58809f2d845d48b1903aa2d12025c9db13e607544e840419d1200a4059403f802600e419380c3139a00fc02089cd0186012c11181e50226238a025c16d01860c9c1a68113054901064e680c3088a0c9c020921d1b86092c678805d00d209f40548d431c3d01060098039139a030c193803f850607c4068401381860c9c22282450072004c79f8444807300e45d9403d80b63cfa01cceb30042030c59084ef088a0c9c6e789c7005a3ce457b80db041a008c0bb86f1007a00e401f92830a6214cc912927f174100f60168f3915ee02fc4e640239642030c229803d066e01040118982808300b4906403d81ee030c229802307b900ce2298023813a0086041802308a605ec01980210cc601845d9403383d6008a018cfa11ce2108c7894023804600b4008865d030e4a0a011c0110eae001c008868b005a13c400380310cc6008490d802280631eac0034021805a004432e801100620c8c33180330bc61bc401e8393004100ce1548032807b004401883230cc60d4c3cc808302f633c4713808d005a243c0329087212e1af401e85a90c361e9c0f781e9087e487404586b306fe07242648500807b0044041817b19e200b42e3803c806300b448780310bd201b4154918724c6333433180f30c3a0ed40e987a70c3a243c0088c450c9e04c401ec08b01c500ce00880830502018c1f283eb030e22aa018c011010609f2010c68d009500564e789f68027020413d400f800225046fd400b800e00060078af3002a00b43048021002a002c01880110026013c6fd80011ed1002e005800f004200443aa923b00be00cc4d28641210e0102019c01500fa0082018c02100220054005804f006245ec02383d2806300841938011001e1d54298800908a6238c81d402180e2005600a800b00420a147988f39016e2b9c1b5918f106620143698dfa8043008400a800f0016013c7988f3915ce4a0c1b586db02b63e32010c00f00622aa40104031802a002c74483270016004c010921b17664a0c191843b203e05dc90381a717ee37ea010c445002b2564007c02d001e00545d1400f802a002c0078b030416114c016811d00b22d7200ac021002a013c00480248043114c010800b006200cc029854b1a5600b45af4033946e114c1b68057227500860058021007a00cc037403d805a00f45b940338042002c2298b6304c601fa010c0310016293c010802d0066015450a4033804200cc2878b1d0cb232e45e44031806200540058a2708a63594452883b1ad6227c45a8067158e289c0168adb04c64222033c02d15b6013c2298217072e00444ef8ed90c6a379433d4015a472005202ac9c90cb232e44f34033805a2f942878a14802b096c005820b002a01545818067005a2b6c5f08a5d16de1eac1578839105e00cc419880510c61f8c229802d08622efc0608551101646c40b3842d085e204c385812a80cf002c02a8b03002a082c12d84530f5610c40338a3d15962dc40848b650f0e10e42a880750cfa069446788c90e161f8c43188051166059c0db842d056a1cec0958d8080eb1e1c3af86590e722c34476911b100e0a14159406788a601664cb875f16fe2b645d3830701350156005801500b2019c105845300aa01d40448aeb0a921e4c4758659156a0b1c558408988a60dac03fd273080d01d6229800b0416005402c806700aa01be4ce850f14c901560378a27148a0db42a3805480df152c1b7805480cf082c229845b0f261d7c5b182632205016600a825b005a2b6c0058453007a28fc5b989e106e235942a5889b16ce1f844028861018210bc40581490f7d00f6229802d15b600f41b6913b0a96015e2a38a44807b00b403340158016114c0168015007a2b6c02b805900cf298c0339271178d01660168adb08a618ec1b680592275015e01680ac807b)) (q (ReplayFast.packedGroup 5 0x41540608833100a1b4c142911b162e200c2c48b42800700345298002801b001c3ab8283003a1714000811710022b8c8cc800d137613e469e87730ef21fe403582131a9a4b4c314401d9f1e1d5c12d822b1e21005e0028e44802b001400a800b0676197200acf39002a2dfc0028015152a002c4be89f100ee1ab400b8327174a321441c87cd01fa02fc56c4017800a002c32e4015802a007401482110f2e005c1ca8839114223ac00a8bb325062b9c04980cf0a922df200ec01711d614c400a802123b5005e1c58038802b00541c5800501860f346fd400580663cc40118729003a0e2c01c802d0ce60db4002801712c2279c6bf89f08047016c010802d0356005200ecf39005a00da00bce4506da00b46fd8017130235fc5d24017802e143c59686e51bf60824157850f106622cc31d836d0a9a39141c5803902a2201441a881d10621e2c394837b005a034c4be8b91173a2cb428380bf242e2e5c15982351a5a0a1438382d1006a0e4415d898e802f0824157883121c20e2c722802d0072007419e803d0046005c31d897716221b5c06d82870579007600e863b167e2e0c283903116f50076722838b00720cf400bc0211f39003e23c8042800f0074008800f0056001c0c28f2d002d001e000801d000e342c00f8273242a03a410d801114a9005e0138001003a001c00f825b0012004400b826311c600c2015c01d05ee003a013caf3001f000400e8007003e09cc008802d001e342c404921513d20de46fd40178002001c1098016801f00b40b6801d00220004003800f23f600bc4d78593093e16b400f808504b60c9c08581050056048401381a924ae0cca017cf1f1e463c8437e8142805700040038011005a188470f8808801f000400e8007003e0214008800f005600bc0858105038e18848be8e1f1df62b42017c001002200ea015c16d003a004400f827304b60004003802f005602140438327121e0bf4088802700771ebc512402b9e3e3c047908f150cee0252007c01d00220004015800f0eaa387c047400f801e04140858001003a0044015801f010a088c31080a51aa2187c0a084e316f1003e000801d002200ac00f827315a201444b5800e803b007c12d804100760074000800700523e3c78880450bc200fc3364045804e3c42020c03b0736000a01dc01f0016010401d876d0002342c924801d02da021404380e908620d3487b80031f1e2ecc7c88f9b0b62139c2e883cf0f4620fc8368e6f086a45ea020c085010e002c68580e902da00041a6804518aa012c10b80410e7a0aa409f80728097000c1318f8c808b294c0058d0b00063cc40b681cf24c619bc03d89dc8083) (q (ReplayFast.packedGroup 3 0x1401240038042000a000c001001d000e3318442800302dc00581eb0002001c08b80e9000e00046e680030012002c0168df1001a2dfc05a8003064e002c003802d219a20e43f189e70af62914404836b036e05fc712400d816a000c0048011064e002c003802d08c21e7c670893f0f2a20e441987e3100a005c0068049008e032c2b18a4b0b9a063c31c86d3050a006420c83ec80331624517401781d2000c004800b000200b400d80a3014e032494385630896063c3ba80192341003606a8001000e3b92001c00b0002001c0f580e91b9a1d5c00b800314a6082c016800b1be220240f584610c721e542e68a49031e) (ReplayFast.packedGroup 0 0x4002801f000e033400980090006034a004c00708a6001400a8340800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30022 : (runProg 6 (evenMask 217) (s30022,get4 s30022 0) p30022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R Z7728 u94 94),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R (R Z5028 u76 76) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1920 u102 102),(R (R Z5975 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6756 u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R Z166 u36 36),Z3727,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1021 u88 88),(R Z5254 u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2105,Z6130,Z2105,Z2105⟩,⟨(R Z2885 u24 24),Z6968,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z4002,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1341,(R (R Z5412 u86 86) u112 112),Z1341,Z1341⟩,⟨(R u44 Z2246 44),(R (R Z6367 u24 24) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u44 Z3087 44),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),Z6578,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),Z7446,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,Z7799,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5069 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1939,Z6015,Z1939,Z1939⟩,⟨(R u113 Z2739 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1082,(R (R Z5283 u102 102) u124 124),Z1082,Z1082⟩,⟨(R u44 Z2137 44),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u49 Z2917 49),Z7014,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4237 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,(R (R Z5598 u36 36) u100 100),Z1390,Z1390⟩,⟨Z2330,Z6402,Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4925 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5782 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z6626,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R (R (R Z7512 u24 24) u88 88) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,(R Z5146 u124 124),Z941,Z941⟩,⟨Z2009,Z6054,Z2009,Z2009⟩,⟨Z2778,Z6840,Z2778,Z2778⟩⟩,⟨⟨Z267,Z3800,Z267,Z267⟩,⟨(R Z1153 u24 24),(R (R Z5354 u86 86) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,(R Z6219 u82 82),Z2154,Z2154⟩,⟨Z2968,(R (R Z7083 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4560 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z5664 u36 36) u100 100),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2359,Z6479,Z2359,Z2359⟩,⟨Z3209,(R Z7271 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z708,(R (R Z4949 u76 76) u86 86),Z708,Z708⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5812 u102 102) u112 112) u124 124),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2568 113),Z6706,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3378,(R (R Z7536 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z974,(R Z5190 u124 124),Z974,Z974⟩,⟨Z2044,Z6090,Z2044,Z2044⟩,⟨(R u127 Z2837 127),(R Z6907 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3862,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),(R (R Z5382 u86 86) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2186 u108 108),Z6314,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3023 63),Z7133,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z504 90),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1503,(R (R (R Z5715 u36 36) u100 100) u124 124),Z1503,Z1503⟩,⟨(R (R Z2395 u102 102) u112 112),Z6534,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3239 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z5009 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1813 u100 100),(R Z5870 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2632 113),Z6735,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,(R (R Z7563 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,Z7744,(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R Z5048 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1927,Z5983,Z1927,Z1927⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6763 u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R Z188 u76 76),Z3735,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1045,(R Z5259 u102 102),Z1045,Z1045⟩,⟨Z2110,Z6138,Z2110,Z2110⟩,⟨Z2896,Z6980,Z2896,Z2896⟩⟩,⟨⟨Z386,Z4038,Z386,Z386⟩,⟨Z1362,(R (R Z5417 u86 86) u124 124),Z1362,Z1362⟩,⟨(R u44 Z2254 44),(R (R Z6374 u24 24) u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3125 63),(R Z7185 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4899 u112 112) u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5765 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),Z6589,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R (R Z7494 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,Z7831,(R u65 Z34 65)⟩,⟨Z877,(R (R Z5079 u86 86) u102 102),Z877,Z877⟩,⟨Z1943,Z6022,Z1943,Z1943⟩,⟨Z2750,(R (R Z6798 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1086,(R Z5299 u112 112),Z1086,Z1086⟩,⟨Z2141,(R Z6187 u82 82),Z2141,Z2141⟩,⟨(R u49 Z2930 49),Z7026,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1399,(R (R Z5610 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2343,Z6418,Z2343,Z2343⟩,⟨Z3177,(R Z7235 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z671,(R Z4931 u76 76),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z6647,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z950,(R (R (R Z5153 u36 36) u100 100) u112 112),Z950,Z950⟩,⟨Z2024,Z6062,Z2024,Z2024⟩,⟨(R Z2801 u86 86),Z6860,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z275,Z3827,Z275,Z275⟩,⟨(R Z1176 u88 88),(R Z5366 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2168,(R Z6227 u82 82),Z2168,Z2168⟩,⟨(R Z2988 u26 26),(R (R Z7087 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z472,(R (R Z4578 u36 36) u100 100),Z472,Z472⟩,⟨Z1465,(R (R Z5678 u102 102) u124 124),Z1465,Z1465⟩,⟨Z2363,Z6487,Z2363,Z2363⟩,⟨Z3217,(R Z7280 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R Z718 u94 94),(R Z4965 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1782,(R (R Z5816 u102 102) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2573 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3394,(R (R Z7543 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z984,(R Z5197 u86 86),Z984,Z984⟩,⟨(R Z2051 u36 36),Z6098,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u127 Z2847 127),(R Z6916 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3874,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1267 90),(R (R (R Z5388 u86 86) u102 102) u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2191 44),Z6323,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3056 127),Z7149,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1510,(R (R Z5723 u102 102) u124 124),Z1510,Z1510⟩,⟨(R (R Z2400 u102 102) u112 112),Z6543,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3248 127),Z7380,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1873,(R Z5887 u82 82),Z1873,Z1873⟩,⟨(R u113 Z2636 113),Z6740,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,Z7590,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,Z7752,(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R (R Z5053 u76 76) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1931,Z5994,Z1931,Z1931⟩,⟨(R u49 Z2707 49),Z6772,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3746,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1064,(R (R Z5271 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2116,Z6147,Z2116,Z2116⟩,⟨Z2906,Z6993,Z2906,Z2906⟩⟩,⟨⟨Z397,(R (R (R Z4084 u36 36) u76 76) u100 100),Z397,Z397⟩,⟨Z1370,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1370,Z1370⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z6386 u24 24) u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3137 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4910 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,(R (R (R Z5770 u36 36) u100 100) u112 112),Z1629,Z1629⟩,⟨(R u113 Z2528 113),Z6595,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z888 u26 26),(R (R Z5128 u36 36) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1977,Z6031,Z1977,Z1977⟩,⟨Z2761,(R (R Z6804 u24 24) u88 88),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1096,(R Z5326 u86 86),Z1096,Z1096⟩,⟨Z2146,(R Z6198 u82 82),Z2146,Z2146⟩,⟨(R u113 Z2946 113),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z429,(R Z4454 u112 112),Z429,Z429⟩,⟨Z1404,(R (R (R Z5615 u36 36) u100 100) u124 124),Z1404,Z1404⟩,⟨Z2348,Z6446,Z2348,Z2348⟩,⟨Z3195,(R Z7249 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z690,(R (R Z4939 u76 76) u86 86),Z690,Z690⟩,⟨Z1712,(R Z5799 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6666,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R (R Z7522 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z964,(R Z5158 u102 102),Z964,Z964⟩,⟨Z2029,Z6070,Z2029,Z2029⟩,⟨(R (R Z2805 u86 86) u102 102),Z6881,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3832,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1181,(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),Z1181,Z1181⟩,⟨Z2172,Z6271,Z2172,Z2172⟩,⟨Z2997,(R (R Z7092 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z483 u26 26),Z4630,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1490,(R Z5707 u124 124),Z1490,Z1490⟩,⟨Z2368,(R Z6498 u94 94),Z2368,Z2368⟩,⟨(R Z3226 u94 94),(R Z7292 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1787 u36 36),(R Z5843 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2597 49),Z6727,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3405,(R (R Z7549 u24 24) u88 88),Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z141,Z3697,Z141,Z141⟩,⟨(R Z995 u24 24),(R Z5205 u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6110,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2855,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z3880,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1317 90),(R (R Z5395 u86 86) u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2235,Z6346,Z2235,Z2235⟩,⟨(R u127 Z3063 127),Z7155,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4796 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1520,(R Z5749 u112 112),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6558,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1893,Z5957,Z1893,Z1893⟩,⟨Z2665,Z6747,Z2665,Z2665⟩,⟨Z3493,Z7665,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7766,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5057 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1935,Z6003,Z1935,Z1935⟩,⟨(R u113 Z2731 113),Z6783,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3758,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5275 u36 36) u100 100) u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2133,Z6159,Z2133,Z2133⟩,⟨(R Z2910 u88 88),Z6999,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4114 u76 76) u124 124),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1381,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1381,Z1381⟩,⟨Z2318,(R (R Z6394 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u127 Z3153 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4918 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5776 u36 36) u100 100),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2532 113),Z6615,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,(R Z5139 u102 102),Z934,Z934⟩,⟨Z2002,Z6043,Z2002,Z2002⟩,⟨Z2769,(R Z6831 u94 94),Z2769,Z2769⟩⟩,⟨⟨Z256,Z3793,Z256,Z256⟩,⟨Z1141,(R (R Z5350 u86 86) u124 124),Z1141,Z1141⟩,⟨(R u44 Z2150 44),(R Z6207 u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2955 113),(R Z7050 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4514 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R (R Z5653 u36 36) u100 100),Z1414,Z1414⟩,⟨Z2354,Z6463,Z2354,Z2354⟩,⟨Z3201,(R Z7262 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z697,(R (R (R Z4943 u76 76) u86 86) u102 102),Z697,Z697⟩,⟨Z1737,(R (R Z5805 u102 102) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2548 49),Z6694,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3355,(R (R Z7528 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,Z5177,Z969,Z969⟩,⟨Z2034,Z6079,Z2034,Z2034⟩,⟨(R u63 Z2815 63),Z6898,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3848,Z300,Z300⟩,⟨Z1254,(R (R (R (R Z5378 u36 36) u86 86) u100 100) u112 112),Z1254,Z1254⟩,⟨Z2182,(R (R Z6294 u24 24) u88 88),Z2182,Z2182⟩,⟨(R u90 Z3009 90),(R Z7125 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z492,(R Z4678 u112 112),Z492,Z492⟩,⟨(R Z1496 u94 94),(R (R Z5711 u36 36) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2380,(R Z6519 u94 94),Z2380,Z2380⟩,⟨(R u63 Z3232 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5001 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,(R (R Z5858 u112 112) u124 124),Z1808,Z1808⟩,⟨(R u113 Z2621 113),(R Z6731 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,(R (R Z7555 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z162,Z3704,Z162,Z162⟩,⟨Z1016,(R (R Z5237 u36 36) u100 100),Z1016,Z1016⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6119,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R Z2881 u24 24),(R (R Z6955 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z366,Z3885,Z366,Z366⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z5404 u86 86) u112 112),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R Z2240 u108 108),(R (R (R Z6358 u24 24) u88 88) u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3082,Z7168,Z3082,Z3082⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4860 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1553,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6566,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5023 u76 76) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R Z5963 u82 82),Z1911,Z1911⟩,⟨(R Z2672 u36 36),(R Z6751 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3510,(R Z7695 u94 94),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,(R Z7730 u94 94),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R Z5039 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1922 u102 102),Z5978,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2695 u124 124),(R Z6757 u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R Z167 u36 36),Z3729,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5256 u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2107,Z6131,Z2107,Z2107⟩,⟨Z2886,Z6972,Z2886,Z2886⟩⟩,⟨⟨(R Z379 u24 24),Z4006,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1343,(R (R (R Z5413 u86 86) u112 112) u124 124),Z1343,Z1343⟩,⟨(R u44 Z2248 44),(R (R Z6370 u24 24) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3091 44),(R Z7176 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4874 u102 102) u124 124),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R (R Z5759 u36 36) u100 100) u102 102) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),Z6579,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z7458,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,Z7801,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5071 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1940,Z6017,Z1940,Z1940⟩,⟨(R u113 Z2743 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1083,(R Z5284 u102 102),Z1083,Z1083⟩,⟨(R u44 Z2138 44),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2920 49),Z7018,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4238 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1392,(R Z5599 u102 102),Z1392,Z1392⟩,⟨Z2338,Z6410,Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z6631,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R (R (R Z7513 u24 24) u88 88) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z5147,Z943,Z943⟩,⟨Z2015,Z6055,Z2015,Z2015⟩,⟨Z2781,Z6846,Z2781,Z2781⟩⟩,⟨⟨Z269,Z3813,Z269,Z269⟩,⟨(R Z1154 u24 24),(R (R Z5361 u86 86) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,(R Z6222 u82 82),Z2155,Z2155⟩,⟨Z2977,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4561 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1447,Z1447⟩,⟨Z2360,Z6482,Z2360,Z2360⟩,⟨Z3211,(R Z7272 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z710,(R (R (R Z4950 u76 76) u86 86) u124 124),Z710,Z710⟩,⟨(R Z1762 u100 100),(R (R Z5813 u102 102) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2569 113),Z6710,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,(R (R Z7537 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z978,Z5191,Z978,Z978⟩,⟨Z2045,Z6091,Z2045,Z2045⟩,⟨(R u127 Z2840 127),(R Z6909 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1262 90),(R (R Z5383 u86 86) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2187,Z6315,Z2187,Z2187⟩,⟨(R u63 Z3024 63),Z7135,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4747 u76 76) u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1504,(R (R Z5716 u36 36) u100 100),Z1504,Z1504⟩,⟨(R (R Z2396 u102 102) u112 112),Z6535,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3242 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5010 u76 76) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1814 u100 100),(R (R Z5871 u112 112) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2633 113),Z6736,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,(R (R Z7564 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3538,Z7746,(R u1 Z12 1)⟩,⟨(R u15 Z765 15),(R Z5050 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1928,(R Z5986 u94 94),Z1928,Z1928⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6765 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3739,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1046,Z5267,Z1046,Z1046⟩,⟨Z2112,Z6139,Z2112,Z2112⟩,⟨Z2897,(R Z6988 u94 94),Z2897,Z2897⟩⟩,⟨⟨Z390,(R Z4053 u76 76),Z390,Z390⟩,⟨Z1364,(R (R Z5454 u36 36) u100 100),Z1364,Z1364⟩,⟨(R u44 Z2255 44),(R (R Z6375 u24 24) u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3126 63),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4901 u124 124),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1606,(R (R (R Z5766 u36 36) u100 100) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2525 113),Z6590,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z7839,Z35⟩,⟨(R Z885 u26 26),(R Z5081 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1944,Z6023,Z1944,Z1944⟩,⟨Z2753,(R (R Z6799 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z233 65),Z3769,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1093,(R Z5303 u112 112),Z1093,Z1093⟩,⟨Z2142,(R (R Z6191 u82 82) u94 94),Z2142,Z2142⟩,⟨(R u49 Z2932 49),Z7032,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1400,(R (R Z5611 u36 36) u100 100),Z1400,Z1400⟩,⟨Z2344,Z6426,Z2344,Z2344⟩,⟨Z3186,(R (R Z7241 u82 82) u94 94),Z3186,Z3186⟩⟩,⟨⟨Z683,(R (R Z4933 u76 76) u112 112),Z683,Z683⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5787 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z6659,Z2541,Z2541⟩,⟨Z3324,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z951,(R (R Z5154 u36 36) u100 100),Z951,Z951⟩,⟨Z2025,Z6063,Z2025,Z2025⟩,⟨(R (R Z2802 u86 86) u102 102),Z6861,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z284,Z3829,Z284,Z284⟩,⟨(R Z1177 u88 88),(R (R Z5369 u86 86) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2169,(R Z6230 u82 82),Z2169,Z2169⟩,⟨(R Z2989 u26 26),(R (R Z7088 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4581 u36 36) u100 100) u124 124),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1468,(R Z5679 u102 102),Z1468,Z1468⟩,⟨Z2364,Z6490,Z2364,Z2364⟩,⟨Z3220,(R Z7287 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z719,(R (R (R Z4981 u36 36) u76 76) u100 100),Z719,Z719⟩,⟨Z1784,(R Z5819 u112 112),Z1784,Z1784⟩,⟨(R u113 Z2575 113),Z6721,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R (R Z7544 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z985,(R (R (R Z5198 u36 36) u86 86) u100 100),Z985,Z985⟩,⟨(R Z2052 u36 36),(R Z6102 u82 82),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z2849 127),(R (R Z6932 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3875,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1268 90),(R (R Z5389 u86 86) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2229,Z6338,Z2229,Z2229⟩,⟨(R u127 Z3057 127),Z7150,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4790 u86 86) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1514,(R Z5724 u102 102),Z1514,Z1514⟩,⟨Z2401,Z6546,Z2401,Z2401⟩,⟨(R u127 Z3249 127),Z7385,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1874,Z5919,Z1874,Z1874⟩,⟨Z2645,Z6741,Z2645,Z2645⟩,⟨Z3488,Z7644,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,Z7755,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R (R Z5054 u76 76) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1932,Z5995,Z1932,Z1932⟩,⟨(R u49 Z2718 49),Z6776,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3747,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1069,(R (R Z5272 u36 36) u100 100),Z1069,Z1069⟩,⟨Z2121,Z6154,Z2121,Z2121⟩,⟨(R Z2907 u88 88),Z6994,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4098 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1371,(R (R Z5465 u36 36) u100 100),Z1371,Z1371⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z6387 u24 24) u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3140 63),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z643,(R (R (R Z4911 u36 36) u76 76) u100 100),Z643,Z643⟩,⟨(R Z1630 u24 24),(R (R Z5771 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2529 113),Z6598,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z889 u26 26),(R Z5129 u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1978,(R Z6034 u82 82),Z1978,Z1978⟩,⟨Z2762,(R (R Z6805 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z244,Z3787,Z244,Z244⟩,⟨(R Z1100 u24 24),(R Z5341 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u44 Z2147 44),(R Z6199 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2947 113),(R Z7044 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4482,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R (R Z5623 u102 102) u124 124),Z1411,Z1411⟩,⟨Z2350,Z6454,Z2350,Z2350⟩,⟨Z3196,(R Z7254 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z691,(R (R Z4940 u76 76) u86 86),Z691,Z691⟩,⟨(R Z1733 u36 36),(R (R Z5800 u102 102) u124 124),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2545 49),Z6667,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3345,(R (R Z7523 u24 24) u88 88),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z965,(R (R Z5163 u102 102) u124 124),Z965,Z965⟩,⟨Z2030,Z6071,Z2030,Z2030⟩,⟨Z2806,Z6882,Z2806,Z2806⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3842,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1235,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1235,Z1235⟩,⟨Z2179,Z6279,Z2179,Z2179⟩,⟨(R u90 Z2998 90),(R (R Z7093 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4634 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1491,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1491,Z1491⟩,⟨Z2369,(R Z6499 u94 94),Z2369,Z2369⟩,⟨(R Z3227 u94 94),(R (R Z7293 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4995 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1788 u36 36),(R Z5849 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2598 49),Z6728,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3408,(R (R Z7550 u24 24) u88 88),Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z146,Z3699,Z146,Z146⟩,⟨Z1004,(R (R Z5206 u86 86) u124 124),Z1004,Z1004⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6111,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2859,(R (R Z6949 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z3881,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1318 90),(R Z5398 u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2236 u108 108),(R (R Z6350 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3068 u124 124),Z7156,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4849 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1521 u26 26),Z5751,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6559,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1894,Z5958,Z1894,Z1894⟩,⟨(R Z2668 u36 36),(R Z6748 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3495,Z7671,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,Z7767,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5061,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1936,Z6006,Z1936,Z1936⟩,⟨(R u113 Z2732 113),Z6784,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3759,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1074 u86 86),(R (R Z5276 u36 36) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2134,Z6162,Z2134,Z2134⟩,⟨(R Z2911 u88 88),Z7006,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z404 u88 88),Z4158,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1382,(R (R Z5472 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2319,(R (R Z6395 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u127 Z3154 127),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4919 u76 76) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1655 u94 94),(R (R (R Z5777 u36 36) u100 100) u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2533 113),Z6619,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,Z5141,Z935,Z935⟩,⟨Z2004,(R (R Z6046 u24 24) u88 88),Z2004,Z2004⟩,⟨Z2773,(R Z6836 u94 94),Z2773,Z2773⟩⟩,⟨⟨Z261,Z3794,Z261,Z261⟩,⟨Z1142,(R Z5351 u86 86),Z1142,Z1142⟩,⟨(R u44 Z2151 44),(R Z6210 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2956 113),(R Z7051 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4538 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1421 90),(R Z5654 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2356,Z6467,Z2356,Z2356⟩,⟨Z3202,(R Z7264 u82 82),Z3202,Z3202⟩⟩,⟨⟨Z702,(R (R Z4945 u76 76) u86 86),Z702,Z702⟩,⟨Z1758,(R (R Z5807 u102 102) u112 112),Z1758,Z1758⟩,⟨(R u49 Z2549 49),Z6695,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R (R Z7529 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z113,Z3665,Z113,Z113⟩,⟨Z970,(R Z5179 u112 112),Z970,Z970⟩,⟨Z2038,Z6086,Z2038,Z2038⟩,⟨(R u63 Z2824 63),Z6899,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3849,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1256 u26 26),(R (R (R Z5379 u36 36) u86 86) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2183 u108 108),(R (R Z6295 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z3010 90),(R Z7126 u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4686 u124 124),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1497 u94 94),(R (R Z5712 u36 36) u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2381,(R Z6522 u94 94),Z2381,Z2381⟩,⟨(R u63 Z3234 63),(R (R Z7311 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1809,(R Z5859 u112 112),Z1809,Z1809⟩,⟨(R u113 Z2622 113),Z6732,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,(R (R Z7556 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3706,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5243 u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2083,Z6122,Z2083,Z2083⟩,⟨(R Z2882 u24 24),(R (R Z6956 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),Z3886,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R Z5406 u86 86) u124 124),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2241,(R (R Z6362 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u44 Z3083 44),Z7170,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4861 u36 36) u100 100),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u44 Z2465 44),Z6570,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3259 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,Z5967,Z1912,Z1912⟩,⟨(R Z2673 u36 36),(R Z6752 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3517,(R Z7696 u94 94),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R Z7732 u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),(R (R Z5043 u76 76) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1925,Z5979,Z1925,Z1925⟩,⟨(R Z2696 u100 100),(R Z6761 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z173,Z3730,Z173,Z173⟩,⟨Z1023,Z5257,Z1023,Z1023⟩,⟨Z2108,Z6134,Z2108,Z2108⟩,⟨Z2888,Z6974,Z2888,Z2888⟩⟩,⟨⟨Z380,Z4018,Z380,Z380⟩,⟨Z1355,(R (R Z5414 u86 86) u112 112),Z1355,Z1355⟩,⟨(R u44 Z2249 44),(R (R Z6371 u24 24) u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3093,(R (R Z7177 u82 82) u94 94),Z3093,Z3093⟩⟩,⟨⟨Z586,(R Z4890 u112 112),Z586,Z586⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),Z6586,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,Z7815,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5072,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1941,Z6018,Z1941,Z1941⟩,⟨(R u113 Z2744 113),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1084,Z5292,Z1084,Z1084⟩,⟨(R u44 Z2139 44),(R Z6182 u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2921 49),Z7020,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4239 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,Z5607,Z1393,Z1393⟩,⟨Z2339,Z6411,Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R Z7220 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4928 u76 76) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z5784 u36 36) u100 100) u112 112) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),Z6639,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z948,(R (R (R Z5148 u36 36) u100 100) u102 102),Z948,Z948⟩,⟨Z2016,(R Z6058 u94 94),Z2016,Z2016⟩,⟨Z2790,Z6853,Z2790,Z2790⟩⟩,⟨⟨Z270,Z3823,Z270,Z270⟩,⟨Z1167,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1167,Z1167⟩,⟨Z2156,(R Z6223 u82 82),Z2156,Z2156⟩,⟨Z2986,(R (R Z7085 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z455,(R (R (R Z4574 u36 36) u100 100) u112 112),Z455,Z455⟩,⟨Z1452,(R (R (R Z5670 u36 36) u100 100) u124 124),Z1452,Z1452⟩,⟨Z2361,Z6483,Z2361,Z2361⟩,⟨Z3214,(R Z7275 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z712,(R (R Z4951 u76 76) u86 86),Z712,Z712⟩,⟨(R Z1763 u102 102),(R (R Z5814 u102 102) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2570 113),Z6713,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,(R (R Z7539 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,(R Z5192 u124 124),Z979,Z979⟩,⟨Z2046,Z6094,Z2046,Z2046⟩,⟨(R u127 Z2841 127),(R Z6914 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1264 90),(R (R (R Z5386 u86 86) u102 102) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2188 u108 108),Z6318,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3025 63),Z7143,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4758 u36 36) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1508,(R (R Z5721 u102 102) u112 112),Z1508,Z1508⟩,⟨(R (R Z2398 u102 102) u112 112),Z6538,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3244 63),Z7340,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5011 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1815 u100 100),(R Z5872 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2634 113),(R Z6737 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,(R (R Z7565 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,Z7748,(R u1 Z15 1)⟩,⟨(R u15 Z766 15),(R (R Z5051 u76 76) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1929,Z5990,Z1929,Z1929⟩,⟨Z2700,Z6767,Z2700,Z2700⟩⟩,⟨⟨(R Z190 u100 100),Z3742,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1048,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1048,Z1048⟩,⟨Z2113,Z6142,Z2113,Z2113⟩,⟨Z2899,(R Z6989 u94 94),Z2899,Z2899⟩⟩,⟨⟨Z392,(R Z4055 u76 76),Z392,Z392⟩,⟨Z1366,(R Z5460 u112 112),Z1366,Z1366⟩,⟨(R u44 Z2258 44),(R (R Z6378 u24 24) u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3127 63),(R Z7195 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4904 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1627 u24 24),(R (R Z5767 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2526 113),Z6591,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3602,Z7841,(R u1 Z36 1)⟩,⟨(R Z886 u26 26),(R (R Z5086 u86 86) u124 124),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1948,Z6026,Z1948,Z1948⟩,⟨Z2756,(R (R Z6802 u24 24) u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z237 65),Z3771,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1094,(R Z5310 u124 124),Z1094,Z1094⟩,⟨Z2144,(R Z6194 u82 82),Z2144,Z2144⟩,⟨(R u113 Z2940 113),Z7034,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4330 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1401,(R (R (R Z5613 u36 36) u100 100) u112 112),Z1401,Z1401⟩,⟨Z2345,Z6438,Z2345,Z2345⟩,⟨Z3192,(R (R Z7245 u82 82) u94 94),Z3192,Z3192⟩⟩,⟨⟨Z688,(R Z4934 u76 76),Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z6662,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3644,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z952,(R (R (R Z5155 u36 36) u100 100) u124 124),Z952,Z952⟩,⟨Z2027,Z6066,Z2027,Z2027⟩,⟨(R (R Z2803 u86 86) u102 102),Z6866,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3830,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1179 u88 88),(R (R Z5371 u86 86) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2170,(R (R Z6238 u24 24) u88 88),Z2170,Z2170⟩,⟨(R Z2990 u26 26),(R (R Z7089 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z481,(R (R (R Z4582 u36 36) u100 100) u124 124),Z481,Z481⟩,⟨Z1470,(R Z5702 u112 112),Z1470,Z1470⟩,⟨Z2365,(R Z6494 u94 94),Z2365,Z2365⟩,⟨Z3224,(R Z7290 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4982 u76 76) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1785,(R Z5824 u112 112),Z1785,Z1785⟩,⟨(R Z2593 u82 82),Z6722,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3397,(R (R Z7546 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z986,(R (R Z5199 u86 86) u102 102),Z986,Z986⟩,⟨(R Z2053 u36 36),(R Z6103 u82 82),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z2850 127),(R (R Z6946 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3877,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,(R Z5390 u86 86),Z1273,Z1273⟩,⟨Z2230,Z6339,Z2230,Z2230⟩,⟨(R u127 Z3061 127),Z7151,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4791 u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1515,Z5737,Z1515,Z1515⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6547,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1880,Z5954,Z1880,Z1880⟩,⟨Z2647,Z6745,Z2647,Z2647⟩,⟨Z3489,Z7645,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,Z7758,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R Z5055 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1933,Z5998,Z1933,Z1933⟩,⟨(R u49 Z2719 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3749,Z194,Z194⟩,⟨(R Z1070 u86 86),(R (R (R Z5273 u36 36) u100 100) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2130,Z6155,Z2130,Z2130⟩,⟨(R Z2908 u88 88),Z6997,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z401,(R Z4100 u76 76),Z401,Z401⟩,⟨Z1375,(R (R Z5467 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2295,(R (R Z6390 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4912 u76 76) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5772 u36 36) u100 100) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2530 113),Z6603,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R (R Z7505 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R Z5136 u124 124),Z917,Z917⟩,⟨Z1989,(R Z6035 u82 82),Z1989,Z1989⟩,⟨Z2767,Z6826,Z2767,Z2767⟩⟩,⟨⟨Z247,Z3791,Z247,Z247⟩,⟨(R Z1102 u24 24),(R (R Z5343 u86 86) u102 102),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u44 Z2148 44),(R Z6202 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2952 113),(R Z7045 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4498 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,(R Z5647 u112 112),Z1412,Z1412⟩,⟨Z2351,Z6455,Z2351,Z2351⟩,⟨Z3197,(R Z7255 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z695,(R (R Z4941 u76 76) u86 86),Z695,Z695⟩,⟨(R Z1735 u36 36),(R Z5801 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2546 49),Z6670,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R (R Z7524 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z966,(R Z5164 u102 102),Z966,Z966⟩,⟨Z2032,Z6075,Z2032,Z2032⟩,⟨(R u63 Z2808 63),(R Z6884 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3843,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1248,(R (R (R Z5375 u36 36) u86 86) u100 100),Z1248,Z1248⟩,⟨Z2180,Z6283,Z2180,Z2180⟩,⟨(R u90 Z3001 90),(R (R Z7094 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z485 u26 26),Z4638,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1494 u94 94),(R (R Z5709 u36 36) u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2370,(R Z6507 u94 94),Z2370,Z2370⟩,⟨(R Z3228 u94 94),(R (R Z7308 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4999 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1789 u36 36),Z5851,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2610 49),Z6729,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R (R Z7551 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z147,Z3701,Z147,Z147⟩,⟨Z1005,(R Z5207 u86 86),Z1005,Z1005⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z6114 u24 24) u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2860,(R (R Z6951 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z349,Z3882,Z349,Z349⟩,⟨(R u90 Z1324 90),(R (R Z5399 u86 86) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2237 u108 108),(R (R Z6354 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3073,Z7157,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z556 79),(R Z4855 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1522 u26 26),(R Z5752 u124 124),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6562,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1896,Z5959,Z1896,Z1896⟩,⟨(R Z2670 u36 36),(R Z6749 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3496,(R Z7690 u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7794,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5062,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1937,Z6007,Z1937,Z1937⟩,⟨(R u113 Z2733 113),Z6790,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3760,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1075,(R (R Z5281 u102 102) u112 112),Z1075,Z1075⟩,⟨Z2135,Z6163,Z2135,Z2135⟩,⟨Z2912,Z7009,Z2912,Z2912⟩⟩,⟨⟨(R Z405 u88 88),(R Z4190 u86 86),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1388,(R Z5508 u124 124),Z1388,Z1388⟩,⟨Z2326,(R (R Z6398 u24 24) u88 88),Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4920 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R (R Z5779 u36 36) u100 100) u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2534 113),Z6622,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3299 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,(R Z5144 u112 112),Z936,Z936⟩,⟨Z2006,(R (R Z6047 u24 24) u88 88),Z2006,Z2006⟩,⟨Z2775,(R Z6837 u94 94),Z2775,Z2775⟩⟩,⟨⟨Z262,Z3797,Z262,Z262⟩,⟨(R Z1150 u24 24),(R Z5352 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 Z2152 44),(R Z6211 u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2958 113),(R Z7052 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1422 90),(R Z5661 u124 124),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2357,Z6470,Z2357,Z2357⟩,⟨Z3203,(R Z7265 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z704,(R (R Z4946 u76 76) u86 86),Z704,Z704⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5809 u102 102) u124 124),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2550 49),Z6702,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R (R Z7530 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3666,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z972,(R Z5187 u112 112),Z972,Z972⟩,⟨Z2039,Z6087,Z2039,Z2039⟩,⟨(R u63 Z2826 63),Z6900,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3854,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1257 u26 26),(R (R (R (R Z5380 u36 36) u86 86) u100 100) u124 124),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2184 u108 108),Z6310,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u90 Z3011 90),(R Z7127 u94 94),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4710 u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1499,(R (R (R Z5713 u36 36) u100 100) u112 112),Z1499,Z1499⟩,⟨Z2384,(R Z6523 u94 94),Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R (R Z7312 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5003 u76 76) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1810,(R Z5863 u112 112),Z1810,Z1810⟩,⟨(R u113 Z2623 113),Z6733,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,(R (R Z7561 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3725,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5247,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2086,Z6123,Z2086,Z2086⟩,⟨(R Z2883 u24 24),(R (R Z6957 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z376 u24 24),Z3982,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z5408 u86 86) u112 112),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u44 Z2243 44),(R (R Z6363 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3085 44),Z7171,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z579,(R (R (R Z4864 u36 36) u100 100) u112 112),Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2478,Z6571,Z2478,Z2478⟩,⟨(R u127 Z3260 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z758,(R (R Z5026 u76 76) u102 102),Z758,Z758⟩,⟨(R Z1918 u102 102),Z5970,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2680,(R (R Z6753 u82 82) u94 94),Z2680,Z2680⟩,⟨Z3521,(R Z7703 u94 94),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,Z7741,(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R (R Z5045 u76 76) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1926,Z5982,Z1926,Z1926⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6762 u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z179,Z3732,Z179,Z179⟩,⟨Z1025,(R (R Z5258 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2109,Z6135,Z2109,Z2109⟩,⟨Z2891,Z6975,Z2891,Z2891⟩⟩,⟨⟨Z383,(R Z4034 u112 112),Z383,Z383⟩,⟨Z1356,(R (R Z5415 u86 86) u124 124),Z1356,Z1356⟩,⟨(R u44 Z2252 44),(R (R Z6373 u24 24) u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3124,(R Z7181 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z618,(R Z4894 u112 112),Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5764 u36 36) u100 100) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),Z6587,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,Z7820,(R u65 Z30 65)⟩,⟨Z876,(R (R (R Z5078 u36 36) u86 86) u100 100),Z876,Z876⟩,⟨Z1942,Z6019,Z1942,Z1942⟩,⟨(R u113 Z2745 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1085,(R Z5294 u112 112),Z1085,Z1085⟩,⟨(R u44 Z2140 44),(R Z6186 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u49 Z2927 49),Z7024,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4266 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1394,Z1394⟩,⟨Z2342,Z6414,Z2342,Z2342⟩,⟨Z3175,(R Z7231 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z669,(R Z4930 u76 76),Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2539 113),Z6643,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,(R (R (R Z7515 u24 24) u88 88) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z949,(R (R Z5150 u36 36) u100 100),Z949,Z949⟩,⟨Z2022,(R Z6059 u94 94),Z2022,Z2022⟩,⟨(R Z2800 u102 102),Z6854,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z272,Z3826,Z272,Z272⟩,⟨Z1168,(R (R Z5364 u86 86) u102 102),Z1168,Z1168⟩,⟨Z2167,(R Z6226 u82 82),Z2167,Z2167⟩,⟨(R Z2987 u26 26),(R (R Z7086 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z459,(R (R (R Z4576 u36 36) u100 100) u112 112),Z459,Z459⟩,⟨Z1464,(R (R Z5671 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2362,Z6486,Z2362,Z2362⟩,⟨Z3215,(R Z7277 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z715,(R (R (R Z4956 u36 36) u76 76) u100 100),Z715,Z715⟩,⟨Z1765,(R Z5815 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2572 113),(R Z6714 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3393,(R (R Z7542 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,(R Z5196 u86 86),Z980,Z980⟩,⟨Z2050,Z6095,Z2050,Z2050⟩,⟨(R u127 Z2846 127),(R Z6915 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3873,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1265 90),(R (R Z5387 u86 86) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2189,Z6319,Z2189,Z2189⟩,⟨(R u63 Z3035 63),Z7144,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z512,(R (R Z4774 u36 36) u100 100),Z512,Z512⟩,⟨Z1509,(R Z5722 u102 102),Z1509,Z1509⟩,⟨(R Z2399 u102 102),Z6539,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3247 63),(R Z7350 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z5879,Z1871,Z1871⟩,⟨(R u113 Z2635 113),Z6739,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,(R (R Z7566 u24 24) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,Z7750,(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1930,Z5991,Z1930,Z1930⟩,⟨(R u49 Z2706 49),(R Z6768 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3745,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1063,(R (R Z5269 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2115,Z6143,Z2115,Z2115⟩,⟨Z2902,(R Z6990 u94 94),Z2902,Z2902⟩⟩,⟨⟨Z394,(R (R (R Z4082 u36 36) u76 76) u100 100),Z394,Z394⟩,⟨Z1369,Z5463,Z1369,Z1369⟩,⟨(R u44 Z2261 44),(R (R Z6379 u24 24) u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3128 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4909 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1628 u24 24),(R (R Z5768 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2527 113),Z6594,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7852,(R u1 Z37 1)⟩,⟨Z887,(R Z5125 u124 124),Z887,Z887⟩,⟨Z1950,Z6030,Z1950,Z1950⟩,⟨Z2757,(R (R Z6803 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z238 65),Z3773,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1095,Z5311,Z1095,Z1095⟩,⟨Z2145,(R Z6195 u82 82),Z2145,Z2145⟩,⟨(R u113 Z2943 113),Z7035,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4438,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1402,(R (R Z5614 u36 36) u100 100),Z1402,Z1402⟩,⟨Z2347,Z6443,Z2347,Z2347⟩,⟨Z3194,(R (R Z7246 u82 82) u94 94),Z3194,Z3194⟩⟩,⟨⟨Z689,(R Z4936 u76 76),Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5798 u102 102) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6663,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨Z960,(R (R Z5156 u36 36) u100 100),Z960,Z960⟩,⟨Z2028,Z6067,Z2028,Z2028⟩,⟨(R (R Z2804 u86 86) u102 102),Z6871,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3831,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1180 u88 88),(R Z5372 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2171,Z6255,Z2171,Z2171⟩,⟨(R Z2991 u26 26),(R (R Z7091 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4584 u36 36) u100 100) u124 124),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1471,(R (R Z5703 u112 112) u124 124),Z1471,Z1471⟩,⟨Z2366,(R Z6495 u94 94),Z2366,Z2366⟩,⟨(R Z3225 u94 94),(R Z7291 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4991 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1786 u36 36),(R Z5839 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2594,Z6723,Z2594,Z2594⟩,⟨Z3399,(R (R Z7548 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3696,Z139,Z139⟩,⟨Z990,(R (R Z5204 u86 86) u112 112),Z990,Z990⟩,⟨Z2066,Z6107,Z2066,Z2066⟩,⟨(R u127 Z2852 127),(R (R Z6947 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,(R (R Z5393 u86 86) u112 112),Z1287,Z1287⟩,⟨Z2231,Z6343,Z2231,Z2231⟩,⟨(R u127 Z3062 127),Z7154,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4795 u86 86) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,(R Z5747 u112 112),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6555,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1892,Z5955,Z1892,Z1892⟩,⟨Z2656,Z6746,Z2656,Z2656⟩,⟨Z3491,Z7660,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,Z7765,(R u65 Z22 65)⟩,⟨(R u79 Z792 79),(R (R Z5056 u76 76) u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1934,Z5999,Z1934,Z1934⟩,⟨(R u113 Z2727 113),(R Z6782 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1071 u86 86),(R (R Z5274 u36 36) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2131,Z6158,Z2131,Z2131⟩,⟨(R Z2909 u88 88),Z6998,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4106 u76 76) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1376,(R (R (R Z5469 u36 36) u100 100) u112 112),Z1376,Z1376⟩,⟨Z2300,(R (R Z6391 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4917 u76 76) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R (R Z5775 u36 36) u100 100) u112 112),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2531 113),Z6607,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,(R (R Z5138 u36 36) u100 100),Z922,Z922⟩,⟨Z2001,Z6042,Z2001,Z2001⟩,⟨Z2768,(R Z6830 u94 94),Z2768,Z2768⟩⟩,⟨⟨Z249,Z3792,Z249,Z249⟩,⟨Z1129,(R (R Z5348 u86 86) u112 112),Z1129,Z1129⟩,⟨(R u44 Z2149 44),(R Z6203 u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2953 113),(R Z7046 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4502,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R (R Z5648 u112 112) u124 124),Z1413,Z1413⟩,⟨Z2352,Z6459,Z2352,Z2352⟩,⟨Z3199,(R Z7256 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z696,(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),Z696,Z696⟩,⟨(R Z1736 u36 36),(R (R Z5803 u102 102) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2547 49),Z6691,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R (R Z7527 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z967,(R Z5174 u112 112),Z967,Z967⟩,⟨Z2033,Z6078,Z2033,Z2033⟩,⟨(R u63 Z2814 63),(R (R Z6887 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3847,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1251,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1251,Z1251⟩,⟨Z2181,Z6287,Z2181,Z2181⟩,⟨Z3008,(R Z7118 u94 94),Z3008,Z3008⟩⟩,⟨⟨(R u90 Z491 90),Z4646,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1495 u94 94),(R (R Z5710 u36 36) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2371,(R Z6511 u94 94),Z2371,Z2371⟩,⟨(R Z3229 u94 94),(R (R (R Z7309 u24 24) u88 88) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5000 u76 76) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,(R Z5857 u112 112),Z1791,Z1791⟩,⟨Z2619,Z6730,Z2619,Z2619⟩,⟨Z3417,(R (R Z7554 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z158,Z3703,Z158,Z158⟩,⟨Z1006,(R (R Z5212 u36 36) u100 100),Z1006,Z1006⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z6115 u24 24) u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2871,(R (R Z6952 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,⟨(R u90 Z1330 90),(R Z5402 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2238 u108 108),(R (R Z6355 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3080,Z7159,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1525 u26 26),(R (R (R Z5753 u36 36) u100 100) u102 102),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6563,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7404 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,(R Z5962 u82 82),Z1897,Z1897⟩,⟨(R Z2671 u36 36),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3498,(R Z7693 u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,Z7795,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5063 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1938,Z6014,Z1938,Z1938⟩,⟨(R u113 Z2738 113),Z6791,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z218,Z3761,Z218,Z218⟩,⟨Z1081,(R Z5282 u102 102),Z1081,Z1081⟩,⟨Z2136,(R Z6174 u82 82),Z2136,Z2136⟩,⟨(R u49 Z2914 49),Z7012,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z406,Z4210,Z406,Z406⟩,⟨Z1389,(R Z5589 u102 102),Z1389,Z1389⟩,⟨Z2327,(R (R Z6399 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4921 u76 76) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1657 u88 88),(R (R (R Z5781 u36 36) u100 100) u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2535 113),Z6623,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z7511 u24 24) u88 88),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,Z5145,Z940,Z940⟩,⟨Z2007,Z6050,Z2007,Z2007⟩,⟨Z2776,(R Z6838 u94 94),Z2776,Z2776⟩⟩,⟨⟨Z263,Z3799,Z263,Z263⟩,⟨(R Z1151 u24 24),(R (R (R Z5353 u36 36) u86 86) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2153,(R Z6218 u82 82),Z2153,Z2153⟩,⟨Z2965,(R (R Z7054 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1431 90),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2358,Z6471,Z2358,Z2358⟩,⟨Z3208,(R Z7270 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z706,(R (R (R Z4948 u76 76) u86 86) u112 112),Z706,Z706⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5811 u102 102) u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2551 49),Z6703,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3365,(R (R Z7532 u24 24) u88 88),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z973,(R (R Z5188 u112 112) u124 124),Z973,Z973⟩,⟨Z2040,Z6089,Z2040,Z2040⟩,⟨(R u127 Z2834 127),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3861,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1259 u26 26),(R (R (R Z5381 u36 36) u86 86) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2185 u108 108),Z6311,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3012 u124 124),Z7131,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z503,(R (R Z4714 u112 112) u124 124),Z503,Z503⟩,⟨Z1502,(R (R Z5714 u36 36) u100 100),Z1502,Z1502⟩,⟨Z2393,(R Z6527 u94 94),Z2393,Z2393⟩,⟨(R u63 Z3238 63),(R (R Z7313 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5008 u76 76) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1812 u100 100),(R (R Z5869 u112 112) u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2624 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3446,(R (R Z7562 u24 24) u88 88),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3726,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5248 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2104,(R Z6127 u94 94),Z2104,Z2104⟩,⟨(R Z2884 u24 24),(R (R Z6958 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z377 u24 24),(R Z3986 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R Z5410 u86 86) u124 124),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u44 Z2245 44),(R (R Z6366 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3086,Z7172,Z3086,Z3086⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4865 u36 36) u100 100),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R (R Z5757 u36 36) u100 100) u102 102) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z6575,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z7441 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5027 u76 76) u102 102) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1919 u102 102),(R (R Z5974 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2686,(R Z6755 u82 82),Z2686,Z2686⟩,⟨Z3522,(R Z7715 u94 94),Z3522,Z3522⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30022 ok30022)
