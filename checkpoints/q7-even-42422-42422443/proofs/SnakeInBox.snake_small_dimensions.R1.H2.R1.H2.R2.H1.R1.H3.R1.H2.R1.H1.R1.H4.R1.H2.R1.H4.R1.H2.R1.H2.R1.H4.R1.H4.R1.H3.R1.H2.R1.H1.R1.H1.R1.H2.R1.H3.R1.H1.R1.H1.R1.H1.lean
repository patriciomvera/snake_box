import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s15118 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 936839988938145830) (lf 57349) (lf 57349)) (lf 62126769446929) (lf 68727060930661) (lf 131953610063926)) (node (node (lf 1206973497100812292) (lf 1098976173398753330) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 7010609527555859234970) (lf 16980599019) (lf 6567671468958578475016)) (node (lf 1237139) (lf 1486246156383641610) (lf 3490079) (lf 7231925394598193938444)) (node (lf 100617059377319) (lf 8389369885) (lf 3187075) (lf 1062940778772611108))) (node (node (node (lf 4630618117) (lf 1062947375842476080) (lf 4630618117) (lf 4630618117)) (lf 7852204083) (lf 16175194343) (lf 105013292957716)) (node (node (lf 9731956871) (lf 1062957271447568452) (lf 9731956871) (lf 9731956871)) (lf 139100906021021) (lf 139105067180253) (lf 882780298319003656)) (node (lf 12550627467) (lf 1071971074416656526) (lf 3350935) (lf 6936723450620822208532)) (node (lf 57728185999399) (lf 1925351) (lf 113259361976336) (lf 846774590507466788))) (node (node (node (lf 11208302727) (lf 891820483057057840) (lf 11208302727) (lf 11208302727)) (lf 31339772698647) (lf 132507192107217) (lf 860285396503117862)) (node (lf 79724190736521) (lf 11806492703664705601584) (lf 2105595) (lf 801715507442368520)) (node (lf 103914654638221) (lf 1522279352254488594) (lf 3195211) (lf 7305712375291212873748)) (node (lf 12349415560) (lf 134156258156740) (lf 119858042454056) (lf 107759119400996))) (node (node (node (lf 1006739467) (lf 129749620686896) (lf 1006739467) (lf 1006739467)) (lf 106115288719529) (lf 1126034063570387122) (lf 134153237332016)) (node (lf 10403094675) (lf 1468229558850871302) (lf 2105537) (lf 747674506507878412)) (node (lf 1319055) (lf 1098999269451923604) (lf 3228009) (lf 8707800032884510294036)) (node (lf 91277957943850287122137102) (lf 1621357445551783976) (lf 105565599039546) (lf 828753594659766310)))) (node (node (node (node (lf 1138821) (lf 828755793683021866) (lf 1138821) (lf 1138821)) (lf 3959873587) (lf 1639378441600868452) (lf 138554572243056)) (node (node (lf 86321394720907) (lf 1062950674377801784) (lf 86321394720907) (lf 86321394720907)) (lf 9224227823600260169882) (lf 16846250203) (lf 666607514862911496)) (node (lf 172041) (lf 119860593516682) (lf 3227941) (lf 9002893890470824935436)) (node (lf 1035927981531660455) (lf 138553297944732) (lf 3383707) (lf 1062942977795899428))) (node (node (node (lf 9463472261) (lf 891813885987192880) (lf 9463472261) (lf 9463472261)) (lf 3422855189) (lf 16040943791) (lf 105014500835364)) (node (node (lf 13892706443) (lf 1062970465587101788) (lf 13892706443) (lf 13892706443)) (lf 1135012671898730652) (lf 141304224653533) (lf 1062924286098178056)) (node (lf 33537050976269) (lf 7583965263) (lf 3547567) (lf 6936741465019331723284)) (node (lf 57727649128485) (lf 7315726437) (lf 1277980) (lf 1062947375842476068))) (node (node (node (lf 11208417415) (lf 1098986069003108400) (lf 11208417415) (lf 11208417415)) (lf 101717107859607) (lf 132507124990160) (lf 105014501376038)) (node (lf 114909770817677) (lf 1153027620231151800) (lf 2056383) (lf 828737105206640648)) (node (lf 121508719730837) (lf 14698569875) (lf 3293521) (lf 6936804515414115024916)) (node (lf 102816082649227) (lf 7047274567) (lf 105564391079976) (lf 111057654333476))) (node (node (node (lf 5033517067) (lf 9002839868166017318962) (lf 5033517067) (lf 5033517067)) (lf 105565532897448) (lf 16980549861) (lf 891817741928415288)) (node (lf 14161207443) (lf 13893165191) (lf 3285391) (lf 1062926485121433612)) (node (lf 1564827) (lf 1720470) (lf 3178861) (lf 9003074038853966594068)) (node (lf 1071961176664260774) (lf 7315742763) (lf 113262583201856) (lf 1062940778772693030)))) (node (node (node (node (lf 1204363) (lf 882798992432857130) (lf 1204363) (lf 1204363)) (lf 133603213598867) (lf 1135039063399416036) (lf 105012755988492)) (node (node (lf 79174300680324) (lf 8117504244514963456060) (lf 79174300680324) (lf 79174300680324)) (lf 68723839311931) (lf 68727732084829) (lf 7231790284410349322248)) (node (lf 3959660571) (lf 44535523139655) (lf 3162407) (lf 846758097832935444)) (node (lf 1384489) (lf 876645) (lf 8855193839290336739344) (lf 107756703318052))) (node (node (node (lf 13221601413) (lf 1062950674377408560) (lf 13221601413) (lf 13221601413)) (lf 7852236857) (lf 8855513644349823500462) (lf 105015708942372)) (node (lf 7600842263877932630150) (lf 516155) (lf 139104127525053) (lf 801715503818473480)) (node (lf 10478164998020038606868) (lf 1513271052884099088) (lf 3260741) (lf 882786895388868628)) (node (lf 31339370061833) (lf 7852630117) (lf 113260167282716) (lf 936849882931986468))) (node (node (node (lf 2751602697) (lf 945870276460675120) (lf 2751602697) (lf 2751602697)) (lf 855784546461073558) (lf 7852679251) (lf 1098983323848310826)) (node (lf 936828446616682632) (lf 21744091205) (lf 1056893) (lf 990866691792273416)) (node (lf 8117414157133615939732) (lf 14161584277) (lf 3318163) (lf 7674692292762348781588)) (node (lf 128655344124075) (lf 16040911015) (lf 102266258800686) (lf 115455700910116))) (node (node (node (lf 13624254603) (lf 8707746006181656166450) (lf 13624254603) (lf 13624254603)) (lf 94905178124558541550600218) (lf 2097396) (lf 1062957277017636932)) (node (lf 7748434236364146507923) (lf 13356277897) (lf 3195149) (lf 828739301008605196)) (node (lf 855771900466610318) (lf 121510733439179) (lf 3375473) (lf 828753594659684388)) (node (lf 26941189333009) (lf 15906726091) (lf 1687630) (lf 9002812839971183280166)))) (node (node (node (node (lf 2483101701) (lf 882803388063301680) (lf 2483101701) (lf 2483101701)) (lf 133053390676114) (lf 138554573168868) (lf 1062954524816015372)) (node (node (lf 1171471) (lf 9003002003250161090620) (lf 1171471) (lf 1171471)) (lf 68723839311901) (lf 68727329235005) (lf 747672307484622856)) (node (lf 12550643867) (lf 131405532717255) (lf 3359023) (lf 81370840072212)) (node (lf 57727112241189) (lf 1594336947366314084) (lf 131951059927056) (lf 6979715108))) (node (node (node (lf 4764803079) (lf 990895278289027120) (lf 4764803079) (lf 4764803079)) (lf 4093943829) (lf 62129722499121) (lf 114362027737124)) (node (lf 44533509398541) (lf 1564855) (lf 9445872513899808129212) (lf 990866690986606600)) (node (lf 103914386186381) (lf 131955422773392) (lf 3211591) (lf 81370840170516)) (node (lf 101716168335497) (lf 6778560549) (lf 102265856147496) (lf 936852081955274788))) (node (node (node (lf 9731907717) (lf 1098992666072973360) (lf 9731907717) (lf 9731907717)) (lf 3825655849) (lf 16443662515) (lf 107764957872176)) (node (lf 1204243) (lf 178127595151364) (lf 2105597) (lf 666609713886167052)) (node (lf 221207) (lf 16443482261) (lf 3514795) (lf 9002893894868871446548)) (node (lf 1433647) (lf 13282160193960349040680) (lf 138550143057966) (lf 134148204068900))) (node (node (node (lf 13624500363) (lf 936846586007912498) (lf 13624500363) (lf 13624500363)) (lf 103916399583387) (lf 2097336) (lf 134153237332072)) (node (lf 10537312389) (lf 114362498449544) (lf 3490065) (lf 990868890009862156)) (node (lf 1315106069458231300) (lf 1126020867820241050) (lf 3277173) (lf 936839987327189028)) (node (lf 62125695688721) (lf 16846250187) (lf 131955220676686) (lf 882796793409601574))))) (node (node (node (node (node (lf 90117) (lf 990883184466690086) (lf 90117) (lf 90117)) (lf 11216124826914795094032) (lf 1639371844329750628) (lf 113262583201856)) (node (node (lf 1206980094371930122) (lf 9003074055346641010738) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 9224227824150620029098) (lf 16980599003) (lf 6789032397843495747592)) (node (lf 12282159239) (lf 1486246157188947978) (lf 3522847) (lf 9002812825677532119052)) (node (lf 96218610196615) (lf 16980353243) (lf 3219847) (lf 1098969576328445988))) (node (node (node (lf 2483200005) (lf 1098976173398310960) (lf 2483200005) (lf 2483200005)) (lf 4094058533) (lf 16175194319) (lf 882810540257738772)) (node (node (lf 11745239183) (lf 1098986069003403332) (lf 11745239183) (lf 11745239183)) (lf 139101174472861) (lf 139105067180221) (lf 936823494652755976)) (node (lf 14698111115) (lf 1071971074416623758) (lf 3375425) (lf 747678908983590932)) (node (lf 57727112241161) (lf 1990887) (lf 131951059927056) (lf 891810587452260388))) (node (node (node (lf 13355786375) (lf 936856480001851440) (lf 13355786375) (lf 13355786375)) (lf 65424767508519) (lf 141303419347153) (lf 860288695038050342)) (node (lf 114908697059469) (lf 11806492703664705568816) (lf 2105583) (lf 8707664918298619166728)) (node (lf 121506840682637) (lf 1794259) (lf 3490127) (lf 801722104512135188)) (node (lf 1400875) (lf 1892455) (lf 131952670539816) (lf 1062957271447273508))) (node (node (node (lf 1812045835) (lf 134148204068912) (lf 1812045835) (lf 1812045835)) (lf 12953526455) (lf 1675407238955417700) (lf 882810542271004722)) (node (lf 12013707411) (lf 179227241013254) (lf 17248952513) (lf 76969035464716)) (node (lf 1564833) (lf 134155184144532) (lf 3260777) (lf 9002947938064399990804)) (node (lf 131403384971431) (lf 1925227) (lf 1523770) (lf 882796790993518630)))) (node (node (node (node (lf 1204357) (lf 882798990016774186) (lf 1204357) (lf 1204357)) (lf 63225878470707) (lf 139104396091627) (lf 860264503768612872)) (node (node (lf 86321394720901) (lf 8117450201319434911804) (lf 86321394720901) (lf 86321394720901)) (lf 1548349) (lf 16846250171) (lf 6567707497755597504520)) (node (lf 466965) (lf 128656686538890) (lf 3260709) (lf 747678904554389524)) (node (lf 1035923583082487942) (lf 761937) (lf 3506559) (lf 97859890708516))) (node (node (node (lf 10000343173) (lf 909828284765110320) (lf 10000343173) (lf 10000343173)) (lf 7852154917) (lf 16040911055) (lf 105014769303588)) (node (node (lf 11745222791) (lf 1099008059235991656) (lf 11745222791) (lf 11745222791)) (lf 138551150198940) (lf 141304224653501) (lf 1098953083654012936)) (node (lf 51129237020685) (lf 5436465169) (lf 3178821) (lf 801722100888240148)) (node (lf 31338833158153) (lf 7852597349) (lf 119857237147676) (lf 1098976173398310948))) (node (node (node (lf 13355901063) (lf 936857579513495600) (lf 13355901063) (lf 13355901063)) (lf 100617327796375) (lf 140753663541456) (lf 1098983323579875366)) (node (lf 114909770817673) (lf 1153027620231151776) (lf 1958079) (lf 9002839845076273135624)) (node (lf 121508719730829) (lf 16443482323) (lf 3162451) (lf 9002839851673342902292)) (node (lf 129204361715851) (lf 7047274535) (lf 113260972589096) (lf 114356189265956))) (node (node (node (lf 9597722763) (lf 8117414167024857743410) (lf 9597722763) (lf 9597722763)) (lf 1531963) (lf 2072821) (lf 882810542942093372)) (node (lf 12013756563) (lf 1892551) (lf 3211529) (lf 747674507178983436)) (node (lf 1237135) (lf 1622166) (lf 3244397) (lf 765703198936973348)) (node (lf 1071961176664260750) (lf 7181262891) (lf 119859653066816) (lf 1098969576328527910)))) (node (node (node (node (lf 80273610948740) (lf 8707746001783609655338) (lf 80273610948740) (lf 80273610948740)) (lf 102266796662930) (lf 131957302051044) (lf 860278797688422412)) (node (node (lf 85771571798154) (lf 936852083566051388) (lf 85771571798154) (lf 85771571798154)) (lf 68723570860061) (lf 70926889558109) (lf 666607518621007880)) (node (lf 6107144219) (lf 12322920481182758518798) (lf 3211559) (lf 882786895388770324)) (node (lf 26940786663461) (lf 942181) (lf 95667175669776) (lf 108856349163556))) (node (node (node (lf 13221666949) (lf 1098979471933243440) (lf 13221666949) (lf 13221666949)) (lf 3825508373) (lf 1974385) (lf 105015977410596)) (node (lf 1187857) (lf 516143) (lf 9445872513900345131228) (lf 828737101985349640)) (node (lf 10478164998020038557708) (lf 16174948559) (lf 3293509) (lf 891794094777827348)) (node (lf 57728186064937) (lf 7315693637) (lf 131951865233436) (lf 101162049536036))) (node (node (node (lf 9740061023700435124228) (lf 990906273405468720) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1515577) (lf 7718199347) (lf 105015306240048)) (node (lf 936836693155233932) (lf 21743837188) (lf 8658067521) (lf 1062924286098735112)) (node (lf 8117414157133615939724) (lf 16443400341) (lf 3408225) (lf 846758100785922068)) (node (lf 128654538793098) (lf 15503777959) (lf 105564793733166) (lf 120953259130916))) (node (node (node (lf 11476787339) (lf 9002893911361545863218) (lf 11476787339) (lf 11476787339)) (lf 103916399648939) (lf 17181868216) (lf 1098986074036666436)) (node (lf 1220629) (lf 14027382921) (lf 3244301) (lf 846753699786522636)) (node (lf 10805813393) (lf 138003542139083) (lf 3457393) (lf 846767993437601828)) (node (lf 62125695688745) (lf 15906726059) (lf 1785946) (lf 7674674288259443916838)))) (node (node (node (node (lf 4630585349) (lf 891810587452260400) (lf 4630585349) (lf 4630585349)) (lf 1089973376620322962) (lf 7584210991) (lf 1098983321835044876)) (node (node (lf 3154255887) (lf 1062952873401057340) (lf 3154255887) (lf 3154255887)) (lf 8389107741) (lf 68726792364093) (lf 74770012209160)) (node (lf 14698127515) (lf 113813078204559) (lf 3244337) (lf 1062930883167944724)) (node (lf 31339370061863) (lf 1892581) (lf 138548129792016) (lf 129749620228132))) (node (node (node (lf 4765048839) (lf 103361072824368) (lf 4765048839) (lf 4765048839)) (lf 7852236837) (lf 62129454063665) (lf 12818645028)) (node (lf 44533509398537) (lf 1564847) (lf 9335178535360133824700) (lf 74773770403848)) (node (lf 121506572230797) (lf 1728595) (lf 3260743) (lf 1062930883168043028)) (node (lf 12349415590) (lf 16443613413) (lf 105564391079976) (lf 990895278289027108))) (node (node (node (lf 11342585993) (lf 120953259130928) (lf 11342585993) (lf 11342585993)) (lf 532537) (lf 16846315731) (lf 114354578513968)) (node (lf 5570207763) (lf 1876165) (lf 17249050865) (lf 6567707499954620760076)) (node (lf 1288063580033433614) (lf 16443285653) (lf 3162467) (lf 9002902902068126203924)) (node (lf 26941189349415) (lf 13282160193960349040680) (lf 105565330604086) (lf 1099008059235991588))) (node (node (node (lf 7453250302387237781643) (lf 9002947954557074407474) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 138001394393259) (lf 8389615675) (lf 1099008064269221996)) (node (lf 85771907383428) (lf 13289160840) (lf 3424537) (lf 76972793659404)) (node (lf 1368103) (lf 1810525) (lf 3342709) (lf 945847186716147748)) (node (lf 35737416572945) (lf 16846250155) (lf 131956025983066) (lf 8707745999584586399782))))) (node (node (node (node (node (lf 90119) (lf 1062940778773151782) (lf 90119) (lf 90119)) (lf 11216124835161333628944) (lf 1639378441600868458) (lf 131954281152576)) (node (node (lf 1206980094170578948) (lf 9002857885863061717048) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 9224227824150620029082) (lf 16980598971) (lf 9002641686692668473352)) (node (lf 1237127) (lf 129207314800843) (lf 3178789) (lf 882782499758440460)) (node (lf 127005338443943) (lf 14832853149) (lf 3416479) (lf 936842186350477348))) (node (node (node (lf 4630683653) (lf 846777889042399280) (lf 4630683653) (lf 4630683653)) (lf 4094058517) (lf 16175194287) (lf 105013293416468)) (node (node (lf 13892722831) (lf 1098992666073170000) (lf 13892722831) (lf 13892722831)) (lf 105565801365660) (lf 141304224719085) (lf 990866690986508296)) (node (lf 14698373275) (lf 1071970524325265550) (lf 3473729) (lf 9002758786880050085908)) (node (lf 31339370061861) (lf 1990891) (lf 92369446043676) (lf 990889780730806308))) (node (node (node (lf 11208351879) (lf 107759119401008) (lf 11208351879) (lf 11208351879)) (lf 101717107957927) (lf 1153054011731837136) (lf 860290894061338662)) (node (lf 88520417976457) (lf 106115557171361) (lf 2105535) (lf 9002812823478508863496)) (node (lf 103914386137229) (lf 1990867) (lf 3539279) (lf 8707664924895688933396)) (node (lf 1342130966160039946) (lf 7449944167) (lf 138549740404776) (lf 1098986069003108388))) (node (node (node (lf 2885787659) (lf 1099008059235991600) (lf 2885787659) (lf 2885787659)) (lf 12416639145) (lf 16980549875) (lf 105015306682418)) (node (lf 14161191059) (lf 1695943) (lf 3187075) (lf 936825693676011532)) (node (lf 1269911) (lf 14161600663) (lf 3309929) (lf 1062930883168501780)) (node (lf 131403384938639) (lf 8255283307) (lf 131953878499386) (lf 936839987327270950)))) (node (node (node (node (lf 1138823) (lf 936842186350526506) (lf 1138823) (lf 1138823)) (lf 102816619585683) (lf 139104396091621) (lf 882810539452432392)) (node (node (lf 702640716170477700) (lf 7674737350748855124028) (lf 702640716170477700) (lf 702640716170477700)) (lf 4362575931) (lf 16846119099) (lf 6789068426640514777096)) (node (lf 466953) (lf 128657491845258) (lf 3309861) (lf 81367081975828)) (node (lf 1035927981128999046) (lf 193522637176912) (lf 92368640737296) (lf 101158828245028))) (node (node (node (lf 13221568645) (lf 936849882931986480) (lf 13221568645) (lf 13221568645)) (lf 7852154901) (lf 16040911023) (lf 12818186276)) (node (lf 13892706439) (lf 138551351550108) (lf 139104664527069) (lf 747672308155727880)) (node (lf 51131384569877) (lf 62127843434513) (lf 3195205) (lf 828743699055116308)) (node (lf 57728185999397) (lf 7047258181) (lf 131951865233436) (lf 846777889042399268))) (node (node (node (lf 13356032135) (lf 1062958370958917680) (lf 13356032135) (lf 13356032135)) (lf 855785096552530070) (lf 140753663525072) (lf 860288695306485802)) (node (lf 720655664502898824) (lf 1153027620231119008) (lf 140754267521214) (lf 9002893888271801679880)) (node (lf 6936696433977169445004) (lf 14832787605) (lf 3277139) (lf 7231970434992514236436)) (node (lf 129205167022219) (lf 6912794663) (lf 131952670539816) (lf 1062963868517138468))) (node (node (node (lf 10403029131) (lf 9002857882564526833714) (lf 10403029131) (lf 10403029131)) (lf 33539064487979) (lf 2007269) (lf 107759119401023)) (node (lf 14161240211) (lf 1630343) (lf 3293449) (lf 747674510937079820)) (node (lf 1564823) (lf 1794139) (lf 3342701) (lf 91262686642212)) (node (lf 1071961176664227982) (lf 16040960235) (lf 131954281152576) (lf 7231925408891845099558)))) (node (node (node (node (lf 872488965) (lf 828760191729549360) (lf 872488965) (lf 872488965)) (lf 133053390700723) (lf 138554573168874) (lf 860288693293219852)) (node (node (lf 85771370446980) (lf 8707800054874742849596) (lf 85771370446980) (lf 85771370446980)) (lf 4362575901) (lf 68727329366109) (lf 8707529810309797806088)) (node (lf 10537361555) (lf 12322920480632667160590) (lf 3162411) (lf 891794094777729044)) (node (lf 31338833174565) (lf 876647) (lf 105562780467216) (lf 114354578391076))) (node (node (node (lf 882786900221427845) (lf 882808885621522480) (lf 882786900221427845) (lf 882786900221427845)) (lf 7852204069) (lf 62129722695761) (lf 107764957872164)) (node (lf 26939175837705) (lf 1581247) (lf 9445872513900345131196) (lf 846751500763267080)) (node (lf 86322065875085) (lf 14027448465) (lf 3342661) (lf 936830091722620948)) (node (lf 57727649128457) (lf 7315693605) (lf 95668786282536) (lf 1062950674377408548))) (node (node (node (lf 92918464454791) (lf 114356189265968) (lf 92918464454791) (lf 92918464454791)) (lf 466999) (lf 16846332147) (lf 105015708942384)) (node (lf 936836693155233928) (lf 178127595151364) (lf 1056881) (lf 1098953083654569992)) (node (lf 8117414155484147122316) (lf 16443482309) (lf 3440993) (lf 8707709960891962720276)) (node (lf 128655344099466) (lf 130857387475110) (lf 1425454) (lf 1098999263142838308))) (node (node (node (lf 11476885643) (lf 9002902918560800620594) (lf 11476885643) (lf 11476885643)) (lf 103916399648923) (lf 17181868216) (lf 1098989372571549770)) (node (lf 237589) (lf 14027366537) (lf 3293453) (lf 882782497342357516)) (node (lf 12953329821) (lf 138003407855819) (lf 3482023) (lf 882796790993436708)) (node (lf 35737416622097) (lf 16040943819) (lf 1966192) (lf 828753597881057318)))) (node (node (node (node (lf 1409392645) (lf 936846584397054000) (lf 1409392645) (lf 1409392645)) (lf 4094107699) (lf 7449731119) (lf 105013292859412)) (node (node (lf 5301985295) (lf 936856481612562500) (lf 5301985295) (lf 5301985295)) (lf 106115557187741) (lf 139105067245805) (lf 801715503818375176)) (node (lf 12550627475) (lf 1071971074416656582) (lf 3359035) (lf 1098959680723779604)) (node (lf 26940786663433) (lf 1925349) (lf 100065222246416) (lf 134148203610148))) (node (node (node (lf 9597689991) (lf 1062952873400696880) (lf 9597689991) (lf 9597689991)) (lf 7852236821) (lf 111225898279995991998988336) (lf 134153237332004)) (node (lf 10035389090457605750796) (lf 70922862534705) (lf 9445872510601273245884) (lf 1062924286098276360)) (node (lf 88521223348365) (lf 185825116242003) (lf 3293511) (lf 1098959680723877908)) (node (lf 11342758024) (lf 15906676933) (lf 1376296) (lf 103361072824356))) (node (node (node (lf 756683911430455428) (lf 1062970465587003440) (lf 756683911430455428) (lf 756683911430455428)) (lf 466985) (lf 16846315699) (lf 114362027737136)) (node (lf 5570453523) (lf 1613957) (lf 17249050817) (lf 6936642381429482881036)) (node (lf 1319067) (lf 134155184259268) (lf 3178857) (lf 9002920916466635718676)) (node (lf 61026184060967) (lf 1621353597059760168) (lf 1490998) (lf 765703203097755686))) (node (node (node (lf 1155085) (lf 9003001997752602951730) (lf 1155085) (lf 1155085)) (lf 138001394393243) (lf 8255135803) (lf 5460866824533992112136)) (node (lf 450583) (lf 13960265864) (lf 3391773) (lf 1062926485121531916)) (node (lf 10847144907794660253702) (lf 8389369947) (lf 3252619) (lf 990883183660941348)) (node (lf 62126769446953) (lf 15772246187) (lf 138553095848026) (lf 9002893904764476096550))))) (node (node (node (node (node (lf 1106053) (lf 1098969576328986662) (lf 1106053) (lf 1106053)) (lf 1466419) (lf 1639378441399517284) (lf 138552290541646)) (node (node (lf 1206980094371930116) (lf 9002893914660080746552) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 9224227824150619963546) (lf 16846315707) (lf 666607514057605128)) (node (lf 1499287) (lf 128657491869899) (lf 3195173) (lf 8707745985290935238668)) (node (lf 819750800968704134) (lf 16980353181) (lf 3359103) (lf 93465468026916))) (node (node (node (lf 4630814725) (lf 882806686598234160) (lf 4630814725) (lf 4630814725)) (lf 7852236851) (lf 16040943823) (lf 1098983322371915796)) (node (node (lf 11745222795) (lf 9003074071839315427408) (lf 11745222795) (lf 11745222795)) (lf 138551351550138) (lf 141304224719037) (lf 74773770305544)) (node (lf 1286173) (lf 1712209) (lf 3506497) (lf 765693303735009300)) (node (lf 26940786647049) (lf 133056612319460) (lf 105563585773596) (lf 97863514603556))) (node (node (node (lf 13355835527) (lf 1062957271447273520) (lf 13355835527) (lf 13355835527)) (lf 101717107957911) (lf 140753663541484) (lf 909832139229970470)) (node (lf 114908697043081) (lf 141300197728441) (lf 2056431) (lf 7674674271766769500168)) (node (lf 121506572181645) (lf 1728659) (lf 3211601) (lf 9002812830075578630164)) (node (lf 1342130966965346314) (lf 7986815079) (lf 100066832859176) (lf 1098987168514752548))) (node (node (node (lf 5033271307) (lf 6936804531906789441586) (lf 5033271307) (lf 5033271307)) (lf 12953526441) (lf 2007283) (lf 1098983324385181746)) (node (lf 12013723795) (lf 15503843527) (lf 3219847) (lf 76972793561100)) (node (lf 1269903) (lf 1720518) (lf 3342697) (lf 1098959680724336660)) (node (lf 855780147877691534) (lf 7315742795) (lf 1572928) (lf 91266444820518)))) (node (node (node (node (lf 1204359) (lf 9002812842170206535722) (lf 1204359) (lf 1204359)) (lf 133603213631667) (lf 1135039063399416036) (lf 1062954524547579912)) (node (node (lf 702640716170477700) (lf 7748569363040101335100) (lf 702640716170477700) (lf 702640716170477700)) (lf 35738222026781) (lf 9298289549712696230074) (lf 6936642379230459625480)) (node (lf 1261038683465875464) (lf 1695823) (lf 3326245) (lf 801722100888141844)) (node (lf 1035927981531652230) (lf 843877) (lf 92368640737296) (lf 103358119936036))) (node (node (node (lf 10000375941) (lf 101162049536048) (lf 10000375941) (lf 10000375941)) (lf 4094107685) (lf 16040714415) (lf 105015306240036)) (node (lf 13892968591) (lf 532543) (lf 139104664527037) (lf 747672311913824264)) (node (lf 51131384569869) (lf 7583965201) (lf 3227973) (lf 846758097833033748)) (node (lf 57727112224777) (lf 7047258149) (lf 138548935098396) (lf 891813885987192868))) (node (node (node (lf 1122313) (lf 1098987168514752560) (lf 1122313) (lf 1122313)) (lf 855785096552431766) (lf 1990771) (lf 882810541734133802)) (node (lf 7674566190327676371080) (lf 1613893) (lf 8658067569) (lf 936823496263729160)) (node (lf 8117288054694580748428) (lf 16443400389) (lf 3391835) (lf 7305757411287486660628)) (node (lf 102266259726474) (lf 16040911047) (lf 100067235512366) (lf 1098992666072973348))) (node (node (node (lf 11476770955) (lf 882803390479368242) (lf 11476770955) (lf 11476770955)) (lf 94905178124558541550665754) (lf 17248985273) (lf 107764958167108)) (node (lf 14161436819) (lf 14027382981) (lf 3178765) (lf 801717702841729036)) (node (lf 1564815) (lf 12765696388745191374874) (lf 3285391) (lf 801731996492808228)) (node (lf 35737416622121) (lf 16846266603) (lf 138551351017536) (lf 801732000116785190)))) (node (node (node (node (lf 1409359877) (lf 846774590507466800) (lf 1409359877) (lf 1409359877)) (lf 133053122240658) (lf 138554371817700) (lf 882810539720867852)) (node (node (lf 85771571798148) (lf 9002947960054632546364) (lf 85771571798148) (lf 85771571798148)) (lf 8389140541) (lf 68727329366077) (lf 9002677715489687502856)) (node (lf 10537361547) (lf 114912858300615) (lf 3195179) (lf 936830091722522644)) (node (lf 22542605918217) (lf 942183) (lf 1179664) (lf 120952453464100))) (node (node (node (lf 2617319431) (lf 936852081955274800) (lf 2617319431) (lf 2617319431)) (lf 7852204053) (lf 62129722695729) (lf 108864469516324)) (node (lf 44531361882121) (lf 1564859) (lf 9445872513900345000124) (lf 936823494652854280)) (node (lf 103914386186389) (lf 16174948497) (lf 3162439) (lf 990873288056373268)) (node (lf 57728185999369) (lf 7852564517) (lf 100066832859176) (lf 1098979471933243428))) (node (node (node (lf 9731907719) (lf 1062963868517138480) (lf 9731907719) (lf 9731907719)) (lf 4362543159) (lf 16443662547) (lf 105015977410608)) (node (lf 936836693155217544) (lf 178127595151364) (lf 1056833) (lf 666609713080860684)) (node (lf 8117414157133615890572) (lf 14832672917) (lf 3490145) (lf 9002857866071852417044)) (node (lf 1053944579064422538) (lf 1621357445551800420) (lf 131953073193006) (lf 129749620686884))) (node (node (node (lf 13624369291) (lf 9002920932959310135346) (lf 13624369291) (lf 13624369291)) (lf 138001394393267) (lf 1999032) (lf 1098993770618060882)) (node (lf 10537312403) (lf 13960265924) (lf 3326221) (lf 936825693676109836)) (node (lf 12953329809) (lf 138003407790235) (lf 3195253) (lf 909818389160312868)) (node (lf 62126769446959) (lf 16040943787) (lf 2064508) (lf 846767996390572070)))) (node (node (node (node (lf 2483134469) (lf 97863514603568) (lf 2483134469) (lf 2483134469)) (lf 3825623077) (lf 16175194347) (lf 860278798225293332)) (node (node (lf 9731956875) (lf 8707800059272789360708) (lf 9731956875) (lf 9731956875)) (lf 139101174472891) (lf 139105067245757) (lf 828737101985251336)) (node (lf 14698111123) (lf 936862535504150670) (lf 3506491) (lf 747678905225494548)) (node (lf 57727649128487) (lf 1990885) (lf 105562780467216) (lf 828760191729549348))) (node (node (node (lf 10134560903) (lf 1098981670956531760) (lf 10134560903) (lf 10134560903)) (lf 7852040213) (lf 111225898279995991730552880) (lf 860280998456541222)) (node (lf 10035389090457605750792) (lf 11806492703664705601592) (lf 14093889000144529899582) (lf 1098953083654111240)) (node (lf 103914654638229) (lf 185825116184594) (lf 3162443) (lf 6936777493816350752788)) (node (lf 101166412513416) (lf 16443547845) (lf 113260972589096) (lf 1098981670956531748))) (node (node (node (lf 1138699) (lf 1098999263142838320) (lf 1138699) (lf 1138699)) (lf 4362543145) (lf 16309182643) (lf 12818645040)) (node (lf 10134659219) (lf 1630279) (lf 2105585) (lf 9002677717688710758412)) (node (lf 1319063) (lf 134154513055892) (lf 3211625) (lf 936830093333495828)) (node (lf 91277957943850287122169870) (lf 1621357445551800360) (lf 131953610063926) (lf 801731996492890150))) (node (node (node (lf 9887580933094851559428) (lf 1062947375842918450) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 138001260109995) (lf 16980599027) (lf 630578717038575624)) (node (lf 12282159251) (lf 13960249480) (lf 3490077) (lf 1098955282677366796)) (node (lf 10847144912192706764806) (lf 6241869853) (lf 3449251) (lf 91266444738596)) (node (lf 62125695639569) (lf 1941613) (lf 105565330604086) (lf 909818391173873702))))))
set_option maxRecDepth 524288 in
private def p15118 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x192c11f862892cb0ae415d89638082061a21ec41b0879258601382d1119b23340bc495f88ba133223dc09f0142004a137c11108f609ba4aec1770d93099c36446d390c21b4c0d387d6835706ac3cc495b87720b5a364c4e111d5182630486c90f66069c41746c9836a06bc3c646098d661b240d4869e8c0f181c19486088bfb10541b545ab8b5617f41bf85ae8b570df41c085aa92b30e840ea40e981da03a40b8495786860d9a4aac007001a02524a9c2b7023205c2174c0ad08460ba2125c119050d083e107824a92a301bc4a7494192820b524a7c3f303a515c608c89048a0314042b8494d86860da20acc3fb03a9043e0ac810e826303d4098443d83f210f227fc4ff0261252e11586be9293038c1094947820e0daa28fc00f01f513fe27f851e830306040f6816b049d25160578586928713dc29a494187ba24fe273852c897f00ac25f8012927b059c06a42e985d20c8a2a7c54f0aa524ee27f85269273109426d844a822f022c4794115822a045c00948ff82ee23fa125c24b042d15c62b8843c82a3045407b8150926f05d449ac4e3059524ce1ee893189ce141a268c38109a20e3248ac4c7050d239e1f981d091bf138c22548d1810a0f7427384f0919b143c29a4313813a0c4a160c32f04020b02463c0a101a909c623e827091870b9418f48bd814614fa160c4d70aae0b0245dc03d00b9162626b85888b1701c404a458984be0afa2c3c42f0a7d16160d187988b0705d447544bf807a00fc0b8415b82b612fa2c0c00d00b915f6172836a8af303bc22f82188aeb00bc4634539875614e22b9c01911bd15be00e88bc8ab30ec446842af855e239a269c2af09a5035e1f580d68aa3058c45d45438052230a25bc4d9096d14a61d788cc85870abc16141e18566078215fc2af057d0ac629482b082b715640ad44ff8ab213fa290c5590a8513e62ac84f88a1f148428744f78a4213da2a4c5510a9113d62a884f48ab715d42b9454f8b0a153a280c5890a0114762c4851c8a9715bc2bc451b8afa146a279c57d09e5151e2c18546873316041cc45038b02152a25fc58b097d14062c384be8733156c1cc415b8a02056a158c50302b509be158826e84e30ac41384905856e245247bc3d311ed24061f58904917305dc480457f857622e20f4c2bb03d1093e15c824e84a30ae41284289856e0a22141c2b705050a0615b8280849b0ae412642c9856a0b22151c175054513ee2bf84fa83d7061c0c683d103d524be3ce84950f2d24b62128446925705d41654929808a1cdc0c5440b881610341d347378156029c00946f98e6e20e409486f8924f108420f83a6924b0104491c02b00b92486442836a850b0adc142491f8082017248ec9171231246e007805c923301040c6491787a2133248ac485050913b62b2855109d90a1e15b828692270adc242828692230ff403c81d483db0aec0f644ef89de071a487c3ad07b924362168429074d071e03281c692170eb416b44ef8a2a13ba484c72d02121aca483c4c108f10b6601082d8920b01a40e342d987660b62299c5510a65240e1d083a3091d22161e9888483bf106c15981f90136077a480c0a301a50a8e15188ff89ba0b2a269c4d3057d23f628a850488ff11fc26c84cc81af01a40e240d181ae058406848fb89d614b247cc01b05a923de122888491eb046c08b830891e71054009811502e1168619783290b4114662c4851891e31c340cb871e89fb154c240c58509f911fe240847f074d23be1bf85f2812f05dc05180d48127024c004809691db01c418542cd856a138413182cc91d70ad416648b1815e22c2474c0710619239e1618557871a149c2ac855691cb05dc06a48e3856e123426644b788d612da2ffc45f01de085a0abc0a302ee03320aac15502ba055a12cc25f04b217fa470c3cd00760b8a46fc19711bb05e446dc0530a0e13ae2c184ea91b300bc07d48d7805e051407d48d58ad61422469c1af02f1234624a8406919f052c04b48cd835205e2465c3e70805232624b8404918f230c0a288b301820232462c52f0ad715f42b548c38282031404648c1827205c245fc10706d122f609580869177057c12748b9884a07b2204c48306f1101620483910809113645980fa88931124261844c916f0ff403c830a916b0e541ed48b381c2037c0b848b1885e0c82457c2bb085e07b229fc2bb03d512f62178324897712ec26084bc8a27000c289453d8aa214f229bc5810a7d13962728536915b00042a0c3cb02f914562c085148a2f145c2a0454d80060fa40e244e989d215322afc00107920b82273c4e70abd14e61ee839708c5145e27385388a270f9c18041e78576079a288c5130b06145a20cc5810a211056080810500250e7620c839d0829040e08180ff00250b2e15a82ca9113046c1bc4885809a0632160c2af058121a607182168f5b10ec21c88888f3f038c118c459042d08be08b811b0619083e1d1820f031d088611787ad04421efc10f886c845f1e7c118821d045e1eaa433c4c5098204641424221844208d43d047b78f1e08ac40b47ad8f5a1e7e3db822704761e7a3dbc7b7044621a23d6c7ad10ce08ac442489b913610e421a883a913720f421d889a90ff22b4410843b10fd22b621c8435103d1b5e022804902e119f6456867d002a006436b467d915a1a1c00f867c915b005c00e80230cfd) (q (ReplayFast.packedGroup 6 0x170c2cc81f10bad1e8e4f985c313b616620d9c1b303361dfa38ac7c70e2a08b43d14a0b80e20242504c57904a1281e026818a8d331a640cf86a6914f012450348a58d161aaa08dc12502360aaa3b2c8a5086e229a3b0c437113d1d7e3af843b08721d923afc761086e1d7a321c0070c85281626184788bb7095412d85da8a2328140f981ff0b2505f6288817c940f09240c64a058b1a07e42da4a01940a10e45004a058fae10ec3e64a0380da04e404a4a01886e1f2a4ffc5e70d4307dc2ea4017802e1a8213cc27903a927f607381708b7716ec0fb81fd0b6916ee2dd81f30ba527ee0b580cc89db13b402949f982ee23aa4fbc42f067127d61008596810f021c0fc81f70b29021e2e982010b25020e26184708007021c001808291f7006c47d45f9865617e24f9c9f30b2a07f42c649f383fe08042dd48fb80a623ec47c49f18bce17d40fe85bc83cf028c0f349ef83ea175a4f6c0a302e603524f5c06f0121178e2fb85e30522179a4f4c15d02ce03324f3c0e7042d2796143824b024202524f1c0c7005202420a6c173029927861ca862893bf0f2c1ed855d0aca106429988ad05a924fe49f82d493bb05cc06649db83f617b24ecc1f907b525061d689408aeb00442ba49d7803e19d24d9c3b1136518361d4860c93ab008416a4975835225d24e9c3b912c1083e024820e923b259448e49d1803e05e230bc3a90c2d234e00c88d284df0a4c13749cf89ae0afa174c33305d127360ae816701a5272e15382ad02320a222c5c0310b15272630481a503661a9a1b8c371061922261c28888938f01bc035853e91130d0c4444315846608dc3554047808e05c20dbc609035706c40db81aa813b027420e83148e831d0411582290eb51d063a0823f10e91d0e4e38881047e1d0a4e3c22b04521d9a4e2c0a502e1270e21383a6855f135c15749c180de07524dfc4d908e126f622c862e937706e448c49b980de074a28bc3af0352145a4dbc9b1012926d610b82889367125423145598ab2231416c49b1802203ea2b9c0370ae526be07180fa935b007c29449a38622268a4d5c3cb006e068c0be48d3875e234a4d4c3af02f1269e1f981d4934b1164071821893030eec25789808c83116432049a380760f34170498f8736263a4d0c4590431267e1f8830683af0f9c1d981d6933b137c23c499b85a224fe49f83da8d3b00ec0be468b8d1608ac11686868d171a2c11f869c865b019c1f3832c933309cc488499784e60914109498d89be11c24c0c3f3082d25b61f9841292b70e8c0c6467b87e20c2a33cc3a1031519de1fe830c8ceb0ea430b8665926205e2330c1b50f39194603380808c8309cc10c463d917e085a319c3c907b918be12282168c4b004404a4623832605e230fc02712b5114e10e862301b20ee401382d70a6a143c30f822908a5188e10e80d90cc608a43114611856e0ad44b64341895e184206ec0dd0681187e1dc8027055205e40cc862488a70ee401382a905ae14d42878179033219921a0c4530681187621b866e8c230eec203c3f1082d087606c821d0c6218d415482b9056a09a40c8898d0c760f2c48785650a660b421b0c3e9080d087631786110216187415b82b5043a187c31940d981b2184432082b70572252410a84590c7a0adc15a82a502960d8231ec63d0c3a08f43194621883205f206cc20701b20ee41db89808c37002c0088090889f003404843998016004404741d785ae231420140d983ae036431288e9047e19e20ebc2b70572252206cc2b7057225244cb80d9004e0b5c29a850f0a52188206cc997004e0aa41e58641056e0ae415d823f0426085406c8011089e0e9422c81d70c36194433b83990a5219821ccc5050a060e641a083e907d60db433d86450ce9265e10382b7057225244c08995847e188a2acc3e90ab1264e46a84028c2f0f24306c43507b5145e21d83da8a270c4428985170abd182e305801b002a185a305c60d0042182a4c8c3c907b5263e1d084168c8f074432381ce931b26341d783ad0c69263633783b90c75262e2da81f50b750f6627383d891db0fc447649898456198a4c3c2b705720aec4c2c21504260e8c4c1c00f031d260615b82b90ce6184c331497f80ca020229ec3e908050b8e1e482e30aca0f72171c3c9007214f4171497b879200e400c897b02f125f61fe807903ad25ee28284e505c525e649883da92ef02e42d1430187d60c02154c2a912cf192c0b6836a91d30adc15c861291cf24cc0bc464b85720aec324c3d3009a063a323c3a1001a063a322c3f111d1190e006808e865b141428685090a6e13d42b5830101020cb42014317862e22da320c2b7057203bc22f821a8c7f0adc15d88e68c530ea421b84028c3f0514152461388b20852154c2a90c5102160328084838f0fa40e342a98c8606444b386410452088c115861f0c8a192c32483af05520514309801f02f218fc279c4f30a110aa615b82b5055118fe15b82bb024e0514309808500be0194033863f0c8e0ff40eb420b84160e624bac50709ce14242b583af086e22d42014973898a11e24b8c3c9121d25be22980dd067d259e15b82b9042a252422c861f047e192a321c64312ce1902321c62905720ad4321496d895e0a9a4b5c2b9056a09a24b4c4c508e1190e10f8642855311ac154464384d2190a4b3c2b7057208544a484590c3e) (ReplayFast.packedGroup 6 0x2520e8c52d0a5e139c2b589e107b501ce4d381d100e607b21b7c9c7147d0af619586c88487028c0f6424187e627020eec337149105fe23e836e82b719fc2384063904608a439e4061940e142428d850d09ea141420c801f017210e40408203040a07dc002806100c6077415e839507ca05fc120824302b5177e18685df0cf10e4600a839086e70fe41b9830c8bbf19dc4a283088a9f0bd4362438d845608ec11f873e86ff0dfc114823910d90dfe3ab82230e8d0dbe1bf838d0a9e0dba2ecc1af141917464d088e913f915361da819303b610e42a645cf806e02d447d421b92be086a2b4c7bd02921c62264c02b14a112ce116879c87c7098c23c438787e20c32148c1ed0b750a3623d80d2841722fc4424209924e111a0fbc3b51326281a096c2090cb20a440fb82b7057604b40e883a50572073c008821b0cc60a3433883e30552132c262866f088e0f2c31483a90bbe179410585688523196414686710c3a0ad414684cb098a111c2f6420985761752096c28d0cb2193c09682910cd60ae415d85cf056e17441c382090cc50e1e26482b7098a0ad447482a7054a0e1c259429185760adc2e882b50ba61324262828b052209b42ec866311d212d2146c659056e0aec15a86350c7e04b42e9828d0ba118d633586350c2219cc4ca82b7057225244c4412d8552076c327412b82561b6409686f2872302d4508417d80ca25ec1c8838f02fa07124bdc1790c4214141ca851503891a161d781af12f5188631081788d03138c223467f88da2722216c2bb085a1332091c6810d0a08ac33f411f8246047a52bc02914ad0496092848d050904ce12d813294bf11cc22b816d06d1047e08f8012936300244d84a5d814a0c8a52dc0770619023e0188071011d29661d08412888b137c2224a5780e2004a52ac06f0025294e0358071064129460728012949f021c0f6894e8c470ee431142c187020a64160438d89aa0e32526c46508d2270a525c2b9099929262128a328cef01e433b4a478dae063a0acc27b02b129164af821488b7116c266447388aa1332144c4850511102e26f840b08ca11ca521c2e50afa05ac1914a4185ca0bf23f3c4e113f11f8623289be83431f843f381ad03421db251fc0130e6e01040f647f5832606943fa47e1905e1f843c64a3d898e13042234a09820e251c45f8571141128ee26084709473226c41b4a3389be112a508c039086e0ea40da8a10825704ac097872e8d77078c519420f81ce083a34cc4410d3110761dc86ba862710741894a07876a27422b8c3d3140d0a861508570946f097c2f347e78fce06543cc47e183321f82462c8c505a11fa60cc87e8946b17c419485f48d93164c3644a3380821612375c6fb03321baa2e5c5cb0b991b263ca885503321f922e4c0a3019913f61e88188832f13f40cb45c78b92095c2e346af8d7a06bc3cd45cb8652172a180c06906011a661de86c889fb13f4357869894630edc4324a2f875e22aa514c4cb098e004c514890c8d770ecc1d687d68d5b0ebc1da83b9114116161e8818a832f065c35d86ad0d35065e0cb85850ed9065e0d781970fcd28b635d81ad0d35189600586248d5b06bc0cc86ac943f078c50f4a2b80461a42514c0e908c1033e0af816b019d289e4a68388826703d40994a25838209240de4a23887610e44554a1d84721d8a1ccc39911b118161978604942f285c4e145518aa223aa507c4cb01ce283a44ac895086e224a3d4c7db0e371c6c11687a88e8b08ac3a248dd803223724fdc049143924ee1a38368857f057c4fd40d582be0352099c295057e24ec09946038c0a0ca43014a1d8996131c2618a1c94430fd4185406d80da01ac0b8427581d609d41094a1f87ee074a50ec917031d24f60ae893c93ff057c4ff4087810e1f2e3e58a1c8a4314842934087810e17d20fac1f50b2d0afe14a82be943b108420f87c7074d03560b580d493ff05ac069429382ba0b2a043c80113fe2004043895d0525286e23589be94330b941b3441187da104227fc3f713710a4e2de81f30ba909be1378293022213fa46dc01911b6234a364c3ed0825021e2198801010e1b242884a1785ca0d124e1c42b1385285614d85a68f97130c3e54a138f8e130c23889c988ce0e9a4c5c10704a222fc22f83a69003130c3e387cb121907fe2de85f503fe165a3e5c46708e10d161a283668da327240d886088d5f06a40c986ae8d4b1a940d486d08b2b05cc23d89528b27164c3e581931001164e0d4819f0ef113f60da819d034e1dfa0fac5e703ea17520f8c0f509f907be0f8898b0b2a07bc2c9498b8b1a07c64c581fb03e2174a4f9c10704a12296452859693df069c38c48a583e2175227ec29b09f91d0e1bf85c08e83098c23946c18e861d0436087d88d171a2c45249cf80860c7a360c22d047e1e9a353c6a704561b02367c6cf036a06a435146cf8f96069c367455789ae155c4e747418e861c6238ac7410e29175e043859913de17b22ddc9f30b7617b40f785d6942313b44c84a0f81d605c2506c01911a600e446d46c984ce2812310c6210a091a7613381c08adb05d4364454d87d2100c2b4856d0a2a143c2a68178879b0f3434e44d38532134a4f9c5bb0b8513ce00f800309e605e234ac69504521b0a345c68b0d2e08a436249db8d2608a436047c788da020a27ec38109a213f409945118a22))) (q (q (ReplayFast.packedGroup 6 0x75c179844904da0a44502804308ee221410c8013020624ea148c2f3037628140eb8449052205ac49d8060851b0d1c080426d80b21e8a10cc009002201841e98571125214fc0e5867e84231ab420e87c307521f02102c46508d20e9a0ebc4e108f107465008961038b071421d8760838b227421c88a0828713841f140dd81d20374069411d9136225204ec00b00b901860018061013a0eb408e843b02860744168414380c2047421d809d075a000c0a1878107960f6c2b2853313aa1ba406e878903b6277a0a1c061013a04ee013861f0a6a143c294411d80c202741d6800305e604743e68027119a242a08ec3ad00060bcc21b811d0ef20f2c1ed855d0aca145420c853301ae1e1406e89d50dc904761d68960813b0184179844900060bc404e889f0876047440980dd0e0e02e42e6805b0b4504be28b89311359047603082f1013a1fec1e582f3113e000c0ed87c30d5a145c2ae85670832143c456817881bb010c0148a5481af076c1f48541000a071204ec2f300c210dc039406180060bcc17882df01ae1ab406e8961113a1fe433688a10e0a02e421c8061003e281c279850d0a120cb42a4851b0ad60cc41018205080a027429084d281bb0bc406b800305e6010c014801300de037444e87f91142153440840dd8d5a258206bc2f3089228042fa4073889217d2001c2f305e2010c00184490b26193c20e80730872035c06e819305a214bc2b5811d004a04bc09d802900b225dc373413b80e610740eb853d0c6a1e1c03c8012825f0bc408e82f30b26035c06e819307161f4c079812f069604060808368825f0d1c1af411d85e2193c1798593000601cc20e80d701ba064c168852f0ad614ac28184390e3200ac1c587d3069a1f4408e80e312de1e9a08ec71906b21f64464856901f5037606b81910efe11f4178864f000601cc17985930c3e10e420e852f0ad614f43ee85950fee100c1f3863500f2010c06e87230056132400980df06d1037611489990fdd035e179859305e2193c001841d00e610e4168852d0a5e139c2b589e107ad01ce039819f03521e02039c7d703262012034c4df0106112a001c0690602067c00180730f0e076c04381e90ba901ce014804312a201bc120801300e6035c08e80dd03da24143e38211121901ce021802900de004c12089510c760bc42a182730aea01cc06e81ed095e1f1c514407392a2028c467898106c5000e034819f06020bcc2c9800307161f4a001c069033e0c04179859305e2193c373802105a614ac281853509ee000c3de831b0f0e01cc004802b134e09cc4c086c080e701a40cf830105e6164c178864f0dce0084169853509ee02e402180730253004c02f808081bb07b42bf87c7082101ce034819f06020bcc2c982f10c9e1b9c01082d30a56140c29a84f700061ef405c801100e6020418d80670f0e18d41f9837113020d7a039c0110dce164c07280e30fa21e9c06e836d01720084040831b00ce1e1c31a83f30619000e05c80210086020418d800300be019c3c3812f025218d41f987d30e320dc401586770fa2004c1b680e301ba1e9a034c30105e2193c17985930322010c3bf83ad08760b4429585350a6214b428a853709ee152c273854700e61dcc034878307ae0e5c2318227047a12643b7870b0efa00ac071805d135e11ec0b9814701a501a63b9877f05e6164c21d82f10c9e01a43b5813b0dc2008405c80810662019c18788b70c6904ee021802912a201bc527801301af028c30d406985e2193c17985930322010c18d86e1005201a4059805c80d31dfc21d8331061e0e2c476877d0c6a12b403480d707d6240418181d904d609b41b6876f0712116409d81430432174400880c1016101ce178864f06021dfc1d682d10a6a13dc295851505e6164c039876b051a12c425783410c6a240413582ab0716052c3be428d860201cc146876a89631b8418dc0210cd50a36178864f0efe0eb43c182d105e6164c29a84f70a56140c28a819106361dbc25880e30056010c4d7805d027e051414644b185e2193c179859300861c2c1af80250af203bc335826b0dc2240452b863480e70bc432783010efe0eb4168852b0a060bcc2c9808700e609cc3b789810f060c6e116870b07161df44b7834d0ef50c06178864f05e6164c0c881a9032611f4180831b0fba165425887f68b2b010c11c823b04461c8c40387ef005626943cf80e300ba26bc12385948963021c03982730fde08ac4c0880680e70fcc039431b8c3e14d427b852b0a2a064c0d480270cd61bb44768635120209ac1c5880306361fdc258814b05550c6e11c823b0e460d64403430185e2193c30f853509ee14ac29b81930352009c179859300860c3c331831b115e0c0431a86510fba19ac52b86ec8cd702e44bf465180f2253a180c3010fba254432886ec86370c3c057831b015219aa331c2f10c9e0bcc2c981910086002c33180a500b9198e008830f0c3e14ac29b8193035222bc331866b8c6a0c04335465181721942331c0110c3e14d427b81930352009c0c886630dda02e44bf866b929e1f72331c2a90cb21c8c11f880704720d043fb4659805222cc062805c8c9f193c3ba819f0f81193e0d481930ff118d631a81a903261ffa31ac7c9033e1dda314c3ad079624fa30ec47d0ee2067c3d941fb8b7a179c0fd859688fb06a43fa43e5938e) (ReplayFast.packedGroup 6 0x8520cac479033606522f6c1990e3d17ae3ca8735047e21622f4c0890116004a164c2ad05920a9a19bc3370387137c0e184488b5f0ab441242978906133214ac297052a16ba083c2b9020d17960e583bb093a105a149c2930559100e1d988c5080517860bd81890ba30aa448b45b988e20d3c1b4411f823e296a251c3bb0c22128a2d6c2171395128e25184f2835706ac30445a78dd61b8a2cac7950e6a08cc41641958f2a1f940ca882c8b271e44424822b1031162615b817085db0bb400945818f1e20ec0d786b48aff1cbc11f883e8947128c1f78416840b0814041457981ee15d623d89dc8ad300943864279876a28c2085c10b021a1a2203ac07504f1159e1398215074a270227fc2b500de13fc180455b80ae231a2a6c1450a4911ce038832488b711cc22d835e8a93072c2094431839210c2204c9bf0739045e044811687070e0c20441e1875a07822a3c06d0129150e27087408a831b5c0c34537922e291a299c0c9018605c2298c045031913be44284ee8a5300c417f452789b2292a292c62511b1148e00182f68a43245c0c6451f916612fa28ec5ff06cd07561d281d48a3309ec15344f989160e9a1fcc3f9099913ce23784cc89df0ce417e4285894612ac26641d18396074420b41cf80de0a140e744d783960e9a269c64905f5133e26c84b48267135c09944bd806210944e384bd012227b404a44c9928a0ce225ec337096112e61de841688d311a444b44b3864a0ce2258c031012112b647f839c884305dc069440b8896108420f840b082d1286036809089370eec20b4397892a126c41f406380c60e5a23ec03d139d0de6277897e846f08cc11b879c841b08cc3ca41cd841a0734009416f823e0de20b1c16302de034a031c23f00c511e63d8882d03261fca0cdc19b034a1de2234c23f0ea1117e4af821688af08e411d873c889b137c49642c982e6254a116c2c9045a1c4221fc1c90242245429f417f877a05fa21ec429034e06a436a422f82ce23d41178427064503be077845f0c5d10b6015844c88531e7443181af0d7d041e0838a090522004c23d812102e106ae12981ab0da228b220ec13508990a6614c85568837235446544118a0e139c4c8440580220752003c0070a3d100601580fa873f0e941cf841286670ef420942c18e3608fc3a2413180121602087c0f50702043c09841e185a214c4296854b09ce14e2032c5250ab6133c20d832f058210f4032843e83bf1b8c377822b0dfd02fe177881a817b0ccc225409b8d36252c3584065880207e420d809b0a4e148c27c8519017e02f40ef81e1002a068c03283cb11a1012e39e872b04561c32023c04b008d0fb608a814e87d701e41fe81d287cf191418683f9097108b63df822d0f410f86056801287bf2554066438f87c20e3c1ef43e3879e13321e9c9cd00f50dbe02c836f01a50e5e259878a85a70084169438d82d213320eec28b03b90dfe0138622836f013c0db41a1804e068210cc4e104310dc6037815886db06bc46d4341814a0c82149c28905490a0e44c87bb045621aa140c28102ba0a4c141433b885e2882142c28505020fec4dc433187960ebc0cc83dc865b0cbc2cb431d8f6e20fa095c12b0df105f600f817c860700641da899302f106861dc817880c301840d0424d853a0932164c38d06fd0a4e26082ca851f138c496427189ba0a7c149890484db108c18e40af815e12f2126c8671255086613182c88413098c126815f059907ce1cd83a3041107b63e2888704661d620eec1dd04760dfa0eec1dd0e3a089c38741dd844a08f43d541d18952128426641c582ee0b3208dc11b04fa240a0d9c5d50b7a07cc2fa406188fa06cc30e40038006018426f82f30387112c23883bb07da105c21083ed0409018603085bb00c2070c001851111fe12bc4df40618386136400189bf0fc20eec24e84af00c20b2c0b0842d02fd018600180610f46028c0f684c307da281423883bb038a09a20e5c3ed07de13320e2c2eb1315018617980610ae2071449c87a3038a221426e83e2838b15c41798a4903870e74001417f921a0e9c1f9853e822304540b9817101a60224081406180c2000c02d84770ae203741e983bb074e115c105407394360e72030c05b00c201ca06ec3ed07e622f2039c05b0ae2016402183d300060bcc00981cb01ba271c45c807281bb130c21287c708220814238407380b6221445f85710086016400983d3114e028c32582f3117a070c0e480dd02e622fc19d82e504a604440ee8072822304440fe85bf0b721694194828f0aae25343a141118b4e17a42f08329022225340bf85ea80e7170c2f285ad0bda0a3c08885890a46253428e82710bf5000e1798449000617d2030c3470415000e03982f305e2084410c806100b628040e28961000606a447b81d1087221fc11588ab06b20e2c45441d185e6280417881c5042225840d4806100b6086400188f703fa01cc13680a30576010c43c8223023a074445c85e683a3051432c88d880e70bc41798a0100c2016c10c81d10ebe000c0d488f7045221fc43c406185e60bc4039806103220742039c2f300e502762fc859880c3010c04e806104320f4c4dd82f30892098c3d1430182b20b1c26641cb839610a445e426d843209b41468060852327cc07788be84db06e42b8421985e20bcc10c819100e6074610881d08433)) (q (ReplayFast.packedGroup 6 0x139416b867912810b5e3c988e10ed907264b1891d0392123a169c2d302210b561fc8306851b09a4270836706a611c20f3c1eb03cd0656244826880b3065402b8059051a004a075c211003a211437d873910b60b5c4a1856e81cf03ac0738589042908de11b878d0e5a08fc41941958c8a065415a82d5080205d425f813705cf138416542d580420b542368467032a138415a82f302be0ce44e1836b12ae05ac19283f906190b5607d802105ea0d7c2ff804a82c708e40b142d389c211c20cac021032a0bcc015805d007e0daa0cac11108ee241c322846b08ce065407d82d31222096431742d38b5a096430e419580420bcc502815f0672179419241638452205a088c26901f7008403cc2f3128d017e3c789d3106900860af80fb004200b402f811102c6004403c85b30631058e0b181111172017c0af81b282c7057c07d802100be044416982f10616021c52e41118042057c02f8645026200b432c405f8222008437b805f10ae06544ff8162832b1e541788855075e212c1e4802d00ba01043648933140d017e01080fb02be0c12010c52305ce065402f88b90166044407d884310ae0ecc37b802105aa14d427b86f712fe0fac40642e7832a017c210809f07d213720cac1110f2a0b9c0ca882c85cf0444173884310ae0ecc37b802105aa14d42878795140e1e5417b86c907a62212173c0fb02620fc4231830a835b06944e9405f8a46017c088879510aa06b412fc79513a6210a02fc1110f2a097c416826901661bdc42180210cba187c4e985350d9213dc122808112fe207402f880d05ce088c35d883702b213ca173c22b10b1097e12f81110f2a0656129884313a60944492819484bf0444184882c82230dd41bc865105ce0bc4088837504be281452e425f86760dd408887e702be097a19dc37513fe0b9c178811101f6057c182866308fa0182182c3f106650b9e231833b06f20b9c18289ff0af90b4e1fa83fd05a50c1629182e70166044407d815f04be209c37880210f1a187c29a84f7116e25fc40442e782be0cec098811101f60bdc02182e708ee163c03083050bbd149e3c686230e59137633d80fa852f137414b411182220de41ba43f987ea0fe21bac33b01f6168429382f106e916861fa842b1425149e19d846385ca0bda1bcc2b513fe27340bb89c506f110c60af81fe87d30294210437982be28d219dc15f01390446088833a86eb0c8c01688ba8677057c2c789ff0afa172a18cc08705a722f42dd41118ca2044413482f1128d0a461be8462803b007401280210db104a61f48378822309a418489ff00b2273417b8043057203ec0af8431025215c4051811105221ab445f429185720c641694129842202cc2d385b100420b5429a84f7052204a218cc8f70ae20c6403c894514690c6600985df067603c41ba84f285a7084402582450b4e16c4169852d09ce0c62218c2b902be09c2184c2f7008603ec0af813100ba00ac1844319849e193c2f683d707961db2184c2f704d20ae42f583090632290a182c3050cfd02762d0809c846f08dc38682350e790f4e49282450e6a08a440e43cf847a1e72198c331057b0ebc3324251841a1cd2127c6730f310736293826881f70af44ff80fb02c70bc41b540fb8a460bdc0af82bd0c6a010c0b18059143603ea0b1c9ff139a058c0bb89c50b7a28d436440fb85ca27fc363825101f60f3c041829113420f4c00981cd086103ee4ff8251049e058c1218107052228240b983d301f609fc51384f306c515fe2bf878e8d8f09a412c80610b9620b231ac2f700820af44ff816302be22142b8805901460da408886ad0ae222c451a86348d5b0394200447d928e248215ec2bd08f91546270855088fb148c35682bd805a0174020847d057917b60cc85ed0fd5097612e85bc8bd70cb42f546ad82be0bdc021805d00561ab21fbc3fb07ee13ca356c32d0c6919e60cc871f04521f7a339c739047e218a338c2b9039518d642187950e6a274c11982290d9220b447b881c80c711bc31a404b80c6012a244c2b504e30e7426c854908e109360928271049a0e22184ca2106160c2424484f28cdf021c45e466d946e16f2335c945122202ba331c8310de220b4417882913ae1e3232cc087147e144212fc60304be172a327c4350fd21e6a196c32d0be9171e33b812512f916ce23d842088c3131c23089c284b309642e3447989b211e22d8c64f1089007637a801d0e61163e2e6832f0b1d0ca62d983290b6119460af89f08a930eec25285488c9f1f8c0cc87908c970e6c52c41eb92ca01044b180a303d51916005891a8c771ce43cc8229103d17960b5836a82bf137c0af84a38f96111a0afc99d03860bcc22085e504d2128c49a815f06d518d60e5867e8947070c22084a31319179626f82b9149617944c6455184c61542317c78d0e5a1874139862384522052032c20100c9066e22e819a887f029c21f45d182f61742180c2b506010af62de8597057a17c22f6c23f0bda1ce230ec8250f1a08e4396444f8052113c02e46118e621e4411488188c1321243c8823f0e6117ee11d82270f490f4e009847b07a517be36381a70f61048600881211369107e32481bc840b10541b441f389b607cc223841f040903ce26f81f280c703cc0314295852a28542f740d38572034c08885468bf3283c109447988e21274266419b84ee) (ReplayFast.packedGroup 6 0xd5c4d7816f0b560692069c95d03c501360b488b30bd21b5c0de4041809a03440268041012b27b413f82fc80830134069826501ce0bfc312893d00620254037891304260102073c0d312ba0a9424284d904ca06f42e880e70ace1f840418217117a260a073c0d312ba0a94026852914060254037828881a7034c07d804d037a091407340fb81a60102073ca3b01060bfc018809507ca01bc14340d3809a0ab404b826105f90136026833704e101364ae80d3029a099451d8083099e032406181bd01ce0134177811701f5039e0de82fb0062058c0738183022d039e14380e70232191a143c9e5130a01020b1c2fb0062151c1f28955012a05940c7806f050e0e8c0b14251898e0dc445e414d81a6032406181bd029a013408b81e3937e0ab20a6c0d30192030c0de82fb0062280c29986d71476020c0a689c711e60f920a6ca25037a094429b83a1074613644dc89e71395034e0f189e9029a0afc51d84cf06d60bbc06941e383c60b2405189dd054a09cc04188bc859309fc149c2bf06d5078e15f89e9037a0f9c05189dd05920a4c0f182db07810f9e13f867d009602cc34586c10e2a176450887a8872f12641cb886487c7217424b885e87c30cdc043824307ab179c35085f4871b155c2f3437787620ea4431430d89da0f720e7c4c3098e12d208ec11d147101de1928077061a0e32073c9b9039e0e9407342c18582220c3ed82290ed10c361bb830c87a71a9c36a433b856a27a40ab8540840b01cc030c0610385018e008834704090186030806303720bcc221844107aa0cea1e7c9470a390cee4c6836b0776297c0b684d6856f088c39541bf8d120cec35f406380c611ac4df806380c60e720b1c2a7037d018e0308a1b05f6137c4c7847100c60aec13f41158e5e058c3c7408d8026045404641ef856e117a030c01d079e0f4c3f0849d095e11bc1dd82fb00c20ad415d88e903de195c32982230c5901860e5806087a70f3c4b5898f00c50f3e4df898d07390f0e45285bc81d303a42f743a78ba2063a1ccc2110d4a069c0da80b50dcd0e260d481b50d0d0a6e3478753035e1c4208ac11501e105a60b4838881af067c06b4297856a0a5a087c29b021d0e260ae841c870f01c41f34153822a054a07bc0f901ee004a190c5e713ea17d20f3c1e706410a3614681250cd50de60ca84cc86eb18142cf4227844e1e2a17bc90d0a7d010e17b82ff0086248a1b7c01d03550d9617a81bc868b19c410a433b847e1a6a105c885015e082a0f5c2ef03d60ce2195c22b103d0c6617784b28617079c19142b7856e084a184c84513a61e62183c1e714ae0c7a175c05b00390b5e0dc801c85030a041438487042d041609e810485ab04b44e9821c85a720dc42c823b0f290b4621e87d90cc21aaa0f2c985148a07942fc426184c2107a146c9450cee02ba141c01b004a1a1a11ec9e9047a05320f1c18503c611fa13fc1bd04ca1922112c22502c61e2a070c8d90732037c07085328317063c132818a84b306f413284d284a306f41328a4684970e24108423d81ee03e42ba42318d9e1e5442a81af0d6d08b6400821b8e6e14fa108c79710b606bc35c420b8ae2061c27e8045064907ae19281e781520f820eec32301520e1a0e4c94910d2117412541bf842a01020d8c7bb13a6222a0d2c2830bf61f54111887c81cf039c10b406187c60e9a02bc05700c21f3c11e8716832b0fec13f84050435057e41f883d092a20e2090c06b08e5042e2118a52820f17c41958596820b03dc09a8047002503fe0df80ca81f70d7c1b280d281db1b2c11f868c81d306940d886a281b3042c48440d3944e0d8a065c1ab0b790316082836a8183085c2ff810080c308ec50e405788d21ee2020c1dd0459007603084e1003a0bc42388021869e0d9a00ec01d0042031c03080c500ae0104060802905ee138416587e70aa20ad4065847108ce11ac27f8117012a0aac175815b09160482030c0210082018419b80fb0b7501860108057003a031c19b804101b20bc40748a0512e6297403085cb105a034c12840d98042015c00e807d01d203b406980d90ca6195410f821c81a7030406280d281db0104074801d0042031c030833705ee165417285ca81d3008400e80c500ae010401482690196041a02ec4350e7501660a088c080830074014804100ba031402c84e1059a0b2c48e837103d5016600e80290082017406080c5018e259402c8a0501da258c1b780e9020103b6020801d00520174076894680b30074014804100ba031c06080c500b209a2076c0c1018a031c0208965005222142b880ed049203fc502836e81db01b40b8801301da082a098c9d30e6104461e7870c81a722cc2f4842c80f715241ce40598492034a010c44f003b01ec010801d0006050c02c828d0fcd032e40082428043008417a80ca81f7021c12140cb82be00740d9802100b201ec06584e10596071415a801d0006079c400824308b6246448e8a1b074209ec4ab848e81d70fdc33f407b82be27c400e40598862007601082f3003a016423b835306cd016607d801d00b204c401082f300220d1410b87e704b2149a00ec02105e600744a3828c803b04440af802100b204c417a82f305a607142708195056a0cd4059809f08d6119c1088011046200744ab836706d60b541a5816500f603ac1fb815b0786072430882d10a56)))) (q (q (ReplayFast.packedGroup 6 0x6341d1839b05ee061a08bc029060d04160178104822705cc08b410d930e079206ec3a50689014e1458224809b131c0ca4041822625b201cc3bd080d00563b3873d002a1d6409d871c802b00540978696802b1cf43b380150dbe00e43b48437008202ec3b182ef0eb609fc38e40418ece005436f80390ed210dc0fb85990ece005436f804f00721da421b81b503ee189c086874b009a170a01cc04f03ee189c1de805300721d6c1778763087604343a58599012a010420780dd0e3a15c40d14053806207dc05980bb1416186c3b1808703d500e62ec871c802b1d9c0da807d002a02d40fc875d00ce020427884eb042e0bbc02980390eb5085e02781f70ec6034421d859883f31d9c0fc876903ee0c120fcc3910eb610dc05a807d009e07dc17780d10b4507de39e81f7025e1a5c0da876683ef1d9c097869708660a1c38e4193875e10d445a81f6825f1cf41178191044215742728767042e1d64178875b07920bd43b182eb0e3a04bc0c986df0abe0c440fc422f8ece085c3ac82f50ec60bac38e873d0352021c21d85c311be07ea110c767042e1d64178875b07920bd43b1871d0a2e1cf210bc71d0ece085c0d4873c842f274c38e41f983f21d72101c191003907e60148a0a83471c940fc820303460bbc3ac41a38346274a101c6850eb507e600c87630e4a068c1e581930e79077605b88dc8257055409541d986ca112a0e4c8ef0b5106860b38161029d0246017809082bf057c1cb83e282df25a40b7896b12e505be0c8807d06b60b5206bc2290ddd025604a80d7147612da06bc4a908e102c600f8199066101b6036806f048e0722047c1dd133d00de4ba89ac80031eac0d087f101ae21ec440819907960004362801903f100060d080011106085c0b740018f56080c00f870300461d1c0138873000200dc0d087f111020f2c0cc83af01ae21ec333843507b615742728419115a0764178887513460b8443b830f00e2023c058822f027a147a101c1a10fe222041e587ab0332035c0fc887a806f0bac01b41f99046064e15e8516806f02cc0d087f111020f2c3d58199075e1b1400c80370619035e41181a10fe21eac0c981f911060ed406b85050aba0dfc43982ef04c2220206bc20310ee08843d581f9110606843f881930a2a10641e68875062e203c06b8880844306843f881db101e076410183eb10ed080e0fc8883110210dc0d087f107961eac1da8193040621cc4bc87ab11a6153a101c3b508360dfa0fcc7ab03421fc40fc887306fe141420c82030326220411086c5018e00a410b89eb0376203c00181db079a21d2110c3cb06fe141c273850508320ee40c989ab13b215ca0fcc1a10fe21eac0c982f511021b1417783af0796006401b88750ae618840fc827e840706843f887ab0e06088443982f50d8a02d4101422183421fc43d5819306fe141c27388810796243a101c03706da22020d0c8811046088421d887b0406090438180b50d8a0bd40d088728483208c4408221087621ec21b8883040608040fc843301660904049839d054613242e942418482024c150839c84431eac411888103520ebc12c8221110622043d5828905ea1b1413f82ef10e90a26101882310f602ec362821708ed088610180b30f56208c44081a905120a3443a827f0d8a0ac443d80b90cea1c0c01185130e8e21dc16b808f028a0882158c2890f562204146887504fe153a146c2890406208c177887b01760bc436242898f56208c44081a9075e09664b088728407208c3d588810352080c4e9887283431eac41188810352068428384e705e625c443a42038f56208c44081a904061b1446985d90a0e21d427382ef10f610ec1c74203851a0a243d58823110206a410186c505d60bd412c859084071eac41188810352234c2ec850910ea146c177857110f6076421d820285131eac411888103520cdc2c682890d8a0a360dc8476851310cc3d58823110206a4143c8d30a0e139c1c7427f875e06bc20888d284e310dc3144261886e264443a4259887621ea10bc2eb040a00b417a82f1110221ec43a83c9104600740dc87f10f5604bc10b87030aba282c27289a310ed085e102851705ea21ea0f1ca0703ee141c1ca83d8822315fc22b811080c30e7427182b5066e072c25c806080c717f403182ec8017002c007861b07d907562ea85f503f2165a0d8c9c100ea053a0d2c3370cde0f520b7c1bb003905a60c8836e825704ac2d44163809a259c0de405b80b601320a6c2eb01f9044e08983bb0811044e08983bb08ed044e19b83bd00c103f60e080ca81f709dc15540e584a20cea04cc055003900ae015801d01320afc07d80e506d103ee00e817708f6033204cc54d02ee0b9a015c02b005e05dc4ae82630676065c07c817704c62574017802b019a026415a89e9057e2714068832702ae03ec16f85b50b7e16942db82b3062603f42a282b1022625342e040fb805600cc17d40118426085400881d4816300f405840e7903e1ac40d7878a81c30c9414685c681a702841ef40c3885e133204ac4ab08e10136061804d0129030e02682ff009a03440208033136d013606980c302e601342e482588187034c020804d006615e2026c0d302e6010401780c30099034e02080e101a60d3415f836881a70104069895d143628ec14a80e706ba06440d883430b55039e00383510066) (q (ReplayFast.packedGroup 6 0x7401882fa80ef22140628a1b0326063409783a112060e140d840618322138400682c500b2286c4428137038a05fc0c689571205016650d82aa809b001c4d8819302b204ba006c04109c20644165892b02c2003405c804d000e26c40c68959025d0136088861300a5012611d8226801b1384165815d032202e40248189030e0e84006800f03a60a02024c19101721384165815d12560074020843f009206340078281143e07bc09289050b56092a024c1910172138416581611256007402083d10ba2238c29f804d090a16ac1268210808313840c8801d008202e4024805903560184165816102ee14444a280b90322221404381ad01c101864428087058a0184335818903020e840b3807680c3082c14f8061128a01d60c4818102361782030c3fd00ea09ec0e24059810e13842a182630412086452581d90b0603ea024c0410846138405e404189c201040bb82cb0226098c0c8801d01720cec0308045009201644aa404189c20104089826302a60644079892d031202e20a9c11304c6064400e84ef0171044e0c8801d0da103b6089815701d9044e34f83150d0d03a61c4816e80c3064c1288186808301840438a3301d2098c02040e980c2064400e84e113f2021c225809d01d101860c8801d0da2098c03080418322192c043839f01720624298804102250186220819f00c103e60b981510bd2055407c81528083010445e41f581c6265a01fc12f017100f6321803f007907c60e884df094507a600c8a2a807b00f402c41578466055a0cec1a7033a1c2a0f2c9d30f35076e410879b04521cea0ecc4a7093e05b209dc3270275045608a85690f21045601380230e61014e08a8053056e1c32050c17f0379027e050809f01ee053a0e8c98d03a207561dd8465124e067a0e8c98d09be05f424d41cb874616b20e4c2eb02c507160bf8192837708a400041b3848a066a001c00303c901b6001806c8187000c06141ad80060de2082c00302090136001804c80b3000c02c407b800601ea0d2c0030509067e00184788333000c2994193800614820c1c00309e50606001854082ff000c36b40478006011a0bec003039505d600189c482e3000c25f416d800613320adc00302e1055e11a8014821f1c3439987390d0a1a22075c5710b0a297204bc0b90b79016e001810f00b6021c04b817d04ce0c8412188bd030a06e40758162821f000c04b817d021e061426f844d0396056a089c17f0409043e19b805b010e025c0be810f09b624b40ec8204821f05f419b808703d2016c22683f30972081202dc087012e05f40c0899d0bba025c089810f0bea16a4059895d0bce05b412b805b0f5a034e06985f68227043c04b856d000605cc0be80a3012e0f840c182eb02261722087c1d70641034e1c08298812f034c08785bd02ae007404b4157803a05f4051833702e6277404381f70bea02240fe85e709c21f9c18082ca812f0cdc0be85f70bea16a40fe85e7012e055c193807d03e1043e0be8597010e07ec2de85f703fe0a3c46f84e1064e014408785a902ea0184475410f89a215542a984fb0902097408740d38006021c069833709b6111c206859703f616f40e882a3052e007404981c90731034e04381ff000613640be8243003a17d42de81fd0bce0a8c0bb815711fe071406982510a4105f60bd817d0326099c4ce419382fa0cdc1e1417d83aa06cc4ae817b87aa0cdc0fa405b89b211ac001805b08e905be4f786928277112404e40bb8006128205cc191003a065a05ac753016a1d4438880b90d1e006414d80bb135102d638880b90d1e234c05c829b016a1d543478711086a141c273860d072a0c0a096c1931262281a05dc50709ce1c4405c829b016a1d541da80bb0e9a0bbc319874e817302ec3a682f501761d341788751016a1d5405d874d005a1c4405c874f025a185c0c88199123e1c82096c0b50eaa10d438883b50ac215ac096853d0e5104b605d874d005a1c4409681a90e5d04b638880b9016a1d544eb89eb0db902ee3a9871102761cba05cc72f066e02d43aa85f5086e1d4a05ac72f02f602d43a8872f010e165c05c80bb0dba1a3c014861b012627ac0be821b126e07d205ac72f02f6165c0b7868f016a1b74049817d126e07ec0fa84bd025a07020bec5f5073a080415185e682f70cdc02084ad034905be17a874d025a1cbc3a481ad0e2105b62cb8041034904b6102833700820e7447f81a50e5d03fe1da83af10c100ee21289f68007000c0b684c50b71000e00182a903f20f2c09683ad0c5a009c0cc88e68007000c03e816e800700ec00182eb01fd000e15d80030c7e05ea01dc03b05d6081415d817b8996131415a84470bad00ee00181f90552067c09683ad0c7e00ec30c85cf0c1d00ee09682a903f2182c0cf827080070aa40bd82b9056a000c01d81bd04d100ee0fc82a9033e04b401d821d0c56076c0be855d0aca106427a83cd063618dc179863882fb0aa40fc819f0796243c096403b855207e41e5812d06fe141c273819f121d000e0be81f90552067c0bd81bb01fe193430a86310006076c01d417d84a625ca01dc17d007619a207fc2a902f603fa0fcc65f055205ec15a83e105760ad40fa416f82de114a0fbc087117a06ca0f5c1090d6907961248540834728d419b81068203040431e404d898201320cac2650039010619b8040825f) (ReplayFast.packedGroup 6 0x156001859a808b000c19c40438006165a00dc0450007000c0b980728007006c17580031481006e19b804306520bac0a6805502c6006c03e826708d6180c03f813280ab0154175806f00b6006c292808301120a540404089829a00d400184d9011207341a08a5309060dcc1c34089949a073a02ac00300de006c02a82a5055a121426c89550106030c07580b880e7010c175800300e501be03780838346010a03fc043066e0ca41c0860680ab0cdc02180550b9501ce06a893d02ea068a037c0a505d6000c472401985ca036a002c019016e00140ee406780b61ad2023c05b104d010e0018056804b042405a4021876e009200dc2eb01a2000e50d805b0106179c12d808300060a2c14a809101120bac11e4003810601cc00182eb0166010c41888270d6602bc412801b0766049c0b98021054e01bc06686f104d614d4051812909ee202403f83eb00ce20aa021c083008e027c1538119008602260458089082a0662021c08305d60c9c4ee838d06f6010a04fc2eb0102004c11e404781060c9c02385a8813b004c2924091814e0a52041c95d02ee0b34175800305f6221405c895d0b7901be16c88f90d05011e06985e680430bac3598825028a011a001c02108ee07242de82eb05de0a4c1778021032205a405c8003006201bc2fe4003810622f404880c900060daa048c2eb052500861778020810307ac05a402b80561b4a036c0e50d79018600988d8808f04240204005800a020200bc0170e25011619c8046800f01140034055866a018201fc0ad034202a407b4035806a00fa023c09d00ad010e0b98167013d00fe0398204804b0ed45174007804a001a017c191007d00ae35781b503521aa2009c013027a04d40bf804701ed004e015804305e6015403581f1008600bc0098a0b00da0ce202ac02b13c6010a015c1bd0055004e0158043026a04f401780890332031c06f80a1002500ae0218135005e011c02a8199020600aa038c00d04d100ae015826880db041c19240558122011e044804303e20ce408382e50241010e02b80cf008e070c09e801d028a051c0a8802f05fa010c082835b06a20b6c04e806d00e20312023c145027a051c0a88135008e0154055817080ab00bc09e8135028e0514023815105fa0bfc082835b06a20b6c0368071018a070c04e404781f2015402382fc819f05140a3813d0ab603e204cc4bb012b057c2fb404980921eda001c165000500f604c803c804f009c0f4407b875a266a036c13d00d901a60ce88f080c3029417582e5118615f417c858b019d01660908338805b016402b803508ee2814222806105d60bc4016809d01c20c2c0b0807b00d209540a1859d065e180203dc35506b6010407a800b0b5101a612d837480c311dc1ad805b01b100d603480610886110401a817d097101a602d801f012a02cc03d8069065901ee06e83bd08de01ec0be81d5082d03761de847700f6137c205409581e6016c2cb83bd082625b41ce82eb127a02541ad84af094a014c48980dc821b286c1534073866e01ca085c79d109210a44e941078106109c215867e81f7016c35940f3866e165a004c009138e0fb2078c2290d110396084873a807300e417a8449023a17d2070c31f0b420c8a06dc367142e0d1c185408f80b620ea046c3b503c5015e02d801e807300e41a782f106cd00e601682f505e201cc01c81a300ad00e6211803880af01cc21982f105ea224c446889707920eac1eb855d0ac6140c2a5805706a20d5c447889108a20a4419e403985d209b4185803907e2023c08f83490705007e06d801f0e6a042404640db81ca007c39a80fb03220bc406d81b901c1036e078885901f60d3c428884b003e1cd406d88550fca238429d84e509d2157419f83930c6503c600f8735047e1e52072c6b7003e042439a401f803e03ec078881d06b6038c46b82d2803f03ec083835b10b20d5c42983ff01e61e5442a83af0cb603943ca86f7003e03cc4d4885481cb142c283854b09ce14e41c783dd0926124407240f181f61e5411580f0820f2154083885910ae03ec0798795075e0d441ab885110a611444d9857709ce18cc425810b05e21ada085c855020e216442b80fb06ae214c1a8885108a226cc2bd850f11a61e52083c35b01f7097c079c191003a08c2078c35b10b103961e283c70a010386106882c818b11840f340bd83a20e72057c2950b5d02ae083810b0659009609b813f02b5008e0138282802f00940118016814f04642f1408d803a1ada03bc05b025501d611c823b0029018632582ef0d320c1402c806106720c6405780ad0316025c32582ef060a02bc056818b06c9018602c833307de0e7434c82f500c201ec0b14061839a069447f405985ea03f2026c1af0259010602d872c806b067c0f9400d832200740cb8191003a032c0c8800d008213841628059053a018403a8167009a00d402540758322138400682c500b20a7c14e801d008207142468a3b006a0d6403b4061833609d40e240358322138400682c500b20a7c03a829d003a010403081c5098e09ec24680e50a7e01dc13b803480ef16ac108403582d60d2c1aa80f10e6e024c01a406189c209f4400816c80b30034162819109c2016450d806100ea064450d800d058a1384086888500ee059c0b580ab014614c405381c512060e140a780bd00260d2404640bd8322))) (q (q (ReplayFast.packedGroup 6 0x2007c00b0006006a005c00f007a002c0c8805b000601aa007c1910016016c001806e8017002c007803d00320044115801300b61afa009c0110456003c01e80350d0a018c02b805b05de213a008c00f007a00d40c8801300b60042009c0030032026c09180370d850046469850709ce000c1d7800503be013431980bf00ad003e005810d032200441df8019037a00540c2802f001e08a400980870305004e01a803f002e0064177810e801f00fc01a80030032004c00784370d61005600c817b004208a400a86888043000c00c80130d61005602d80350032001408786d905de013400f40138006016c084872a802300d4005800300b20b040258015086e08ac04686da801f000c00c8694800f000c00c89da8007000c00c80cb000e000e001800980321a72001c003005200e41344007807200aa001c007003207040de80030046002403989bc8013006403a80248007001c004800306b60d5403b4007803207040de8007001e002c008400f836609144de846f0306003c40083a6800f002400c81c1037a091401980e303ea08b40034011803207040de8245006a064433e80210a0a1454086801104d6016c00280310e4e071c36c401184e60042004c0190012004c001803d008a064405c802711ee08e4074810e808b000c01e800900b6017c11c8092808310dc022402b80e216f2003c869074625240c7820f000d0026004803d000500260158009002611640608039848a025a015c009002600640de80ef08b20402009c01300530064065401380320702004c009001600e2004c019002600e402089d300b6064401a8207003200140188009037e1b6401580690e4e09cc014404180720104077835e8083010430481a7003206f42de404180321a4411f86cc807300e400c89d301da069c11b403982ae01040f6401b80b6014a000c05b00010066001803d0032006c01d80390472019200dc05b0406274c00c8731047220d200cc04f00360062023c32b10c5006e1ad80028033011c005804f008e006400d82f500b600ec10180050c76007c09680d70db1006e0ca846f033605b4083801a80b308fc0dd4019808e013c00582f50076006402c803e80330bd401d8203000a093c0188019003d016602c823f0ebd011e02782cf008e08cc01d806585ea005c01f404f8406274c0368067009e00f416b800b00ca08ac38488a301621ff2035c9d30b25013e10189d300ce1534036804f00c2087c03d803b00d501ee10189d31031019e02d806680df274c308406d80b6080c027806713a601b4424823500c20b5c04e87e3061202c437a406d8406019c4e980e3007600144d2864104d6202c03688d70de901b61da820313a223f40e340678406274c033800b007600141da8203022a05e4422850709ce1bd4096801f05e618cc42040678406274c033406b8406011c10f88710e0221bc21b808c80cf011c119873080cb21bc38080b10fd900960128066804300840bc405580aa01442e2406181f600b600e80470322274c0c88047005a018417987af0f660f24032807a80c31ec4023802d03221e3421c80610f65019621b878c805b011c01d802d0f69018e006803e80c3100c1ca807a801b10ec006404583e2173200dc1f1003500fe0f885f4807b07c41a98a19003500c611f8008803304b436c400d886a0012001ca1b08ee000c00681f10106016c12985e7055e0dec1b1809d03e2020c01d85e7055e0dec2fa84d50586007c0228099008617dc1568065007e17542c381f101060a2c15685190bee0e341be88890be500361318267001a16f2001c05b007a0b6c16e8003064e0062001ca1b0076018423b805b0006007c002837700620a2c12985f7092a0e34163847080c3016c50d803b02220d5c04a402b85b214bc2b5853509ee14ac28a83b10ab2071c042826f06c10026004810b003a1e74004802b109100264318111046e1e7401a8279000a0024030801f0063218c01882f505a101860f884350be900a61228028807b07c401e400180920c741118000800b001435e8063108e01841ab885d07160bd400f40638f36001435e802d803a00ae0c889d2800b00b437e879b01fe013c015886100c6234c342850d109a13d4002809080c7013c015808a805b013c015808b00c20274016406180da076c03082f1079d0186423801d0322079202ec79b0f1e125c3ce4047805a011a020c23f0081009e0138580807b28d4022801e807700d423b846b0179005e3af80170e7100c63ce86ff10ca281c4e985071092139c1778633109d00be22a84f88053084c10a800f12b5009e03381b5011d008e0718060802f017400f40138046009c00b400b80b6000e0f8800900060bec17f82e50089000e00d800908c60bcc01481070006018a004c00905ea070c03781410296007c00982f1007a28d40058116801300bc037814100620204512807d00fe06f401a800905de192400f8945011100260378141010201f4039813902fe286c0a58013006a0bf401d80030d02002451e81cb031d00ee01d89fa805f16f40378139028202e40bf80b9006201fc03e808100d60924017409382621c32048c2ef003d022e0f2884680b3288c3b2400380060162044c003027500ee001803a8017000c005408380060cb2040c003017501fe00184b080fb000c4f540738006186a037c0030125) (ReplayFast.packedGroup 3 0x18cc00182f30212002a008c03b0022176c01d803f01fa005c0068079003d006e0248006802b007402d800b0212003a008c061005a00240088015036e07040204001800224ba00cc00100b9005e0008798802b00043d9401380021e42008c0010f69003e000870c8017000434d400980021e32003c0010f39000e3c98001800216f400480030032069c0d48007007a0f4a004c00b000e0024005c0010b79002601e80030032039c11582d0800f00240d381a9000d002600180190012039c0d780f08003006400081c08013000c31d4001801200f4000805b0006011a004c0010006016c31d40018012002c001800f007a)) (q (ReplayFast.packedGroup 2 0xc02d866d001200d4002802b003a00e40058007143600f402a801b00420002003c0150007016c01f8011006a005c006801f000a0ea40c8800705ea0bbc00582e30005001e01a8005002e0ea4009800f143600f400381e100020064010c1490559003e009803f006a005c006801f001e0454485852d09ce) (ReplayFast.packedGroup 0 0x10c000801d0b7a014402d800a8003000413381d70003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15118 : (runProg 6 (evenMask 217) (s15118,get4 s15118 0) p15118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4277 u22 22) u38 38) u86 86) u102 102)
  have u81 := (R (R (R (R Z4278 u22 22) u38 38) u86 86) u102 102)
  have u33 := (R (R (R (R Z4279 u22 22) u38 38) u86 86) u102 102)
  have u97 := (R (R (R (R Z4280 u22 22) u38 38) u86 86) u102 102)
  have u12 := (R (R (R (R (R Z4943 u22 22) u38 38) u76 76) u86 86) u102 102)
  have u26 := (R (R (R (R (R Z5331 u22 22) u38 38) u86 86) u90 90) u102 102)
  have u48 := (R (R (R (R (R Z5386 u22 22) u38 38) u86 86) u102 102) u112 112)
  have u16 := (R u48 (R u15 (R u12 Z765 12) 15) 48)
  have u43 := (R u48 (R u44 (R u12 Z2249 12) 44) 48)
  have u42 := (R u48 (R u44 (R u12 Z2255 12) 44) 48)
  have u60 := (R u48 (R u44 (R u12 Z2261 12) 44) 48)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u106 := (R (R (R (R (R Z5383 u22 22) u38 38) u42 42) u86 86) u102 102)
  have u107 := (R (R (R (R (R Z5384 u22 22) u38 38) u43 43) u86 86) u102 102)
  have u124 := (R (R (R (R (R Z5388 u22 22) u38 38) u60 60) u86 86) u102 102)
  have u111 := (R u127 (R u107 (R u79 Z2446 79) 107) 127)
  have u123 := (R u127 (R u124 (R u107 Z3050 107) 124) 127)
  have good : Claims4 f s15118 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7380 u116 116),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1202,Z2764,(R (R Z5622 u38 38) u102 102)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z7631 u116 116),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,Z1494,(R u127 Z3152 127),Z6718⟩,⟨(R u107 (R u79 Z551 79) 107),(R (R Z1894 u33 33) u38 38),Z3465,Z6961⟩,⟨Z948,(R u48 Z2364 48),Z3866,(R Z7186 u82 82)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7499 u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u26 Z1292 26),(R u127 Z2837 127),(R Z6114 u88 88)⟩,⟨⟨(R u79 Z331 79),(R Z7766 u116 116),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1536,Z3211,(R Z6754 u82 82)⟩,⟨(R u79 Z658 79),(R Z2027 u111 111),Z3613,Z7057⟩,⟨Z979,(R u113 Z2530 113),(R (R Z4868 u38 38) u102 102),(R Z7216 u82 82)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7522 u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1349,Z2888,Z6242⟩,⟨Z380,(R Z1630 u16 16),(R u127 Z3248 127),(R Z6815 u116 116)⟩,⟨Z711,(R (R Z2108 u33 33) u42 42),Z3663,Z7098⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z5203 u22 22) u86 86),(R (R Z7254 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7564 u88 88) u116 116),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1425,(R Z2961 u123 123),(R Z6398 u88 88)⟩,⟨(R u65 Z437 65),(R (R Z1788 u33 33) u36 36),(R u127 (R u124 Z3297 124) 127),(R Z6901 u82 82)⟩,⟨(R u79 Z744 79),(R u106 Z2187 106),Z3795,Z7156⟩,⟨Z1154,(R (R Z2673 u36 36) u60 60),(R (R Z5352 u22 22) u86 86),(R Z7308 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7399 u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u26 Z1236 26),(R (R Z2779 u22 22) u38 38),(R (R Z5815 u38 38) u102 102)⟩,⟨⟨Z275,(R Z7685 u116 116),Z275,Z275⟩,Z1499,(R u127 Z3164 127),(R Z6734 u88 88)⟩,⟨(R u44 (R u12 Z580 12) 44),(R (R Z1919 u97 97) u102 102),Z3491,Z7000⟩,⟨(R Z965 u81 81),(R (R Z2398 u102 102) u112 112),Z3881,(R Z7200 u82 82)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7503 u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 Z1296 26),(R u127 Z2847 127),(R Z6170 u82 82)⟩,⟨⟨(R u79 Z341 79),(R Z7849 u116 116),(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1549 u90 90),Z3217,(R Z6762 u82 82)⟩,⟨Z688,(R u48 Z2038 48),Z3620,Z7071⟩,⟨Z983,(R u49 Z2542 49),(R (R (R (R Z5079 u22 22) u38 38) u86 86) u102 102),(R Z7225 u82 82)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7530 u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1375,(R (R Z2908 u88 88) u116 116),(R Z6282 u116 116)⟩,⟨Z394,(R Z1654 u88 88),(R u127 Z3256 127),(R Z6826 u116 116)⟩,⟨Z716,(R u106 Z2116 106),Z3694,Z7107⟩,⟨Z1063,(R u49 Z2597 49),(R (R Z5259 u38 38) u102 102),(R (R Z7269 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z7577,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1441 u76 76) u90 90),(R u124 Z3002 124),Z6458⟩,⟨(R u65 Z447 65),(R u100 Z1798 100),Z3324,(R Z6915 u82 82)⟩,⟨(R u79 Z749 79),(R (R (R (R u107 Z2238 107) u108 108) u111 111) u123 123),Z3810,Z7172⟩,⟨(R Z1177 u88 88),(R u49 Z2707 49),(R (R Z5365 u22 22) u86 86),(R Z7318 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7450 u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1280,(R Z2801 u86 86),(R Z6034 u82 82)⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z7714,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,Z1504,Z3183,Z6738⟩,⟨(R u15 Z621 15),Z1978,Z3498,(R Z7042 u82 82)⟩,⟨Z970,(R u49 Z2510 49),Z4781,(R (R Z7205 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7510 u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u26 Z1301 26),Z2855,(R Z6186 u82 82)⟩,⟨Z349,(R u63 (R u15 Z1569 15) 63),Z3223,(R Z6793 u88 88)⟩,⟨(R Z694 u16 16),(R (R Z2053 u36 36) u38 38),Z3637,(R Z7085 u88 88)⟩,⟨Z987,(R u49 Z2546 49),(R (R Z5157 u38 38) u102 102),(R Z7231 u82 82)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z7546 u88 88),(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1393 u123 123),(R u49 Z2920 49),Z6346⟩,⟨(R Z402 u88 88),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R u63 (R u48 Z3267 48) 63),(R Z6878 u116 116)⟩,⟨Z720,(R u106 Z2171 106),Z3756,Z7121⟩,⟨(R (R Z1071 u81 81) u86 86),(R u113 Z2633 113),(R (R Z5315 u22 22) u86 86),(R (R Z7280 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7595,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1471,(R u124 (R (R (R Z3118 u108 108) u116 116) u123 123) 124),Z6562⟩,⟨Z455,(R u100 Z1848 100),Z3373,(R Z6947 u88 88)⟩,⟨(R (R u79 Z757 79) u111 111),Z2326,Z3826,(R Z7176 u82 82)⟩,⟨Z1188,(R u113 Z2732 113),(R (R (R (R Z5382 u22 22) u38 38) u86 86) u102 102),Z7331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7491 u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1286 u81 81) u90 90),(R (R Z2805 u86 86) u102 102),Z6094⟩,⟨⟨Z300,Z7729,Z300,Z300⟩,Z1516,Z3196,(R Z6748 u82 82)⟩,⟨(R u79 Z647 79),Z2015,Z3536,(R (R Z7050 u82 82) u116 116)⟩,⟨Z974,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z4796 u22 22) u86 86),(R (R (R Z7212 u82 82) u88 88) u116 116)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7518 u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u26 Z1305 26),Z2875,(R Z6206 u82 82)⟩,⟨Z369,(R u127 (R u79 Z1598 79) 127),Z3227,(R Z6802 u88 88)⟩,⟨Z705,(R (R Z2080 u102 102) u112 112),Z3644,(R (R Z7092 u88 88) u116 116)⟩,⟨Z1004,(R u49 Z2551 49),(R (R Z5196 u22 22) u86 86),(R Z7241 u82 82)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z7551 u88 88),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u12 Z1402 12),(R u113 Z2947 113),(R Z6362 u88 88)⟩,⟨Z406,(R (R (R Z1737 u33 33) u38 38) u42 42),(R u127 (R u124 Z3291 124) 127),(R Z6887 u88 88)⟩,⟨(R u15 Z731 15),(R u106 Z2181 106),Z3763,Z7136⟩,⟨Z1129,(R Z2669 u60 60),(R (R Z5326 u22 22) u86 86),(R (R Z7291 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7615 u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1481,(R u124 (R (R (R Z3122 u108 108) u116 116) u123 123) 124),(R Z6706 u116 116)⟩,⟨(R u106 Z503 106),(R (R u100 Z1866 100) u108 108),Z3397,(R Z6955 u88 88)⟩,⟨(R (R Z887 u17 17) u22 22),(R Z2344 u111 111),Z3847,(R Z7181 u82 82)⟩,⟨Z1192,(R u113 Z2743 113),(R (R Z5394 u22 22) u86 86),(R Z7359 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7392 u116 116),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1205 u22 22),(R (R Z2776 u22 22) u38 38),(R (R Z5717 u38 38) u102 102)⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z7632,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,Z1495,(R u127 Z3153 127),Z6719⟩,⟨(R u79 Z555 79),(R (R Z1896 u33 33) u38 38),Z3467,Z6970⟩,⟨Z949,(R u106 Z2380 106),Z3868,(R Z7187 u82 82)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7500 u88 88),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u26 Z1293 26),(R u127 Z2840 127),Z6130⟩,⟨⟨(R u79 Z334 79),(R Z7767 u116 116),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1542,Z3212,(R Z6757 u82 82)⟩,⟨(R u79 Z659 79),(R Z2028 u111 111),Z3614,(R Z7065 u116 116)⟩,⟨Z980,(R u113 Z2531 113),(R (R Z4873 u38 38) u102 102),(R Z7218 u82 82)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7524 u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1350,Z2899,Z6246⟩,⟨Z383,(R Z1631 u16 16),(R u127 Z3250 127),Z6816⟩,⟨Z712,(R u107 (R u106 Z2110 106) 107),Z3686,(R Z7104 u116 116)⟩,⟨Z1023,Z2594,(R (R Z5205 u22 22) u86 86),(R Z7255 u82 82)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z7565 u88 88) u116 116),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u124 Z1427 124),(R (R Z2986 u42 42) u60 60),Z6410⟩,⟨(R u65 Z440 65),(R (R (R Z1789 u33 33) u36 36) u43 43),(R u127 Z3299 127),(R (R Z6903 u82 82) u88 88)⟩,⟨(R u79 Z745 79),(R (R u106 Z2188 106) u108 108),Z3797,Z7157⟩,⟨Z1168,Z2700,(R (R (R (R Z5354 u22 22) u38 38) u86 86) u102 102),(R Z7310 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7401 u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1248,Z2781,Z5954⟩,⟨⟨Z284,Z7693,Z284,Z284⟩,Z1500,(R u127 Z3165 127),Z6735⟩,⟨(R u44 (R u12 Z581 12) 44),(R (R Z1920 u97 97) u102 102),Z3493,(R Z7037 u82 82)⟩,⟨(R Z966 u81 81),(R u48 (R u44 Z2465 44) 48),Z3885,(R (R Z7202 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7504 u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z1297 26),(R u127 Z2849 127),(R Z6174 u82 82)⟩,⟨⟨(R u79 Z343 79),(R Z7852 u116 116),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1551 u86 86) u90 90),Z3218,(R Z6763 u82 82)⟩,⟨Z689,(R u48 Z2039 48),Z3632,(R Z7082 u88 88)⟩,⟨Z984,(R u49 Z2543 49),(R (R Z5083 u22 22) u86 86),(R Z7226 u82 82)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7532 u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1381,(R (R Z2910 u88 88) u116 116),Z6290⟩,⟨Z397,(R Z1656 u88 88),(R u127 Z3261 127),Z6828⟩,⟨Z717,(R u106 Z2168 106),Z3697,Z7117⟩,⟨Z1065,(R u49 Z2598 49),(R (R Z5277 u38 38) u102 102),(R (R Z7275 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7584,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1447,(R u124 (R u106 Z3003 106) 124),Z6494⟩,⟨(R u65 Z449 65),(R u107 (R u100 Z1799 100) 107),Z3352,(R Z6918 u88 88)⟩,⟨(R u79 Z751 79),(R (R (R (R u107 Z2240 107) u108 108) u111 111) u123 123),Z3813,(R Z7173 u82 82)⟩,⟨(R Z1179 u88 88),(R u49 Z2719 49),(R (R Z5368 u22 22) u86 86),(R Z7319 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z7451,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R (R Z1282 u81 81) u90 90),(R (R Z2802 u86 86) u102 102),Z6038⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z7715 u116 116),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,Z1510,Z3189,(R Z6745 u116 116)⟩,⟨(R u15 Z622 15),(R Z2002 u47 47),Z3500,(R Z7043 u82 82)⟩,⟨Z971,(R u49 Z2511 49),(R (R Z4784 u22 22) u86 86),(R (R Z7206 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7511 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u26 Z1302 26),Z2859,(R Z6190 u82 82)⟩,⟨Z353,(R u63 (R u15 Z1573 15) 63),Z3224,(R Z6794 u88 88)⟩,⟨(R Z697 u16 16),(R u100 Z2062 100),Z3639,(R Z7086 u88 88)⟩,⟨Z988,(R u49 Z2547 49),(R (R Z5162 u38 38) u102 102),(R (R Z7235 u82 82) u116 116)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z7548 u88 88),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1394,(R u49 Z2932 49),(R Z6350 u88 88)⟩,⟨(R Z403 u88 88),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R u63 Z3268 63),(R Z6881 u116 116)⟩,⟨Z721,(R u106 Z2172 106),Z3759,(R Z7125 u116 116)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u113 Z2636 113),(R (R Z5316 u22 22) u86 86),(R (R Z7287 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7596,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1478,(R u124 (R (R Z3119 u116 116) u123 123) 124),Z6566⟩,⟨Z459,(R u100 Z1851 100),Z3375,(R Z6948 u88 88)⟩,⟨(R u79 Z786 79),Z2329,Z3829,(R Z7177 u82 82)⟩,⟨Z1189,(R u113 Z2733 113),(R (R (R (R Z5385 u22 22) u38 38) u86 86) u102 102),Z7336⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7492 u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1287 u81 81),(R u63 Z2815 63),Z6098⟩,⟨⟨(R u15 Z308 15),(R Z7730 u116 116),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u26 Z1519 26),Z3197,(R (R Z6750 u82 82) u88 88)⟩,⟨(R u79 Z648 79),Z2016,Z3547,(R Z7051 u82 82)⟩,⟨Z975,(R u113 Z2525 113),(R (R Z4798 u22 22) u86 86),(R (R Z7213 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7519 u88 88) u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u26 Z1306 26),Z2878,(R (R Z6222 u82 82) u116 116)⟩,⟨Z372,(R u127 (R u79 Z1599 79) 127),Z3228,(R (R Z6803 u88 88) u116 116)⟩,⟨Z706,Z2083,Z3647,(R Z7093 u88 88)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R u113 Z2572 113),(R (R Z5197 u22 22) u86 86),(R Z7244 u82 82)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z7561 u88 88) u116 116),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u26 (R u12 Z1406 12) 26),(R u113 Z2955 113),(R Z6373 u88 88)⟩,⟨(R u1 Z415 1),(R u106 (R u100 Z1752 100) 106),(R u127 Z3292 127),Z6888⟩,⟨(R (R (R u15 Z741 15) u16 16) u47 47),(R u106 Z2182 106),Z3765,Z7144⟩,⟨Z1130,(R Z2670 u36 36),(R (R Z5341 u22 22) u86 86),(R Z7292 u82 82)⟩⟩,⟨⟨⟨Z244,Z7617,Z244,Z244⟩,Z1482,(R u63 Z3128 63),Z6710⟩,⟨(R (R Z506 u76 76) u90 90),(R (R (R u100 Z1868 100) u108 108) u116 116),Z3434,(R (R Z6956 u88 88) u116 116)⟩,⟨Z917,Z2348,Z3849,(R Z7182 u82 82)⟩,⟨Z1199,(R u113 Z2744 113),(R (R Z5409 u22 22) u86 86),Z7360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7395 u116 116),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1208 u22 22),(R (R Z2777 u22 22) u38 38),(R (R Z5722 u38 38) u102 102)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z7642,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,Z1496,(R u127 Z3154 127),Z6730⟩,⟨(R u107 (R u79 Z556 79) 107),Z1911,Z3488,(R Z6998 u116 116)⟩,⟨Z950,(R u106 Z2381 106),Z3875,(R Z7195 u82 82)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7501 u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z1294 26),(R u127 Z2841 127),(R Z6158 u116 116)⟩,⟨⟨(R u79 Z335 79),(R Z7831 u116 116),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1547 u86 86) u90 90),Z3214,(R Z6760 u82 82)⟩,⟨(R u79 Z660 79),(R Z2029 u111 111),Z3617,Z7067⟩,⟨Z981,(R u113 Z2534 113),(R (R Z5057 u22 22) u86 86),(R Z7223 u82 82)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7528 u88 88) u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1369,(R Z2906 u116 116),Z6250⟩,⟨Z390,Z1644,(R u127 Z3252 127),Z6817⟩,⟨Z714,(R u107 (R u106 Z2112 106) 107),Z3688,Z7105⟩,⟨(R (R Z1046 u17 17) u22 22),(R u49 Z2595 49),(R (R Z5207 u22 22) u86 86),(R Z7256 u82 82)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7566 u88 88),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u124 Z1429 124),(R u124 Z2992 124),(R Z6438 u116 116)⟩,⟨(R u65 Z441 65),(R u107 (R u100 Z1796 100) 107),Z3318,(R Z6910 u82 82)⟩,⟨(R u79 Z747 79),(R u107 Z2230 107),Z3799,(R Z7170 u116 116)⟩,⟨Z1174,(R u49 Z2705 49),(R (R Z5360 u22 22) u86 86),(R Z7313 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7404 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1273,Z2790,Z5990⟩,⟨⟨(R Z294 u86 86),Z7698,(R Z294 u86 86),(R Z294 u86 86)⟩,(R u26 Z1501 26),(R u127 Z3166 127),Z6736⟩,⟨(R u44 (R u12 Z585 12) 44),(R (R Z1922 u97 97) u102 102),Z3495,(R (R Z7039 u82 82) u88 88)⟩,⟨(R Z967 u81 81),(R u48 (R (R Z2478 u16 16) u47 47) 48),(R (R Z4768 u22 22) u86 86),(R (R Z7203 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7505 u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z1298 26),(R u127 Z2850 127),(R (R Z6178 u82 82) u88 88)⟩,⟨(R u79 Z344 79),(R (R Z1552 u86 86) u90 90),Z3220,(R Z6765 u88 88)⟩,⟨Z690,Z2040,Z3633,(R Z7083 u88 88)⟩,⟨Z985,(R u49 Z2544 49),(R (R Z5085 u22 22) u86 86),(R Z7227 u82 82)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7537 u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1390 u123 123),(R (R Z2911 u88 88) u116 116),Z6302⟩,⟨(R Z400 u88 88),(R Z1657 u88 88),(R u127 (R (R Z3263 u111 111) u123 123) 127),Z6847⟩,⟨Z718,(R u106 Z2169 106),Z3703,Z7118⟩,⟨Z1069,(R u49 Z2610 49),(R (R Z5282 u38 38) u102 102),(R Z7276 u82 82)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7587,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1452,(R u124 (R u106 Z3005 106) 124),(R Z6557 u116 116)⟩,⟨(R u65 Z450 65),(R u107 (R u100 Z1800 100) 107),Z3357,(R Z6929 u116 116)⟩,⟨(R u79 Z752 79),Z2295,Z3817,(R (R Z7174 u82 82) u88 88)⟩,⟨(R Z1180 u88 88),(R u113 Z2727 113),(R (R Z5370 u22 22) u86 86),Z7322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7489 u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1283 u81 81) u90 90),(R (R Z2803 u86 86) u102 102),Z6054⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z7716,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,(R u26 Z1512 26),Z3194,Z6746⟩,⟨(R u79 Z645 79),(R Z2003 u47 47),Z3517,(R Z7044 u82 82)⟩,⟨Z972,(R u49 Z2514 49),(R (R Z4788 u22 22) u86 86),(R (R Z7208 u82 82) u88 88)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z7512 u88 88),(R Z87 u82 82),(R Z87 u82 82)⟩,(R u26 Z1303 26),Z2871,(R Z6194 u82 82)⟩,⟨Z365,(R u127 (R u79 Z1589 79) 127),Z3225,(R Z6795 u88 88)⟩,⟨Z702,(R u100 Z2063 100),Z3641,(R Z7088 u88 88)⟩,⟨Z989,(R u49 Z2548 49),(R (R Z5193 u22 22) u86 86),(R Z7236 u82 82)⟩⟩,⟨⟨⟨Z173,(R (R Z7549 u88 88) u116 116),Z173,Z173⟩,(R u26 (R u12 Z1397 12) 26),(R u113 Z2943 113),(R Z6354 u88 88)⟩,⟨(R Z404 u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R u63 (R u48 Z3272 48) 63),(R Z6882 u116 116)⟩,⟨Z722,(R u106 Z2179 106),Z3760,Z7126⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2645 u116 116) u123 123),(R (R (R (R Z5318 u22 22) u38 38) u86 86) u102 102),(R Z7289 u82 82)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z7604,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1479,(R u124 (R (R Z3120 u108 108) u123 123) 124),Z6626⟩,⟨(R u26 (R u12 Z471 12) 26),(R u100 Z1857 100),Z3378,(R Z6949 u88 88)⟩,⟨(R u79 Z787 79),Z2338,Z3830,(R Z7178 u82 82)⟩,⟨Z1190,(R u113 Z2738 113),(R (R (R (R Z5387 u22 22) u38 38) u86 86) u102 102),(R Z7340 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7494 u88 88),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u26 Z1289 26),(R u63 Z2826 63),(R Z6102 u82 82)⟩,⟨⟨(R u15 Z320 15),(R Z7751 u116 116),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1529,Z3208,(R Z6751 u82 82)⟩,⟨(R u79 Z656 79),(R Z2024 u111 111),Z3589,(R Z7052 u82 82)⟩,⟨Z976,(R u113 Z2526 113),(R (R Z4829 u38 38) u102 102),(R (R Z7214 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7520 u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u26 Z1307 26),Z2883,(R Z6230 u82 82)⟩,⟨(R Z377 u16 16),Z1624,Z3229,(R Z6804 u88 88)⟩,⟨Z708,(R (R (R Z2104 u33 33) u42 42) u43 43),Z3649,(R Z7094 u88 88)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R u113 Z2573 113),(R (R (R (R Z5199 u22 22) u38 38) u86 86) u102 102),(R (R Z7245 u82 82) u116 116)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z7562 u88 88),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u26 (R u12 Z1408 12) 26),(R u113 Z2956 113),(R Z6374 u88 88)⟩,⟨(R u1 Z426 1),(R u106 (R u100 Z1753 100) 106),(R u127 Z3294 127),Z6890⟩,⟨(R u79 Z742 79),(R (R u106 Z2183 106) u108 108),Z3793,Z7151⟩,⟨Z1136,(R (R Z2671 u36 36) u60 60),(R (R (R (R Z5343 u22 22) u38 38) u86 86) u102 102),(R Z7304 u116 116)⟩⟩,⟨⟨⟨Z247,Z7629,Z247,Z247⟩,Z1483,(R u63 Z3140 63),Z6713⟩,⟨(R u15 (R u12 Z518 12) 15),(R (R (R u100 Z1869 100) u108 108) u116 116),Z3452,(R Z6957 u88 88)⟩,⟨(R Z940 u17 17),(R u48 Z2351 48),Z3854,(R Z7184 u82 82)⟩,⟨Z1200,(R u113 Z2745 113),(R (R Z5411 u22 22) u86 86),Z7361⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7396 u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1235,(R (R Z2778 u22 22) u38 38),(R (R Z5795 u38 38) u102 102)⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z7651,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,Z1497,(R u127 Z3163 127),(R Z6731 u82 82)⟩,⟨(R u107 (R u79 Z557 79) 107),(R (R Z1918 u97 97) u102 102),Z3489,Z6999⟩,⟨(R Z964 u81 81),(R u106 Z2393 106),Z3880,(R (R Z7199 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7502 u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u26 Z1295 26),(R u127 Z2846 127),Z6166⟩,⟨⟨(R u79 Z340 79),Z7832,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1548 u86 86) u90 90),Z3216,(R (R Z6761 u82 82) u116 116)⟩,⟨Z671,Z2030,Z3618,(R Z7068 u88 88)⟩,⟨Z982,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z5077 u22 22) u86 86),(R (R Z7224 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7529 u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1370,(R (R Z2907 u88 88) u116 116),Z6262⟩,⟨Z392,Z1645,(R u127 Z3254 127),Z6822⟩,⟨Z715,(R u107 (R u106 Z2113 106) 107),Z3690,Z7106⟩,⟨(R (R Z1048 u17 17) u22 22),(R u49 Z2596 49),(R (R Z5238 u38 38) u102 102),(R Z7264 u82 82)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z7567,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u124 Z1438 124),(R u124 (R u106 Z2994 106) 124),Z6446⟩,⟨(R u65 Z446 65),(R u100 Z1797 100),Z3320,(R (R Z6914 u82 82) u116 116)⟩,⟨(R u79 Z748 79),(R (R (R (R u107 Z2236 107) u108 108) u111 111) u123 123),Z3800,(R Z7171 u116 116)⟩,⟨(R Z1176 u88 88),(R u49 Z2706 49),(R (R (R (R Z5364 u22 22) u38 38) u86 86) u102 102),(R (R Z7317 u88 88) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7422,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1274,(R Z2800 u102 102),Z6022⟩,⟨⟨(R Z295 u102 102),Z7712,(R Z295 u102 102),(R Z295 u102 102)⟩,Z1503,Z3175,Z6737⟩,⟨(R (R u12 Z586 12) u16 16),Z1977,Z3496,(R Z7040 u82 82)⟩,⟨(R Z969 u81 81),(R u49 Z2509 49),(R (R Z4775 u38 38) u102 102),(R (R Z7204 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7509 u88 88) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z1299 26),(R u127 Z2852 127),(R Z6182 u82 82)⟩,⟨(R u79 Z346 79),(R u63 (R u15 Z1563 15) 63),Z3221,(R Z6776 u116 116)⟩,⟨Z691,(R u48 Z2050 48),Z3635,(R Z7084 u88 88)⟩,⟨Z986,(R u49 Z2545 49),(R (R Z5087 u22 22) u86 86),(R Z7229 u82 82)⟩⟩,⟨⟨⟨Z141,(R Z7538 u88 88),Z141,Z141⟩,(R Z1392 u123 123),Z2912,Z6310⟩,⟨Z401,Z1712,(R u63 Z3266 63),(R Z6866 u116 116)⟩,⟨Z719,(R u106 Z2170 106),Z3735,Z7119⟩,⟨(R (R Z1070 u81 81) u86 86),(R u113 Z2632 113),(R (R Z5314 u22 22) u86 86),(R Z7277 u82 82)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7594 u116 116),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1470,(R u124 Z3110 124),(R Z6558 u116 116)⟩,⟨(R u65 Z452 65),(R u100 Z1845 100),Z3372,(R Z6946 u88 88)⟩,⟨(R u79 Z754 79),(R Z2318 u47 47),Z3823,(R Z7175 u82 82)⟩,⟨Z1187,(R u113 Z2731 113),(R (R Z5372 u22 22) u86 86),(R Z7329 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7490 u88 88),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1285 u81 81) u90 90),(R (R Z2804 u86 86) u102 102),Z6062⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z7717,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,(R u26 Z1513 26),Z3195,Z6747⟩,⟨(R u79 Z646 79),Z2004,Z3519,(R Z7046 u82 82)⟩,⟨Z973,(R u49 Z2515 49),(R (R (R (R Z4790 u22 22) u38 38) u86 86) u102 102),(R (R Z7211 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7515 u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u26 Z1304 26),Z2872,(R Z6198 u82 82)⟩,⟨Z366,(R u127 (R u79 Z1595 79) 127),Z3226,(R Z6799 u88 88)⟩,⟨Z703,(R u100 Z2075 100),Z3642,(R Z7091 u88 88)⟩,⟨Z990,(R u49 Z2550 49),(R (R Z5195 u22 22) u86 86),(R Z7237 u82 82)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z7550 u88 88),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u12 Z1400 12),(R u113 Z2946 113),(R Z6358 u88 88)⟩,⟨(R Z405 u88 88),(R (R (R Z1736 u33 33) u36 36) u42 42),(R u63 (R u48 Z3274 48) 63),(R Z6884 u82 82)⟩,⟨Z723,(R u106 Z2180 106),Z3762,Z7127⟩,⟨(R Z1075 u81 81),(R (R Z2668 u36 36) u60 60),(R (R Z5324 u22 22) u86 86),(R (R Z7290 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z7611,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1480,(R u124 (R (R (R Z3121 u108 108) u116 116) u123 123) 124),Z6670⟩,⟨(R u106 Z492 106),(R (R (R u100 Z1865 100) u108 108) u116 116),Z3380,(R Z6952 u88 88)⟩,⟨(R u79 Z792 79),Z2341,Z3843,(R Z7180 u82 82)⟩,⟨Z1191,(R u113 Z2739 113),(R (R (R (R Z5389 u22 22) u38 38) u86 86) u102 102),(R Z7350 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7498 u88 88) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u26 Z1290 26),(R u127 Z2834 127),Z6106⟩,⟨⟨(R u79 Z328 79),Z7752,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1530,Z3210,(R Z6752 u82 82)⟩,⟨(R u79 Z657 79),(R Z2025 u111 111),Z3595,(R Z7054 u88 88)⟩,⟨Z977,(R u113 Z2527 113),(R (R Z4850 u38 38) u102 102),(R Z7215 u82 82)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7521 u88 88),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u26 Z1308 26),Z2884,Z6234⟩,⟨(R Z378 u16 16),(R Z1629 u16 16),(R u63 (R Z3247 u47 47) 63),(R Z6805 u88 88)⟩,⟨Z709,(R (R (R Z2107 u33 33) u42 42) u43 43),Z3661,Z7096⟩,⟨(R (R Z1021 u88 88) u116 116),(R u113 Z2575 113),(R (R Z5200 u22 22) u86 86),(R Z7247 u82 82)⟩⟩,⟨⟨⟨Z194,(R Z7563 u88 88),Z194,Z194⟩,(R u12 Z1411 12),(R u113 Z2958 113),(R (R Z6390 u88 88) u116 116)⟩,⟨(R u65 Z434 65),Z1765,(R u127 (R u124 Z3295 124) 127),Z6900⟩,⟨(R u79 Z743 79),(R (R u106 Z2186 106) u108 108),Z3794,(R Z7155 u116 116)⟩,⟨Z1153,(R (R Z2672 u36 36) u60 60),(R (R Z5349 u22 22) u86 86),(R Z7307 u88 88)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z7630 u116 116),(R Z269 u38 38),(R Z269 u38 38)⟩,Z1491,(R u127 Z3151 127),(R Z6714 u82 82)⟩,⟨(R u79 Z550 79),(R (R (R u100 Z1870 100) u108 108) u116 116),Z3456,(R Z6958 u88 88)⟩,⟨(R Z941 u17 17),(R u48 Z2352 48),Z3861,(R (R Z7185 u82 82) u116 116)⟩,⟨Z1201,Z2753,(R (R Z5599 u38 38) u102 102),(R Z7374 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15118 ok15118)
