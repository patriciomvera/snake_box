import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102265520603176) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 9150666010240467468316) (lf 1368103) (lf 1368103)) (node (lf 64327403610133) (lf 91269397528596) (lf 64327403610133) (lf 64327403610133)) (lf 16980599019)) (node (node (lf 109960827576454) (lf 112161125400640) (lf 109960827576454) (lf 109960827576454)) (node (lf 102816485367955) (lf 1080959575597416494) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725718556701) (lf 9002956954059747770404) (lf 68725718556701) (lf 68725718556701)) (lf 3293449)) (node (node (lf 10805715081) (lf 1135043458626453624) (lf 10805715081) (lf 10805715081)) (node (lf 66524279119913) (lf 927851480038883400) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315742763) (lf 129756465823826) (lf 7315742763) (lf 7315742763)) (lf 3227975)) (node (node (lf 14698111115) (lf 918836583665713176) (lf 14698111115) (lf 14698111115)) (node (lf 13490503816) (lf 120955406614536) (lf 13490503816) (lf 13490503816)) (lf 16846315699) (lf 734172510832263184))) (node (node (node (lf 1335443) (lf 131952334995496) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 918834384642424872) (lf 31338833174537) (lf 31338833174537)) (node (lf 1108004270019068054) (lf 7748542319452104507412) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 14020088513050675347548)) (node (node (lf 1155085) (lf 109964249694280) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 9150503893848021368884) (lf 101716973740181) (lf 101716973740181)) (node (lf 14765719712) (lf 134151559610406) (lf 14765719712) (lf 14765719712)) (lf 3473693)) (node (node (lf 15944596496403) (lf 79170474672144) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260109995) (lf 9150666036628746534988) (lf 138001260109995) (lf 138001260109995)) (node (lf 139104396091627) (lf 129755928952906) (lf 139104396091627) (lf 139104396091627)) (lf 3359067)) (node (node (lf 121506840682637) (lf 112155823800344) (lf 121506840682637) (lf 121506840682637)) (node (lf 1679437) (lf 81373255860236) (lf 1679437) (lf 1679437)) (lf 136905641205941) (lf 981891930814890000))) (node (node (node (lf 11074183301) (lf 100066497396790) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 138546787123240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136903762043081) (lf 7305658340891777351716) (lf 136903762043081) (lf 136903762043081)) (lf 1056879)) (node (node (lf 918813498284261508) (lf 1080976071694614604) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772796951) (lf 1080963973643763766) (lf 31339772796951) (lf 31339772796951)) (node (lf 1925315) (lf 129753781469226) (lf 1925315) (lf 1925315)) (lf 3457325)) (node (node (lf 98966516703364) (lf 900805692213133336) (lf 98966516703364) (lf 98966516703364)) (node (lf 5704884297) (lf 8707493781512778776584) (lf 5704884297) (lf 5704884297)) (node (lf 7584210991) (lf 9002984000946279481426) (lf 7584210991) (lf 7584210991)) (lf 3244397)) (node (node (lf 1319063) (lf 810733698323644444) (lf 1319063) (lf 1319063)) (node (lf 1062970472097464460) (lf 101164465455116) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16712130743) (lf 117658683621400))) (node (node (node (lf 1122313) (lf 918836589504331834) (lf 1122313) (lf 1122313)) (node (lf 11745419407) (lf 1117005965339246632) (lf 11745419407) (lf 11745419407)) (node (lf 120410684874907) (lf 8707691955289546227748) (lf 120410684874907) (lf 120410684874907)) (lf 8658034801)) (node (node (lf 11745222795) (lf 119859854393428) (lf 11745222795) (lf 11745222795)) (node (lf 1107986675685179542) (lf 1080976068271767616) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16040911015) (lf 8707773031077955321912) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 84628054144109948558278664) (lf 138546786926616) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 127008023109831) (lf 91268592222216) (lf 127008023109831) (lf 127008023109831)) (lf 1657395039200723052) (lf 3539321)) (node (node (lf 303139) (lf 85767544635420) (lf 303139) (lf 303139)) (node (lf 12470512451469814947858) (lf 120955675049996) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 141303956283577) (lf 918841536836894748)))) (node (node (node (node (lf 1106053) (lf 13086752808) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 837768490630152232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7852433429) (lf 97866467393556) (lf 7852433429) (lf 7852433429)) (lf 16846315707)) (node (node (lf 5033271307) (lf 13086916672) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 918833285130879028) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832853149) (lf 93469628776486) (lf 14832853149) (lf 14832853149)) (lf 3490065)) (node (node (lf 5570453523) (lf 900799095143333904) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023577) (lf 1117002666804412488) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906726059) (lf 134154915053656) (lf 15906726059) (lf 15906726059)) (lf 3490125)) (node (node (lf 51129237020685) (lf 113254932676632) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829979639883) (lf 7748524298456525225992) (lf 58829979639883) (lf 58829979639883)) (lf 68727597867123) (lf 837759150552727568))) (node (node (node (lf 1409359877) (lf 107214061174830) (lf 1409359877) (lf 1409359877)) (node (lf 3825541157) (lf 102258876825640) (lf 3825541157) (lf 3825541157)) (node (lf 48934106603593) (lf 134150351650836) (lf 48934106603593) (lf 48934106603593)) (lf 139105067180253)) (node (node (lf 1946263557) (lf 1080973874818842696) (lf 1946263557) (lf 1946263557)) (node (lf 134702322573461) (lf 963869282075836468) (lf 134702322573461) (lf 134702322573461)) (node (lf 942183) (lf 129753513033766) (lf 942183) (lf 942183)) (lf 3408159)) (node (node (lf 46732801187861) (lf 7379535378184181071888) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451504287914) (lf 1117010363385823316) (lf 137451504287914) (lf 137451504287914)) (node (lf 132507057823949) (lf 9002956974950468698186) (lf 132507057823949) (lf 132507057823949)) (lf 3490139)) (node (node (lf 990879889489084564) (lf 1117004865827602456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7315628109) (lf 90169349013516) (lf 7315628109) (lf 7315628109)) (lf 1135043461982863540) (lf 1134996725959720976))) (node (node (node (lf 4764803079) (lf 918841538581725238) (lf 4764803079) (lf 4764803079)) (node (lf 7315169293) (lf 963880277192015912) (lf 7315169293) (lf 7315169293)) (node (lf 50033349713947) (lf 8707610890496253411364) (lf 50033349713947) (lf 50033349713947)) (lf 1720445434587955310)) (node (node (lf 1171471) (lf 1135019267223158860) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 900819986669961270) (lf 101717107957911) (lf 101717107957911)) (node (lf 1597603) (lf 1458226) (lf 1597603) (lf 1597603)) (lf 3457327)) (node (node (lf 5838921751) (lf 98959536488472) (lf 5838921751) (lf 5838921751)) (node (lf 178126521434116) (lf 7748299118475156291592) (lf 178126521434116) (lf 178126521434116)) (lf 16175194347) (lf 3408241)) (node (node (lf 1237135) (lf 85767544438812) (lf 1237135) (lf 1237135)) (node (lf 1504262753983479822) (lf 115458116829196) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 16577781943) (lf 138551552344088))) (node (node (node (lf 40134926016521) (lf 102265520816186) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174669969) (lf 136347495596072) (lf 16174669969) (lf 16174669969)) (node (lf 1126020867820241050) (lf 1343524) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 17249050865)) (node (node (lf 13892968591) (lf 981902379597906006) (lf 13892968591) (lf 13892968591)) (node (lf 31339772813353) (lf 131948912214080) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108016365720617126) (lf 134152767569976) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473729)) (node (node (lf 84628054252200188107194376) (lf 900818886352863256) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8486430125394151096454) (lf 93467615510536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1990771) (lf 3391869)) (node (node (lf 1351843) (lf 8855337961075482624028) (lf 1351843) (lf 1351843)) (node (lf 981902380672499858) (lf 8117513225325939146764) (lf 981902380672499858) (lf 981902380672499858)) (lf 1153058410315284664) (lf 963877533110681628)))) (node (node (node (node (lf 1597573) (lf 112163272884264) (lf 1597573) (lf 1597573)) (node (lf 127005338427527) (lf 927840484519739432) (lf 127005338427527) (lf 127005338427527)) (node (lf 12618104419557713690646) (lf 9002839851673342902292) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 9298289549712696230074)) (node (node (lf 11476770955) (lf 131952334995520) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 7527172400960118521908) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353229) (lf 101166210285606) (lf 16980353229) (lf 16980353229)) (lf 3375385)) (node (node (lf 14161191059) (lf 702640709391581200) (lf 14161191059) (lf 14161191059)) (node (lf 12416630964) (lf 9298276015816687157320) (lf 12416630964) (lf 12416630964)) (node (lf 16846250155) (lf 111063962566726) (lf 16846250155) (lf 16846250155)) (lf 3490127)) (node (node (lf 10478164982626875817996) (lf 138546787123224) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 120410282221707) (lf 118756383326216) (lf 120410282221707) (lf 120410282221707)) (lf 68727329169461) (lf 900827137522073616))) (node (node (node (lf 2483200005) (lf 107214061338670) (lf 2483200005) (lf 2483200005)) (node (lf 3959808043) (lf 109955995140136) (lf 3959808043) (lf 3959808043)) (node (lf 48934106505241) (lf 9002956945263654748180) (lf 48934106505241) (lf 48934106505241)) (lf 139104664527069)) (node (node (lf 112709673787531) (lf 927853684363739212) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322458773) (lf 1135006070466052148) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990885) (lf 101166478721066) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 83418980840616371656237060) (lf 7527172381168909221904) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 175926222979104) (lf 1135039055815114836) (lf 175926222979104) (lf 175926222979104)) (node (lf 1135039063399416036) (lf 9003002010946742485066) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162467)) (node (node (lf 270363) (lf 131948912214040) (lf 270363) (lf 270363)) (node (lf 130306960629963) (lf 91268860657676) (lf 130306960629963) (lf 130306960629963)) (lf 2023543) (lf 13086556184))) (node (node (node (lf 11208302727) (lf 981884785264377910) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 1135017065582231592) (lf 1433647) (lf 1433647)) (node (lf 12765696388194831515674) (lf 93469494558756) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2056439)) (node (node (lf 5301739535) (lf 981897979403911246) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669463) (lf 1080963973643927606) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443547813) (lf 134152364916786) (lf 16443547813) (lf 16443547813)) (lf 3424567)) (node (node (lf 14429642887) (lf 109955994943512) (lf 14429642887) (lf 14429642887)) (node (lf 56630687948871) (lf 6789140484234552836104) (lf 56630687948871) (lf 56630687948871)) (lf 16040943823) (lf 3178869)) (node (node (lf 2214830097) (lf 1116978477548240924) (lf 2214830097) (lf 2214830097)) (node (lf 130855776895174) (lf 134149814779916) (lf 130855776895174) (lf 130855776895174)) (lf 8121131097) (lf 878301993364799516))) (node (node (node (lf 79791760605869320014209030) (lf 981891933633462330) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16107552912) (lf 1135024762163740712) (lf 16107552912) (lf 16107552912)) (node (lf 51133398294605) (lf 129753378816036) (lf 51133398294605) (lf 51133398294605)) (lf 2105585)) (node (node (lf 1224988445433233416) (lf 1080983768276009050) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524816023607) (lf 1135039055815114816) (lf 66524816023607) (lf 66524816023607)) (node (lf 7583899689) (lf 1654858) (lf 7583899689) (lf 7583899689)) (lf 3178821)) (node (node (lf 6107389979) (lf 100059853537304) (lf 6107389979) (lf 6107389979)) (node (lf 598087) (lf 97865662087176) (lf 598087) (lf 598087)) (lf 7718199347) (lf 3539325)) (node (node (lf 1351717) (lf 918820091528314908) (lf 1351717) (lf 1351717)) (node (lf 5973385299) (lf 9002983962463372509196) (lf 5973385299) (lf 5973385299)) (lf 2056315) (lf 1080971123422527516)))) (node (node (node (node (lf 1597575) (lf 13086916648) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 1116991671687872552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311441649815) (lf 129752305074196) (lf 119311441649815) (lf 119311441649815)) (lf 114852675792889672658419804)) (node (node (lf 11476885643) (lf 138551552344128) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864357) (lf 8855337974269622157364) (lf 64325255864357) (lf 64325255864357)) (node (lf 1135028616763637916) (lf 115459861659686) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3522841)) (node (node (lf 14161240211) (lf 810727101253877776) (lf 14161240211) (lf 14161240211)) (node (lf 1414197357163462698) (lf 1117004865827668044) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 8389533805) (lf 129755660517446) (lf 8389533805) (lf 8389533805)) (lf 3408215)) (node (node (lf 121506572230805) (lf 1080973869248479256) (lf 121506572230805) (lf 121506572230805)) (node (lf 8043708269824413548682) (lf 7969939270536971042824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 136905641320629) (lf 89619862028304))) (node (node (node (lf 10000343173) (lf 1135014320159031342) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 117653516058664) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 66526426865689) (lf 9003074038853966594068) (lf 66526426865689) (lf 66526426865689)) (lf 1139548161054703836)) (node (node (lf 112710479126669) (lf 963882481382768716) (lf 112710479126669) (lf 112710479126669)) (node (lf 9002839869819446395028) (lf 9298239976024551850036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1990887) (lf 108863060230186) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 85771907383428) (lf 918813494458548240) (lf 85771907383428) (lf 85771907383428)) (node (lf 1441222253865271328) (lf 6272523563778688778248) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 1135039063399366860) (lf 129757136912476) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3178857)) (node (node (lf 221199) (lf 1117012562409111576) (lf 221199) (lf 221199)) (node (lf 129757137707210) (lf 97865930522636) (lf 129757137707210) (lf 129757137707210)) (lf 7986667575) (lf 112161125400600))) (node (node (node (lf 11208417415) (lf 1135007172595253302) (lf 11208417415) (lf 11208417415)) (node (lf 1360147563759845390) (lf 1080976068271767592) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 138003542139083) (lf 97867541135396) (lf 138003542139083) (lf 138003542139083)) (lf 2105473)) (node (node (lf 9731956875) (lf 1117005970372755534) (lf 9731956875) (lf 9731956875)) (node (lf 135801968320663) (lf 918844280247222336) (lf 135801968320663) (lf 135801968320663)) (node (lf 974951) (lf 129754720993336) (lf 974951) (lf 974951)) (lf 3440955)) (node (node (lf 18143619751945) (lf 117653515862040) (lf 18143619751945) (lf 18143619751945)) (node (lf 127007486189767) (lf 7969732104954111623176) (lf 127007486189767) (lf 127007486189767)) (lf 16040714415) (lf 3408249)) (node (node (lf 4362346513) (lf 9150395794262824747036) (lf 4362346513) (lf 4362346513)) (node (lf 1071970524325265550) (lf 8117477196528920117260) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 136905775554777) (lf 900809546141335580))) (node (node (node (lf 79174032212100) (lf 1135009371618508858) (lf 79174032212100) (lf 79174032212100)) (node (lf 92487031319405306755432466) (lf 1135039055815114792) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398229021) (lf 120957285662756) (lf 51133398229021) (lf 51133398229021)) (lf 3260675)) (node (node (lf 9731956877) (lf 1135026965952036954) (lf 9731956877) (lf 9731956877)) (node (lf 35737953542185) (lf 8043699260418551283784) (lf 35737953542185) (lf 35737953542185)) (node (lf 1621361843396739112) (lf 1769560) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3293509)) (node (node (lf 14698127515) (lf 1116992771199516696) (lf 14698127515) (lf 14698127515)) (node (lf 598025) (lf 7969822176946659196936) (lf 598025) (lf 598025)) (lf 16443662515) (lf 3506559)) (node (node (lf 125356406513826) (lf 9298077833243826683932) (lf 125356406513826) (lf 125356406513826)) (node (lf 64327135158293) (lf 90169885884436) (lf 64327135158293) (lf 64327135158293)) (lf 8255332443) (lf 95668450738216))))) (node (node (node (node (node (lf 155653) (lf 107214866432040) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 810743593928343592) (lf 30239724216359) (lf 30239724216359)) (node (lf 7852499029) (lf 7748380189865518874644) (lf 7852499029) (lf 7852499029)) (lf 16980599003)) (node (node (lf 109960827576452) (lf 112163272884288) (lf 109960827576452) (lf 109960827576452)) (node (lf 133603213615283) (lf 819754092523339828) (lf 133603213615283) (lf 133603213615283)) (node (lf 68725718491165) (lf 8707836070477622345764) (lf 68725718491165) (lf 68725718491165)) (lf 3326217)) (node (node (lf 720655664502898824) (lf 702640708586242064) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279119897) (lf 963880277192114248) (lf 66524279119897) (lf 66524279119897)) (node (lf 16040960235) (lf 134154512400466) (lf 16040960235) (lf 16040960235)) (lf 3342663)) (node (node (lf 14698373275) (lf 1116994970222805016) (lf 14698373275) (lf 14698373275)) (node (lf 14497161352) (lf 129751499767816) (lf 14497161352) (lf 14497161352)) (lf 16309182643) (lf 878287698908119056))) (node (node (node (lf 1597587) (lf 131954482479144) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 1080963973643681832) (lf 3825541159) (lf 3825541159)) (node (lf 1108004270018969750) (lf 115458653700116) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 14020102025498824900700)) (node (node (lf 1946296333) (lf 963880284506996808) (lf 1946296333) (lf 1946296333)) (node (lf 134702591025331) (lf 9298077846437966217268) (lf 134702591025331) (lf 134702591025331)) (node (lf 140752254075040) (lf 108862791794726) (lf 140752254075040) (lf 140752254075040)) (lf 3490077)) (node (node (lf 29139004497941) (lf 1116971880478474256) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260109979) (lf 9298276018015710412876) (lf 138001260109979) (lf 138001260109979)) (node (lf 132507057873101) (lf 134153975529546) (lf 132507057873101) (lf 132507057873101)) (lf 3391835)) (node (node (lf 121506572181645) (lf 963882476215304216) (lf 121506572181645) (lf 121506572181645)) (node (lf 6241755211) (lf 7748299120674179547148) (lf 6241755211) (lf 6241755211)) (lf 139104664461493) (lf 1080971122617221136))) (node (node (node (lf 738671712145571973) (lf 107214598045750) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 2885984269) (lf 918844280247222312) (lf 2885984269) (lf 2885984269)) (node (lf 16711885001) (lf 91270471270436) (lf 16711885001) (lf 16711885001)) (lf 1007735)) (node (node (lf 918820095555379338) (lf 1080976073842098252) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11437512781245968695318) (lf 1116992771199598646) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1925283) (lf 108863060230186) (lf 1925283) (lf 1925283)) (lf 3359023)) (node (node (lf 1237015) (lf 918820090991050776) (lf 1237015) (lf 1237015)) (node (lf 178126521466952) (lf 6789068426640514777096) (lf 178126521466952) (lf 178126521466952)) (node (lf 7449927759) (lf 8707854110164899299410) (lf 7449927759) (lf 7449927759)) (lf 3211631)) (node (node (lf 1319055) (lf 85766202261532) (lf 1319055) (lf 1319055)) (node (lf 129757137707148) (lf 8707691942095406694412) (lf 129757137707148) (lf 129757137707148)) (lf 16577880279) (lf 117660831105048))) (node (node (node (lf 22541666164743) (lf 918841538850160698) (lf 22541666164743) (lf 22541666164743)) (node (lf 16040452263) (lf 117653516222504) (lf 16040452263) (lf 16040452263)) (node (lf 138003407790235) (lf 9002839860469435924516) (lf 138003407790235) (lf 138003407790235)) (lf 8658034753)) (node (node (lf 13892706443) (lf 131954482479188) (lf 13892706443) (lf 13892706443)) (node (lf 1107986125593821334) (lf 1117004865827602496) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16577781959) (lf 115461069619256) (lf 16577781959) (lf 16577781959)) (lf 3375425)) (node (node (lf 84628054252200188107210772) (lf 1116988373152940056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127007486173319) (lf 7969741112153366380552) (lf 127007486173319) (lf 127007486173319)) (lf 16175194349) (lf 3187075)) (node (node (lf 319523) (lf 1116978477548437532) (lf 319523) (lf 319523)) (node (lf 12470512453668838203410) (lf 129751768203276) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 136905641107641) (lf 927831143905607708)))) (node (node (node (node (lf 1138821) (lf 109962102112296) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 98960341893160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1761367) (lf 101165002326036) (lf 1761367) (lf 1761367)) (lf 16846250203)) (node (node (lf 2885804043) (lf 117660831105088) (lf 2885804043) (lf 2885804043)) (node (lf 1482805) (lf 98961684168756) (lf 1482805) (lf 1482805)) (node (lf 139103053766861) (lf 93469628776486) (lf 139103053766861) (lf 139103053766861)) (lf 3522833)) (node (node (lf 10134659219) (lf 918813493921251344) (lf 10134659219) (lf 10134659219)) (node (lf 66524279021593) (lf 1135017065582329928) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040943819) (lf 129757136912476) (lf 16040943819) (lf 16040943819)) (lf 3359055)) (node (node (lf 10477894764999764770828) (lf 5637668888) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12175328519691929477130) (lf 7969885227341442498568) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 68727597867093) (lf 89619861864464))) (node (node (node (lf 2483101701) (lf 900827139535339566) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 900822184887795752) (lf 2751766537) (lf 2751766537)) (node (lf 66526426882133) (lf 7969939277134040809492) (lf 66526426882133) (lf 66526426882133)) (lf 141304224719085)) (node (node (lf 5167489029) (lf 1117002671837872200) (lf 5167489029) (lf 5167489029)) (node (lf 101716973625493) (lf 981883680853753908) (lf 101716973625493) (lf 101716973625493)) (node (lf 1594336947366314018) (lf 134151559610406) (lf 1594336947366314018) (lf 1594336947366314018)) (lf 3440927)) (node (node (lf 83418980840616371656237074) (lf 900799095143661584) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 137451504287898) (lf 1080983764853276756) (lf 137451504287898) (lf 137451504287898)) (node (lf 139104396091597) (lf 8117540281008563880010) (lf 139104396091597) (lf 139104396091597)) (lf 3539291)) (node (node (lf 990879889489084556) (lf 1135019264605519896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6241755149) (lf 90169349013516) (lf 6241755149) (lf 6241755149)) (lf 1117027414004498612) (lf 1135014318145765392))) (node (node (node (lf 4765048839) (lf 927841589735833654) (lf 4765048839) (lf 4765048839)) (node (lf 164933992267812) (lf 981894675969933352) (lf 164933992267812) (lf 164933992267812)) (node (lf 12765561280206010400794) (lf 9002758795676143108132) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 2105595)) (node (node (lf 1140973579) (lf 1135019269370642508) (lf 1140973579) (lf 1140973579)) (node (lf 135802102669491) (lf 7896107283534492270646) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929278100447367282850) (lf 120958225186866) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162419)) (node (node (lf 12282159251) (lf 100059182333976) (lf 12282159251) (lf 12282159251)) (node (lf 178126521466884) (lf 8117233999950018412552) (lf 178126521466884) (lf 178126521466884)) (lf 16175194343) (lf 3457393)) (node (node (lf 87971266216078) (lf 963856087935942684) (lf 87971266216078) (lf 87971266216078)) (node (lf 1504262753983447054) (lf 118756651761676) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 16577650871) (lf 89620666974236))) (node (node (node (lf 40134926082057) (lf 107214866645050) (lf 40134926082057) (lf 40134926082057)) (node (lf 1425552) (lf 138546787287080) (lf 1425552) (lf 1425552)) (node (lf 1126020867820175514) (lf 115459727441956) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105597)) (node (node (lf 1187857) (lf 1080981571400237142) (lf 1187857) (lf 1187857)) (node (lf 31339772813337) (lf 136347495596096) (lf 31339772813337) (lf 31339772813337)) (node (lf 8121098343) (lf 9002956965054864048184) (lf 8121098343) (lf 8121098343)) (lf 3506497)) (node (node (lf 1269787) (lf 918833285130780696) (lf 1269787) (lf 1269787)) (node (lf 8486466154191170060422) (lf 93467615510536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986913395) (lf 3416479)) (node (node (lf 1368227) (lf 9150485866255372320796) (lf 1368227) (lf 1368227)) (node (lf 1089988771729391762) (lf 9002956940865608237068) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1121531563521802424) (lf 981874339434151964)))) (node (node (node (node (lf 1138823) (lf 113260637044776) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 98961684070440) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311441748167) (lf 1212436) (lf 119311441748167) (lf 119311441748167)) (lf 2072701)) (node (node (lf 13624254603) (lf 131954482479168) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 900818887158333492) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832738461) (lf 7969822193439333613606) (lf 14832738461) (lf 14832738461)) (lf 3424537)) (node (node (lf 12013723795) (lf 7379400270195359711248) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 963882476215369804) (lf 16644513974) (lf 16644513974)) (node (lf 15772246187) (lf 115462009143366) (lf 15772246187) (lf 15772246187)) (lf 3162451)) (node (node (lf 10478164980977407000588) (lf 918844280247222296) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 129207314800843) (lf 120955406614536) (lf 129207314800843) (lf 129207314800843)) (lf 13724918087124272185396) (lf 918823943845543952))) (node (node (node (lf 172037) (lf 981891932828155950) (lf 172037) (lf 172037)) (node (lf 7181131819) (lf 112155286831144) (lf 7181131819) (lf 7181131819)) (node (lf 66526426882073) (lf 8707836061681529323540) (lf 66526426882073) (lf 66526426882073)) (lf 1153060609606975724)) (node (node (lf 112710479093899) (lf 927853686511222860) (lf 112710479093899) (lf 112710479093899)) (node (lf 828761849185206420) (lf 9150548929844295155764) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1876163) (lf 7305739408983605051434) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 99516339626131) (lf 900799095949033488) (lf 99516339626131) (lf 99516339626131)) (node (lf 175930450911288) (lf 1135043453861691476) (lf 175930450911288) (lf 175930450911288)) (node (lf 1080994218402152652) (lf 129756465823826) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3195235)) (node (node (lf 270359) (lf 136347495596056) (lf 270359) (lf 270359)) (node (lf 121509793849485) (lf 6789167508031340363788) (lf 121509793849485) (lf 121509793849485)) (lf 8121147479) (lf 107214597963800))) (node (node (node (lf 13355786375) (lf 981891933365026870) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 112155823800360) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510733439179) (lf 7969759141945038684196) (lf 121510733439179) (lf 121510733439179)) (lf 2056431)) (node (node (lf 5301723147) (lf 981897981551394894) (lf 5301723147) (lf 5301723147)) (node (lf 100617327796375) (lf 1116994970222854202) (lf 100617327796375) (lf 100617327796375)) (node (lf 134156258156708) (lf 1507384) (lf 134156258156708) (lf 134156258156708)) (lf 3277113)) (node (node (lf 14429905047) (lf 112155286634520) (lf 14429905047) (lf 14429905047)) (node (lf 12027736546106405347334) (lf 90169080578056) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16040943791) (lf 3277173)) (node (node (lf 4362346525) (lf 1134992876326158364) (lf 4362346525) (lf 4362346525)) (node (lf 113813011087502) (lf 111060070252556) (lf 113813011087502) (lf 113813011087502)) (lf 8121131065) (lf 837759151358033948))) (node (node (node (lf 79791760605869320014209028) (lf 1080966176089964602) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1966224) (lf 1080983764853276712) (lf 1966224) (lf 1966224)) (node (lf 68725718605909) (lf 134151425392676) (lf 68725718605909) (lf 68725718605909)) (lf 3162371)) (node (node (lf 1224996691971784716) (lf 1080983770423492698) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772715033) (lf 1135043453861691456) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120770601) (lf 120959835799626) (lf 8120770601) (lf 8120770601)) (lf 3195205)) (node (node (lf 10537361555) (lf 900819985864507416) (lf 10537361555) (lf 10537361555)) (node (lf 4899528713) (lf 101164197019656) (lf 4899528713) (lf 4899528713)) (lf 16577896691) (lf 3359103)) (node (node (lf 3557105701) (lf 7896125283639350624284) (lf 3557105701) (lf 3557105701)) (node (lf 6241820755) (lf 8707854071681992327180) (lf 6241820755) (lf 6241820755)) (lf 8389615731) (lf 1116999920441557020)))) (node (node (node (node (lf 1204363) (lf 117660831105064) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 1135006070465789992) (lf 31338833174565) (lf 31338833174565)) (node (lf 135804116066455) (lf 134150351650836) (lf 135804116066455) (lf 135804116066455)) (lf 14020102025499227619436)) (node (node (lf 13624369291) (lf 918844286085726280) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864341) (lf 9150485879449511854132) (lf 64325255864341) (lf 64325255864341)) (node (lf 17248788697) (lf 118758396592166) (lf 17248788697) (lf 17248788697)) (lf 3375389)) (node (node (lf 14161436819) (lf 79169132494864) (lf 14161436819) (lf 14161436819)) (node (lf 1414197357163462682) (lf 1135019264605585484) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 7584194637) (lf 134153707094086) (lf 7584194637) (lf 7584194637)) (lf 3424599)) (node (node (lf 121506572230797) (lf 1117002666804314136) (lf 121506572230797) (lf 121506572230797)) (node (lf 8634004080183119200394) (lf 8117513223126915891208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104664576181) (lf 107212048072720))) (node (node (node (lf 11074084997) (lf 837768497676632116) (lf 11074084997) (lf 11074084997)) (node (lf 1053944579064422562) (lf 119852807749672) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 66526426767385) (lf 6272640672762163413028) (lf 66526426767385) (lf 66526426767385)) (lf 1153060609204256988)) (node (node (lf 112710479093893) (lf 963882483530252364) (lf 112710479093893) (lf 112710479093893)) (node (lf 1098977826827436180) (lf 9298276004821570879540) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1892547) (lf 1392682) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 98966516703378) (lf 981863889644453904) (lf 98966516703378) (lf 98966516703378)) (node (lf 1630403) (lf 6789032397843495747592) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 134155183489116) (lf 1957999) (lf 1957999)) (lf 3211625)) (node (node (lf 188431) (lf 1117024657037197336) (lf 188431) (lf 188431)) (node (lf 120960038027404) (lf 101164465455116) (lf 120960038027404) (lf 120960038027404)) (lf 16712130803) (lf 112163272884248))) (node (node (node (lf 13355901063) (lf 1135014320695902262) (lf 13355901063) (lf 13355901063)) (node (lf 11745452199) (lf 1117004865827602472) (lf 11745452199) (lf 11745452199)) (node (lf 121510733373595) (lf 101166076067876) (lf 121510733373595) (lf 121510733373595)) (lf 8658067577)) (node (node (lf 9731956871) (lf 1135020366734786638) (lf 9731956871) (lf 9731956871)) (node (lf 828762948696850582) (lf 109956800512064) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 843847) (lf 134152767569976) (lf 843847) (lf 843847)) (lf 3473723)) (node (node (lf 31337759285257) (lf 119852807553048) (lf 31337759285257) (lf 31337759285257)) (node (lf 113812943986823) (lf 8117306057544056471560) (lf 113812943986823) (lf 113812943986823)) (lf 8855513644349823500462) (lf 3424633)) (node (node (lf 10805813393) (lf 7527091322972686172188) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 8707773006888699510796) (lf 1728595) (lf 1728595)) (lf 136905775554745) (lf 900827138327379996))) (node (node (node (lf 900799099506311300) (lf 1135014320964337722) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816619602099) (lf 1135043453861691432) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725718605853) (lf 129753378816036) (lf 68725718605853) (lf 68725718605853)) (lf 3285391)) (node (node (lf 9731956873) (lf 1117024662070427760) (lf 9731956873) (lf 9731956873)) (node (lf 35737953542169) (lf 8855355999663247949896) (lf 35737953542169) (lf 35737953542169)) (node (lf 1621361844067827752) (lf 1802332) (lf 1621361844067827752) (lf 1621361844067827752)) (lf 3342661)) (node (node (lf 12550627475) (lf 1135007169977434136) (lf 12550627475) (lf 12550627475)) (node (lf 119310502125705) (lf 8117396129536604045320) (lf 119310502125705) (lf 119310502125705)) (lf 16577880275) (lf 3539327)) (node (node (lf 125355399856260) (lf 963856087936303132) (lf 125355399856260) (lf 125355399856260)) (node (lf 51133264076821) (lf 7748371182666264117268) (lf 51133264076821) (lf 51133264076821)) (lf 8255266907) (lf 107214061027368))))) (node (node (node (node (node (lf 286725) (lf 4295295011) (lf 286725) (lf 286725)) (node (lf 30239321546759) (lf 900815587817930792) (lf 30239321546759) (lf 30239321546759)) (node (lf 6241820693) (lf 9002758786880050085908) (lf 6241820693) (lf 6241820693)) (lf 16980598971)) (node (node (lf 1138699) (lf 113260637044800) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 7379517383576880857140) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832853197) (lf 9003001990056021557284) (lf 14832853197) (lf 14832853197)) (lf 3375377)) (node (node (lf 3422724115) (lf 79167521751056) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 981894675970031688) (lf 35737953443865) (lf 35737953443865)) (node (lf 16846266603) (lf 120960775323736) (lf 16846266603) (lf 16846266603)) (lf 3244363)) (node (node (lf 8043618171440365453450) (lf 109955995140120) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663051) (lf 134149546344456) (lf 1663051) (lf 1663051)) (lf 9224480056519836713138) (lf 89619861667856))) (node (node (node (lf 7158066364012550996100) (lf 136352529055784) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 1116992771199516712) (lf 2751782921) (lf 2751782921)) (node (lf 1108003719927611542) (lf 120956211920916) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139105067245805)) (node (node (lf 42333143965709) (lf 981894680869027912) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517816152213) (lf 927840484922605620) (lf 99517816152213) (lf 99517816152213)) (node (lf 17181671584) (lf 118758396592166) (lf 17181671584) (lf 17181671584)) (lf 3522845)) (node (node (lf 46731190542357) (lf 810727103401459728) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260044443) (lf 1117005965339295822) (lf 138001260044443) (lf 138001260044443)) (node (lf 139104127639757) (lf 7969939306820854759498) (lf 139104127639757) (lf 139104127639757)) (lf 3440987)) (node (node (lf 720662262378037388) (lf 981896874993221656) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7315497035) (lf 9002677717688710758412) (lf 7315497035) (lf 7315497035)) (lf 1135043461982863588) (lf 1116982327450206224))) (node (node (node (lf 1006706695) (lf 900827140072210486) (lf 1006706695) (lf 1006706695)) (node (lf 7315218469) (lf 927851479636181032) (lf 7315218469) (lf 7315218469)) (node (lf 136354006221000) (lf 7748380198661611896868) (lf 136354006221000) (lf 136354006221000)) (lf 1007727)) (node (node (lf 918820095354028164) (lf 1117004868713644108) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11437512781245968597014) (lf 1135007169977516086) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1990851) (lf 8707836073776157229098) (lf 1990851) (lf 1990851)) (lf 3408175)) (node (node (lf 3691192343) (lf 85767544340504) (lf 3691192343) (lf 3691192343)) (node (lf 1459212463857270788) (lf 81372987424776) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7449731119) (lf 9003002015344788996178) (lf 7449731119) (lf 7449731119)) (lf 3285391)) (node (node (lf 1269911) (lf 900805692213231644) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 108861046964236) (lf 1695823) (lf 1695823)) (lf 16577880247) (lf 131954482479128))) (node (node (node (lf 22541666230281) (lf 927843788759089210) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040452239) (lf 119852807913512) (lf 16040452239) (lf 16040452239)) (node (lf 1126020867820241098) (lf 108862657576996) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8657969217)) (node (node (lf 11745222791) (lf 136352529055828) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 1135019264605519936) (lf 1515577) (lf 1515577)) (node (lf 16577781927) (lf 118759604551736) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 84628054252196339615170568) (lf 819754091852234776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8486466157489772093634) (lf 8707610875103090622472) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 17248952557) (lf 3219847)) (node (node (lf 352291) (lf 7527172387765978988572) (lf 352291) (lf 352291)) (node (lf 133605361377491) (lf 134149814779916) (lf 133605361377491) (lf 133605361377491)) (lf 141303956054201) (lf 927848736091652124)))) (node (node (node (node (lf 1204357) (lf 109964249595944) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 900818886352863272) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834326425623) (lf 101165002326036) (lf 47834326425623) (lf 47834326425623)) (lf 16846250171)) (node (node (lf 9597722763) (lf 119857706909760) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 1116991671687970868) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733389981) (lf 97867675353126) (lf 121510733389981) (lf 121510733389981)) (lf 3178773)) (node (node (lf 10403094675) (lf 79170474541072) (lf 10403094675) (lf 10403094675)) (node (lf 94300641405253634983526424) (lf 9150548940839411433544) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16040943787) (lf 134155183489116) (lf 16040943787) (lf 16040943787)) (lf 3408207)) (node (node (lf 85837127537679366701088780) (lf 131948912050200) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 120410416455883) (lf 9002902895471056437256) (lf 120410416455883) (lf 120410416455883)) (lf 68727597867061) (lf 107212047908880))) (node (node (node (lf 73733) (lf 918841538044854318) (lf 73733) (lf 73733)) (node (lf 3825541129) (lf 1080966172666970152) (lf 3825541129) (lf 3825541129)) (node (lf 48934106603545) (lf 8117513229723985657876) (lf 48934106603545) (lf 48934106603545)) (lf 141304224719069)) (node (node (lf 5167620109) (lf 1135017068199903304) (lf 5167620109) (lf 5167620109)) (node (lf 134702591025317) (lf 1080962874132299828) (lf 134702591025317) (lf 134702591025317)) (node (lf 1892581) (lf 9002956955159259398182) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 83418980840614172431630340) (lf 79170474868752) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 137451504222362) (lf 1117012562409111636) (lf 137451504222362) (lf 137451504222362)) (node (lf 139104127590605) (lf 9002983996548232970314) (lf 139104127590605) (lf 139104127590605)) (lf 3318163)) (node (node (lf 990878240020267148) (lf 1117005965339246616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7315496973) (lf 7969732107153134878732) (lf 7315496973) (lf 7315496973)) (lf 1135041812513980596) (lf 89620666875928))) (node (node (node (lf 9597689991) (lf 927848737836482614) (lf 9597689991) (lf 9597689991)) (node (lf 164933992267788) (lf 1080973869248479272) (lf 164933992267788) (lf 164933992267788)) (node (lf 12765696388745191374874) (lf 6789167521225479897124) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 2105591)) (node (node (lf 1140973575) (lf 113262784577614) (lf 1140973575) (lf 1140973575)) (node (lf 101717107859607) (lf 9150485880549023481910) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443613413) (lf 129754318340146) (lf 16443613413) (lf 16443613413)) (lf 3326259)) (node (node (lf 14429642899) (lf 102258474024984) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 9002677715489687502856) (lf 1630279) (lf 1630279)) (lf 16175194319) (lf 3482023)) (node (node (lf 1318945) (lf 981870486713860124) (lf 1318945) (lf 1318945)) (node (lf 131405532717255) (lf 120955675049996) (lf 131405532717255) (lf 131405532717255)) (lf 9150697582724241866934) (lf 878297595318222876))) (node (node (node (lf 79791760605864921497911300) (lf 963877535123947578) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1966254) (lf 1080981565829988392) (lf 1966254) (lf 1966254)) (node (lf 1126020317460381850) (lf 118758262374436) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 17249018097)) (node (node (lf 10035172900632860393480) (lf 1117010368419266646) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558569) (lf 1117012562409111616) (lf 35737953558569) (lf 35737953558569)) (node (lf 8121098313) (lf 8707836081472738623544) (lf 8121098313) (lf 8121098313)) (lf 3522881)) (node (node (lf 3959660571) (lf 98961684070424) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 8707628889501600137224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7852679251) (lf 3441021)) (node (node (lf 1400995) (lf 9298059818845317169180) (lf 1400995) (lf 1400995)) (node (lf 1089990970752647314) (lf 8117540246923703418892) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1153058410315055288) (lf 981891931620196380)))) (node (node (node (node (lf 1204359) (lf 113262784528424) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652258) (lf 963869282075574312) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 135804250415315) (lf 115458653700116) (lf 135804250415315) (lf 135804250415315)) (lf 68727732084845)) (node (node (lf 11476787339) (lf 136352529055808) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 7896107282434980642868) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980353181) (lf 8707691956389057855526) (lf 16980353181) (lf 16980353181)) (lf 3473689)) (node (node (lf 14161207443) (lf 7526974222785304559632) (lf 14161207443) (lf 14161207443)) (node (lf 16644513972) (lf 981896874993287244) (lf 16644513972) (lf 16644513972)) (node (lf 1941613) (lf 118760544075846) (lf 1941613) (lf 1941613)) (lf 3277139)) (node (node (lf 10478164982626875768844) (lf 109956800512024) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 120410416439435) (lf 129751499767816) (lf 120410416439435) (lf 120410416439435)) (lf 13724936101522781667380) (lf 918841536031588368))) (node (node (node (lf 303109) (lf 1080971124630487086) (lf 303109) (lf 303109)) (node (lf 102816082649227) (lf 113254932676648) (lf 102816082649227) (lf 102816082649227)) (node (lf 66526426865737) (lf 9002983966861419020308) (lf 66526426865737) (lf 66526426865737)) (lf 1153060609606975708)) (node (node (lf 86321394720901) (lf 112161125466188) (lf 86321394720901) (lf 86321394720901)) (node (lf 1098979476296319140) (lf 9150566944242804670516) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1876131) (lf 101166478721066) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 99516339626117) (lf 9150485859658302554128) (lf 99516339626117) (lf 99516339626117)) (node (lf 1441222253865271328) (lf 9298276037806919712880) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 1135039063399416012) (lf 134154512400466) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3309923)) (node (node (lf 270351) (lf 1117010363385823256) (lf 270351) (lf 270351)) (node (lf 130305886871693) (lf 93467883945996) (lf 130305886871693) (lf 130305886871693)) (lf 8121147447) (lf 13086752792))) (node (node (node (lf 11208351879) (lf 1080971125167358006) (lf 11208351879) (lf 11208351879)) (node (lf 1360112928808026126) (lf 963882476215304232) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 138003542139091) (lf 6789203550022498926628) (lf 138003542139091) (lf 138003542139091)) (lf 2023663)) (node (node (lf 5301723143) (lf 1080977173353726030) (lf 5301723143) (lf 5301723143)) (node (lf 135801968418983) (lf 1080966172667183162) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892455) (lf 118759604551736) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 963870385950048390) (lf 113254932480024) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12027736550504451858438) (lf 7305649318299359805448) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040911055) (lf 3309941)) (node (node (lf 2214797329) (lf 7379508363183486566428) (lf 2214797329) (lf 2214797329)) (node (lf 130855776895118) (lf 7748542315054057996300) (lf 130855776895118) (lf 130855776895118)) (lf 8120901689) (lf 89620667170844))) (node (node (node (lf 110510650499207) (lf 1080971125435793466) (lf 110510650499207) (lf 110510650499207)) (node (lf 1466419) (lf 1117012562409111592) (lf 1466419) (lf 1466419)) (node (lf 51133398294557) (lf 108862657576996) (lf 51133398294557) (lf 51133398294557)) (lf 3187075)) (node (node (lf 1224996691971784712) (lf 1117012567442522202) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279136297) (lf 918844280784126024) (lf 66524279136297) (lf 66524279136297)) (node (lf 1621361844068073544) (lf 134153975529546) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3227973)) (node (node (lf 10537361547) (lf 918834384642424856) (lf 10537361547) (lf 10537361547)) (node (lf 4899528713) (lf 7305739390291907379208) (lf 4899528713) (lf 4899528713)) (lf 16846332147) (lf 3383707)) (node (node (lf 10773132748219717271556) (lf 8855355975473992138780) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7852433491) (lf 6789140490831622602772) (lf 7852433491) (lf 7852433491)) (lf 8389615707) (lf 1134996726765027356)))) (node (node (node (node (lf 1335435) (lf 119857706909736) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 100059853537320) (lf 22542605918217) (lf 22542605918217)) (node (lf 1108004270019068102) (lf 7748524305053594992660) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 14020102025499227619420)) (node (node (lf 13624500363) (lf 918844288233209928) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 9298059832039456702516) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832836769) (lf 120957419880486) (lf 14832836769) (lf 14832836769)) (lf 3391773)) (node (node (lf 7748434236364146507923) (lf 900799095143464976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414197357163397146) (lf 9150548943038434689100) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 8389501005) (lf 115462277578826) (lf 8389501005) (lf 8389501005)) (lf 3490135)) (node (node (lf 88521223348365) (lf 1135017065582231576) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634058123378647646346) (lf 9002956938666584981512) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 139104933028069) (lf 963859940119330832))) (node (node (node (lf 10000375941) (lf 900827139937992756) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 131948912050216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14564384969) (lf 6789149506826970382372) (lf 14564384969) (lf 14564384969)) (lf 1056891)) (node (node (lf 702640716170477700) (lf 981896879892283468) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1098979476296204436) (lf 900819985864589366) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1892515) (lf 118758665027626) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 98966046916740) (lf 1134986279256752144) (lf 98966046916740) (lf 98966046916740)) (node (lf 1663171) (lf 76974940848136) (lf 1663171) (lf 1663171)) (node (lf 7584211047) (lf 134156257230956) (lf 7584211047) (lf 7584211047)) (lf 3260777)) (node (node (lf 1288047087359016974) (lf 1135039055815114776) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 129756131049612) (lf 7305739392490930634764) (lf 129756131049612) (lf 129756131049612)) (lf 16712130791) (lf 113262784528408))) (node (node (node (lf 13356032135) (lf 102265520652346) (lf 13356032135) (lf 13356032135)) (node (lf 11745452175) (lf 1135019264605519912) (lf 11745452175) (lf 11745452175)) (node (lf 138003542139035) (lf 101166076067876) (lf 138003542139035) (lf 138003542139035)) (lf 8658067569)) (node (node (lf 11745239183) (lf 1135020368882270286) (lf 11745239183) (lf 11745239183)) (node (lf 1107986675685277862) (lf 1117002666804314176) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 843815) (lf 108863999754296) (lf 843815) (lf 843815)) (lf 3506491)) (node (node (lf 48929945329673) (lf 131948911853592) (lf 48929945329673) (lf 48929945329673)) (node (lf 127008023060679) (lf 8707601867903835865096) (lf 127008023060679) (lf 127008023060679)) (lf 1974385) (lf 3449251)) (node (node (lf 1319069) (lf 900805692213428252) (lf 1319069) (lf 1319069)) (node (lf 50033618231379) (lf 115458116829196) (lf 50033618231379) (lf 50033618231379)) (lf 136905775325369) (lf 918820090991108124))) (node (node (node (lf 900799099506311300) (lf 109962102112320) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617462112403) (lf 9150395804158429397038) (lf 100617462112403) (lf 100617462112403)) (node (lf 68725718556749) (lf 134151425392676) (lf 68725718556749) (lf 68725718556749)) (lf 3178761)) (node (node (lf 9731940489) (lf 1135039058432458864) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023605) (lf 9150503904843137646664) (lf 66524816023605) (lf 66524816023605)) (node (lf 7449976939) (lf 1933420) (lf 7449976939) (lf 7449976939)) (lf 3162439)) (node (node (lf 14698111123) (lf 102258876825624) (lf 14698111123) (lf 14698111123)) (node (lf 14497161414) (lf 8707691939896383438856) (lf 14497161414) (lf 14497161414)) (lf 16577880243) (lf 13086916643)) (node (node (lf 1026919682161262724) (lf 1080949679992766492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7852466261) (lf 9002749779680795328532) (lf 7852466261) (lf 7852466261)) (lf 8255135803) (lf 107214463729704))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 10939269160) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 88859811120685952419553314) (lf 819754091852234792) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 64327672045589) (lf 6789203541226405904404) (lf 64327672045589) (lf 64327672045589)) (lf 16846315739)) (node (node (lf 1812045835) (lf 113262784528448) (lf 1812045835) (lf 1812045835)) (node (lf 8929061900174174208146) (lf 900818886352961588) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16980353243) (lf 6789167522324991524902) (lf 16980353243) (lf 16980353243)) (lf 3457297)) (node (node (lf 5570207763) (lf 79169132363792) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023593) (lf 1080973869248577608) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906726091) (lf 129756868477016) (lf 15906726091) (lf 15906726091)) (lf 3457357)) (node (node (lf 1286173) (lf 112155286831128) (lf 1286173) (lf 1286173)) (node (lf 50033081294923) (lf 108860778528776) (lf 50033081294923) (lf 50033081294923)) (lf 2007157) (lf 107212047712272))) (node (node (node (lf 1089541) (lf 138549404860456) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 1135007169977434152) (lf 31338833158153) (lf 31338833158153)) (node (lf 1777753) (lf 129752305074196) (lf 1777753) (lf 1777753)) (lf 139105067245789)) (node (node (lf 5167521805) (lf 981894683016511560) (lf 5167521805) (lf 5167521805)) (node (lf 134702322573477) (lf 9150512901047276126260) (lf 134702322573477) (lf 134702322573477)) (node (lf 17181638816) (lf 120957419880486) (lf 17181638816) (lf 17181638816)) (lf 3359007)) (node (node (lf 46732801155093) (lf 9150395787665754980368) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816283967642) (lf 1080981565829988436) (lf 102816283967642) (lf 102816283967642)) (node (lf 139104396091621) (lf 8117513259410799607882) (lf 139104396091621) (lf 139104396091621)) (lf 3473755)) (node (node (lf 8117288054694580748428) (lf 1080976068271767576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5167996941) (lf 6789140486433576091660) (lf 5167996941) (lf 5167996941)) (lf 9298276040563618513076) (lf 1116999919636250640))) (node (node (node (lf 2617319431) (lf 918834390481076278) (lf 2617319431) (lf 2617319431)) (node (lf 7315218445) (lf 109956800512040) (lf 7315218445) (lf 7315218445)) (node (lf 51133398278219) (lf 7969741127546529169444) (lf 51133398278219) (lf 51133398278219)) (lf 974959)) (node (node (lf 918820095555379332) (lf 1117004870861127756) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101717107957927) (lf 7527172402059630149686) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990819) (lf 101167015591986) (lf 1990819) (lf 1990819)) (lf 3440943)) (node (node (lf 5838675991) (lf 1116978477548142616) (lf 5838675991) (lf 5838675991)) (node (lf 178125984563204) (lf 81372987424776) (lf 178125984563204) (lf 178125984563204)) (node (lf 110620845065368920025317422) (lf 9003074078436385194076) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375473)) (node (node (lf 1269903) (lf 918820090991149084) (lf 1269903) (lf 1269903)) (node (lf 61028197556239) (lf 1146892) (lf 61028197556239) (lf 61028197556239)) (lf 16577781975) (lf 136352529055768))) (node (node (node (lf 40133852274697) (lf 927848738104918074) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071952929991475342) (lf 131948912214056) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990912328639266970) (lf 111061680865316) (lf 990912328639266970) (lf 990912328639266970)) (lf 17249050873)) (node (node (lf 13892706439) (lf 138551552344148) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558581) (lf 1117005965339246656) (lf 35737953558581) (lf 35737953558581)) (node (lf 15503777959) (lf 129754720993336) (lf 15503777959) (lf 15503777959)) (lf 3440961)) (node (node (lf 84628054252200188107210760) (lf 98960341893144) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7896134315035445444742) (lf 6789167505832317108232) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 140753663541484) (lf 3375485)) (node (node (lf 417827) (lf 900805693018800156) (lf 417827) (lf 417827)) (node (lf 1089990970954113218) (lf 7969939272735994298380) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1153058410315284696) (lf 107212853379100)))) (node (node (node (node (lf 1335429) (lf 112161125400616) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 918833285130780712) (lf 127005875364007) (lf 127005875364007)) (node (lf 12618104419557713788950) (lf 7748461254658811691028) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16846119099)) (node (node (lf 10403029131) (lf 119859854393408) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864371) (lf 1135006070465888308) (lf 64325255864371) (lf 64325255864371)) (node (lf 139103053766813) (lf 101166210285606) (lf 139103053766813) (lf 139103053766813)) (lf 3326229)) (node (node (lf 12013707411) (lf 1116971880478343184) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297269) (lf 9298239987019668127816) (lf 136901614297269) (lf 136901614297269)) (node (lf 16846250187) (lf 134156257230956) (lf 16846250187) (lf 16846250187)) (lf 3457359)) (node (node (lf 10478164982626875818004) (lf 136347495432216) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 113813212455051) (lf 115457848393736) (lf 113813212455051) (lf 113813212455051)) (lf 66528305913909) (lf 900809545336029200))) (node (node (node (lf 106501) (lf 927848737299611694) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 1116994970222805032) (lf 1400875) (lf 1400875)) (node (lf 66526426882121) (lf 8707809040083765051412) (lf 66526426882121) (lf 66526426882121)) (lf 141304224653533)) (node (node (lf 86321394720907) (lf 1135017070347386952) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025301) (lf 1116991671688134708) (lf 134702591025301) (lf 134702591025301)) (node (lf 1925349) (lf 97867943788586) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 83418980840616371454885892) (lf 1116971880478670864) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126002723126591642) (lf 1117024657037197396) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9298240007368016167116) (lf 8707854105766852788298) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3514795)) (node (node (lf 990879889489035404) (lf 117653516222488) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12249124504285601153036) (lf 91268860657676) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1135043461982748852) (lf 107212852920344))) (node (node (node (lf 10134560903) (lf 107214598209590) (lf 10134560903) (lf 10134560903)) (node (lf 164933992218636) (lf 1117002666804314152) (lf 164933992218636) (lf 164933992218636)) (node (lf 12765696388745191309338) (lf 93469494558756) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2105583)) (node (node (lf 3154255887) (lf 963883583041880142) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 963870381587464246) (lf 135802102669479) (lf 135802102669479)) (node (lf 15906676901) (lf 134152364916786) (lf 15906676901) (lf 15906676901)) (lf 3359031)) (node (node (lf 12282159239) (lf 4295295000) (lf 12282159239) (lf 12282159239)) (node (lf 47834058006599) (lf 6272631650169745866760) (lf 47834058006599) (lf 47834058006599)) (lf 16175194287) (lf 3539313)) (node (node (lf 2214830105) (lf 1080949679992406044) (lf 2214830105) (lf 2214830105)) (node (lf 113813078204559) (lf 129751768203276) (lf 113813078204559) (lf 113813078204559)) (lf 2039929) (lf 819744752848519196))) (node (node (node (lf 79791760605869319544422404) (lf 981886984287633466) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16107552912) (lf 1117010363385823272) (lf 16107552912) (lf 16107552912)) (node (lf 1810525) (lf 120957285662756) (lf 1810525) (lf 1810525)) (lf 2105593)) (node (node (lf 10035172900632860393480) (lf 1135024766928781398) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558553) (lf 1117024657037197376) (lf 35737953558553) (lf 35737953558553)) (node (lf 8121098281) (lf 1622086) (lf 8121098281) (lf 8121098281)) (lf 3547567)) (node (node (lf 6107144219) (lf 1116991671687872536) (lf 6107144219) (lf 6107144219)) (node (lf 1646665) (lf 97865662087176) (lf 1646665) (lf 1646665)) (lf 7852679219) (lf 3506557)) (node (node (lf 1466531) (lf 7600977378459460927516) (lf 1466531) (lf 1466531)) (node (lf 8929206034056095482002) (lf 8707836057283482812428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1153058410180837560) (lf 1080953531236483100)))) (node (node (node (node (lf 1335431) (lf 5637472291) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 1080962874132037672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135804250415303) (lf 118757188632596) (lf 135804250415303) (lf 135804250415303)) (lf 70926889558125)) (node (node (lf 13624270987) (lf 138549404860480) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 8043681235024925491252) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103053652125) (lf 1359910) (lf 139103053652125) (lf 139103053652125)) (lf 3490073)) (node (node (lf 12013756563) (lf 702640712344371216) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1080976068271833164) (lf 1531963) (lf 1531963)) (node (lf 68727060930637) (lf 120959567364166) (lf 68727060930637) (lf 68727060930637)) (lf 3359063)) (node (node (lf 86322065875085) (lf 963880277192015896) (lf 86322065875085) (lf 86322065875085)) (node (lf 8634058124478226456770) (lf 134149546344456) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 139104933028083) (lf 927831143100301328))) (node (node (node (lf 9463472261) (lf 1116999921649516590) (lf 9463472261) (lf 9463472261)) (node (lf 129204361715851) (lf 5637668904) (lf 129204361715851) (lf 129204361715851)) (node (lf 48933972287513) (lf 9003001981259928535060) (lf 48933972287513) (lf 48933972287513)) (lf 1153060609606910172)) (node (node (lf 112709673787525) (lf 112163272949836) (lf 112709673787525) (lf 112709673787525)) (node (lf 1098979476296319124) (lf 9150666023434607001652) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1925351) (lf 8707691958588081111082) (lf 1925351) (lf 1925351)) (lf 3260709)) (node (node (lf 810733704834072708) (lf 9298059812248247402512) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 175930450911264) (lf 6051162634893771505672) (lf 175930450911264) (lf 175930450911264)) (node (lf 1135037413930598604) (lf 129756868477016) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342691)) (node (node (lf 221207) (lf 1135024762163740696) (lf 221207) (lf 221207)) (node (lf 130306960629901) (lf 7969759128750899150860) (lf 130306960629901) (lf 130306960629901)) (lf 7986896983) (lf 109964249595928))) (node (node (node (lf 13355835527) (lf 1116999922186387510) (lf 13355835527) (lf 13355835527)) (node (lf 1360147563759878158) (lf 981896874993221672) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 121510733439131) (lf 97867541135396) (lf 121510733439131) (lf 121510733439131)) (lf 140754267586798)) (node (node (lf 5301985295) (lf 1117005968225271886) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418967) (lf 1116994970223018042) (lf 135801968418967) (lf 135801968418967)) (node (lf 909415) (lf 120958627840056) (lf 909415) (lf 909415)) (lf 3391803)) (node (node (lf 31337759301653) (lf 5637472280) (lf 31337759301653) (lf 31337759301653)) (node (lf 118211393167559) (lf 90169080578056) (lf 118211393167559) (lf 118211393167559)) (lf 16040911023) (lf 3252619)) (node (node (lf 4362346521) (lf 810733700471226396) (lf 4362346521) (lf 4362346521)) (node (lf 130855776862350) (lf 7969903243938975268876) (lf 130855776862350) (lf 130855776862350)) (lf 113643749955258445950812216) (lf 107212853215260))) (node (node (node (lf 110510650499205) (lf 1116999922454822970) (lf 110510650499205) (lf 110510650499205)) (node (lf 92487031301390908245950482) (lf 1117024657037197352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725718605901) (lf 118758262374436) (lf 68725718605901) (lf 68725718605901)) (lf 3219847)) (node (node (lf 1224996691971768328) (lf 1135026963804553306) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524279136281) (lf 7896125307828606435400) (lf 66524279136281) (lf 66524279136281)) (node (lf 1621357445350228008) (lf 1720402) (lf 1621357445350228008) (lf 1621357445350228008)) (lf 3260741)) (node (node (lf 12550643867) (lf 1080963973643681816) (lf 12550643867) (lf 12550643867)) (node (lf 729161) (lf 101164197019656) (lf 729161) (lf 729161)) (lf 16443662547) (lf 3408255)) (node (node (lf 98967120789636) (lf 9150503880653881835548) (lf 98967120789636) (lf 98967120789636)) (node (lf 5704933397) (lf 90169885884436) (lf 5704933397) (lf 5704933397)) (lf 8389615675) (lf 1135014318951071772)))) (node (node (node (node (lf 1597579) (lf 119859854393384) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 900819985864507432) (lf 2751782949) (lf 2751782949)) (node (lf 972895731106496662) (lf 111060607123476) (lf 972895731106496662) (lf 972895731106496662)) (lf 14020102025499227553884)) (node (node (lf 7453250302387237781643) (lf 927851487487967304) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 8855355988668131672116) (lf 101716973740197) (lf 101716973740197)) (node (lf 17181671640) (lf 129753513033766) (lf 17181671640) (lf 17181671640)) (lf 3440925)) (node (node (lf 1220629) (lf 918813493921382416) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 9150566957436944203852) (lf 102816351084699) (lf 102816351084699)) (node (lf 13429788193594314408012) (lf 120959835799626) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3539287)) (node (node (lf 121506840682645) (lf 927853678659469336) (lf 121506840682645) (lf 121506840682645)) (node (lf 8634058124478159274122) (lf 9003001974662858768392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139104933028021) (lf 981874338628845584))) (node (node (node (lf 11074117765) (lf 1116991671687872547) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578863022218) (lf 136347495432232) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16711885015) (lf 91270471270436) (lf 16711885015) (lf 16711885015)) (lf 1056887)) (node (node (lf 7526974222789667537028) (lf 981896882039767116) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 918834384642506806) (lf 1499191) (lf 1499191)) (node (lf 1990891) (lf 120957688315946) (lf 1990891) (lf 1990891)) (lf 3391789)) (node (node (lf 810733704834072708) (lf 85764591550488) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1728707) (lf 76974940848136) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 8707836095766389784658) (lf 7584211023) (lf 7584211023)) (lf 3309929)) (node (node (lf 1319067) (lf 1135043453861691416) (lf 1319067) (lf 1319067)) (node (lf 1062970472097464460) (lf 7453313345080875483148) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16712130775) (lf 13086916632))) (node (node (node (lf 7305658333200028598407) (lf 107214866481210) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040452267) (lf 113255335444520) (lf 16040452267) (lf 16040452267)) (node (lf 138003407855819) (lf 8117396144929766834212) (lf 138003407855819) (lf 138003407855819)) (lf 8658067521)) (node (node (lf 13892722831) (lf 117660831105108) (lf 13892722831) (lf 13892722831)) (node (lf 1107986675685277846) (lf 112155823800384) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16040911047) (lf 111063023042616) (lf 16040911047) (lf 16040911047)) (lf 3522875)) (node (node (lf 48932092846089) (lf 136347495235608) (lf 48932092846089) (lf 48932092846089)) (node (lf 118210990497927) (lf 91268592222216) (lf 118210990497927) (lf 118210990497927)) (lf 7584211053) (lf 3506553)) (node (node (lf 1319057) (lf 918820090991345692) (lf 1319057) (lf 1319057)) (node (lf 63228026216531) (lf 118756651761676) (lf 63228026216531) (lf 63228026216531)) (lf 141303956283609) (lf 918823944650850332))) (node (node (node (lf 109960357789828) (lf 109964249595968) (lf 109960357789828) (lf 109960357789828)) (node (lf 133602945179827) (lf 7527172397661583638574) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995575837) (lf 8117513238520078680100) (lf 51132995575837) (lf 51132995575837)) (lf 3211529)) (node (node (lf 10805715085) (lf 1135039060579942512) (lf 10805715085) (lf 10805715085)) (node (lf 31339638497305) (lf 9298077857433082495048) (lf 31339638497305) (lf 31339638497305)) (node (lf 7315742795) (lf 1998964) (lf 7315742795) (lf 7315742795)) (lf 3211591)) (node (node (lf 12550627467) (lf 900822184887795736) (lf 12550627467) (lf 12550627467)) (node (lf 118760746303624) (lf 1114120) (lf 118760746303624) (lf 118760746303624)) (lf 16846315731) (lf 107212047581200)) (node (node (lf 1026919682161262724) (lf 1116978477548601372) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973385237) (lf 6789149498030877360148) (lf 5973385237) (lf 5973385237)) (lf 16980599027) (lf 107214597963816))))))
set_option maxRecDepth 524288 in
private def p27782 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d143a946d38e8a1b4a382c7570e09151e3b285468e631d8c39846738ec619ca389c7630e2519263bd86488e6f1ddc32447358ef21922399c7730c91151e3a1854689571ccc25547318e6212aa358c73709551abe39a84aa837b1abc0de46ad8d5a06f2355c6b103791a9e35581bc8cf31a9c0de40078cf2001a339c673000d37c61e1839c84bb07b412e4de383d6378a6f6c1ed1be136f619f8dec9b4f139c6d341f783d207da072c0e51b791bf619e86fc9b5b160c6d64d9b867a366a6bfc1ef1afd368619e8da09ad701046b541f983d207e211cc1ed047108f60f6823c847707b411d439f867a0e7a1ccc33d07310e5e19e839687cf0cfc1f3421983d6086210ac1eb042908fe0f6823e850b07bc14243ef867e0fba1f4c33f07d1084e0f5821286d70cec1b5428983de0a22143c1ef050d09060f6824086db0cec1b6436986760da21b2c33b06c90d9e19d836687370cf41cd439d867a0e721f6c33f07d9357e2a68d5e9aaf0cf46ab4e15867638526f7c4cf1b29373e0f68dce899313246f741fd89a207f2349c75d0d25085e27382168d531aa40de4e2580660d22711c473155d1c76397871c8da31d743684d739ae609da710c1770349387e2c98e1d8692386e37c8754980b04145124c039806301212ec25d012a08f270cc0551c22368a70bc5210a4e132a70ac05d09ce0db2709c1ef0c0a17fc1444e1181ca03840124e0f802212cc0fd4e0d897600646d14c2b87fa0fd42048c2a9bb338346ec895105de287a6ecc3051bb138364c28abd05e628c21f5c33f07d5300e1fa84091805382e0e9816d031d38260c080d903951a9637786a49c0f05c42fe8e0587ba1132701c605065138062a5854909951d6e3ae875a9bff37fc700894f05e2252a700c30905ee28726ffc30b05ea0c1c4b84dfd9bfa1ec418488089bfb0c2c18387b49bf72d1459e8189170137e60288df7807201e26fac6cb0de137ce61b83f71a892896019812d0d1f1a3c1a443eb8b060faa4bcca2512f132b62e3835d0845301660283f71959340e60d83f71a050fae08d83ea926b293c4cd80651269363e3348d8f1bc2132a412c825112a0c143e3444b82de0f742254df1867a144c2654def8976006410c4ac38076014403c4a2595860c141778a24958728fc1798ac292f325e44af82ed131d37b608883ec9bd7004400c80789bd337846f14de7807204e46f2c01500f1378e02882189bc31394270865684ef079c13b4ddf867e04441f54ddd8c0a0caa6c7c6691b1d376e19f83ea9bb325cc17689848e5b133c0fd46818e7e1cb43404dd7902a1ef418288869bab00e403f4dd385c2053c03f4dd182ee06aa6e7c513013a08fa6e6c5570aa6132a6e5c671094d2fce49880a313c92f665ec8dcb074a2fca6e5c3a317b12f6e1bc834897b32f6c1d48bd89b93194432585ec9b8f00bc1a541ff83d207fa37cc72d0df107de01f81f683ff00fc0ff468f8df61b843474b9f97360fd45cf4dc5896e12e43084dc3895e12c43084d6189ce35826e0c129031d36fe3298651041e0b8c0e482669b7b194c10882669b77037c1ea4db98cba17d428b84770c3e15846dbc7690ed61d22158c65f066907f60f482b103f91a36365868c9b6b031c33386569b67099c04b80e907351b2e3b186ca9b6307a415581fd808207f26d7c0df020536b608d83ee8cff19fc3794dab805a0d1a6d4c33b00ae03a41b64caf83ca079c657421783d6017413182169b4f0b1c6b04da5875a2f7a37ec17902ea0e62361c7750d851a763b5869c8c031bf438540c78c0217fc26540c38186002c0634da383d6085a6d0c093073535860f58d6097c736841d383a517c5368669083ad17a5367e0dc80f29b3b05bc2274d7181d235c26cdc093073936661d483ab17c532a665483ad1761365e5f083ad1a71365601f81fa9b2700f46ba80249b2317f40b8831a8c1b18346c7c5490cad06be3078656835b06b40df81ae825f0a542048105025d2afe18282f3157d36360368d8b8d6a19fe3b2867e9b1303f403c45ef8c0a195a2f5c5ef0c9a17aa6c3c7170eea1a423a0c7570e81361625a84af0479360e2e5815305bd36060198409069535fe2c0860f050d1d7e2e581530841050634b872f0ebd04ee301846881070504006813a8103020c00480809af70cf46bd4d7d9aea04da6bdc513013a0e6a6b6c60d0651001600280031ad935e6048825b047935de09b801b1aea03fc05e4d75821a042c0e54d738d961d8c3a8471589f21aee38a86ba9ae315641ea463b8ab20f6231cc6390c9618ea6b7c05b004935660f782a91ab135b62b782768dfb1dd43a346758cea1bf238ac7630e711c1e3a687068cf719ec38a473b89f219de33b873a8dff19dc37f4d6b83d20aac0fb4d6983d207da0fdc1e903f5359e3b186ba9acb07a40ff46878e9a1a1a29cc14d02a2009229ac539095e14d26b1c14f029600921d7c51d014e0eba6b0c05d0431357e1c683d49abb06e42fb831d0c3e356e36a87750ecd16be05180ec8b5316bc25885a89ab3043c2bc82849aaf05d40bc839c99c30e9c1d68ce0851f3324669828f19fd35560e181c70355352e1b8837906ee2e2a6a4cd4b1a91354e6698cc9051a31a26a8cbb917520a4c5e84d4b9a9631cc1468cce9a9f22fc6a6c3dd1175352e147829918ad352662d8cc70526336a09fc03d027d) (q (ReplayFast.packedGroup 6 0x6ac6e88175047d3b9601c81389dc7197c2fa84771d1d3b860bb81ca84df039c2a6826e9dbf05dc1964927847a15444934edd8ab203a41eb4e4582ea038c7224edb8462399a76cc15503953b5e18e83371dab1b5c3724ed381223b46284823c9d9f17f47314ecd82ee3772765c5790b553b260b784751b813ace3998eb29b3f074434486a31b3d1ab635680f29d8f00dc05e4ec5899a169a0f1c04703c539c603381669cd717d430f4e59807201ea72bc153084535761188d5c9c930cfc19e84669c470e34711468b81461a2a721c17d0395388e325864f08d6071c1ea4db39cd206426cec16d0bee39ac0c846a78d261a9a5e7c5f51b3a391c30f4abb807a02f255bc16f08992ad627c8aaf8cee1bca354c1470d512a860d68d5503562a840814aa783ba3a52550c03900ea05ca54dc0391aee0092546cd090812305a53ecd7700f1276634986e70671249e28983d4819b19a429580cc907f2e0c64f821d18e1062e0568bce8197032c41f89271bd2062a4b7c0390279249e54680cb0316076c55d865f178e1a7c55a85f512de2adc1348671124e12942378e491d1d25be55d818b0aba146467e8e230a691a7e0bc84890355062e0c589d9019625bc550866b155e1a7c1a08a9a943313440fc496f81963a0c0c547098e122dfa493c249048e31a465d8d6903f2002c6c2418b93b22aec0c58aa1019602b45e3883f81fa2dfc50c81f70e1308ac634418b831636cc4ec418b93b2395c4ec8a8d1cb6197c37586e50dc21a8c3a28e588197032c6f4818a84df0d6c1eb418b8196249c55d8a8d03b2197c0c580a11ce239bc53e80d1154e35c40ee826f094a19c455b851919fa0ed429a426f95762a3449381d90cbe062c0508e6f01a22a9c7388a7d1ae20e1419b86eb0e12032c2378493075e2a820c5cabb124e032c5e380a71c462a82090cb57043e2d82065c92713b2028c7218abb01962adc3348bc7018614ac24880cd8c6e194c2b340cb924e276405181d1107e1574546826f0cca38dc5e38e6f0dd6030c0dc80cd0196034434486a307423af40c58aa701ee00a46b8838d156a11d44b7834b024237f2761c4910949390e49389d90146390c5464c79844e31e2760c6e1089d3afe0ee84931d29388e0ee8493035605e455a8e2319f53af619b81911d371a8c3754e43924e074472d86eb0d461a2474d80f31b3e29f4068848308f62a9c5508e43156936ce6d98cfa9d771ae41a44eb98a2e3a726f4c66b1bd13ade030838082e705cc0ba80249d6b05140b346ad8d0e1ab2300c60107911c36391870c9d671d1c2b04eb18cbe3a22757c70b07913ab62e186569d570e1c2a283c89d5318241958ea78afa195a752c54504ad3a8e27c8ea18cee1ad274fc603090e18da74ec0cf0a821a2a74dc0cf01e53a6632a82669d2f05b42fb831c9d2b19c42524e938a1208ea748c65f1d1f0cdc746c61f1d171d143724e8983b2029c7374e8784620c72742c385079139b63328e6c9d0719ac2488ab29d0306e473746b98d721bea73fc5fd070e113a73ec3350d2e059a73dcd6305c139e606b83ca9cef183c2364e75824a058a739c5b902921042738c0cf1cdf0cdc71780f29cdb38dc6ff85608d531a743544e6b8c3e39a63528770976b09245da4e6782e217f418e4bb7976e09246624e658d4203ca731c171089d39860288da29b3f367c0c84e5f9c5e0cda72ec14702cd396e32f83369cb311bc2428ab5155e05bc2fa844d031e0fe430e4e57839e25ba72ac4cf03f1394e0bc846a9ca314fc1e44e4f89ce0daa726c1c70205392e2fa844e9c93075c4b74e478dc21dba722c38f013d390e1c68d709abb17dc30f8d5d0ece1b0c12b4e4183ba124c2524e3f8306183c2354e3d824a063a71dc1610d321caa71ccbdb0c3d38de0e98e358cca0cda34fc1df17b61a7c4b74e3389121292718c54f0acd38be34486ea9bd312546f44e2d866e093c36086e89c57037c6af4e2982da0642713c0930189386629f834f079537fe376874e9bfb19cc3784ab383be129234fc1cf03be129c2528427087a121c5578ab3156a04940a3816f07ba063c34f869b0e361c842078643089937a60ee84a48d2f1a5c3754dc782de17d47024db389022aba6ccc54504b11a8634386a08cf719ec37b40078e86001a6cbc5f50899069e05c81a69b1f077425346af8df21aba6bcc095013a0f526bbc04d009e072a5edc46f094925e60de87348d1703cc2b0868b0e9d20962a683d68ef7004c03c47798a9a159a3bbc35708451dd62fa8d9c8ee7034407a476b807635a23b4c7450c451d960f58d8e8ec700f46bb475d83d637a23abc33d1b651d4e0f58e188e9b36646cb45af83a216ba397c3ad1b8d1ca60168bda8ddf37f4412420b9bfe25e2097c033025d08260f68d7883c7078c105420783c6081a0fac1e3041107860f081f484f3079c13c46ab8dde1aaa376c6ef0dd91b7e37786de8d331bbc34c468b8dde1a2a0dec72f03791a8e39786a28e131cbc38447118e5e1c42370c72f0e511a2639786888d2f1cbc34b46b98dc21ae2341c6e10d051b3637086cc8e971d343a5470f8e9a1c3a364c74d0d911b063a686c08e371d7438d47458ed61da2391c76b0e451b5e3b586d68d7f1dac35f47338eea1cca33cc7750cf11c863ba87208e2f1dd438b470b8eea1c2a36ac7750da91b3e3ba86ce8e87) (ReplayFast.packedGroup 6 0x411e0c1817b07d941160a982e0a08710fc2f65041806a078281fc01500f540f60e08422a0770704253437399860dcc5b54f6783a60ac26d9c7230dc906ce77383ec832b05bc6d98e6a8327064c0d8819482d3194c3278f6682cb05a40d98164a07306dc0c750378cc639f281ac30b131940ce4ae8a3d05de288a4d7c42f086a26ba73ec1d71cf940c658b8519163540be28c8ae4a05b146428d8afea05701746d1467f8cfe01ca80cc059203140a628c851b14b91aee26e81f50d7613da78ec66303ae3c725c6c3711719409e02d841906d5409611e902380164086009807ea03f16d40a28978a03b178c269501b80a2013c17140d58012035280cc2cd0431405e36882c49e3b3bc478e8334a02b16e42fcc34f08210e2e2fc838aa0271a040365011803602f2807cee707dd402e016900aa01b1abc6c0500b80da19fc6d546f98df23eba804c58d05fa336a803c0910181401601683792007011c0fa8fb79f6e01b2800c1db03493ffe52c851d14f13ff601984090ade387a7fdc05306d109e62b7810504f13e367c683469ff30a7c1954fc1820a3f027fbc01304793b0632f8ec08b5f07642d74eed8cba3bb27fac1171fa93cce0188f329f3b00bc7ce4d73852a35ca755c0d71d5539fe0b88e7e9b8f11d46e3444b88ea112a7b7c2251edd38ce0ee8e329fe7074c72d469f83ba1a7a7f8c0df10493fbe01a83469fdb003c0088e009543076c5504feb80a60dec6ea4e578b96395a2d5c579054616aa7f4c5b505853f9e2448aa69fcb07742504fe38caa194c2c28e009fc3016c1b34fdf8a160e7a7eec4df06d13f6e02b81ca9fb3076c06d81ca9faf0de47eb4cd186e231d2604cc0905220a746684c09981230a27ebc371170d3f5675382869fa7037c0e54cf383ae058a3e1c1eb0676139c06347c18f821f0c265490383a607640eb890287530ea41d28cf29fa315442654e23890a0e3471184a5037e070c235865307a93f3e28c865d0ac13f36068853f07953f2e2bc85a49f93026c22d839c9f8f024411f4fc58cce179a760c4770bea39ac771876f03623b027e1c1d31c513f062b782769f7f0dc47124f33852e07826b9c1050ade35cc7994f9f89a23e7a7dec4d11f713eee00d839e9f7300ec0fd4f25855a3c92512c03306921bc4365810504ee3bc45124fb79ace19f275dc0351d751c0e048823c8413142410446838d061c0a6c4c051006e36224ecc9d902c53ed601f8f309f6701040fd4fb18036002c09c4aaf955e0d1a6b4c0411ad13e867d086f29f5f0de46d541f589ba011c11281f480df0de40374fad8a1208fa7d5c0410e593ea62678db09f4f00e47d2c05100fd3e8e28485309f4319dc27a4f9f855a07e27a2c4ad1e893e761d3834a9f370944075826a9f330274289839e81ab004c05e40d381a603543394f979d16186a7cac10f02793a9606b8ea49f270df403f473d8e861cf26d6c33f1b593e4601d872c9f1f141c1cb4ebd80a60d9a740c66b092a128a3aac483014a074432e8e811d791d463078183065900163a887550d961be400283489d1f197c2fa8e8e9c9f0174727468d8cda17b22f7c6690bdd04b6082856f052a04b434682789f1b2abc27b4f8b9dce376a726c1bf1c993e263378ab296db090c5b64f878cda179c7c2c6550acd3e0e2218dca9f03180c2324f7f8a1214ca7bec25b1da13dee283839a9ef3144c1ce4f77801608f27bac17908d930261498c089ee709245ca435389b60dd402483529ee30b1c10c4f6f89ba078a7b6c4db06ea13e27b5c2c705093da620585cf08893d9e2d186329dd7172c7754ecb86ca0db4029838285530aa47654f65803603127b1c0b90a693d860e98ebc9ebf3cf439a4f5d899a16b2366c6ed0ec11ac636686b09eb7198c2eb87611eb31bb419c4f578cc60ce27aac11102713d4e2578f51897e16927a7c00d003603027a6c01301813d2e25884bf0a6d366e1da8d9a9e9301b434084f69e8f136c27b46fb83c21ae41a3406f845a00b437d86f30d0619dc03782f709f13d1625b85369e8700240fd4f41899a169425f852e9e7f12b425b8532828305040b14da18a0e3682793c4cd0c621692503cf27140d30162048c048b4f12fc2d34ebb9d760782750cea109ed3cce14a8f329d473a8c0f04f3d81ae06f2799c56f1e65366e2838d9a9e77014c03f4f399d36063a79bc4131e6b014c1b54f338ba210042c94f3189a207ea0ffc4cf03fd3cbe2e880ca9e5b024411c4f2b86ea136c02483549e53104c6ef4a85950a25a41778a869e4f3c9c17682f312cd3c9e4a482ef14153c9601d84d11ac93c8e02882129e4315042b04ef988663be278fc5f70e653c7636786e29e371994737c1d91cdd3c6637686489e2f0f741c384711a4d3a9e2c08ea69e2b17dc30f4f13981a33a414e8c5c9e2319c45594f0f83be372a786c0b903b606aa6b7c1cb1dce35ba785c34d07013c260c1860f08d13c1e06c80db00493b0e3358ec28b5f16bc782ce2f06713c0e0b685f706353c062e482e29dff0e1c68f44a383ba128a77ec1df094d0b162dc814905893bee1188e969df3051c2d9840e9b3b120c6ce4ef78b0e0aea77acd63004a09f416f4ef38a7e15826c9c09103da364a778c2f7028a16d41624eef89da29ea776c5190c453bae0a984249dd32f641d383ad1a5d3b9e08c8115039526f628d89bc9ba3))) (q (q (ReplayFast.packedGroup 6 0x16ae2d582b2a2a7137410f8ea2a2a300b470f514f9b5605a2802c225200933ae20483f719d5321e64a8245190d2d368a78b4907ea2d328a7c40907ee2e728a6c3f719013d960068f64a27337a421e90b321f936ae3b2913906de03ac6d5514b8ada16526d5cdef051604846d5514587ba04946114dab96fe31a46d58c96a26f08746d5511b82720aea843d09305760af4824831304f60b2488d47659d061d92652c54d06763f7400b91488ecb45141349137194a1d92405c5a3210d1d96329864f0c6605a42cd8d951016048432986551c1a1d92405c80b101a4526329864f0c6605a4843c59b1c0132968a2854d0a9603fc07c8f0f1e22421c7eb4b91972231dc10e8ca4a287086c8a15145a26e45141365147845a08946485145a18a425c87a90f2844f2b6418289928437089c10d8b56844f08841138c42a287324462e821d16ed4506648822516ed433e57a8af915fa279456c899316c3198c86745ab8caa16ac1898eeb02a6085c171421b84362d8289fc37916ed44f62cf8fc4a26f3a0c2b19139226e44ee3278efca273098c13651378ac6140c29985a3095a37bc28a80ff01f209b42ac81210ca6193c31a853b210e3f5c89aca31149a445c3a786ed1c6e37a44e25087a04e3f7484381caa0ff13cc2788b2098a32b1c57a907f14fd04866288120987708941158c3a98a308941158c4296730de45bf4b379672091459b4b6d84922d761238c5096832d045b68b5c976f09145db4dab808e36360158d8d03c119fe6d5802d0cfd441601984091c3d2d9e15186328b07160c8824b5196ce09145a851338092011c65150f38ca6193c319816921e52c362d184d2935f26bc58651318ca6193c31b512f82da3d820a0c2f7028144b636d86c91d4944ae1ee8d32a1ef3b9c1f450f5801e00740624b0da1ea43dc584842d16194316329864f2189215e3d98856985b0fd461651298cca0ce2865c2f1061225d23d9c7b30612432a0b0c1d702c1449e0878138a24b0edc081415d82ba302a891c64f0caa44862cf85e8a23f08c4658511d816202dc6b1511b830a072a85bce03216e377288cc1c10392040a88bc6650ac1445684982bca2270cec1bf4e699cd2187a888c1d703a6251a879c59b1b99215e42b87c699bf0e9c66f4ee98a1a0904879809503952f665ec83ab1dd1443e24883c2a21b0e1c5e94e3d890238f2885c5b312f1442628b8f14a1af435c74b4e538912394a883c5030a5d331e6058cc70522316a350c6a101dd441608d83eca07b40f42535103837e1292880c00f003a02fa87fc4451e1d1ece86582f10f65215e44a82ef10ad41260899048a1e7026487950fd89be0db287dc579050943e606f83d2a1ef10e42198b02a1eb26544cb842b133526be4d78431087610dc59449af935e26cc21489b4a1e7143412050f186f22e42877c4df06c9017e06d814f00bd156e256855a9597051c0a28aca8ab712bc2ad50ed8a160e6a875c08f011a072a874c05706d1439e286823ca1cb02640e550e3832e0312870c4c707d942ce0048013018908ee2a4823b047a026485950df807a031400d8138a1bb125478850db88ee39aa86cc309219d435618490d4a18f431c34850d79ab63c5286ac4392179434e286823aa1a3049423f9038a19f049423a90389a430e1c6904aa38a32146c5514e75839e39d2866c6530c9e18cc1db8634a1971ed417b8842983b0f7460e50c99d960df22c2c01706d10f961f285848d9b074c15886cd2131428e32d858b2145431e0b78678a18b125431b50c3824640e2860ce7f0bfa427a81cc1cf20720cd285fc1c1094942f609281d709020ac481cc6e70dd61a4c3519038828305142da8140a1770bec06550b98382108285bc17f047942be85782e2a16b05142da8f5ea1671524329832b065a07bc141823d003e3802858c4431df942be0e2832ea15b140c29850ab82ee09ec19550a983d607bc16e50a78a1a1c0a81cd03902c54296329864f0c65428e78f85f70ece1872850cdc70bea427e3918736a13b140c2994e1981ae38627e8c5551fa1426e0ad8bf8a133196c2c585d6a123054c8488eea985f0fc461750978022007c062509589262aca849cd750271276617d81d713b142462c182e2a11f0ab431949d982462762846c03d0271107613f82dc82a3108420e815106d1422e19f833b083942260f7833f0b06132a843c009002642160cd80c4a10709fc16f5081815a3f0a2c7c5f70b1618722c6c58f0b1a29aa83fc2031805417e211905f083941f604a823ca0f7376c2364d1586e23452755ce7f0e1b1c347555073838a1092734ce69031d1da632d81d70ed241ca83cc1471cf941de2c880ca9873164461c50758bee0c62839c30905613c2e0308f0aa0e30c245054cdd86e23372837c1250325123e2478e52828305042eb506d887a372a835c27b1b0541a60a982e2a0cf02945f04c598292103a604cc0918fa2fe414a8c58a0cb012479586838d0601b2831c3dd081d361e6c38166a0c310f472b505f829a0fb282ec27b1bb9416e0e282e29fd305147f45059824a33ca82bc46b08ca05f46ed50558b661042829c48708d541461588e8b1cd5413e1bc8b56a09b00d41a54f478092404c7a3504b9aea0552353c6a702c5412608b81ca99c3037c67047698ed21b92670c08f01263f4c81383d2977f33845e183a5177d) (ReplayFast.packedGroup 6 0x42c678280f48baf051c2d9866306721b9c349871b0eb633cc77c83f90bad41560a3843320a939c60ea8e70a14b18fc19c5091803a0e727e2c5971f8901ce0f9824e80e319a42b3400180e60004038505f8cde110c24f4151895a12c40a8905f07da00541b450838a0e0e7a662ccc5148d414e1b290ef0b23138c32b458d8b1a032c534859114f541162768a16a07307ac1334e999d320b8a02bc05706cd40ae0ec83369a8b11cc1ee8d449fd33c140794f51899a3d442984ed7867a130425985310771161625e85849cbf397c07b4e79895a12dc2984d6f847e099a695c36506d6015c1ea4cc594d213b45334ca583a2028c0ca46c58a0a14c212bc6530c96159a098c2310cca15040988257036a06e476b41318d8a1b0c36b86e3063a06c471a412b8cde129a001c131000604aa5a7c33b169d3246301905298cb17148414c4d85ee3fa25dfc5cb21212ede2a28e78961b19bc858448f8c06123a566c5cb20892af6273902a82d30cec6b74007800e44ea06dc5590a9a09b2003c64f01b62acc24381691d062efc862810101f603f400391230caa408c844850d088a2af401d81fb1c1e01fc258853900a6331255ed123088a2c3455e8bb70a92152c2a78ca521ce319255ec445084e06140e5841902a6082c28f8cdd219d0bd681c8acd05ea0c1c55e4acd959a0bb456e4bbf81b6001c7c8864f01f604046f48ab318e62ece31882bc96cf0c1418389b2969f137c26542a7843e012a0b4d11501b6001c89180750caa45540b4820b0dde42a416e827f054e2c348b18e0104d9202e5f18741a2721d045a78ae28e830c1c18589868477324410f8c5c82d3445406d8077047605a40fd46f5848e32d228fcce7075a2f0211dce831a56445406d8b0d01fa001c1b7823b176d0d1e5da8b668477147c5df854f047615741a3451f8a9a0cf4876801d10150d1e3098b67068e1bd43a0851f0a022ecc1248c4c868f0d1c7f7802f174d34ae88a90a497db2fb41d38d2aa22b158c28191150b463a0c299511581b63e4403b800703be37a413680dd2229458e32a820b0dde42a416e827f1b9945865e08cb5048631725a7c30513511436006801500fd001e8b080070a9e14345a7914901b545862b180069c4f0ecc713514d91d623cc1ee88e2a297142c1cb400781b6001c5a780fd176f2edc89a514981fa44d65da8cfca113003c00b807e9937326c0258c6ca10f014c7ee40078c9e001c77e507398560ffc1f88c309937326c10f8c6c975b373c1dd40078c9e001c3188ab2800f036c7c8800704d91a5e894869702c11bde64b81b3843e31a2003c00701b6155c2ac8ffb01ba194c3278635175a140c28a81df1d061254243826304be14cc25881b318e61bdc6688cbb04862f1a37bc613051614ec89a8c830ded31ce01c909298cb194c32a8e03065a4224839474f82ce1a5c19843cd89be0f347fd474380a2138237dc3a317a51bde5f786f718d1156e1218cba83cb2f24042c3f517a1012e01a86fa800f036c7c882e501b60dbc03b837b03be3a0c3278443087a37a425284870c6201d48aa8313000e156c06f83d32126421c04d82bb05923f4a003c51501b6184c145853b01ba43dc8498f9104be421c042874f19062fbc37b8c6b189e2fdc61f8c652296041c0f280330096001a37bc03506921bdc3a1914b043e32623a7cbfd0e9e28da5fecc731a052fee5fd914d17f92fee1fa840917f5320e5f78c7387ea102460a4bef9942087c6394bad81fa036e06d8f0f22c1122e5d68bee81b7122c8b085630a9e15342a585490caa4524641912303be43747418f11090e040c88c839701b643a427082e1084e082c7eb8bbf219d45268b0848b0a9a077c836810301b643f41c04c83a2c2158c329864f1906458c1894c83891645842a785632232320c0f58e0d2291320e1878c82a2d3074c65e5167853e0b8a6d7c1df1b5d4596092908f870e30861ee8c208e9f1d3c0e98cbd12ba299c560c12518251d3e4e7874f127d263656082f3131940e65188a4f05e2287a7acca31149e0c244a84cbd997a44a2662c1b308491d3e88b866503ae3d643a74bb5998a09145da4cc596ba2eaa65bc37500923632641c6530c9e1954189863305460b8a510c95314660bbc5104c53824a40e25e1c22d04462d92153c6530c9e0a9c3194bb784be09b25b3cc611786090c65b4b4f8ca6193c847450d8ca6193c28690d316ce42da59bcb4f166d2eb65db8c53048e2eb25a7c24704922d3a5f7ccc517de090c64151638b3e18ca878c37721e1458624581df04da457e06e8102a2bb32f471a515b94ee28f4184895c8ab7156c84e515980d6059a6ffc4f309e22cba65ecdff222d2f2e5e58c6d048632f2633c3a718cd2e7620183f31739453e65c824317893ede0238fb6a1e7194c327863498231104189476586760e022d5c5ab0625122e3b2848b21e603fc608513992a6296c1848a32982315341c0833b214a202c00b906d21f9303e60883f5181d43ce2b1848aa19b449c15a4dab857a16ae16382ba8917122c1c1876489171d9489c80b7017236ac8a78d9522b6122c866826d07020cec2cf859b0ab243cc00b802103de43f409c83ed0b5543368669139a27236ac8625139a29e456487a90970b363f443b291390701456e6d5913089c313846d151599b5642928abc6530c65455627082631b45)) (q (ReplayFast.packedGroup 6 0x3a9c14450e5815a3d8218cc22f063143861308da28837106c1b64ce183be024c6dd864f0aaa338477e40f78a36445a078c0f1036a03da865c1450d5543160e2832aa107197c0b7847b1ec141fe2e282e105c609fc18a504b876235c281ac65d2211408625684b90b593fde10a8213096e3fda11cc239012b02548724ceb8b8217b2607cceb181d31466288a428f77220c44080248f731eec3dc802499bf337c85d89a899bf0bf4184896a985f0f7477c4b238b961112590c3a919f9078e1d0843517c5042608481e2963f19543a182e0962b141c1ce4ae583ae175a34bc14503ae1a5a408d04b0395196626184b50a6d108e66f8bc087d3204446384ef118504661dd9083078504460ee8fe5094e47143268c2f07d204640cc811102a607746f4812b094e3c3c7f28493185e19341f491c50232068c0cc811108de19640a183130a6a01848f18422823347140ee84a70c9a30bc1f4811901fa476a211c535084640c456f89a1162a2c6c0eb8e8e8847108c5718ae515c2261c28c84391a6d108e2118b21163e26a459181d71ddb14647474423a1960ccc37287450846269c4d5858b1dd9108e21c8e7c8233422c210842300a6408408c90e102e504462108111098e36f2088d08b0842072c0888f069d9741fc52d84ed14b126de1d68c7a87d33f942498f0f1bd214d41f4442f87e20ff45f543e9885e34dc1f48fe5092607740958c2f23be10bc4db874100ea03f4672833b03ba129c326812b062a0c4c81a81c901ba037c55e8ecb05c612f415091caa06b07740958313094e192c18a90ab03ba129c19d864f1e1e09b481c817303960b3413390c51d9612b40fd91dc936f34dc07e8da4885f07747f284931e1e04ac6f48b1d136e10ba577c307206926ee4dd830515dd10be0ee91c51fca124c8ef83e922e2478406f90f702562c7419d8075185e10bc0f58d6102e6072c07e82cd0a3e34cc1f885d5136629a41828aea885f47147f2849322e23de40ee84a70c9e3c3c07d842ea3c7082c28f51e19d9612dc1cb51719fca124c0ee812b22e22c728efc37d07d147765ef824918ed475e1c38ec0966b0c144df49b7966a26dc8eac51b0a3a2cc259ac51b0a3a2cd24dbc42b087214744db517181fa2f8a58ed17123aa2c7421689a8a3ab10ac21c89a2a2e3268458984331631408607d81ca87d303f41f44d3f898612d42974435898212cc29743e99fca124c61781dd094e193c8e283e91ef210d48108398886b3c3c06f83d71c9e10be133826c87d33c3c7f284931bd214d40ee84a70c9e47140958dbb17c63af421783e901f63b9a217c535085e2bdc57e8af515f62be4215902d07ba34fa217c42f1a2a10a421a8b1c885f2c4c58c842f1a2940e60f69038985f0774253864f1fca124c78791c5025637a4004800b001a02d403b80390076475c06e853522e226bc1f491d51dba0e645f18bdf18ee26bc29a8d1515ea0924617517183ba129c32691710846476e0e281a4a2e30774253864f1fca124c8e291db1ae245c47fd8267096e388411f51db873a3de425f826707da47663af8d60a3af3c3c13651d586ce0dac6dd84b70739474e72b8abd15994746338854f0cad473e2e082dea39b09f416d51cb82e6069227bc4dd09ed30ce6ba896e985f30bc61983f71a7d30be1ff8c2ea3933e4408151878026461a8e3c63117992ade0bc81dd091206a252bc4731c0d1c6623a8ab68c7f28cc32f866314ba296c5298719087e18fa38cc1c1146619946e58a588c7f18fc6f489c68c7f295431f8a570cb20704252848714ba197c519463f8cb207040a1847502de18fc21384a68c7f18fc31e83dd081e11343918718a18f431c0b145578aae195a8e2c4891fc905f60c0817ca387077c25051c18c3a3a2c7ab43cf87a20f3c1ea51bf899a14ba366c2f10d9946f60c1860f065546ee3b891b98dda0cda8dbc4cd0acd46d60e081a4a36712d426385a4a36315541b083d6a33b0cf4266919c8eef193c326877682fb05f401243cf838e0f3c23650b9825616fc85c4e8d9d1a0cd2848d091099546be0528f60a35b0f441e98655039210928d5c0b9077539de0c18e76a35319ac24391031921181e303860b0995469e2a683d4a34b180c31a51a381be0f5a8d0c25b1579467e337849e9cd30494734519d8a0e132a7cac5630cad3cde1bd8f36854b0a947ca519b8a6a46663358efca32f00ec79d51958cd6127a8c9c54d0cda159a8c8c66d231f16fc2f3518d802a04e28c5c0eb0aba09ca8c4c03b00a60dec03f5187801601e28c2c41307cd460e029837ca303143409c408d811a024c1ea517f84523cca8bec03b00fd15c6338849e84ef19c43bc41e38ae209da037c4dd008e1bc40378d6703c535e62a68d791da145ee2e086569ef302747bc517980ba45c28bbc5bf0bd145d6338854d094a070c1eb5173801e00740604b5586f22d528b8c4e706d12d561b88b54a2df2714032894092ff28ac032897ea0ef162c83b457b8afe15ec32b516d8b86195c2bf842498ff0fd463f4d5b9ab60c72498c99312620194521516b8aea15cc32b516383a2028c0c8513b8c0a0cba89cc5f508e61862345c1d10d15448e09981351c21366606b8d98a22b1a743728330a19f16f42dd84ca83770ce40dd86e70d2639c27e3c5091f8d42c60ec90b0a18b15646e78dba8eef0d5c3bb81c907ad) (ReplayFast.packedGroup 6 0x162c69443c1831a1f5c911888f03ba06c41e0888308ee22242269231110e0e1c7258db90e4a41b47c1871b0f6a222c6178894889b06343eb83c11112220c911888f0c260cec19e833f112610d428b8d21110e46b4895888a87830cf424987b503aa46ac3c6418d892e0ebc414818d112a48a432d844d07821cdc36b8efa8783308424b833f067a217c73b888f02de063444a865b2452113432483c10d561c1c44590a111111c1e19d833f1dd6210c0a287b4892f0cf419f85f7242911361d7882906760cf429d854507a2221a1e0c3af10520cec19e80cf01ae0f043c6418d892e0ebc414833b067a0634449922111162224383888f089a371c3c68727161a1c3c43f90f91c32221a383c66f090a2e6a226c16f03a238a46e3418d892e0ebc414833b067a0cfc91888870f6a035c0e787070f1a487c2378485089a223c1de888902de0284092818d0d361c8433c8dc7028a489a383c7b52462221c0c3802300220cec19f8f111e1e2c34242843f10fe222409c888f111604941a78c1c892f220c383878d0e1a125c44a470d8c2648d421a9231110e1c34444833f067a39dc42f83af1052151444184832452428a24bc889161a125a383c33f067a184c91a84352462221c3868e7710be0ebc41480d71106120c0e887068e1b223c4418483075e20a41c3870d0ee948d64418187067a48ce84b8be2a4630cec19e8b20878343e444343af878222641d7889309661304298851919f930860e787b4875f09a41d743c1a206221c1d78e831106123c44783870cd60f043eb802300220cf419f88891b723bf421e87b50272222c0928c209b73220c24bc34110fd123e2438dfa87830ebc13483af078222644499103110e12cc2608531067a0cfc24b8e77111e123c4418519067a348224bc8991126197429f885f092e220c7e78db90e92223c3a28e9d08de3e0224bc4c1096614c4247c33d01720ef21e0c3af067a123c4479103110e09a444984970782220c28d8d20892f12cc260833d0a6602e424b83ba87830cf405c8497078148be1678218a45b14cc5f152259dd6212290cc33d17c536de6db8fce83c70cf40f14f818a323c52732cdeb22251f463e88eeb0fd137ee19e833f1f012d260328dfa8fb71f9c5a487da9c531cac3528e3d0f690ebe88188870f1a0cf419f922511060ebc42f8e77111e0e1c73280a71c513996912801f00220302714c33d17a5202655380be875f440c4439225075e443444c43af875e1e3491288831012007c0088aa70fae02fc052848317c10ebe3c69103110e4894441910d113248642379103110e03441d787d70e0f02947328e28875f11bc88188872446223c1c38e7f0e4e1c1c1d74e29814a38a2915c4b3098214dc2b3522986760cfc2da85b3244f210c775888aa44b20243c6801f00220cf475f921f089a02f41de444d89222264242888f0bea3afc3eb816f111211bc28a91630d361a8c390876f089a0fd4310521f9d7e007c008833d017a0eea886c8830f1a007c008833d1bd246a43eb80bf111e02948864809a43e2022911c4891d3948862df843f2115487e449833b1bd613c41c0887ea43307543da51038ab2440a90ac85f0bea39dc447510386760cf407483d89e370cec19e854d07b12d263d7836f003200443c1807b169118ee31d8023003200447888aa70f063c6c3ed807b0f5e04e45a4c06716920fcc1fb8b4a9737440c7244b49867e2d242028b9a9e373c443c186710f5e127c0ea87d7084e110c21e87f30fd20c242eb4e9d82f239225ecc47d08e223e231dc7e7154e18ec6f48bd9067a0eec21a4d0b86760cf429d853f07b223325ecc33d07822f6445b4b218a9a0f4231dc4b3098218ec78880b9116e14cc19e8b208c77112405081c70f36222431d8aa71e36238a31dc33b067a033c068863a889322246f48449243a22da224ce4911c248546f4921f11ce197c3df81d72436028419e833f08ee342c3cd8aa711c6145c74e8d431a5e20c422483870d5a23342ac9218a43f48745538434a43b3afc76b521b86760cfc0a28147109d486619d833d01920f6446680d1070e1e6c05c88b69a17239c90a84b3098202e445b85370a3a342a90bc27b239d48560ee81aa909f213c77588de8c77233431d8830a42715fc1f3521188824642907c30b060e2642906c4cd0a65482e32b845f222d482631786290cad481e1d883d4a40b09ec18a520389c6172c79a520181360e7a8ffc4e30b7e3cd28fec54d210d47ee0ef812a943b0bec1758a1ca3f3140c2828656a3ef0c0c50551f5855e0c528f9ccfb23e30eac5e351ef8cce17b28eccd7123b147b60d18fe48b4f12bc2d351e782f218420a6c14d1dce479c25351eb8cde363a8f4c6550c9e17b22cec5970b3a132a8f3c64d0841306e5468be787fe0ff460d442f885e2f9c1fa8bf0a3cb138c2df836c9c3b38742ca4da1876a36827e5cfcb0565361e21981471b0e41528f1cb0d00f147862a690fca3bf037c8d351dd978e156c63450698cde10fc77e40038d1e000a7d7c5cb20d12ad61bc8ab51f5d47668ec8e14a3b7143c22c839ca2e30274289823ca22f15ec1f64eb58aee114c1f64ccf98360a44667458d8516163272fc1d90146397a0cac47b03293a1625784bf0b591a261778eb4877f1bac388853f01a23a1406886eb0dd21a243a580f31de6028428a83bea213)))) (q (q (q (ReplayFast.packedGroup 6 0xf4446647c786fe0cec19f87c68e8f22dc2fe87350e6643043708747119a398c8818831074a3c8234dc37f0cc211bc4558de910a617f419d833d067e1a6c3f087d10f6a1cd486086e10fca381c8d687e88f6b0cec19e853b0a7e0f443f2469b8aba22ac6f4885306fe12cc260833d0d360ebc84b922d0cc211bc45581710bfa008c00c801f00220cec19e833f0f6a20b434e86e11c0e22ec77591ad0f72212445981cf21691a76330833b067e1ed439a85b30b6a489445d469b86fe198423788ab1bd2214c0b884c5003e004419e81d30d3602fc34e8be31e4e1c643758e348e3317f419f87188d3b074c23780230032007c00887950d3a2d6234dc46f1156008c00c801f00221a6c71b86eb0d46382c34ec1250f711a6e19d833d21f2074c237885306fe23640508fc30d361a7439086e51cfe381c7ab82f11099236623788530bfa131419e833f17c63c9c71b86eb0e331a8c3708e0b0e32047c1fc8d0290a7007c008833d1bd222ac45f8853018a2f8a429c8531156231e25984c10a6522ae19e8491188e0eea429c8e1067a37a43f68853117e425c23f80ad17c6471c43bcbe5067e0fd45e44853867a14ac24883b8909f0f7462c47c78b6616d442747a786760cfc2d985b510a50dfe26284b30f4e0dfc46387f3092216943e347f39e22487a3e3c7a706fe231c75f87f311ca008c00887c7106f04e409286a90e4f0fd461446a9867e308a1bfc7a724622364472833d067e0dfc7878341115610f447686a9244623d41c383dd1a391aa63d3837f1e1e23941a088ab087a23b43e3923111b2008c008833d067e1fcc09c81250d52123c84788f48d531e9c472834111561f1c3f981cf06fe3c441d0833d067e240424c8e7710ee05b43d3923111b209a441b80d71e1e239421e87c711da1aa471e437f8f4e48c446c83a1003e004419e833f06fe34741c383a711ea1c9c5ee437f8f4e23942628023096600441a083f507ee22ac1bf843d11da0f7447a848f1fce169409c8c288f4f2394262801f00220cf419f8c2f1716231c47d89011bd21fcc5eb87a7017e02945f18bdd010b3c9c0424bd791f6240424788f50cd62e2c46388e506760cf419f90f91dfa23641c38d1d06820f74455843d11d923ee5c588c711f6239426284b3067e184c28b85a5086a34f41fa8d32971730bc2488901090a23d45eb83a1171623ec25984c1067a14c428c83bd014206540e787c698db14547484c2f867a30bc1dd8ed7188f007c0088de91d0602f2617c8e5003e00444638c2f0cd6123c6f48ab311ea1fcc05f87a708e2419a617c4c5096616946174c35867a0cfc78b4c2f918e23ec472833f120210d423e85171843350c1fa8d468d5f3efc26d86ae87b30cec19e83d8983b073c0ea878291d30cec19f85b311d12fc603f8fd697db0bfc18580ca97af197432d88fa81df1a140774b9b9e223b5a5bcc3091ecd2d8e1d084b309820cf429b9232909b0cec19f884d1dd6233a1e0c33b067e051c0a283c091d316d41e048df86760cfc40d8eeb0ffd1f4619d833f0b6616d43e848998a8a3d7a429c8e91dd6214a3c6c33b01fa3f5a1ecc0df07b110a62148898819f0344067878c8853237c5b187b708521efa5b1c42d0862228246fcb7916c6109c5cd437f86763c3c1bf48999132237c21384c50966130425d87c1087210dc47688a317372c347324b99874e33d25c5c7f30926231a5bcc43308561efa5b1c8e5085a1f1a5accf3920550dfe6f5837e8f5f008c00c801f00221ebc24987b89133109c845864d06760cfc20fd03b083d225632f83329127074c0b7818e911f17d432f861c91173b54781488981463d82443c023002204e2441c26900f91bbe172885f0ddd21fe0f9801900220cec7c9485f8b820b72350c19303a21a82421c3b7018914be918852e8f770cf43dd47d78fae2fb2414c33b06f91f5e1d183ab17ad1c3e40d834f102907ce19d8d4b03e5103613d82dd05b6194486241f383e6444c20684c90fae2034115822d044a324c3878c468faf444c4068b63043e088c5ac870f16f11036889880d0fae10341148e0f16b1103619d8b8b22260cfc77588a3173210340f98b79061e06343db903711551f5e889833b067e3bac45181f30fae20a4187818d0f6e22ac0eb85d7114120a68898ce50faf08b4406470f896636c4156870f114107ce0f987d718d907ce889883d03e620323ebc4b3002235923ddcbf1074e34b23dac5410a7e1e36416910311651dd619e833f07ea3492393d223017d1c3e19f8c2b0e1b30d41fb8d40889b194431943c190b63bac4774157898a12cc26084bb06760cfc0a18157084a1f02138c33b067a43e20c6c271031a2264011801106760cf419f8e830cd6123c441888f078221fc77e843d111243e46f487b50272222c44391650fad0f060c6889904e23a0c1b78db9111109c61d78271031a226400c80110046007c1e087bb0922063444c80190022008c00f83c10f7614ac2264707884e41ca1e0c3a1031a2264918910d110d06360c687d70c260f0424bc4932439113619e83b887830f040c687d72446223c3098883089a224c21a8517092e224c32e83af10520cec19e8be321f2028475c878c892f10d4441833d1a42221a226c18d0fae22244419223111e077430984c509660cf419f9231110e0e1c6dc906d1f06222c44a85a507ba) (ReplayFast.packedGroup 6 0x219a224c6510c690f0619f8c2082af0dfc0c6866302ae239c19f833d028221ac73b88e103a21f9c0bb8495089107460b7847921c9055e0c6814110d61f1c1bf865b0a3a055c91888cd03a21e6c19ac0d11d61074691888cd067e0cf473b88e108ee17d413488310a8a1ccc29741578c260e8421a8cfc82830f040a0851d02820f040ab81d10f8e0dfc32d87e72446238423b85f7066a398c390852f8ece39aa19ac7e7244623842fb8387119a440c918883111c61504759415786fe055c1e08141066a2d8c91184c5096616942c7858b0b6616d4297458f88fa196c214858f0eda1d6c3d99098866b05041e0847d06fe162c26284b302ae16940118011067e0cd430c8e9d027237ca30cc69d066a05041e0847d06fe162c1d0865b0bee074426284b302ae1694214801f0022488c30c87330d4a03143dd46a58a760e8424d87b524561fc234ec33506fe074491187d0866b0afc0a083c106fe162c26284b302ae169419a85b30a5f1e9c19e8d23074212cc2608387074a21342978d3c866b05041e0847d06fe162c1d084c50966055c2d284c1067a0cd469883a50a6e351a19ac33b067e3bac1e0837f0b1605041d084c50966055c2d28499066a078c1f4c1a31a050cd623e865b0bee48c41f488d30c321ccc2a28833075e09a43d081d9066a0c1c40f46198cb61a921f4c47d0b16196c1f488cf1cfe1c8435243e988fa17dc19e833f07ba295c6948721074a1d9c30c414186fe0f0432d85f7098a12cc0ab85a508520cec19f872524461cac45b88bf0b1611cc0a08eeb117616cc6a283dd14ae350439086e109361d9c34e87350c32230c29d85150acd050639588b707821c94262815703a212cc2d2837f109205043ca87471e220fa23a3c429244622fc42485b508e6196c3d782f721321d643a2858e8283488c45f817108e6162c32d8429067e033c0a08df30f5e16d40ea82f721961d8484c41418852008c00c801f0022047c3dc81d502811cae0ab84970e490cd62c5865b08520cd48e086e708e61d6c3d390988e4b055c1e0837f03a21f9c2c584c50966169419f88871a051b7e0d88d5a8d4b1d9c2c743c183a2055c3fb83c10c93125c46543c182ae0cec19f83c11dd623bc0e887f706fe239c30e864911f2381c1ee87250e363be43e4464982ae074491187f68c3b11bc74e8bd88783055c0e887f72446055c42d81d10fee239c1bf88f9078211bc238921d11950f0647c83c10cc2198c47f83af1d7e48c441c88cb1d5623721e0c6a510720f040b8861d11d2192436f8e868d4b23a488183af11ba0bc435286e3066a075c3e446a58c3a1c843998e7f0a7e232c75f88fe8c3b0cf419f85f10bfa3dd447c43c18a8a150446e923111fd07461bf81570c3a1cac1e081d10cc606321e0c33d067e17c42fe88f9090a11920e8c37f02ae187439588e70e8e23a419d833d067e074446e91032462388c41c88ff235a23e42a086a511dd07461bf81570c3a1cac473874711d205b40e888ff0fe6121447c83c110720ebc13488890f550f060b6833b067e151406b86490e6a1b8470388ef1dd6216c3e481cf219507461bf81570c3a1cac473874711d210a419d833f0a7e192439a86990dc207443d58b9b090a23e470388ef1dd6216c3e482f7078239d20e8c37f02ae1cac474853f02da0744068897907821f223a3c33d067e11bc23a874711f11cae19e833f0e5611bc23d848111c21d1e7248465037e192c252472b8e561d1c3df478386760cf41e8853b12f11d1e39587c706fe196c2fb816d0e8e20c41d78b7911121b8c3cd873301ba342c13488e28e8f486c0e7816d1df61b743518f3d22c62334138879a8e570dfc0c384c50966055c2d2802300220cfc355c58b0272340a30ec1570c3a17dc35588ca8c3b055c30e87198e32120c23f88e68e33232c24088b68c3b055c1bf86ab119622dc32d858b0c3a1d9c3b886d50dda3fcc1d78efb10591aae0c38b6302af123c0ab46a5a13e381a34dc37f09da238a0c7c1d72251055e429866b003e004419d833d1bd222ac0ab84a5156606340e180bf07a61a6c0c787e70fca11c477f418f88f2063c833879a831f063423c837f0852131425984c10976215c0c787c1186a1ef20c7c663031d1a6e1bf86630852008c00c801f002222dc3f090d90f71063e1848c5282af22ac42981710bfa0dfc237869b02ae230c91888b3031e20b4118912d0639063e6f488ab0fc20ebc134866311121e520abc7470d3611bc6f48853067a0cfc0ab9103031e1fc446a8857070e453468e418f86fe055c1d7866322061d1c23788ab1bd2214c262801f00220cf413480bf17c63c9c0c787e50f060344744418f86fe0ebc33181d30e321bac19b41578d3611bc6f4885302ae20d43e69231105e39fc39586a5210206320abc69b08de37a442981570fe248c475587e482af1d1c34d846f10a605c41bf818d0cc6074c3f4923110ae23644678e7f0a8a035c39590c10d561a9437685b1031e055c7ab48d98cc6381c8dc872a90af06340e9837f0cc605c419d833f1dd6215c19a86eb0d461b840c78e7f024a1ef23f4c18d0cc605c419d833d0fd243e475588d48fd306348d787a28e8f1a6c23788ab1bd2214c47188b70fce48c44668e7f0e561a943a38eab10611d1e84083ae8d3711bc455885306fe0cec19e86610d361f1c3a3853b0a7e)) (q (ReplayFast.packedGroup 6 0xf140678e0d220637ac19d833f1dd60d2c11e83d9078e01ac1f4c0690efd0f661ec87b6878b37ac19d833f1dd6050426284b3098212ec0e48f1b069608f41ec87c10efe1ef43db806907890f661e3806b00ca1e421e3c14116ed08f66f5814106761ec43c3880d0e1e0f1a00fc3af010a110c19d833f1dd6004400c807f1c1e0cec7f88141003e1304134823d1c1a450c406870f16aa1e34659824317790f1e0338b74878b0d3c5ba43c196a22df21d7c42910fd0e262dc884e828305041b7837f803200441b9c33b17e109067079142828309040a087b706970cec6f58380867b029c07942c38c6214da120c141010a2c343db4141810a05045868241101a0c140c6424184820aa619d8fd684830064008807f0282078e5868084828337ac214814103e5055e33391208283050422180848283007c0a084c102ae090400c801100f60cec0f18803101a1fec118837283c7055c7078e0d0032004403d821a82af0064008807b0676440c1d782ef060a375c46f8787101a0d3c0338b868283063417783050ffe063417d83050ffa055c0c68305010a0b9413d885f0f0e0214008833b161a05020abc08506760cfc775818d060a0cf473b842901d6055c1e2881f103637ac0f98443101a2064387806707ba2e220abc18d05f60c1418b815706961ff20abd103102905067d28fd71019033e2e082e0817f03f41de4085817e02140118019003e004406788ab0f71033e19d833f02ae02fc3358141019e10f420f414186760cfc0ab8eeb017e02140a0837f085212cc7418863116e078c4248605055216d40a282f70fc2073c092816f02c61a9c34886cf058609d419581c5084a19541ec88b301ae20b45b083ae819f0cec19f81571dd602fc042837f08520e242488495116e078c4248795183a1f840a282f7019e04948634389817e02141c488ab11390e2600c801100f60e2405f80850282008c25983c70fe6218c45b87950552019c09c83c107e604945a543c78032004403d80bf091e0dfc01184b30d360f1c15481390782049427688f30f4611d40338b4a878f05041bf84ed10e90e2605f88ab07110f06011801102721f6a154c6050cd6125476681dd02ee18d415481a8871302fc6f4838882af02fc4558de902ae0e2604287e1116e008c00c801f00221ee409c81250d51055e04288b71a9a078a05fc0bf07121fdc0ab84c5096616940118011106e1f221c4c0bf010a192205fc0bf02ae0dfc2c584c5096616943d9831319d102fe19d833f1dd602fa1a5ce0d100609ec37741e3810a050419e833f10c639dc45f41b787ba103c0db8d96817f055c042814106fe008c008833d067e02fc2c5887b119623bc3e48e77092e23e409c91450fed02fe0ab84c509661694042802300220cfc69a83f707e61c9c69d8139017e124c6a74157810a0dfc45b88e703c6233491888e309da055a0f1c8e7010a22dc1a581579142055c0f1434b867a0cec1a583711a210d2e1bf88e7067e0cf40a0886b1cee238404288b70efa131425985a506760e241f4858906e2344c2238d1709261f9c1fc853f0a8615141e388e30e620f0441882690de21e6c1a58f9d005a1a821fcc33f067a05044358e7711c217d41bf865b0f8e1cd439987110dc62edc41883af16f21efa1f4c33b06e2346a1e0c5892019078e24b87e682af0cfc19e814110d639dc470816f0bea0dfc32d87c708520cec3df921b039e055c466889910620ebc1848eb7206d055e0e7921b06760cf41e980c90f0502fe0428141067a0cfc2468e7710c50216042833d19e102160ab814106fe131401184b300220cf419f80851cee123c91185a50d5621ea042c0852462055c1d0837f098a12cc05f85a503c6162c1e0801f00220fa4788880887d30cfc1f4849887830e9c43b41e391f20e1c46e40bf82ae131405f849507f248641e08f27070e078c3f643f9892a0e8484b43c1810a48c424a87e502ae131490c8f2703c702b443b40bf83c6007c1d08011010a3c440ab8aa7017e1504214833d0fae48c431d83c1070e0f74467843d0682227a1e0d0670f41078e042815708de11fc31d4085810a0cfc19e814103c621d473b815706fe131425983c1229a37a42d288ff0b1634d21e0c1e307820fe446a43c1810a078c19f833d028221d473b88f302ae10a426284b3070e0f048a6852f1d021dd42d28d2c8a5f10f41a088a887830cfc19e8d1c810b0e8400f8011018a078c3f880ad03c60cfc19e814110ea39dc479852f11aa0e1c0ab84c507822f540428be28a5f078c19f833d028221d473b82710fe20e8400f8011067e02fc3d180a507f245345ee43f986760cf419f91ac878323cc2388429067a1f5c2a08341229a10f445441e383c60e8425984c1067a48b20f1c3a1003e004406283c1092a055c1d0837f098a12cc2d2843503c6162c28b8d3c83c7131425985a50782055c1d08141003e004419d833d067e21ec73b849911f2078c0d183f911ba43e406043f9867a0cfc1c38d23183e0fe468e43c182ae0e8426284b30a5e169421a858f0a360f022c7c3a10e3211f430e87f68a5f0e8425984c10a6614bc302866b0c6d14be6fd8157028221c4238858f0a5e0cf419f8d27074a350a297c157028237ec438847107ba21b428d833d0a5e34ba2c7c3a1118d150619e833f1a4e0e9c5f4452f86760cf419f8387235a) (ReplayFast.packedGroup 6 0x71c0e182c1067a1e1403e83c9015a1e041ec83e920da3f9c3ce83ef1a3a1e641ee879e87d31e943c284f30f1d0f661c38fe70f3d0f268b981e903da2f4c1c383c90f3d0cf6261801d07360b048b981e903da0cf40538bd3070e22341e4cc9106fd0cf6261801d0736076419e80a71d6203cc41386850d0e324438586e9103a0e1c815864107910cf600b81e903d6003c03c812080fb005c0f481eb001e3e0c03e8120858307bc0f581ed0f2e22140ec80a7067a3ac4342868711b61b543748c912276234443281710bfa40ac356831b0cc60cc416088d705ca217c42543cb8cde12921e2c0f5075e130c25a853322e600741cd8be281eb130c1d7801d073612d413480dd207214cc32983c521ea03f47298de901ea0f1c28d851d11f90f1e0f481eb107d03d6261801d0736204c40e80f51a410f1626184b5245909961a784b50986099413488c10a66203c1e381e903d643d407e8de91192146441f4265869e09948b983c511361e4c00b81e903da003c1e38883101e01a459b8b411bd219621e2c7930fbe44041e283c783d212d426181ed0a6644d21e2c89b002e003c441880f00d2028c59f42658f260d3c0f581ed04ca44041e388c10a9e099c0e183c4878f0f1c3328880878f1f7c1a783af116214fc06881e903da2ed434542658f260ebc45881dd04ca122424a88bd119222d41e288c11a7e14fc1e384430cba07a40f691730a323f3c245874907fa1d1489c43c7892a07741e28d3f118222d446491b3118a162c28c8d3c878b22d40108017003a003c7c1906d11021d043dc88c5163a22e40ec85d684cb099455388c0875f03a42ac903884cb1e4c0f78021002e007426181eb03da003c1cd88b10a7e03441328faf11720ebc81c8e990c9e194c0a181c50946394c19787b9088622f443081d5118a17f40b8866122150ebe0f781eb1f5e22e40108017003a07b400781c703920b8c2d886510b82394c19788c50f7222f44308661028e07542fe817112f109963c981eb03da099413391731aa9099642388b101a2130c00e839b03ba008400b800f0c9e194c13284a31ca622d4213843d0f7222f445c8155028e07542dc83dd0396103c0b590cb0e3d0dfe32c913486e7028c5e3435583d60dcc10f8bae869f09ac0f481eb06aa31a464b80fd069e2dfa1b9c1eb03da090c10f8c8886ab07a40f691dc869f08743fc434b83de07a46868c6f0526332a19fc65d0a32186a19dc65d1f01008e0c180228553154c1334271847a17ac2e0831084b3188c31e862084830d3c38587170796191c2fc41f38ab243b20f1c4131c9d00162b780050b25063612d826c82cb17642ef86568283153c58f40f5901e208428b8826810b16f4274407b98561c1c3864063844a300a011c1ef03da183c197401f92060cc200cce4d034900461d780850886383c1d78023010a006425d833f06fe203441e866f11420044112822b003e178c1878219188a0fd4625401f9c1e050462e4011804620f44068011003201fc259801f0aba383c0a0808500c6450c2648e0d04c6096c2e0917b0782055c3624063804620f41e38011003201fc1d7801f02820214214833f0bc60c3c5a6818d108a047c34b4023810a10a40118443161a37ac0f94023803200440b2806300f60044011828b027a0aa43db80f51141018e008816500320dcc0314165810a10a400c801103e647ec03d40638516021401180110cde48842218ab311461edc450813d00c6049c0b288a681eb049c0a08085067e308c60685e30e4d018e145801f0aba131401184b30022123c242813d0f6e228445785ad086a227409385171871007e1e28063048203d400f837f0282021419d88450f223fc4134889f1056035c2a2820304b21b1c36882c52442228a031c1e3115209043d1801f10aa018c0a0808508521f140a2818d03ae059c91082710d2223ac46a87172029078e12081e30f4509060758deb0eca03ac00c801f002201f412082a910890906008801901d601f407a8063003e12ec10c834b048210a4008801901d601f40f980850bc606342148011003203ac03e8141010a008c19f81d924421edc45188a11596059c2dc8b4d0d2204e438b9223109e229a1a5c011003203ac03e82a881eb018c00f88230ffe0d543c3834b101a1ec40a08429028a39c40ea86950d0e03d43b980c91e3620521a5c34b06ab0214586833b003200445f8880c80c701843b283d90032007c25d821906760fa4454880d0f6e211413480631056080c1aa822b1c1e31021aac01f108a22a4134882b06763fc444f8203028202142e784db09ea1ce46cc86750d8e405c1aa43e980c20aa21ecc3d90f620fa43db423d8cda179a0b2c3dd0d51007e042801f00220c3c0c6833b067e3bac0a0842900320f1403f81f30bc60f1c0eb816511d6208c454814700d61d3a0b2c011003201fc19d81651fae20f20b2c18d067605947f88269047a3f5c0eb8141101a20ac44f83310dc61b0c1128d98847b075c0a084290552228c0a3874e82cb06340eb84b3002235940a08429067608f4373869307b2059c0b2814711462d5414e8b8c87b30f643c88065101908f60c681d704790f6603580670f0d0f1e0088019078a01fc19d8fd70f6d0f160428443105108f60a08330803f02141d7801f0886208c3e2814100320044454807f00d62dda00fc01f010a))) (q (q (ReplayFast.packedGroup 6 0xdac7eb4675853a301a32cc43320f1188628b8cbc891b11ec31041a7891a05e40d3464980b63f6a323c47b194919060528d9e8307060c3078f0907d60caa1c3c0a31cdd0076855827b09760072079c0d103b2029c744838701e619047578684834f076c0d3463d8a7e146c8ae463b81ce009231bc0b52001188e32f851d20a118860b78d971b663d9a30fcabd1ae245e230ec08f21c5186632e85171cd5184e32a864f0bd103be068814700ce0904077459d8162040a2c8c4df0b210046008859c8c0f004484845f98022181a0bec01102f917d600891ca82e700440b945b98022433a2d6c0112245163e0088e7a8b13004488e458580223f422a9c0111fc5150e0088aa08a830044783453980223bd2297c0111b25132e0088dcc8993004454d44c780221d4a262c0111c2d13060088e00897b00446da40c78022031a25dc0111ac512ce0088538804b004401244a38022132a12ccf671d16096224bc57f08aa0fba247c21f17e9113e0eb874e888f321c61e44299f5e0c4a20fc5bf08821a32110c0df240d01be110806e88370c3c90b43fd89c6106a1fcc14b23990fa621f90b887b316ec7e243c9802209440108e10878f073c71e43c585f6430a1bfc37520c90d561849036869708ac65b41318a56443a08fc1d31d91008e1778f1c803b1944171400f80420d2c0f781ed0046380c00e8017001e0f14400401d891e007408f80b903da008c0f4852b2269047e0f781ed0046380c08f887310c212d426185330a360ff208fc02321ba007205fc66b1d3d02f625281c105c5007605f8021003a003c118811f048604c405e8bc6826307bc0f680231c0604c41aa8800826303f40f781ed0046380c0f481eb0242200208fc1e918d102fe0f68cba80470084128826b0262047c2378023017e0084788837f0462111c3e9437f896a130c2988131004602fc0f68cc10a3221cc3f788911d2e3b547f94131804207b4098811f004602fc1bf886108fa21a21bfc4b509860dfc75f853086ff008412881e903da0f2489a411f804602fc010825103d207b408f837f078e2ed428e8861079302e413543c7878e196467e43c7823e124c67d437f80420d2e0f68131846232ea08fc023017e00840f4801d03da003c08f87d50fa608c40988bb5017a03f41e383d90f9504c62fb865f1e2a1b7c748411f8262008c05f802103da047c42e823102da3bec65f86dd0db61b5435186c90ece458c19d878b11220dfc1fc411f826202fc01081e903da3fcc37186e50d861b5435f8efb07d2047c5da824521ea1214637411f804202fc7f986e30d861b9435f86d51df60fa43a286eb0d46008c0f781e9003a003c12c85870696107c05e83c9023e354441d434b817e09642c3802303d231bc1a58243023e20ea20fc13100460ff4242865886ff07a40f6800f01be477c6af8e2706fd0fa60988023004212d426181ed197e3a9443283e91982093429886591c560f221f4c023017e07a400e81ed001e14645da8873017a389c8ef4131817e008c1f480210faa1fac3e985f504623b6c0b881310dba1b6c36a87ef0dc21b24371844f1d4a125c1c291df0fc50fa601180bf004207a40f683e9111a21bc32f823121ae44bc1248c4e87d3008c05f80210bea05bc1f4885d04623bec36e86db0daa1a8c37086c90ece458c227833b0f160e1444891df07f33a9444243e982de02fc0f481ed0cbe074c2148f60804702fc0f781e903da008c19383f902ee0fa420f88510f9e074c23d908308532db4747441f883e07bc0f683290c9610a42378ab2885307bc0f6832702ee128c050802107d202fc32f816b065217c40f481eb1ec212cc3e58203085112ce74881d70f59128e1f480bf0cbe07bc0f68327037e0ca432585f102ee07a45da8bdb1d22187c0e987710f961bb41768894883f0fa405f865f03de07b419381bf0652192c2f8817703d2007400780bd092e2ed437287451c710fa60f683f9108207a40f5841f09460fa40108203100d128e0f781ed064e05dc87a81bf0652192c1db84a4883f00840f481eb100e080c1aa8c3e817f00840f481ed104e02fc101885907f221e4118841e817f209c25187a903d207ac0f68c3f1912090c05f8bae89473e6c01044978cbe40ac7f98780823f07bc0f4819304b2047c77b448f804209441364447890221a221ac1d31d2110a66448245187d107e10f8c4e87fb00840f481eb03da44d464f8c71198203f41188b83043a20021fcc1ef03d607b419483270ca2416a1f4cc89187e091464f43c580f20f121ecc1e903d607b461d43c98fa6028c3c443c7804207b41188b68878b07a40f58120875f088c1148c48873703ac139434f84760cf61118229188503d606890b0817f03f4090407d992a087c6304021869e0ebc25a801d0986008403e80f51d06077c06e85312072193c5598e4108de12141cf833d017e040c1e380a10736224428c889687370e6c3f788fd210623c21cdc6650a321fd447b816f1ec10cf63e58821100e209c40e81d31dd90b060ec912884cb3ebc22240f580420d3c03e8272819312141cf407d875e07ac0f682690a9e19c475f826703863b0c252848500fa03242c28fd70f1e1f64452887d115a028c84140c9802e12f4836836d070101f600b800f00f100861a783af098e008400e84c303d607b41cd826501ea0f142a782670192) (ReplayFast.packedGroup 6 0x33f4677855d04d219c42b3824701fa15246ca84d103ee3f5c85380eb16fe1f341168cd31ad622122a4c6710ace09a412390a710f2157412380fd0ce2159c13490a710ee03ac42c4495806a2242123ccfd092a19c42b3854904d2157444488711fae393412384e110ff077c3b04247911203ac1238b3f10fe2ec2123c0eb048e2dac0168c8b044a3d1a444d07d10ab077c0814495892a33f2393c03509ba224224ac4950ce221cc3b58fb90962214478880fb0202159c2a4865304d245c487390d3204a0ef400d809920da072c6ed87d91cee42ac24c449584d219c42b385491fe2001c3b588891e223a0c24a86a522962f8c4468b0d10aa2b6454889e515ea1c9c57c488d97c61dac18a888c9123087c7c6488d877a1d04426488986de409489a488785fa28c2441c02d0f3521664418858910b0a7c357ccbb182633fc65786af1991220e4368c68910335d4846487f844a1f3243ec5890e8121b6015886c90f700ac3cd487790ee21e6661824518e921de1ba88588f3708943cd48759f4a374a439cbc7049231a2438cbc5048e32e2357c5010d5d21be25684b90b4921b61158f46873f0e7c22d83c290d7026c0be839e90d3082c66e486786160c144f148659bea0422431c4bb06250ff607f87930c920ff2430c30b060a2b7242ecc5d048a32d242dc20b159a111242ccb6b048a2d5a42bc203158d21561de885397c6089e1138a4290a32f1c1238cba909f31dc69b824917bd213662e8bc10492339a425ca31089e2542089c31f0225212604c8024908f1e9c8bb9052908b172c0a982e1053e3eba420cd0f18321bbc666483f86ca0d9c2568f428deb1bd466c483d9292253c17e895e9077286c4b0830314f520e68a18de1042920de0a985cb04f60b8a41ad16b1d4e0aea419c5210a4e031c40e47a393262b64565844e85371e8c14d8299185120c62e282de905f0f0c2428f98905b1714171482b813208fa30ec03d0c391fe60ad8c268c1b195c30687f88cf716e42f343e1981a338c6748d810cf60f82089c1cb02260a12414d1f90c21169e26685a70a61130e87580c4896b130c25a85308fb3004c3ec48278c920db22e1c59106d6170c26248258af6376a411c38f07a92086324836a903f1d8410946cd8b6a1b3240ec5c50cad206e18786950bd120666318c55052a2fd240ac0b50f55203e407838090271a542f3480f8706110487e41578b820c3c0ab480d8cce45ea404c2cd03be072a403c54f04a2008433685b90cad200e1778a268433378410c48018cae37842e282188fff0b3c32b4747880a1d1a3fec747081237ca3fdc5050ff3182425147f79d5a171c25146478cb6191a1aec35d09d11fd62a782510042149c3d047f38b2236a23f8c5d31a790f962fc83e487ef0fdc2048bea8fdf2e941fa8ba28fdb14744de47eb8b220da22e2c5c90b8a128a235c17d08d51fa620b8e148fcf08fc25f82888fcb143c32b47e38bb6178432b47e18d2a14140b247db8b9a195a3ecc01b02a91f5e62f840517e91f562ee85e50cad1f4e38184af1b291f4620b85cc8f9f001c85647bf8f7e174c2ea8d08805f00bc7c6437186e233ba3e6c02d1e8d1f2e29b85ff09451f262dc85e88f8f02b405389128f8b0f548bc8fd68f8304cc2a047bf99b6174466a47bd87ea32623d6cb5f191a30043d68ca08f7747e490485368f730e0420c83828f6f35ec5f146338c6619440ab46af881215bc35747b597422f445dc8fc1081237d41a447b3899e3e8a3d8c4e5245d05765b9815d19a91ebe75382d523f2128a047c08f21091eb6016812e8c67167c33386328f5708640b984bb039506a60e381c303511ea63c682ba8f4f194432585e88f4b06840cd81ca8f470a6c5fc45ab8b560c52161c4cd05851e2e3c58cfe874733ec1d18cf08f4316e425e479f8c5645aa3ced0191b463b84859479b808e13747a44799852e3aea3cbc68d0bd613342dc479582e6072a3c9c0ff01f2072a08ec1c7039204723c8c5f90f110fbe00a83ee8f1f17e4232478d8226055214dc297053631f23c5c29d18250a1675382848f13143c1cf4787864a08fa3c2c463073d1e0e0be8391013d1e060bf817b00491dfe04d839c8efb0ddc68a477b9fb242ca3bac14b02391dc62a081028edf0d741be476d9cd6391c6cb47658792099a3b0c05900aa072a3adc1c70dfa355c2a883d687c315b41f047598202072a3a9cf0102960fba3a7c21f193d1a3e14a8fc0825f1024347812e8e9300e46be47478e8e0fcc2018c308e8f30b461b473d81d2209239cd02d15f61474587472b899a3d7474285730aea1a74298472783a6445408f47258af6403a38cc1971af91c3e32483688a4b07ac312862b0a4a378425145938b261cf427c45b78cde10fc8c743df87be16dc207470d806e03f4060c77b01811c2e0158ea28e0f006c11f406f80de1ca2377c29518091b7e14b86b8851b0a3435c46db8db60bfc17c89848db7254417d8a308d9f00e409b40038066000a364c4ed09e2274235cd0410d72413209ec00b003604f2363ccdf15c6261c1818a888d5b12fc25885328d5700247a646a998da159a353c66b0c0a1642077c1d501dd1a962438ab28d4332245d78243187d06de3b786e10eda1c6c0db469d8aca3e5234dc5230a52128a34bc03714f91a562d0859909450f8608383f707c11a2e3a882888d0f)) (q (ReplayFast.packedGroup 6 0x3c8ce8b150d160aea1d4c0171e8a03ec08085650ac6003c03a80770752107c34f8f451e96003c2b2841f0ac61ad427b82ba8d6b159416482cb04f6072c8fc869d02fa18421d4c0170aca158c1d483130d3f0af427bc4cd10b10ea603b8075002e3d1407d81010aca158c00783a923be1a7c27b87e105791a7e7a285650ac6003c27b85dd0bc61f5434f91f90576072c29b817d0646370a34fc5e308821ea227bc37d23ca47e440943a99e963d140078507233a484415d878d03960abe0be877e8367108c40740ab9bd206cc05582af01fa040428688af20460c5400b82691e8a39842b28563038a05dc7fa817905b62c548ef8ffb075106ce05580fb01fa0404007807500ee30cc2fa40ab8202003c05590230a1a06cc45384c88753082c1898cdd115106ce00b80fd0156408c2868f4b1e8a0abc08090011c4205e40d98b1523be3fec87f83ed1dd506ce1898289056502ae00780fd04d2005c7a28e611e960abc07d81010aca01d403b85430bea05cc0998f27004a22ac0e580ab081a0ad474982d7013e47e434e84590c2102ae07e810100ea003c03b801701f605cc0e5836f051609a47a28e6100c215741728f0f084e0dec34f8ff11f1e325c0d983a9178e319c05581e10d6a19dc27b48ad843e130a455d06d1021206e8f785e90c4a0592157cde9055e005c7a580fd020215942b1850d103622ac2e0917b23f222b40bb88af92de0692456cfd50c22406c0bc8dd5034922ae40d80171e8a0abc7a585650ac6003c18888ab099a467429b91df0a0a3fec45481650ef922ae2f491ff06e222a240dc0171e8a1594007841f002e3d141578f4b0ac6003c40d919d0d2a477c2828ffb02ca1f8c3be88a99bb2334a40dc01701fa0abc2868f4b0202206c01c807f1aee229e0cc8f10914b47cc407481b8576388414442af802e03ec07e8101001e01d403b85f502e630cc7a28565001e0abc20fc5c123f2206a157c2af083e2042157c2af24222042451ca4105e62b12450cb7b0456317a44fc3591fe1227655784f49137003c39587c89133265456d8ac9028a113a44bd1f90d29225610f8c8b04862ec2446c1791b85220e6bb8ed890fb198c89745898b12446243dca7b12c229045358a7106122b9242ecd791da2004c1b64859a2d6169242bc1df104f39346d788268ed311bc4a88a31149e29443b4858b148d212e30e8e4c901f290c42b8a7e8fa73e340178035174d0d0e7d083428f5b2fb427d82f90602263a27dc4fb01951c3e3ec81ca8b8f171c27446fd8b8e0d7231fc4fb20e220f227dc30b060e259a261cc6717550ea60a1863f146639f44a94247828e113a11cc9511096051c52441fb94ba28cc52d895314aa196c32c402381fa09a4189820b0846337453f8ac715fa264c521802315b1005e2ae80eb04d2091c55e887703f603f407f80170b9e19b43bc85670a961c3c0fb803f1e6208e42f48d6b053e0ea459c8b831106327a1d4c1c503ee0a2c01f8f311672130c0c380b90dfa066c1d4873f044a1eb21d4c3a909f5130e59c828b007e130c1d084fb0e7e08946008c8d1ffa328239fcb85168a3ff45b744fb96722dfc27d86f90e7d1c3e0fd8269002e19b42b390a7048b091467e42398c92203c387401783f621dc1348247157a005c18983150fa607a46ca803f11222114256805b10c60db48f0808c802f005c1b781fb01fa21dc1348247157a1574075823903d2365401f84ad088e13461058858888f2b34170858f00b6024c1e0d1df06d908e600b836f047207ec07e887704d2091c55e855d01d613441e0820b159a0b8402d888c87830f04630887b088d13460fd80fd04d2091c55e914310ee1344007820b159a0b8443e805b0a3a47842b38669148229ec184896089a308e442e401783f621dc1348247157a134402d87d303ee005c448d1670625005e0fd84d10012005c00980fd10ee09a41238abd0aba03ac2c7820b227e21665b98883191d1f4e67e8239048b31a41228cba89a307ec07f80f904d2091c55e87d303d207dc6ca803f095a13441b4836b23be21140498313096600943c98d75022e0ada3e9c87704d2091c55e87d306260c5444882e320fe003c15184d309822162448c7d30626091c0a9888da3c221623e9c27704d2091c55e823906ce2b3410587039962316c1228cd8847307ec07f80fd10ee09a41238abd0aba03ac3e9888d06de1c0c02d82390626082c62d8c8f10f62dca381c88d03f609a438184b701f2024449380ff01fa21dc1238abd06da1ee444882390625224613481fb1e5a03f4048888d0e0612dc07c8927048e0db43dc8793063e03fc297836f0fa62af40758acd0416331c62d8c8f226e2dca446c1fb04d21c0c43b84b701f2024449380ff048e2af41b4805b04720c4c442c20b19a507ee0fd8cfc90f331c464f9137170507ee0fd885090ef19347c2420385c20b8c14f831483f721dc123826922e2477c43c81fb04060db20fdc009002636140fd4879895a12dc7bb81fa840721e41018549887a0e0a101c26922e2477c43c824703be1522011c203004521e61238877007621c479d4877976a21dc42c854d048e09a487380131fba203c43b826910b2091c86991190caa2af43e683130416213243bc859048e47f4438c37b1e1d21663388566847308e43e6c2e1240a0b8a2a4ce4d02061c3c25b825c848f) (ReplayFast.packedGroup 6 0x1a74118827d07760ccc4388ff106fa02143c884410036026c441433384160c4c8b0427d802e003c13485630aca008c294810101f615741d0852306de080411883b1161a0c4c1d442319da23a4c00d817f0c1a0d744414201801e16e42e2820b0626323c62d84dd043e1f4a011c57d002e158c00780230a42149c2e2863e80b302bc05a880e804715f4011801704d214547a2827d0462080476980ff167201648a18acd14a228c45028a430cbe0ccc7f88da1148a0e8c2a291d708de292c6ae875114550cce00b882106d60d9485991df02f2366a02cc2691b4601643bd90b303363c4212ac55b167908c613e857d0046005c134851505ca08040508ed3167209540908a5114622814521865f06661b9435f8745049a08c4515875121b6292a12ac0f901fe005c7a58f450aca09a416790191b461e7434e91f90f26479c8594201888e005c011911904fa15f42b2856304d2145459c895114a228c45028a4303ae197c19b8ee30dc6292c36186d50d6a1a740d785410be228ac10082311d0e06e412a46b5802e008c59c844704fa15f428a85c10ed23c422a0c2e3035e09d4515823120e9111e00b80231c9a3d14134812110fe368a13ec017001e15942be8f451e96008c13e86b5070209a455e8acd10ba15042b18447102602bc05a87990ca2163a409c0171e963b141348f45157a15f4566885d0046450c2b285630a2a42cc7b2836d23be366c3a88fd51a92032c5018a0f1412270450d865b0462120c86b4799801e02bc05a8edf09760b6c7fa8792888f005c00785650afa3d147a5802304fa1ad41c08269157a150415782bd056a212c01e879305ae111a35ac5c1083e3d742f44541959a3d1442b427d961a0c542a0827d01f203fc1348023002e0e0455e8f450afa15942b1800f0d3a47e429b87990d6a00f4150880f1f5e0236046836c8d6b15f413e80170d3a15948fc8537099a3d2c15d82c904f61e4c35a86108a832c3418a827d002e3d2c2be82d105961e4c30e82af057509f600b800f004615f41348381157a2c3418a91191e8a204c171827d0542010c2a088549027172c42b457d9076005c40985210afa008c2b28269001e207c7698b390f52221441c86291e2122166ec8a1f146228144a88a4f03ae198c19c86e70da2313413a90b7223e28aa40fc83b102615f4011801704d2003c72687a9041644fc442914303be207a442ca43084645c48b0483b8626005c4098521001e149c2dc80171026158c29385650155204e01188130afa2ce4454481b85760fac03d4813802e158c1898f451e1e1f542f8802304d208542be8813002e14547888b3908de29444a88a3103ae3a42409c02302411f862ed8896822f0c8c08b82888f53149c29085650b721f24312869c8c7f4824788457d8c7e15f23ccc05b0ef642cc770888c8e9332fc5e6824318dd18fe58683128753082c2118494855f13342d241b38a124092011c0170aca158c00781b30046148429385c501571eec7884023804618fc18a801704d20abc8118ed1020202ac07d81b30e9203f47a28f4b1d8a39845668f351fe20dc47bd83a88c7f0abc2869023036602ac07d8101002e15942b1800f0b8245ec8fc863f106617bc3128603030a17a41ce81cb23be054c7f082cd010918fe0d980170aca17048fc85cf04d20abc8118ed10046040405580fb0e9203f4030855d1e8a14dc73084cd0bd2179c17284270fc2477c7fd83710c7e10fc11c463f8d42087c5f788ad17ee102426e8342855f06cc07e80170ac609a400782af0a42149c2e285ef1d264772157c1b300462c3418a8269002e3d147308acd055e3d2c762836f020202ac07d874901fa0ea47688e930132006c3d4860f20f50ea618a8cd30e82130c44a855b10762e845e890770f310abe1348017161a3d2c0118ec5062a01dc03a81b301f604040078507055e072c0a58f0f06f63fc41d482871a92032c31f8cd2830306040bf8610901f12ec01281cb022e0b8a0d9c023062206cc44247e181f604047bd8b151fe23cd481384170396118c34e41b380460c4400b85650ac6003c0d985210a4e16e440d41b384d23c8c07e80170fc2408c76886a100460c440078f451e96203c8ef8ffb06e237640d9480f8aca3dec8ce8ff123fe17a23f0c023062215f65868884892b1a8426e849518b5008e011857d002e1484293800f0b8a158c13485ef1d261e3607e91dc8afb005c01185270a4202ac08085650ac615f4811850d0f1a0c4c7888ee517651e36007859f0cf616e43e487d50bde180c709818509920aea2bec017004615f42938521015615942b18269001e01d403b82130f1a0c4c7888631219a2eca3c6c59f0cf61a7e1bd80848afb149c29085650ac6003c3d080c7098a0c4c32b857d0ae60ad2011c0ab01f604046398022875345c43a88f8e8047005c7a285650ac6003c011841f0d3e005c00785651e8a008c20f856309ee005c05580230752143481180fb02020aec16482cb04f6072c34e81850d6b11747884023802e09a41d490231da214347a58f450d6a477c7fd8023002e3d141d48f4b204614341348ed10d6a477c7fd8e6101fa1a840558563001e1f8415e82b30d2a1a2c282849902ca1e323f0c0171e8a158c00787e10d2a14143f147e1802e0ea47a590230a1a09a476880ab05761a2c3d4c4991e211e363be88a48d6b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ba3ccc3a10f6d1e566d28d36819303241de479185363c4a3c2ccff0812304a1cfc39f077919de55f86768ef7406c4074769860a25a21d3cd1f074e2f8239fca69146e0c244ab4727860e0c144d646c38db6283235ac65b2381163e854858e8d5f0c0c575432985fa0bec4d9428385060ca233bc98705da25d231fc66d0bd118e645189908afb200c4b0456983a6156e32f8e8c83273a6c0c942b18cbe3e5c158454586420aea2a0cee7222d13162938669098a031c75644fb8982195a27acb9302b63092268c7f70cad0a9602082a4892b07ac32885c50eb9111e2dc867b0c4a195a1ccc09b0731023e0048761011e18e220fc57705750f6605780b5004904e609c8daa872305e41c843c1957a0e021d6c1db01f601d403b8794874704cc09a80248723195c0bb882886bb076c05c810286ab3c3405c8e4c85eb33f41d68bc684fb09f4114822d16a509f662d822b16e5088e1118b5e84d31abc67742558d3a084e8fc84cd0c4a14da0d9c039230102ae334913d07b2159c2de84c4805f164441040238ace1de47ef4017802e06cc290802f00463e4426781e9167202ac2e282130b720bd46694213802e008c26781b30a4207a405585c504260c4a055c0170046133c0d9852b0aca158c05542138046005c26781b30a5614842b2856303d216e405541b3802e008c6f78f912232159413484cf03f21cb400481e90366368c10984b709723d146f0827d106209ec12a427d8366005c2b280231bde3e44396800904d2368c6f08f45097212dc726800b1da2133c0fc829f064e095630884851e2106ce00b80231f222ce401784cf03f21cb4013855d01d606cc13e8f0f088a21141058254866721844c28307133509f60d9802f1e1e111400b8023099e07e442283128367005c0118f91167200bc6f791190e5a009c2ae80eb0366033c6ec8255991e1e6c5b941b3802e06cc29183a10b9e008c7c88b390aca133c0fc828b0e5a0104013856303d21574075829f055a1cfc33d827d0ad215ec12a84dd1942300c8a8427d802e008c267856503d206cc29181f9055a19ec396800b04d23b447c88def1c9a0a7c19385b90d3a0e8459c802f0082009c2b1855d01d61a6c30884d5010a38ac12a8413107d06ce00b80231f222ce40178565099e07e40f48f450a6e107c28288a9002e158c3ea8f0e805f008c00b8f91070215942b184cf005e14ac0d984e3015506ce0d9802f0046005c2b284cf03f21cb4020856303d21314419916b1d4e0c4c15b41b3802e00bc295852100461cb42b284cf004e002c2b181e90aba1e842de84d5113e1eec13e8f7b074500be2ae8023002e37bc7c8872d004e09a41c08abd005e0e840d984d504fa138c1b7911901d60ccc17084d08667005c011872d004e3e441348381157a00bc1d0855d1bde133c0fc81b309aa09f42719119112109f61b785cf113909562e7828b053e178c39f879b19421ef41a141b3802e00bc291826900463e441c08abd0706159426781f90e5a0104004856303d2128c8b58ea7056e06cc1b68845182106ce01180171bde3e446d7402f84d2008c00b8f9107022af426781f90e5a00247a28537005e141c42283c0805f008c00b8f9107020e0c2b2872d0012133c7a28f4b0a6e141c8fc91df23ca1f42011c017004609f4788801703662ce4726802f0046148c2b2856304d21574075846f04420ccc4448b3918d20954436914e866714ac0078515157a04845188a05148a294432f85451aba28ac754869b0b2217c435481d31d7e27120d9c023002e0ccc1b8802f0a5214ac1d085650ac609a42ae81b318d20d5401a8fef1cc23c8c37984d50cee3e3427a82290b9e458442c82c71f4e0aec18a41b38366005a1aac3710d421c9c634433386663c420d5c00f035606b401c8172866709a455e805301f6040400b802f004614ac2b2856304423fec75e87eb0666054c7d781cb064611746e243338046005c291802f0ac608841348ebd204a3c3c21f8332805f008c00b802f04fb0edc788424382fa119a100cc6f04562e020c0c24316d100be1b78017004614a429183a10aca158c134800f0aba060488c8381157a08042e282e31d4e1a6c26a81211f1a00bc0168b3c840306041c0820104d22af426a836f00460e842ae8121161a082c18987d2840309a400b818107022af4726836f004614a429185650ac6003c2518ea91d262c3401183a10aba082c18984948303005c01185230a561594134810101f601d403b82011cc2084c6f0889f030209f41dd41818972003c8b8835503020e440e58dc505a60c9a1aac4bb0f0a072a13ec01704d2080455e837d084e398425c85651bc201d4109807701f6040403080230a52148c29583a1001e09f40e58143059a0b4c1ae84470b4a352415a894901960d54505444786de226c14583a9809631a21aec0170aca08041348e61001e03ec03b80750426008c080852b0a46378413e81cb05a60b3425c8529161a16946a482b509f6334a13ec4b903021174012817b1b8908c60e2809f097508061b78017004614a429183a10aca158c134800f0aba08041188e930c1a21c42744231802e08c407d8101004614ac291855d074214a41b782010d3a003c03a8077101e09f404f83b11e2109f60e281810b020b8a118c55d002e008c1d085230a520dbc10080fb020215942b18269001e) (ReplayFast.packedGroup 6 0x8e617280611156095c60482c7190608e212bca97153a2a1c54a89d507ba1232011c2a70046068600b88dc806f21dc12b91d0804700dc01182a7002e09ac0d091f5062a0c4c2a784cd0aca45ac46b854f001e148c2c085c5041e13a2153c75f062600dc18a83b904e6003c28582a68bc320bc1de450b899a14247d1860910910ee613980fd077244d21e4c3bd0786480424d850a877300dc3af91f5062a0c4c139807501f61334136860904ce21c47418f50852333241488c128343178c1be4037806e0c542f0844304e104c63a383ac81831e2c6344037826209ac3af8313026217843c6870b230e003c2a787e1006e36240608ec70792099c00e81a11b9e0ee23f0c23d0f1b17843af831302621c2c8c3800f0ac609ac3c680371b123b1c1e48267003a3f1a3c6c1310ebe17848c383ab06260aec13d8fad23b90eae6f38543154d0e9e1d583a68edf126c3fe84988997132c133475f8046110c1be472f8a5609ca37bc145159d178609882728a8700e40cf819914f90eb658989a1048e2b7a154c43912b10a9e07e823c826303f4098823d90e633f2109c2a9072d07ee60182a717f504c6098807700ea040407d80fd0046003c2fa8543075a05cc0fd8313062a0b4424988c683f735d41be844112de0c3c408413180ee01d408080fb0f1a2c340078313062a04c40fd911a815722ec25e40238426008c11e85e10156181e1358e3104e517ce285860706b222f21a1c01704d909560c69134847b0dec01180ab1f0e09cc109cb0d004507ee6ba9049057502ae0118b0d00a637dc385800f00460dec1b782e504e619b42b182131ac20c4414588350be6376c05585db04aa20c41d084d503f6326c1ff83f1182907ee2e783a10aba0dbc1a140ab8e16014c1bd918704d609cc3368563106a376c00780ab0516358403c8037004e14541b7823d057620fc40d85bd05121fcc2c0826711a60c7c234888308de073433685cf23d607ec37b89211d76029c5d445f38cda1dbc3f09190842719b42e0830f042645ec11e852b0aea3d720fdcadf13e22c6c12c86a90be6387a0a6cc7118ae2ea463588650e5d04e626982bb04fe37b2011c02306260dec029826d04e6094407e80fb020201dc0888efd0042193409c814d077a07ec12d809d101d07ee8a48272829b014c189802304da09cc07d810100ee0dec0888efd0c9a193c335813904a2008407e82e500c205344078267013a04c45f18faf0dee07ea0a6c0530626008c136827301f601dc1bd811123863bf43358251004220240be849882733bf4335864f0c9a470c18a8313118e088473c848521923d440a681530ebe0fb409c907e919f37142c848498c56189440e46fb9ef235c2195c0db21f904c616490491092072a011c31506260dec0298017001e461c38580791bee00dc19585711b9619c409884850386008a1d5c3ab0df5008e01185630a52148c1d888db0f6e445c40e88cf0a8a099a011c02307790cae00b832b11bb21dc12b91d104d50cae1bd8dcb038606fc02980171bee461c18a83130ac6005c13588dd0ca20b3c165832b11bf3eb413348dd8ac619c48e882550a8a36ac13348db8aca14a442c48d9838a46d246bc565099a20d412a88590b921ef246acd711c29234e58a8f451ae24322468cfad1d3115461e991a30aa23f22060c0370181233e8ec8abc919b412401248cb8fa214d2464c75f06f63baa463c017111214d2063c6fd018d1ff62fc86568e8f1d1c3fe48c58cde33aa461c315062219bc2f3c5c10bcd0b9e4a582e7129d221e4438a0c91830bfc50e48bf899a47e431285309177083c04247e58fca22ea45ec50b072d22ee4b58305151122e682490fa916f032c45b8a0d09de2a6245bc4f3208922d676588029167142c1ce42f985fe0be41748970916326dc5d548af8cce17a2456c4851f11048e4ca8a930246279a3f2c2ff05f2261a285c50b0fc91da63c48fdf22f51b6e3a191a28a1f142c28787d48d871b0c36d8769150d22ae56d8b03048e265241ecebd1e6a15546dd47ad8f5a20f44558309217522ae8fb8a3e914f45ec10c48a587a60f4476e81c303923ba214ec29d1e5d228e2e091f8913f1914748489b8cce1f2244bc6670c69225618282ed12f5224676e8798911b001c8834889800e4822442d0ed10ff476c32b48718a6a1ec43e88daa8afb15f431c486d8b8214e2430d15b15de26ea42ecb3515e5212e01d918300f115162888545047d20fe328864b0bcd188e32d8622819303241e1483b890a371241ccf370b22104c24b46778cee2882223c667088d20c62f087e0905312c429846c98d92280427989ce903f46741dd48138b0a0f5a401ca430fef2bf42778afa8feb117c22a83ba8fd70ccc7ac47d384f60cac32887cc8fa3133431591f90a651f3e58c8a5309de2c5a385c00d1bc91a966848c17080e3412109c66d0b8245ec187821304e1149629685248cb308ac38546238612196223bc4770c4506de23981b68beb003c2fa45d783ae175a24ac64d0929186629087f48c13005c3e7412f806604ba2cec4770c31036606c859c85071824141469b8cd61a922c0c00f0d35045e2c081168f7b149c290800f09451ede00b826a8baf10ac2eb46bb844a1aea2a1c00f0a8514e685485388d2f35c455e41a18342066c34b479d8626461c007803b1586218c101479b8616)) (q (ReplayFast.packedGroup 6 0x46640ae80b9016a02bc0cd8535039612ec259820b070626bc89f873919d905762859199002e057429a82a710c21d0428d8d07170608b40af42a78a6a0e0c89f873919b1057628581df094e193c32691990942008c06e8017076e02dc05883b302160e0c0ae820b0fd61f142c7415d870644fc66c815d054d17368fc85cb06d9142e285866b0c0e09cc011854f0a1619ac00785210a4e127c314881d09a2082c1c189af19c9057e2ea815f12bd142e28582730ac6159427b83830b9a2ce43f545cd870644fc3df893516e516161db80c28a17068413944d392622cea265c52109822072246c20d004508de11b8266891717141704461959a0d947f084e305c1115e05680a7122111061288022884307d480286bd014e1be21e4c55901d2099a1cbc90512460c2448d4343959a07246d485c905c10c0612d802285f3096c7fb42f38cae16442e642eb80124632174c5c505b90b9e011827301ba099a086c9a70a3226aa085d08d1f620434085879315750a9e4cc851913390a8e8178ae0830b0c7c0c2426d8d2e3852135c0f90ec509a646082e684af097c873425585f209544b382ed12c9095618282f31505091e2c28dba83f72a140fd82e905fe25ca10fc21f17da266c180896884730ddc672421f910e293a0fdc95105d6287a098c0dd20f902ae336827280f740a47ff401d81560c4c15f807b003a1dac14f8d6b1e4a087c67c40ab80f6007405591fb010102ae586884a80f700743b5829f007635ac79282e5231208e4189824700f602ac7d28845088902ae08080fb01fa008c76e84271f7212c4257803b1f2207a4030836f00ea10f47c580ab0d360e5c5f182548157040407e85f501f6008c030813102fa072c0a18255112202ac3c281fa84ab1e141d6407b848e03f400e918900463b743b5829f1ad63c947c885e100f5091e11c801d1f2209cc43b879c847300748c480231dba109c3b58f9105ca01842f285dd061e181c07e8239088610fc5599023110a2f8c1b887a2847300742f28f910c0e03f42f2801d2312008c7dc84af1f22181c76e81010472408c8be839f1aed08e600e8f91077a00ec2f28607020203ec01191891dba1dac187829f1f7212bc6b58f2503d201d4220886b1106006c0a687d504be01ea10fcc1319fe35cc66441fb802e2bac09cca3709de2ba2055c061015504c624c874d026102ae2278269108101ee1348cfc80470d0c135401d8046020408080fb0a1a408c0558313062a00741518139000e01ec8cc80808273020400b810101f603f42868f51027207ec2e581531cae10847d781cb0c3e15dc23083ec83f726bc42741398102005c7a880fd088a09547d7401d81560c5418980230102040407d850d20460074003919900f71114335869b1bd2172c0a98657039618140c2401d81560c5418980230102005c136810101f603f4286801d240601ec09c81530842072c0fd8d7108c204448e1849907da0ec412a907e8273014c03f80390ebe020400b826d01f620f472782671b9e09ec15d407b80460074029807f00721d7c0558313062a020400b826d01f6111420c807b03f635c48d88dab0272099a0fdc75f2406020400b826d01f6408c7fd9179096e1f346b7407b80a601fc01c875f2406020400b826d01f6408c6d587cd11bd007605583130046020400b826d01fa018476e801d00f6395c3be89af0f2a122c2f0850a80f702ac18a83130046020408080fb2046422422285cb00f600e41508fa70ef501ee011808101fa005c1368edd0156007418984450b9603ec0808153039601ec0fd8891116907ee0118081002e03ec055831504da0074189844509a642246d58bbf099501ee1e183bd08b60f2200ec081002e0c4c08080fb01fa143429a860900f6111400e877d091901ee0a98eeb03960fb422b84610775007618a83130102005c13680fb0a1a408c84486091bb601ec01c82a11f4e06cc431801d11a102ae01180810156178c8fd414d87860ef422c87888157008c040801704da408c84481fb062217048fd866f087e2acc10f901d029a3a0c8ab880d0156476c41e414d843e008c040866f156647ec213843f03f60c4415f850d12de005c13680fb01fa0b9411c875f1e6a393c41e883922f6099c22c8dc5064230241238c83029a2ac455685190e9d08e6011808123f6087c80e866f156607ec18885c10a1a25bc00b826d01fa408c8448edd047244d40c6825f010a45ec3b785110f0e400211cc66f115a1da210fc023010219bc55991fb084e10fc0fd83110b8214344b7801704da040407d80fd20460b941538edd04723a0c34d862324123dec87b826304ae130c35083710f0a087c523425780c20dc412b83ac8473020433791fb084e10fc28680170a6a18244568e4107da14344b7831106e208e23b4c76907791d7e06d90868c473eb412f8605101907ee011808101fa08f4187828b0046020400b826d0a1a408c17280610c4639e429a86091bc60e847c488ad23f619bc153849307da109c0d9837103f62262311c30f0102040407d850d204642240038623057613247d381b304ce05dc7d646238cce384c884875d0cae099c2df831f1105182625f88288a172bfc57e899315b2188c57b448d9612291c2778b068773233c1b5424780c22524505824714290a9e0298ab3087e20f41b583b123b6164212bcc831485) (ReplayFast.packedGroup 6 0x92e1678dab099e14dc282869c826b115c5e3413382663afc099813507620e84145838307020dbc21e826d02420ea20cfc647139104d60078313026614a429185c507620edc15f828b07060e042ae82e50a2a0dbc0f8872d053e36c4004800d004e154c338843d0f6e195c412826d04a235c41b68dbf045e04d45a686bb180504d63da824b0d821ba400f89e1014624b2099c31307023d1416483cf02660aec165827b1fce15942b1869d1b861eea099c133026a067c21484c70a85067e189819f033219241b68fe700461e6437d43cf899e37bc6d885370c76141c8d385650b990b267a2831307060e041e7887f05960b2424c843d093a008c34e8da908b921fe7a282bb087a12647d882eb23c20db48de8fad004635c41e482cf0f8d0f3e7a5838307021cb4267800d1fda14dc2838505093219c421e85cd104a0f3a323ca6914d6191c532406380c62d32096c0a3174233fc59e8bb900ca04b22a9c553082647822eac0c323b917367a2872d099e00242e685368aaf0aa42ea4011802216e42ab424384861842076c1d91e0a03b2439c5b90c7d02f605e83128bf33f2c15e44c3845217e2211c4230452130a438cc7904522d6a08ec267023a1d92436c3591025177e7a091bf0bbe17648fc486b802e2232432c0170a6520ce187886c81df10c407745d78612175a20ec0b31c890d862aa8360846f19bc20e40e181c208da40ac1db1029170e32685c28f5707ac3d5405983b601623e2c36f0f891ebe334883283df07bc3d74719837e1c621adc559101a0d6c071485f89ce0e02210cbcd1702108464e413f834204fa42dcc0b19ae06245dd47b9892606b22a1c5430f721e323c3c1c905bd1dfe38387870efd212e19086568df71bec1e442f38c5e18a417992088b07160c1f383ed1f5e0984773484984b64772422c66b090e469234bc64d0d2d21066698cff053231a21e0c3c1228520fe1be838300a637da215cb9d173d0aa61548a6f085a257a154c42b055120ee22191ea87a30d642aa83d0907305d404f43d5859647e21e9c3d507a615541b540e79ae22af407348359ed612e47b8482f801a40fa414c7fb0fa9038e07183d68f371e6c411c3f519ed203e35c8c76901b0094071882290132c1c2778b0889bf137c79a47fd8386129a3f9c66b15651fbe1bc8b468fc3304c67f829519911f2618a844311851f1e24d887e8f4723541c04753897236b43a9476387d61d8c15d44e18f1a0baa073c3d307a2039c270463b838e070c0d240e381c618ea3cfc379172d112632684488f3b16d47ad436186c2171a3cdcb9917a11e6613082cd0f191e5621f83148f1b067c0cc81ca8f174064770445d88ba072a132c265062510a615084288f13358410b881c85c712ec171473f8c06484a063c653018d1c1e383873e8f0f08ac5ce477f973e08ac39f477b927201944d0476f888610fc1b347699616279c23d8b048ec715ec6ef475f9dde29e23a7c74f090211fc52e474f93a611f44e3473f98fe3212393c995148e0194499470788060fcc64046cd9516275c5588aab03a63a3a34bc6510caa134231cc5070efd188e76e8d61079117e66378bf703122ea220fc583083e0fb2288cd6106f9134e3938ae70616134a190c51106421c1c884446d8bf211b2285cadb15ea24cc585833516010fde1fb87ee872f116424c43439462293c50f8a51138a1b3452341a1801a4042037c06f03420d0c00787a8868719c4037839705fa0684311850b099a17a42e083428a1714dc451834289971f1c5f9441d8b7e410a1cbc06f034214a400786710a461f24295839710be033c2bc81c10b0213047ae84a5010a1644206883a872f01bc17e862306872ce46ec42fd88860e0a0f2c9b313160bf44b6406f83ca188c3a0820b06860684338869700de12941d381c10a0e373c17086550e7d01be00b8623068607943a08397014e1eb410583f9159a0684338800f00de148429386290b8a1074265406f9e963c9c6ed806e85e7105c17941e58342188c00783a10a52082c3d681e50c72142a1a1c15d0c46216c1a181a08e7f1d5c01146f9922e24ec23d893c819b1244066450b84161eb4338800f074214ac29181e5103a1714753827b0c220b8424290be872f142c1cb4415882a482a311c55d227e188a1d9c3210765115e22b89c70146247a350c41321dd0e9667883a519f908c63cc8740812f025c1ce41e5801e1d04105852305d107260e4823080df079403743438d420e042b1802304161a5c1a18fc704cd1af63cf86250b221ef2350c36f0aba188e01182510c451a5e105840d0f591836274860c8c7309fc260462396e61aec647406f975e01bc59e45ed90be09522eaca6312ae10cc534457d8e7e2d9c4c5830b15d515ce2bd83e68a17142c182879a8a17241c183890e89a71c9c4c4426980ba163a12ac25504d2281a046cd61041e054c04684ba82bb057428585eb0cde17b41c185bf0b7a15cc26691e9118a47ec09591eb0afa003c0e1919d0b720f541b2877d1bb2108c269852304e5134e5f984d28afb47ec8f58585233d142e0ae866f0a163bf4139450b82ba19bc8f48566894318e444a857c815b128405680a7122d12864f880a31271118648e80a313890ece2888610854f077c8af415d8a16077c01180dd02ba040a0afd17908c10576285802301ba077c00b800f0942))) (q (q (ReplayFast.packedGroup 6 0x25346dd85f712aa14fc75940e18caa14ec16e827504f625342fb8f1f0e6e1b8c36b8e5b03620c6a04ac46d0f5a005c003809503da0b9a04ac46d0f5a001c00b82e7004611b43d6800700ee0b9410583f900ea009404e8dbb01fa038424c809505d2168c15a4095820201dc172846d04161eb41fc8075004a025416b809d08da1eb40038dbb01fa09e411844999f2208c2236c07700ea478a22ac6530d3e3722118c3bd0461114e3ec8094842b19443268de104290bc632682cb05090b0633282f10b6a3c64160442f828e073c23a86c1024a38ea1f4cdc923d2229a162c3b7043b18c41618f4b1e8a140c0dc8f26839b0af415a803d0346449a0dcc4cd0f9605920c9c671001e064c0dc85270c62148433d41b9832606e47a28f4b0ce2129c0e18d8f002e126422991a70d0a142c12e81cd099a176c22a41cda322377c5f341b99e8a005c3388d8f0b0a129c0df81cd08de14541f4846d0bce17ac0dc86bb21e106e617284cb085e24cc5858b0313ce2b6c5648e5b0cbe3d8471686e703721b442d782c5043a291a236cf451e96003c266919d08d91156007857708aa13ea0c9c9af0ce2003c0c985270a4218a42b184d083271df43388d8f1e96005c2658585094e073423782af0ba22c444cd8b0915ba27ac72d81250325174600b84cb0ba22f923bec017010243c2342c6850ef91f2e28287ca8fa7006c00582350ec91d6614f81f68d8b10247124001845645fc0ad8d8b0001169e26686c5215a1f8c2d3426b8516302409fc26b027d1abe2e088ae80c7002c0318ed0865303ec3ac41e583ca1f4c19486ae8fa7032c1848a8a889b193422647d1862a41741894777a2f201ba3b9c067123d00be20b802e8e4b195487987d12261127631884f686af12741ab46c182de381234bc1a311011a167fd90f08c430c1419c460d9e8a1de222cc1d7086616cc1848f5a877319bc8bd8b0d1b762acc8d184591c9e10341dc45ed8bd2159c2dd85bd0b01170e0a3843122b10d5e21e83570eee1ff41eb443b8a7e18820ddc1d500ce10ec3318309037642c2236c46d09310906068877304821a1224ec3570c9e195421e903c8843141c90643438346042a192c7e51466254c17d8a0e85f317b43d6429591163fca13cd2090fe504de01e80b9026d0976040815c84073b9c75a412d852a09e2031c251001e133c2848fa91caa37bc3968f91055a0a7c005800d1f5a46f410180170a9e02f4031866d061e19ec2dc8829100e0be42f7860d09720c9412e8537025a072c24e87b907da1d1c125cb390ed21082096c4190d81018e26785091f5237bc7c88e55055a0a7c396800b1f5a080c00b80bd0a9e46f4004800f0aca097412d87d300c614ac2f78ddd0c0a1a5c2e181bf0e4a3f5c26583f70496291a031cfa91caa37bc396800b1f5a080c284825d04b61f4c2b284cf1f220ab414f8017017a153c8de8317004e002400785370fce06fc19284a709a2207421386470e4a3f5c1a1806313ce04b449947e78a9e0a7c2678ff90ca21fec30683131e0220dc0e08fe1209612923e9c8d902ee1f4c189420384e63954396800b1f5a0a7c2678fa31bba071c0e281bf0c0a3dfc1568f91224a096c224889704060c4a3daca8d101d1e6620985c6842b0b3c10a477b967a06060c08b528d7b0de421542a38546147435e47638a2e26fa340c06d0d023db23a9c0b902151bf61bc8b708df302e400cc1db00311b261b4843d06d91b0602d81548d7b146c578410d802e1fb400b810c87673a9c1d9865687df0fbc1b641499596265c0a4897289f3404c27c46bb9e6a1df2323c59106d5182e64b822516fd118e04d84630cad17fe36489c513d613bc4f445f3998a37fc40443ad938a29145268a31075a290a2e6c1eb00ba00921a5cd19172a0d2c63d455399ce150e1168b94898f133c7bf4467899e14ca232c8711141118e231839c88bb2bd428d8b0681330264824831f0fcd116e13187fe88531a5c21242839ada0a0a1ccc45b07310fae7278267079243ba1f2c6510c9622fa0c2c09903090f567848dcf047e182c23242838506128a1e7c10301ba008a148c29118d10eb60e9863c871b1a4c38d8e5d1e16415217ec1af059646f2164c85119f909fe2a586fc84db075c0ec890c817b02f400e82fc8233028c12540bd84e6158c2b280bd02321af400e8380823302f42b284f6817b02f418a40c7803a0e0a05ec01d0702158c08c852b0a4e1484334800f0626171440e87af241217fc30187c3018e1d4c2f980bd1bd2030a05ec3a704da0a8405e426d8e8e06b44f889a112722d24529424b967a08945d74201876e4772099c0a30f69046600e831502662a9c08c419f8d3a0f54308411982660c4c1c1838105ca003c08c8d6b05423ec41758abb0ce210f48f080230ec6067c29185290b8a212405e419f884e04d43bf820123e21dec1d6411982660c4c1c18381001e092c29185290b8a0464338843d094a02f40df81c304fe09ec1f58581169e16443db861104ce373c2334119801e0c4c12585290a46171409982bf05160e041a682e50a2a0dbc6d38abd09ce36ac2a785810e5a37bc00580270776046470a8671094a0e342bd81cd0e8e1ed467d86f9014625144fd89ff1b0e01940cf411986ae0f9408c424b82660c4c1c080c3049619c425281c304da048409a426d899e173429b8507234d) (ReplayFast.packedGroup 6 0x161207bc2730046153c13340e1844a1c547b740d78a820fb4080882e815313c451b409f99a6174c67f409b99060fdc5fd89c10152454a03ac01d00e902566b8802280eb01d46694077845222c203ac0d708da042403a886700ee03ec080857d21262b0203ac46d012a005c4308109013e134c29f80d70616026c03b807501f604040bd8de915e615f407087411b6e0ba2070c0fd0202124c0d5409f8212035c03b807501f611b404a915507ae039c1bd8111070a1eb400b886104160b9477e91990c9a027c07040d781360424236801710c213bc4c7409f872a14e204ecf9123b9026e084807700ea03ec08080fd08da0254007801710c2082c18383050136251c0b981cb09760c0404f8385013a26e43c183950e82134c29f863d01ee06d4300409d88da082c0078077020203ec03a8109060e0c1404d894705ca005c43087ad012a05ec0b089b502e219946f489bf0afa14641ee84730ed9026e084830708da0c1403b807501f60404172820b002e21843d6800f012a05ec3328e370dc6026c01284bb0a72390c2d8864d0b9226e473085fd0e6614fc4d68edd06f6129a04dc01708da218403b807501f6040407e809502f638dc374874b0dd61b8437181d302da0424183830505ca082c3d6800f02c226d43328317013626e47048143037a05f412d91a1013a22944b180d709a505f60be8305002e218433283070f06027c3a0839509a614fc2b0869b0ec5026e36a820b0bfa36447338275045e026c0e48385089615f204dc20b05ca072c16f809b0b62039c399853f09a505862e58d8302a614e413a81cb1c1205ac0b989b902fe251a084c07700ea03ec080846d012a05ec00787ad002e218410582e50212253c0b089590b96360c0a9853904ea072c704816b02e6256c49f817f8bfa38dc76a831a82c3005c23688610212257c330894f00ee01d407d810101fa02540bd800f041616cc011825b041e058401284bb0f56390c49f895b0bfa07440bf8e830e8105864a7895f02c224fc41c83851bd2258428c81b10a7e25541ca841d12b63b043a041618036257c330894f03a638dc371816112aa35c41ca835b12b607443a04161929e257c330853f0c7a1ccc3a085fd0f06256a084c095002e0634236886102c228fc330880500ee01d407d810101fa05ec00787ad0516082c15f81c5028612ec0a981c914720e1421985b303161d043c1838f147628d40b885fd0a7e1cdc39a86d70e461c7418e831b08a241541ef823302120d44358418b88da058451f820b038a054c51c85b3012a005c0c6800f00ee03f40e484bb00ea03ec080817b10c2018428d818b14760e5451a853f0d3606c4520418b947e10cc0c589c3147e16cc6f48a410afa06dc2ce418b8bfa28fc219818a838b11b4007807500ee040407d81cb02fa1eb410582e518ca008c0e285831191071603b807501f60404236809502f6058400781cb02fa28ec2fe81731386018451c8557031710bc2be416180ee01d407d810108da02540bd800f002e218410582e5061219940b0816b038a05f40b98a7513a217f471b86e70dc61c6c36a831b04ea360c16f8a6f0b6217240a387331cc214fc5308edd069a155c2084161861211b400b886102c2146428d8a7b1d06296a0b0c46d00ee01d404a820b020203ec0e582d305b2003c0eb801710c2199418480fd02f60b940c683370f0e1bac1c286e102c229ec0c583091d9e1a6c53a418b88de1fca0b0c01710c219940eb83370dca1d1437386930416040407d81cb02a6050c03085f71d220cfc0b0857c82f705ec0c58a2f14520c244a6418b801e1eb400b820b04f61e04109417f929e25844ad893f0a3211ec21a417b801e1eb4105818b04f605fc0128d751dce05ec3ba417f8f5a082c13d801702fe084e0c6832681c30c14185886715e62bb432e851908f62f3a04ac46d001e1eb410582e500ea01dc1fc8025052a038404a818b83160c141858ad28317260c183897c812b0384236801710c213bc070809508da2174070846d012a005c43080fd0046146418c830504621d0429a82130316251a118c0e106320c1423680fd0046005c430865d00ee0b9410587ad07f201d4007802501f60d6c269853f0afa08c472d840722210c6618c846d131e005c43085190cba003c03a80770afa0cec4f1840782e6124c786433b8bee073c0b684811cd10c6623680fd0046005c4308519012a1d0429a82130316278a109c0fd01f604441bd8edd0e9a22445f1848904250ba623e90348553120c81a4231959a26d42fb86eb0dc61b8436a8f1f14ae16c44dc82dd0f0609d418c40e188da082c3d6807705ca0fe403a800f004a0a5404a836f01c229ec1188a2e852b0ba4011423192be28fc0eb82e504162b345378147002e218432e87ad051601842fb83370dce1b8c37286930e361d1419f833b02c208c432e85930a7a136478f423194de257c0a3856d0ade15ac2078295084e04444e841618552101c0b040e180ee0b94236820b0f5a0fe403a800f004a02540708a4105ca082c5668a390b661eb400b88610046146411882e9036228a2174c7d3046a09ec32a8653215d08c600b853b0a7e0b9c51a809d1b7506c62fb86611e3e1d9c2e9861a81c3005c23688610cc201dc172820b0f5a0fe403a800f004a0254566830912c225642d980230a32038417387d3013a)) (q (ReplayFast.packedGroup 6 0x2aa455289d7014603ba16dc1d70d110aee34681b90c7d0ade0e98986855b166c2d184a285570dbc343429f8576003415b41ff851607fc3c84283801a3952070c4dd01c107de00681f684a718c42ef41e98ba630a2023c047005a13741bc84f883cf15dc79441bd899a1e5c2608164825f123c5ff412d957a1b6a069c0511f4e01d46fb408b8cda38c2034c00d0ed50116498806900d6242a019c01712b900361568cff05ba07a41458045001a10241bc8032801b003467e40338ade00a470e86c5220a185c30a86f100661bca022c01d16fd00ce09786ef039e1b2c096816d0d1e15bc08281e7081200cc069831d0a021cc402284d7203d0116022808b0ce5034e2da8145020a079c01986d90dba1b5c36881bd0e6e289406984d70abe13f4129854683d30a7c66441a58ebe29420becd61004603dc31190e882b3051c37b41338d4a10041fd8d0c80c700ec0299197003301d403c400d801a3e445bf400d801a133c1558019026637bc31d80630e5a00240ee8de9034a14d429b8f4b0ce2140c1c887b101ed04ce6f782ab0f72003200ccdef001a01841558018801b04cc05e8063002e0034267872d001221ac17387b1002e14d426785330cd647e2099c2f9001a37bc26781e900c604cc396800906323cfc29a909d05ce1ec446384bd05bd04ce031800d1bde133c16e829f055a0a2c0f480170506132c28a8bd117721024377856f025e45440ac82db0cb60ba46ce8930801b003418d4119817a1112006c3170ac600346f785650af6018c00b80bd05f212e4396800905ba0a7c15682ab06d200a41458023002e02f46b8862307620afc190813305e5003618b800d0b02018c08c84e707921eda08cc1e9099e130459083d7076202160e18e94801b018459c800d062e005c05e8def00c20ab41558085183624cc4f38119148d0216006829f0e5a002418b8017017a02141b38faf0ede0c4a042c00d062e07a426784c1002e02f42c080850b8e11140be400d862e133c2c084e71bde1cb400487b10d3a192c2f881e90982003415682ab063e145400b852b017a01847eb832506521d1c1b989e68653005c05e852b08de0dcc4ee89ed03b21aa2192c2e5122624dc190846f0ad224aa190c74712650c7e1f687f50d390c6e18b8017017a01847eb83199bde0b74179837312660494484431784e637bc0308307854e008a17cc06116710bce8b7891285d302f417442f186ea012434042839c063d1414142e992fe24a216fc0170a66141c1d3880285bb0aac60942db8b2a386c39440c593aa25a40928a92812335dc8be403f807e031200dc00b0036408c048877085af146450d403180622fe40148b568597026c04e429589761e4a086c3a1021909e60eb862084bf11d436041318c9604c211ac075070507b603a883c8393071c38c41b78caa0bc202ac05521c106d603a835c81b301d406c409b802e026a046c1eb011906ce2ab887a831707ac40a418583d61e220a8c415104904c6329832081af071c2a8409b8a12026c0ef81510262035c89291c282a301d404d80d71d0647ec7d18efd238619343278485044205440bec9af19f1035e04d919a80c7018c396409b8046062c06b801d03663cfc04d825b04be03740e481b702fa0c4c13c82cb04c905f60ef83810206053e85986c881af06cc04d802304be03740e4814f03be06dc82480d700ea09e434d8381020606141fe40d783161114011825f013606cc0db818b01ae096c0e48acd0369053e011825b03da053c56681b31e7e062c04d825f036e0db40be844483db06cc0c580d70136008c12f81c9036e06d633586ad1e7e09e4559865105e606d443483ac836f36ec34d8f7883673a0c04d418b813606dc28481ed031606cc296889a8367062c04d80d70046096c06e81c9036e131c79f81b3046a1a6c37d42358d5e199c8bb823500ea04042868ffb075a220c66e831f056a0be211ac443108e3f5c1d641b3836e026c0c586af0cce45dc7d681df08a5062e04d802304be1f54089c6290fe5035e011811304b63eb4005872d01ae0482089c0d70136008c12d825f01ba06dc30281131d06131c8a18313062a1f4413d82bb0c3a2152089c50903da1f548a184cf1135035e03a802320463eb42868f910202007404d825f01ba07240db80d7057a06cc1948ddd0cd6062c16b8112836706dc7c880750046408c7d6801d0392040428680d7057a096c18f82f90475035e0f686cf056a0c7c264409b9cf2182429a87b30046096c12f80dd039206dc28a81df046a11bc1db8221224a126c2428075003a035c0d98ffb0f220af4366829518060dc42e7809a846b14d40ef83a11cf218243d9802304b603740e481b715663e24119864d046a0b6c15380b7076a35c471f810b05ba10f41c08f8b0d921d1c00a8649030a048413582bb14250b7608581ed088a102c25987930f9a411c189820b07c10b6e7c48075052b00740d98791057a22da119cfc7175908c620983ee84270a6435c41c99bd2076c28485350172124c6e841c580ea01fa0dbc4cd1f463a0c7bf41b58cd610f43ed41b1864a1d040ab86768023199c008889a806300ac0188b46835715546dd83d10101062e3359209094905fe33885670f7612920bec075070105ee07e808082e3360c0f78acc80af393c1e4805707d5058670a82dc829f053c16d41098346) (ReplayFast.packedGroup 6 0x1f548f5411b802e1aac2b1866d02cd03962b1866d002e0394355811b02cf1e9c453870d00dd046e00b80e51e9e1aac2b1866d1d4e37bc05e870d02ce20d41428287036e0bf42f780230df63d141b4811a82cf158c3368ea7002e0c3c011828902ce17bc2de861882cf3a9c187828900460a8405e8f451ee2059c32885bf0bba191c155881b1dba142a0b3c023109606bc1e4817d02373f5c079c121148a24745258a4301e628c2072c5630cda3a9c6f78017001e0edc1da852b0a4617b42948581017a16e434e808102ce0c3c011884b01ca05a405d80b3004a0a0408d824282d30a841878ea703421a2c20f874716721da43938b8082cf005c2b1866d0bda148c00785290cf616e434e8ea70b0214ac75f80d5034220d46bf84e90766008c1e4876e82b318c40b282ae82ab0d2470f86f309521cea0a1c0171b360ed47f380c2820f0b64168806e811f153c12880210b7e19b490886571c6246dc3e54077811e01d4811850d01fa003c0ed82e5028601dc7c881070846141c6ab84c92001041e00b81b10a6901de03b8143020e023c03a80fd03b60b940aa917d00c60244027875b019e202a0aac33d00ef050c047807501fa0b94028917d00ee089c1148cd118f62eac8d08b5c8287023c03a801702662184278833282731d1c00d41338cde4252083c107011e01d42788dd8811f023c0ed83ce811f003c00b82e5017202d4057808f026612ec2c780cf0caa0b9c43087410136146c5e14133811e02e40998def1786041c28d86768267023c10d411595462a7c28e8ab8811f02e40ed800f022a04cc09c805d002e0b947eb827d1bde023c39c8542827302bc05a80f9031605cc1ec84e70f260aa47eb814b03f504ce1728fb504f9045607c8115015e217c0c5411580ba0e02083c017131a005c18282ed12ed040e0998c12815307647f4406d8c920d9a035c251003500a62938521088d006e054801b12ae075c00b8a670cca077c014806b0dca1ba43a2874b00da29ac28c8fcf0be619143378e3880e714fc736406d802e299c3328e831bd2294c4e481d10d362992035ce5b1c6e29ac6f489c8805302a400d895703ae005c5338665161a15f489486e70dc61a4c38d8b0d0afa29a41b78957002e299c40b80eb09d601ac53181810aae051c82a8ef90b6615b472e81630092041c014806d063a19f429f87130e621ccc2fd83e280d701d42a4401b8152008400d807300d503660ed807501720f3a039c66500ea077c58683cf014201cc6f487f30d360c6c2378f6102de13bc5964073961a15f403a81df079e01cc07c802301b202bc05a84ef13662c6459981d7087611dc5928b2d1dba38cc0bc848902d2192c23440d9802e03640ef8075079e02845868665063638dc37286bf0e8a0934117810303a213bc09c87511659040e00b87ce81b3146c818407380ea077c1e780a1161a15f406c80b90636074c71b86eb0d4601cc08184ef1365040e21e84271c6e1b9435f86e70d26074c2778b291666059c72e407383be0f3c05b80a1238605742378863032203e40b581ca80d7006c03a8017015200844d88a8103ae0c1406e81df161a0cc40818b2f0dce02840358073162e06d416f84852386109c21e838d164d01ce00b806b166226c418281d706621b9435f86eb0d461b9c36880dd00ea077c08180a1161a2cbc8ea847700e609345958aad045e050c4fe8e33015e02d40bc8489238a192c32781cb08d210f413384bb022a1d840aa414383ae120c0c8887d0ab605ac56a85f1065e09d413d8c4d15a101ae00b8b0d165e198c7418de90d362c5c18d81d11655006e05480210046005c00d8305064a26c200dc0dd003601ac0a181d70649050e00b8325063e44a4374874b0dca1afc37386930cca077c00b84f116062c040a18e5d00c2040c05081591d062c2c0b3c5190456093a0acc53f08ba15820a1c42723f626ba035c01713622c1c0eb83310dce1a4c19085c3164d006e00b8edd069a006c4d88b0700d60c7c593406b83ae051c2e184310d221a4c38b86e7214a104200dcedd069a077c2ac8dbb0cca0c8402b801b1b9e144c19281d7031e1b9c349871b028619bc0358159212a38cc1ce415993ce170c4fd4143802e17ca035c1d703be19bc8fd84a5084e11bc1e2806b16062a4c0a38e731cba104456480610b62106c2c487c680d701ac2e181671552050c20d8158864b13c44ca4321802e0c7e83485f28553076c1d18637119a0a7a09ccad713fe0aa459940a982722bac5868adb002e02a45744139802e04e218ec35300921a0a18dcb0d13fe005c4fe84ef13910be621e8efc8303298c4ab8459146d033606681808527206466782930ce90606741827281e33e4400e834e80ef01dc28f40ad84c61d0a00fc081015a008c12d831905f22b6c5238995060a24cc5bb828303022a9c0788e2f003d0c6617c8726815b15942b18081001e008c13080ad0e4e3f5c87887c50632393c2738417076213141cb8656815b008c130846f0aca158c28a8081015a0c64499899503aa2b6c18d8de916150c6e7478e3316090c667eb90f10f8a393c20b84190762141c23181dd039502b601182610ac6020418c80ad07621f1449980a313cd0c662c28081167d0c5e3e1818485f3020459c42f38e8e396435e42e9832e0e8c0ce864885bf2cac5988ae9210627f216eca93124a)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc66986310152001c04d820b1bb245dc01180dd00ae099c3ae8fd68247048c90480b32332005c0c08b22824702cc66986310c26001c10f86c706820792059c0b300ea0dbc6698de901d618bc3188491161a211417c81df024612b425884cf07ce0e0441390df039a07fc0f280cb169a2fec00081e8824718bc17c849100ea37a40078865096e12fc28382470702077c0a78826809f013c09141818a6a170446586ae808b24c4022877312a505f61ce91db08be0f543ab40a981521eb20b0c2c70ee904c608a8cfc81ab08d400783831f2205f43388563003a0df406a80531bf2144427383e90f5e13dc09840d581aa008a098c791057a1efc06540d582fa372c0df85630ce208d41c191870386099c7d68ea9003a003c28487970e1607042b88f9106fa20fc0c080d50b020b0c0b040d58a1211bc33884ad04fe164424585f1092e04c4105886f0bf203520c0c6a70f7905f611a827282c30af413982710f5a30346728c5d053a33a20a0c14107ca14c40a2c62b0cad0506295872a825f026c8c38f7c82530a2c2d4858d010630a2027c04f02522502082d1dd013608f2076c03d1aea1732071cd8306da138c0b040b5a41e25841848a4081531abc12a408f934a0e244d14089828e418a043c19b016a02bc14a40798c4e18b432b40718012004c246858e80cb01c404740298052021c0718017122a250c0ea807913e610cc4e380651cba1a4c3738f5713bd021e0be802880f300a44ef807913ca250c043801703762452043c02900f2279427689f480f3060401489df1206198c4a1830906721b9c34980a900f241844ed82db087227c203cc54906ae0d7c0c0891513de03444ef802912860c2433180a901da10f4044906d038232b42b8846f12060ce437386d10d261b8c1b787dd138e007403c8063107e009c0a089db1ac205147788c4d05b608140978679020a10e41a280871bf9050633887df0b96474c0a0803723a213142f886a913f102a60c08943122a01944e3408993be060448180290cc6250c18483390dd21d2c3758711122a0d5c4f780d108161f744fa81910a7e3bcc7288fcd015213fc275834d1e56022483087010dfe276c38284ab07160b020c0c01701c727d40c08028816701d40ae408f8a9a19b48c9826f00461cf46b883590a0e0aec3cb86510b820dec0594071802e02f48c9402993ee063c00b8915011e279407189ef1286019c0688071005227e44ef89430cbe42c4172818a81c701c404789e50cde1f7c6e581c3234e1de42838797003a43c2038c017122a250c0ea808f13ca019c213843f13e6051c12089ef0a9a00a4337877900e217648db91f90a6d01c6047866f1286005c48a81d513ca019c213843f13e6051c12089ef0a9a27c401487df00e2038c04082aa81c7002400a82eb01c6209479a8b4c80e3005c48a81d513ca019c2138147048218344f740299286005c48a808f13ca019c0ea866f0fbe00a4213843f13e227cc0a3824113de15343bc85210a4e1e842dc92090d3a45d439f862506c60bca014c08f13ca1f7c014854d0a961a12014c02900e1023e01184430fbe153c01b8029006e1f7c0d484431e8a023c86441a99f06070c22180172326469c28380bd0f2d063e4fb89f5138e063c1394191922a27d433280f513dd063e4ef8665128609e43738693060a075c58689e50b8641a44f9418b85de23144ed418189de271a0bec9430616271a094c125025225a2027c125024e2752026c04d009e13820b9c01304d105ae507851b142d05a6106883282cf003c406411d88261e3a08dc4271df903ce17380e50045039e188820f05cd039622d831281ab005c1498c0f15162ac413686a881771e9c45340858242290a00fc00f010a02ec00f85970a4218940de401f8176007c00b800f0f2e148c8f580c2803f02ec00b800f0cda02142ec91f901aa06f426685370b021edc072806f041e007a072c0811b12115200fc085099a19b42ec91f90a6e005c00780d5017606f42f885810b0e145403784e707023f5c00f8a51146224740ec8dd90561007e042866d0bb247e4266853701aa160405d806f09ce3f5c1c0800f0f6e08447ae82c500de37bc00b800f1bb2007c08d8465080a1f5c1158b4281ab02142ec85750d3902ee04280bb0cda176c8fc85e3099a003c2cb84c1088d02ee33680850bc6176c8fc84cd0a6e0edc24f40b3843201ba042c00f01e60edc29185290b721a7407380b30ff63f1c00b808501ed02ce0738017001e03cc29185290b721a742b1866d0bda02f433d83b501ca13a40118d71016603543b740b389d237bc05d80b305c60c441748545023a1e6402b40e7802e158c33680f30bda02f404083b501ca187c0738fd7002e02f4291800f0cda14a42dc869d076e37bc2b181690b0240642bf916d1d7e03540b3813f04d625a43a382dc82d3008c104800f0a4614a42dc869d1b7e08441888167801e0a7c08dc10b01660e8a079c017018603cc6f48f4481e7046c00b80f30046098406190190f4a2a9a079c0171e9e03942b180f300460a7c01e90070ec903ce0b3811b0e1a005c07285630cda008c0b48619001e1f2c05e8f4f0d56030c6f780f31f8e05ac01e876481e746f418886fb1f5e0aac079416b956e370a0b4c651002e3d3c06184ad1e8a1eec2f78fc70eca099c01e81a882cf046c00b80c30ac6) (ReplayFast.packedGroup 6 0x11fc2378a650d36255c00786030cd64654213843d0886298c0518147023e297c8d484a5146e0e4c0df81c30cc6276409d804d14260f6c1568ef9019a1c7c53386ed1c6d047e8ca8443124203440518a370cc60e1a08dc46f0236417c4e483411389046e4e4866b08de028c08d89c5093e24fc21e89cb0bae270a08dc9c908e2273449f869b1222028c0dd89c28113097c321808881831f843ac80c0823303540de8bde81eb024c01f40f1802e00cc51e89cf21aa29e2057cfd90745017e8f681a3154e03c4139800f032e067405780fd062a0e8c17483130ec2017a078c1a30bca067425240d3802e007c08c409d954e09ca044c42d011102662a68166808f0894023402f8ca200ba026c4ad0099023600481728053071c0144081807a072202dc05b011901f61d7807c805f1934017404d897221b2014c1bf0131000e040809d000601d41d54003810201d40018f91013a018400e837b00461cf40148443057a028c3d6879114222464505866301e900a6078808106f602740018f910aca158c2ae836f003a01446c4812f017645842be80290812013204ec27301fa0b2a040c081013605ec04e404d99d231f468d84db023500a61148bf8804f01346ea4003800604a42669089010205ec00b90ad005204d2001c00300ea110c013872f023d009e7a882af0ce2158c8b54003804e034c0018128826b182429a8e79103d046e1148ea122fd034e0138d89015a133406985070a62005c001808081a70eec08d402780a20064013863103d608741d0872b015a00a42ae80170102159424e852306de173c34a84d5113900a6318860907ca0562001cd8900ea034c7de80bd035a0554001802910b6130c0d681348007362405684cd0776000c2838495028105566c48075230e02f426683a1074e141c7bd842102aa14da001cd8901a601d405e8fbd056615e40288019004e461c7be836f03d613341d085250776141c8ce853109aa15747c6828b1f7a0dbc6098bc70e9245840c4889d080a0c2c00141298c5618c4094411f8c5618c408f81299566020208fcde900ea030c07881348237003c2668f450a6e06e47a940d9a2d64672066c6690c69031e79a8e4f00dd028e06680c714b6028c1398e8301b201ca063ca3f0146046c4af81d714ee29ec0638a68823728fc6f489d103a6028c53b8665066e1bac351811b1246190423f8a68823737a44e8895f14d21a6c092847f112629d2066c0cd023e296a066c0cd0235047e527834114d1046e51f80a300e6257c0eb8a7b14ee047c05f851714b6124c08d411f814601cc53d846f0236296c23e8a688237028c5278fe50736248c05c83550f723fac1b840c78a2e11f405fc89f22b9028e05189d11bd229ec75f8a5b147e005c49181d90a3a3b8c7f38a748147061c051801701860dcc49140a394d227444af81250ce2028c0b6816f145e29d4242849f084e28fc05f8a7b025242f406582e5041641ac0c140a394d227444af80a314ea28fc0478a7b017f14ac05f40a38146033453d40a393a2257c0638a3e80e7028c039895e814729ec4e8811b14f628fc4e88ff30dd61a8c4af807503be29ec4e88a690902028a08dc95f14ee28fc0e9865f12463fcc3aa8a5b0236031c53a411b890a388c1df8a60818f05bc0478a68814741bc05083ce80e7274451f8a7b14ee075c03988b50906145c44f8e6c80e728fc53d8a770146298428c8072814728fc7118a7502de17cc047cff31d360f1a022c0c704e601140478993161a1d02022c08f1326011458681d4808b028c0148045134226ac4d4858b0902031c4d389870a320962051c08f132620ec0e6408f818e269c2788952808b37a4047846f0fe6031c4d3811f130e00a4332890b008a397a047c987018e269c6f480291c6e1bac047890b0146367a047cde90052023c0b7869b1349023e4c380c7134e37a40148e370dd61a8c15b866b134237044b5811b018e269c08f8993011e41a427689a8811f001c4d18987018e269c6f480291c6e1bac37086e70e3619ac4d0811f1dfa1a6c22289a5011e097c4ba85f122f5047e06389a7130e19946f4866b005238dc37386eb0e361a8c37081d503be466403a82f90d36129421389a3134a2684237811f02de0e24703896b1ec225d44c080a11c9a41720eac0c7134e462c48541cd9352031c4d384ef12a5055633480230e7a0dec18b806e818f07344c380c71352055401480171216028c06187410cc619c40ea899f01a216bc0308383070210f470a806f017a181a0eac01704ee02f45dd4155802e242c0ec8fe71bd22a9c4d089a5135611bc2c58154818f07340e2844310ee031c34641cd802e02044a9899321e23f5c0f281cd03aa13cc4d441cd9326005c04081e51fae254c8bc81cd006d07964c9801701023f5c8788045157a01bc0f289a90cda178c3cf81e90ace1de43508b8f07ea26820f4c017010207344a941e589e6254a0eacd710a9a10fc727805700de1bec6e7860f0fa90736090828300dd071622180d4837b064c2b841b7887a03520dacb3d03533dcc5a9419b99ca0ffc606419181521fca09ec00b002604f42fa406b80d6008a04bcfc91166025c387418f8b82163a0aac65f2376223a03fc5d302a9006600c807e831700ec5618051038905163128144829f02f400b85350ea6048e03a83068153124409186290c5e)) (q (ReplayFast.packedGroup 6 0x7e02186710166001c0438de905063d145538e330112021400f810901a6050c7a786ab0626054c04a841f06d2172c2124085811202cc04380431bd23d2c3388e33010a0c4c22282650b9620dc0cf40858112021c003800f008637a47a58aa7043a02cc3388e331e8a0a0c0ee80030bba0c3c2db91f9012e0f9c0424089810e001c00780431bd23d2c553821d016619c47198f45050607740018795062a0f9c0698089010b02541b283710a161e6c04240878166010c00380c3010e132c5e3408780062ce2021c0b3000e14ac75f828300861214043801d167204844e28a4b146229442309082810f010c1db80f080873a540e181c10a52148c2958671000e003c2b1804301ee08cc04c85c5035e021a04cc0430ac6008c0598e950386001c07b82330fa60944338801d0ae20a0c75f85290a4614ac00783130622173c00f8807019a178c414828b0c1e15cc2a284d505d6092c215870705e61962043c5c5076620b2021c5630ae214a429586710086178c42c40438ae219c42b180e5060200741418ebf074202cc00380430216020c1dd828b167202bc043857f08be36f2043c77f00961c1a021c5710ce2158c07283011d2a06fc00e82830a4602cc00380c5076a010c04c9175010e1d1c057c3190ef502666b081e302c1010e141801d018a0ed402180b3015e45e402e8098815f001c05986710ac615c40728651018a482c3a383191d2a0704213801d05063afc2948523001e0b947eb80af085205244ca844f15b5031600e82831d7e02cc003861f0776007c0d08313015f36ac0578c131fae0312078c30101e103ce003827281cb195c3ea80e5042903c614191dc81cf014c323408782a2117c7dd405f80be020a00ac7510c720c9a003c01501e2005c04d800705ce008c07384e5111239e200ac0f1002e026c0038283002a48241008534802b005c04d800705ce406407880870046037400e864d0ca21ec416780f30fc600240098015062216ec4218e4d065a0a24270829e81e3005c04d800705ce3e2418982cd0046037400e8283010e077c0e582cf01e216ac0858e4c81e3005c0a28f50810f008c06e801d06ba005c6f48534800f008c06e800f003a005c07881db06ba14d43928007079e021c18840f18506008c131801d024214ec00e82e51672005c01980a50a2a28c48b489c4819b10fc8cf40af981215942b18ea71ed5023e566808f05c211140e083ca811f170422240899d7e0224049813c81130e742878dca806709cc51e8a670112028c0478de914f200cc50b83150b524022019c0cd144602240478de914f2218401981d7015e28b4855864b0c1e4254539847714b102be0668a230112028c0478de914f2162c019843910c2077c0eb800f0bee3d6c35a85b300ce11cc5368a5914e6054c0d381791c1202ba066c0890146023c6f48a790b1600cc21c886103ae1e72047c0330112028c21c866310c2273c0788e8321a22962044ca6703be19bc01984a5011229647208ec3090a273c53c8a7302de023a044c3a123f62c34337843f011240cc2e0803305f6285c0ef84a500460334463817b20462f8c0f987c68113077c252803314da299c21381d70112273c84a8de91c66296453c847714e503365868a4d019a44fc58681df0cde129481981df079e299c5268033001e021c08589cf024a1fba044c14703ae049485e816314f21a4424387170e42022453940cd819a41a453640cd85ca00cc0a38103019a1b9c38f869302262c34526843119e639cc511830f142e049c5334113869a0dc45868a4c820700cc0eb83390cbe29e45868e83149a29641a08a66819b00cc0eb86ed0d320ce432f8a79161a37a45268a67139e10dc82c40c78e9a0e645f140bd9dba008a059c0bd014b02cc00b8e79019a01d41c08113014a192c55940a580ea005c05984b50c1239e40668381023a029406383b5016e415c1af846a818f01d40818380814b047403a80cd02360e0426780c702ba02cc00b81c51ea2182473c8515230a02941da8102823b01d406683810166005c73c8112823701d4063815d002e02cc25a86091cf214c42838381023a046c6f78102823b01d41c0811f023a415a08fc4850199046e03a80cd0702005c05990ad0a62141c6dd80c702ba07147a886091cf2145411880a502270edc081c075036e215a052c075002e0eec05080b9014a006c12883c1023e028a066c0170a6a02ce06380b30fe5031e06687f3019a040c04d80c702261f240ab8007002e18bc079411382260332081c0cd01360c440038075002e0e046b082e6819b040c06684410235047e53389c914d6255c5328661039e065208dc017029e1824063807507060e048c281388207005c29a83b70245033600b8535090a01d4066838081df040c00d40cd802e14d404d81b71566388c70a864f05cd031e06386310fe5031e2668017001e031c73c860910621692063c0170b4d02960858746813b1124054844c80d70df4001838080cf019c6f4806700d611bc04e406b80ce11bc05280c708fa01aa063c017034a3f9421e81b2814b019c0ed846f0795019e1d0804d0e9e27242418a6a809b11bc3358ab308de046c23f8479009a02944908a3714ce1994523895700ce397a052ca3714ca2484052919512ae291c301866b0376028c21f8a6301de297c8ba854d0b221f54063404d88f2) (ReplayFast.packedGroup 6 0x15f2032c1df0832126c7e9806522d6184419182b2803700841b8809708262ff400d8251025a01aa04bc239183615f2021c0951c4600841b88e83074201d407e8017096e139c0d583611cf20d3c1c78df1088a010c4d7886f04720a6c3da409580420dc4741807501fa005c7fd8e790bc244d2045c1910a69021e00183c28103008c12880750fd6002c07e84930026006c04080030335020606485e1095e3ee41a3403981fa01d400b851f0fed006600b8003233239e400c4033806613b4051401980463b740298019007235c412880db00ea422400b80030a6a1824110919d01dd01ae01b8061069e028c276806980d6020401b8069014a2e540438b7704aa082c28c86330941021e035808100d202945ca803706220a2c006808b16ad01a60358081006e021c003806903ee0c445ca8b570516022e28d804a810f01ac0408dd916ed020603a801d115101ae0358b7f003a01d408080fd020a3e447dc818b01220b24257840d1055003e00786f90f820d72035c06b01fa1dac082406b857e03ac59c8b7f005a01ac3058c9700e33edc7b7406b800a005c0358007143201be0c6824480d72dfc59c800501662864669801701d631a40008c1300d6354c16a810f00de026c465813723b901be0078cfd00e209245e383d9027d01ae00b83a90742020c6f4872b0261001615f8017000a1c2459c806b0186210404f83a901960e8435781810261001615f8b3919fe01ac03785cf010235ac16387850fc20014664408180de170433785e880df0c5405d406b96fe2ce464b80e10b9e0c5404f4037806e01bc0038245006e005c019806b01fa0c04090406f806e005c019827d01fa01ae0828037802e00cc03580371f2202ca01bc06b002e00cc01b80fd016500de00b8033004601ac04080dd006e01bc0808fb90316002c03180750122008430984af04ce3b74448839f15f501be00b8033004601ac03740819f7a3ed4037c0af04b60b22035c017004600cc003801d03ee0b2412d860a80bb03ac43c4037806e005c019802310c2037403580070136077c02e8d95239101ae035806f010e0912037c7030dea36545e3406b8046096c035823b1f724502035c02304b600740438120806f005c019886100d600dc11e808719a500de00b803310c200dc0fb8cd2806f03f40358023006e0482035c0070136133c02ed16101fa09f2014c029053d0156122825b192d00de12d8244803f008c00f803680430dbc8cb8370803f007c01080bc803f007c010837d002e022c00fc003003e00841b8401f803e001c059401f80420e0400b8097003e14ac02a8ebf08c1015652280d114a228c432f8e6e803f29140688017001e001c52180a7003e28c43d480a30cc639ba010c06b0042001c001809500de020402a8f4500ba1b2204ac021000e1dda010c06b00060082032c37b0cae105c073402180ca153404a8e4f09ce001c2b28d6102e2133c0358017001e187c06c805d1b46409c01080aa812b001c03740658aca01541ac854d001e019404a80d900aa02042838537099e001c055c27d000e027c0514081801e001c29386690a4202042a680ab00de01743e188008157000c035408180d6001c040800300dd020603585270fd21f0c34e406b81aa02aa02ac5650ac6148c294800f000e01ac062808103f203348d084e700ba358402a81ef01c6469c3d683b522c10336035800700de0dec06a40c580d615942b18529002e001c062806f06f63ee40668ea722d620fc15c40cd802e14a429180c5000e01bc007806b06f61e5c7dc852b055e20fc15e40c580d615942b185230a52003c00384e7030a358425181ef0aea0ad47d9829e81771eb466940ab802e022e003825c8103001c3d4872b10e501b61bb8c7680af13b427880a2805f092442783f11a010086107854f0156473c04580bb099a07ba00acfeb00460944010802f1076005406e85ad04c209cc18a806e802b07740408649004609440108d75002a068c1ec80c4802b077404081cb0c920334408802f0656008c6f48feb01e2048c249849b091209cc3038107000e1eec32b806f1b8646843d182d3002900be0ee80810c92033419580231fd601b40178057104203a429784ad1b5e09cc75f817e819b02040118251004207747f5843d087e10640e585ad062a0332040c02304a200840ee8175033205dc0cb80f101ca10fc040879506260a841d1820d1f5d02060ba817703ba06640cb80f101ca10fc069808081e3048c06240e58046015c6e78257047e12dc695408183ba3fac21e8419019a02040e540cd80460374074877704e502060ee819901020332069c02304a200840ee8feb0b5a111420c81cb0f1a065c066ce4d018b3a54139406980d22cfa061c00706020912059c0b319a5026612d8098816708b45bf40afa28e088c8a04099800e091204bc37107022472034c09700d22dfa04bc007003a06a2044c0171ec5004e01c82eb0031002e009800b0031021e0068314810b1fe45ca404381be077c34b9093007236ba003c00701e5007e5218a31123a294419a8a44800f021400f80430ce2158c01180e504c2141400381dd1bd238cc7a28f4b0f161842003c01f06020a0c02180070ba9021600f80430ce202cc0038283093e363c0c9858506022f2a00fc283003e010c33880b3000e007424f8d8f032616145c884570231))) (q (q (ReplayFast.packedGroup 5 0x66007800119a6000c17f830522862a3c0b48af2801f00046698017001e006401785350072002a017c019001e00046698017036200bc00584671bde02a428383a6805f334c007801d803a06c200cc00f0002334c00b802f003200cc01cc07b060a0a8a019cfab19f900be0fe80031f56003c66980370e82146c2a987f1014500a603882f7008d003e0008cd3004e056c6098027000600940fe8041054a35a40078f5519fe0a3c0168cd3045a334c411807e804f000c5bf4001800200960018b388003004c00040198032167c50c4019813a22ba009c0030165000600980191bd20e840008021074a03d417a40218742006a00ec51b006d006600983a1002e043429a8cfc802703ac33f80688003000c13e80010026258449f8037129e1994741869b008a07444ad4013800609f4000893f19a600dc32e8519002602844a781d31c6e39b405f8e2d0dca191424084830e8a084c19f401383be000c1e74001820a000c13e803719a637a44b0851901d602e40448045172a31ec0338379000234e40d18c268023002c0018bc7036a092484d400b80060212004c36f06e2002400582371c9d002e004801706de000c1b881810b82023485485cf02be037c89f82bf159a033c15583d32232052c25684b709aa15540498059004a00fc01e904f22861fbc79982970d661adc6b386d3061a056c01182e704a205f46e782070022103408a8b6480130dbc1b8815f01be000c42a8ce1227e002403b803f000609f2004c0170065000e00e800906e2002c009823703be0f2c337812b00ea47fc0f68f3509be17a43e3807900064082004c019002604cc0ef83cb00ea009c010800381f6004c0ef812b079601d401380032112143400580fd1d0622b411b866f005e00e401485c122f621d40a68009077100a601488828073002c07e8fb900c612bc8d180c8805f08dc30984df0b3216841de88131fbd00a6159811702ca0af200cc0130036006431981df079601d40138de90043013c3618c0c8033006c07e802100322132010c0fb0026077c1e58075004e002c07e801b046e1dac0c58fb90076018c7de80910962063c30980d700523e2c063826718a10066009801b00ea005c39c8061003201f40344019801603f403a81df079619bc02880ad114e476c429401380ea0184009801b003201a43f580388037005c045401980ae00da009c0fd0026044424980868027006c03a80fd002e004c00c87eb0102216c2ff4019803202f407e80630479006e03a80fb03be0dc4029809500860dac6398e2300420dc4741801700ea03f45e380fb03be006c7a88f530b520f0c1de8203079a019411c806d005e) (ReplayFast.packedGroup 4 0x334c0058e4f20d21faa005c0110016004c0758015201601246774015806e004428d83a10006003c66980eb0d860a2c00d834a80230de4005c013004a01a2000c003001200040058b930686003c082400b8002004c034836f00160024001815d19a611bc033808f002235641b886fd03ce0a341f98b8e8023004c03380110016004c0018cd30d720a643cf40118006100c3cf4001801600d4009800900060574075837900020bc40238ca3002a002c00980090006003c0858083178e0a2c124804b00420172000c3790016004c004800302ba0004669801701d60c0c2e991371b1a012c65591330742019c00a90df194e094c654400b8026003c0008cd3000603ac5ab802d209e002c0148c428017002c55e800302ba002400a810b054d002e007800316ae00b4009815d01d60e0463a82f11ed20dfa004c00f0002334c01b8003002237a400c801d0012146c005827d0152013427a4009844e002433b401d99a60004052800b0032007400840199d06004601180dd0006003c0008cd3006e005c0088515014a09f429a83a106ba00640eb830922ba14f455a8b7e8033000c51889c3209e1fbc09286de802300046698017001600e4001802301ba0d7466980010016003c01b80170022146405880b7016a128400c8a4100e60bec0c781691435)) (q (ReplayFast.packedGroup 3 0x1c0078c43001a000c827400f80120264000400d800e000c5ab80eb200500260008003000b00347cf80050621001e01b800f09e2000400381f10046009c0158009051607843598d6704a207d402a400f804e008c004828b03e2000400380eb226e0152004c001001207c4005c007002e01ba004c0090016000400880c1000607c4090800f006e005c0b58e8305ad00460018b7f03e2000c0908c97001203fc07c81f10006002c01880eb06f244dc03882bf11720a42007c001000e33f2005c05f000100260f88104800300040048003001e002c0528381234244d455e80dd042e03fc01e80ed00b643aa005c0110002) (ReplayFast.packedGroup 1 0xf82730006000400280070002000c0058120800f001c001800916ae00b4004802304a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27782 : (runProg 6 (evenMask 217) (s27782,get4 s27782 0) p27782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h76 h84 h86 h88 h94 h96 h98 h104 h106 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6505 u30 30) u40 40) u94 94) u104 104)
  have u95 := (R (R (R (R Z6506 u30 30) u40 40) u94 94) u104 104)
  have u47 := (R (R (R (R Z6507 u30 30) u40 40) u94 94) u104 104)
  have u111 := (R (R (R (R Z6508 u30 30) u40 40) u94 94) u104 104)
  have u34 := (R (R (R (R (R Z7690 u30 30) u40 40) u94 94) u98 98) u104 104)
  have u52 := (R (R (R (R (R Z7715 u30 30) u40 40) u94 94) u104 104) u116 116)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u50 := (R u52 (R u49 (R u34 Z2544 34) 49) 52)
  have good : Claims4 f s27782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4206 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,Z5190,Z917,Z917⟩,⟨Z2152,(R (R Z7057 u30 30) u94 94),Z2152,Z2152⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4518 u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1267,(R Z5491 u106 106),Z1267,Z1267⟩,⟨Z2367,Z7282,Z2367,Z2367⟩,Z3357⟩,⟨⟨(R u88 Z396 88),Z4732,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1409,(R Z5761 u106 106),Z1409,Z1409⟩,⟨(R u49 Z2707 49),(R (R Z7721 u30 30) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3645⟩,⟨⟨(R u79 Z659 79),(R Z4993 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z6835 u30 30) u94 94),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,(R u113 Z2956 113),Z3978⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4242 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z978,(R Z5238 u84 84),Z978,Z978⟩,⟨(R Z2238 u111 111),Z7146,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3202 u30 30)⟩,⟨⟨Z247,(R Z4564 u106 106),Z247,Z247⟩,⟨Z1317,Z5557,Z1317,Z1317⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R (R Z7352 u30 30) u94 94),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,Z3455⟩,⟨⟨Z460,(R (R Z4777 u84 84) u106 106),Z460,Z460⟩,⟨Z1491,Z5814,Z1491,Z1491⟩,⟨Z2781,(R (R Z7801 u40 40) u104 104),Z2781,Z2781⟩,Z3733⟩,⟨⟨Z712,(R (R Z5022 u76 76) u106 106),Z712,Z712⟩,⟨Z1924,(R (R Z6890 u30 30) u94 94),Z1924,Z1924⟩,Z3006,Z4032⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4426 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,(R (R Z5267 u84 84) u96 96),Z1075,Z1075⟩,⟨Z2276,Z7179,Z2276,Z2276⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z296 u86 86),Z4610,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1344,(R Z5605 u96 96),Z1344,Z1344⟩,⟨(R u113 Z2535 113),(R (R Z7442 u30 30) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3531⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4911 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u34 Z1723 34),Z6729,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u63 Z2815 63),Z7836,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3813⟩,⟨⟨(R u79 Z743 79),(R Z5059 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1975 u98 98),(R (R Z6975 u40 40) u104 104),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u127 Z3051 127),(R Z4098 u76 76)⟩⟩,⟨⟨⟨Z141,Z4478,Z141,Z141⟩,⟨(R u88 Z1161 88),(R Z5290 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2339,Z7236,Z2339,Z2339⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z340 79),(R Z4656 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1392 u95 95),(R Z5722 u96 96),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2633 113),Z7665,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3613⟩,⟨⟨Z587,(R (R Z4936 u76 76) u84 84),Z587,Z587⟩,⟨Z1808,(R (R Z6772 u40 40) u104 104),Z1808,Z1808⟩,(R (R Z2883 u24 24) u40 40),Z3864⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5141 u96 96) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2107 u33 33),(R (R Z7018 u40 40) u104 104),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3110,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4212 u84 84) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R Z5223 u84 84),Z940,Z940⟩,⟨(R u34 Z2156 34),(R (R Z7100 u40 40) u104 104),(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z201 1),(R (R Z4528 u96 96) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,(R Z5533 u96 96),Z1287,Z1287⟩,⟨(R u112 Z2378 112),(R (R Z7296 u30 30) u94 94),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3397⟩,⟨⟨(R u1 Z426 1),(R Z4741 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1413,(R Z5772 u106 106),Z1413,Z1413⟩,⟨(R u113 Z2733 113),(R (R Z7726 u30 30) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3677⟩,⟨⟨Z689,(R (R Z5004 u76 76) u96 96),Z689,Z689⟩,⟨Z1885,Z6850,Z1885,Z1885⟩,Z2966,Z4002⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4328 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 Z985 52),(R (R Z5247 u84 84) u96 96),(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z2244,(R (R Z7157 u40 40) u104 104),Z2244,Z2244⟩,Z3211⟩,⟨⟨(R u22 Z264 22),Z4580,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1324,(R Z5566 u106 106),Z1324,Z1324⟩,⟨(R u49 Z2515 49),(R (R Z7381 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3462⟩,⟨⟨Z478,Z4839,Z478,Z478⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5841 u106 106),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2791,Z7807,Z2791,Z2791⟩,Z3739⟩,⟨⟨(R Z720 u94 94),(R Z5027 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u34 Z1941 34),(R (R Z6906 u30 30) u94 94),(R u34 Z1941 34),(R u34 Z1941 34)⟩,(R Z3014 u106 106),Z4046⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4436,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1095 22),(R Z5271 u84 84),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2313,Z7186,Z2313,Z2313⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z300,Z4618,Z300,Z300⟩,⟨Z1370,(R Z5610 u106 106),Z1370,Z1370⟩,⟨(R u113 Z2539 113),(R (R (R (R Z7581 u30 30) u40 40) u94 94) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3540⟩,⟨⟨(R u15 Z531 15),(R (R Z4923 u76 76) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u50 50),Z6742,(R (R u34 (R Z1736 u33 33) 34) u50 50),(R (R u34 (R Z1736 u33 33) 34) u50 50)⟩,(R u127 Z2834 127),Z3827⟩,⟨⟨(R u79 Z751 79),(R (R Z5066 u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z6986 u30 30) u94 94),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u127 Z3062 127),(R Z4120 u76 76)⟩⟩,⟨⟨⟨Z160,(R Z4486 u106 106),Z160,Z160⟩,⟨(R u88 Z1218 88),(R (R Z5296 u84 84) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2344 u111 111),(R (R (R (R Z7241 u30 30) u40 40) u94 94) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z346 79),Z4676,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1396,(R (R Z5735 u96 96) u106 106),Z1396,Z1396⟩,⟨(R Z2645 u116 116),(R (R Z7672 u40 40) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3617⟩,⟨⟨Z591,(R Z4969 u76 76),Z591,Z591⟩,⟨Z1814,(R (R Z6782 u30 30) u94 94),Z1814,Z1814⟩,Z2912,Z3874⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5154,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2131 u106 106),Z7023,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3119 u116 116),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4220 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z962,(R Z5227 u84 84),Z962,Z962⟩,⟨(R Z2214 u47 47),Z7117,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3175⟩,⟨⟨(R u65 Z226 65),(R Z4542 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1296,Z5542,Z1296,Z1296⟩,⟨(R u112 Z2388 112),(R (R Z7336 u40 40) u104 104),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3432⟩,⟨⟨(R u65 Z441 65),(R Z4751 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5788,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2744 113),(R (R Z7769 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3686⟩,⟨⟨(R Z695 u30 30),(R (R Z5011 u76 76) u96 96),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1906,(R (R Z6864 u40 40) u104 104),Z1906,Z1906⟩,Z2984,Z4012⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4344 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1025 22),(R (R Z5258 u84 84) u96 96),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2251,Z7162,Z2251,Z2251⟩,Z3220⟩,⟨⟨Z277,Z4590,Z277,Z277⟩,⟨Z1334,(R Z5571 u106 106),Z1334,Z1334⟩,⟨(R u113 Z2527 113),(R (R Z7423 u30 30) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3467⟩,⟨⟨Z485,Z4859,Z485,Z485⟩,⟨(R (R (R Z1627 u24 24) u30 30) u31 31),(R Z5851 u106 106),(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R (R Z1627 u24 24) u30 30) u31 31)⟩,⟨(R Z2801 u86 86),Z7814,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3765⟩,⟨⟨(R u15 Z726 15),(R (R Z5039 u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1958,(R (R Z6925 u40 40) u104 104),Z1958,Z1958⟩,Z3018,(R (R Z4056 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4450,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,(R Z5276 u84 84),Z1129,Z1129⟩,⟨(R Z2321 u47 47),(R (R Z7195 u40 40) u104 104),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z309 15),Z4630,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1377,(R Z5635 u106 106),Z1377,Z1377⟩,⟨(R u113 Z2576 113),(R (R Z7617 u40 40) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3575⟩,⟨⟨(R u79 Z556 79),(R (R Z4927 u76 76) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1782,Z6752,Z1782,Z1782⟩,(R u127 Z2846 127),Z3842⟩,⟨⟨(R u15 Z760 15),(R Z5071 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6991 u30 30) u94 94),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u52 Z3085 52),Z4140⟩⟩,⟨⟨⟨Z166,Z4496,Z166,Z166⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5302 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2353,(R (R Z7246 u30 30) u94 94),Z2353,Z2353⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4698,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1401,(R Z5751 u96 96),Z1401,Z1401⟩,⟨(R u52 Z2666 52),(R (R (R (R Z7705 u30 30) u40 40) u94 94) u104 104),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3632⟩,⟨⟨(R u15 Z634 15),(R (R Z4980 u76 76) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u52 (R u34 Z1821 34) 52),(R (R Z6811 u40 40) u104 104),(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,(R u49 Z2932 49),Z3879⟩,⟨⟨Z864,(R Z5158 u106 106),Z864,Z864⟩,⟨(R u34 Z2138 34),Z7030,(R u34 Z2138 34),(R u34 Z2138 34)⟩,Z3124,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4228 u84 84) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R Z5233 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2224,(R (R Z7126 u30 30) u94 94),Z2224,Z2224⟩,Z3198⟩,⟨⟨(R u65 Z237 65),(R Z4552 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1303,Z5548,Z1303,Z1303⟩,⟨(R Z2399 u106 106),(R (R Z7347 u30 30) u94 94),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3439⟩,⟨⟨(R u65 Z450 65),(R Z4770 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5800 u106 106),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u22 Z2768 22),(R (R Z7780 u40 40) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3718⟩,⟨⟨Z704,(R Z5018 u76 76),Z704,Z704⟩,⟨Z1919,Z6869,Z1919,Z1919⟩,Z2995,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4368,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),(R (R Z5262 u84 84) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2258,Z7172,Z2258,Z2258⟩,(R Z3228 u94 94)⟩,⟨⟨Z288,Z4598,Z288,Z288⟩,⟨Z1338,Z5585,Z1338,Z1338⟩,⟨(R u113 Z2531 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3496⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4869 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1631 u24 24) u31 31),Z6716,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R Z2805 u86 86),(R (R Z7828 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3793⟩,⟨⟨(R u15 Z732 15),(R Z5049 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z6960 u30 30) u94 94),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,(R u63 Z3037 63),(R Z4086 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4466,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5282 u84 84),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2329,(R (R Z7220 u40 40) u104 104),Z2329,Z2329⟩,Z3264⟩,⟨⟨(R u79 Z328 79),Z4644,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1387,(R Z5708 u96 96),Z1387,Z1387⟩,⟨(R u52 (R u49 Z2596 49) 52),(R (R Z7641 u30 30) u94 94),(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,Z3593⟩,⟨⟨Z576,(R (R Z4931 u76 76) u84 84),Z576,Z576⟩,⟨Z1797,Z6759,Z1797,Z1797⟩,(R u127 Z2852 127),Z3859⟩,⟨⟨(R u15 Z766 15),Z5113,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2029 u111 111),Z7012,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3100,Z4150⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4510,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1260,(R Z5311 u84 84),Z1260,Z1260⟩,⟨Z2357,(R (R Z7274 u40 40) u104 104),Z2357,Z2357⟩,Z3323⟩,⟨⟨(R u88 Z382 88),Z4708,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1405,Z5756,Z1405,Z1405⟩,⟨(R u52 (R Z2671 u50 50) 52),(R (R (R (R Z7713 u30 30) u40 40) u94 94) u104 104),(R u52 (R Z2671 u50 50) 52),(R u52 (R Z2671 u50 50) 52)⟩,Z3639⟩,⟨⟨(R u79 Z648 79),(R Z4989 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u52 (R u34 Z1834 34) 52),Z6824,(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,(R u113 Z2947 113),Z3885⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z5164,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2146,(R (R Z7046 u40 40) u104 104),Z2146,Z2146⟩,(R u63 Z3136 63),(R Z4194 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4208 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R Z5208 u84 84),Z922,Z922⟩,⟨(R u34 Z2153 34),Z7062,(R u34 Z2153 34),(R u34 Z2153 34)⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4520 u96 96),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1268,(R Z5510 u96 96),Z1268,Z1268⟩,⟨Z2368,Z7285,Z2368,Z2368⟩,Z3359⟩,⟨⟨(R Z401 u104 104),(R Z4733 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1410,(R Z5768 u106 106),Z1410,Z1410⟩,⟨(R u113 Z2727 113),(R (R Z7722 u30 30) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3651⟩,⟨⟨(R u79 Z660 79),(R Z5000 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R Z6837 u30 30) u94 94),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,(R u113 Z2958 113),Z3980⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4244 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z979 52),(R Z5244 u84 84),(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R Z2240 u111 111),(R (R Z7152 u40 40) u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3203 u30 30)⟩,⟨⟨(R u22 Z261 22),Z4568,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1318,Z5558,Z1318,Z1318⟩,⟨(R u112 (R Z2503 u111 111) 112),(R (R Z7363 u40 40) u104 104),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3456⟩,⟨⟨Z471,(R Z4782 u84 84),Z471,Z471⟩,⟨Z1492,Z5816,Z1492,Z1492⟩,⟨Z2782,(R (R Z7802 u40 40) u104 104),Z2782,Z2782⟩,Z3735⟩,⟨⟨Z715,(R Z5023 u76 76),Z715,Z715⟩,⟨(R u34 Z1929 34),Z6895,(R u34 Z1929 34),(R u34 Z1929 34)⟩,Z3009,Z4040⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4428 u96 96),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u22 Z1082 22),(R Z5268 u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u112 Z2285 112),(R (R Z7181 u40 40) u104 104),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z297 u86 86),Z4612,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1364 u31 31),(R Z5606 u96 96),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2536 113),(R (R Z7454 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3536⟩,⟨⟨Z512,(R Z4912 u76 76),Z512,Z512⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z6736,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u63 Z2823 63),Z7838,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3820⟩,⟨⟨(R u79 Z744 79),(R (R Z5062 u84 84) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1976 u98 98) u104 104),Z6980,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,(R u127 Z3056 127),(R Z4100 u76 76)⟩⟩,⟨⟨⟨Z149,Z4480,Z149,Z149⟩,⟨(R u88 Z1162 88),(R (R Z5292 u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2341,Z7237,Z2341,Z2341⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z341 79),(R Z4664 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1393 u95 95),(R Z5723 u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2634 113),(R (R Z7667 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3614⟩,⟨⟨Z588,(R Z4964 u76 76),Z588,Z588⟩,⟨Z1810,Z6774,Z1810,Z1810⟩,(R u88 Z2889 88),Z3866⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5146 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2108 u33 33),(R (R Z7020 u40 40) u104 104),(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z3113,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4214 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R (R Z5224 u84 84) u96 96),Z941,Z941⟩,⟨Z2189,(R (R Z7107 u30 30) u94 94),Z2189,Z2189⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z206 1),(R Z4532 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1288,(R (R Z5535 u96 96) u106 106),Z1288,Z1288⟩,⟨Z2382,(R (R Z7300 u40 40) u104 104),Z2382,Z2382⟩,Z3399⟩,⟨⟨(R u65 Z434 65),(R Z4742 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,(R Z5773 u106 106),Z1414,Z1414⟩,⟨(R u113 Z2738 113),(R (R Z7728 u30 30) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3680⟩,⟨⟨(R Z692 u30 30),(R (R (R Z5005 u76 76) u96 96) u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1896 u33 33),Z6851,(R Z1896 u33 33),(R Z1896 u33 33)⟩,Z2977,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4332,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z986 52),(R Z5248 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2245,Z7158,Z2245,Z2245⟩,Z3214⟩,⟨⟨(R u22 Z266 22),Z4584,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1328,(R Z5567 u106 106),Z1328,Z1328⟩,⟨(R (R u49 (R Z2524 u33 33) 49) u50 50),(R (R Z7382 u40 40) u104 104),(R (R u49 (R Z2524 u33 33) 49) u50 50),(R (R u49 (R Z2524 u33 33) 49) u50 50)⟩,Z3463⟩,⟨⟨Z482,(R Z4849 u96 96),Z482,Z482⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5844 u106 106),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2793,Z7808,Z2793,Z2793⟩,Z3741⟩,⟨⟨(R Z721 u94 94),(R Z5028 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u34 Z1942 34),(R (R Z6910 u40 40) u104 104),(R u34 Z1942 34),(R u34 Z1942 34)⟩,(R Z3015 u106 106),Z4048⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4438,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z5272 u84 84),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R Z2317 u47 47),Z7187,(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z302 15),Z4620,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1371,Z5611,Z1371,Z1371⟩,⟨(R u113 Z2540 113),(R (R Z7584 u30 30) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3553⟩,⟨⟨(R u79 Z550 79),(R (R Z4924 u76 76) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u50 50),Z6744,(R (R u34 (R Z1737 u33 33) 34) u50 50),(R (R u34 (R Z1737 u33 33) 34) u50 50)⟩,(R u127 Z2837 127),Z3829⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5067 u84 84),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z6987 u30 30) u94 94),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u127 Z3063 127),(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4488 u106 106),Z161,Z161⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5297 u84 84) u106 106),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2345 u111 111),(R (R Z7242 u30 30) u94 94),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z353,Z4684,Z353,Z353⟩,⟨Z1397,(R (R Z5736 u96 96) u106 106),Z1397,Z1397⟩,⟨(R u52 Z2652 52),Z7677,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3618⟩,⟨⟨Z618,(R Z4970 u76 76),Z618,Z618⟩,⟨Z1815,(R (R Z6786 u40 40) u104 104),Z1815,Z1815⟩,(R u49 Z2914 49),Z3875⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5155,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2133 u106 106),Z7026,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3121 u116 116),Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4222 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R (R Z5228 u84 84) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2217,(R (R (R (R Z7121 u30 30) u40 40) u94 94) u104 104),Z2217,Z2217⟩,Z3177⟩,⟨⟨(R u65 Z227 65),(R Z4544 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1297,(R Z5544 u106 106),Z1297,Z1297⟩,⟨(R u112 Z2389 112),Z7338,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3434⟩,⟨⟨(R u65 Z446 65),Z4758,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5796 u106 106),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2745 113),(R (R Z7776 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩,⟨⟨(R Z696 u30 30),(R Z5012 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1911,(R (R Z6865 u40 40) u104 104),Z1911,Z1911⟩,(R Z2989 u50 50),Z4014⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4352,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u22 Z1032 22),(R (R Z5259 u84 84) u96 96),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2252,Z7165,Z2252,Z2252⟩,(R Z3225 u94 94)⟩,⟨⟨Z282,Z4592,Z282,Z282⟩,⟨(R Z1335 u94 94),Z5575,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2528 113),Z7425,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3488⟩,⟨⟨Z491,(R Z4861 u106 106),Z491,Z491⟩,⟨(R (R (R Z1628 u24 24) u30 30) u31 31),(R Z5852 u106 106),(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R (R Z1628 u24 24) u30 30) u31 31)⟩,⟨(R Z2802 u86 86),(R (R Z7821 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3767⟩,⟨⟨(R u15 Z727 15),(R (R Z5040 u76 76) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1959,Z6934,Z1959,Z1959⟩,(R u63 Z3024 63),(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4452,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R (R Z5278 u84 84) u106 106),Z1148,Z1148⟩,⟨Z2326,Z7197,Z2326,Z2326⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z315 15),Z4632,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1381,(R Z5661 u96 96),Z1381,Z1381⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R (R (R Z7636 u30 30) u40 40) u94 94) u104 104),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3585⟩,⟨⟨(R u79 Z557 79),(R (R Z4928 u76 76) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1788 u33 33),(R (R Z6753 u30 30) u94 94),(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u127 Z2847 127),Z3847⟩,⟨⟨(R u15 Z761 15),(R Z5072 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7009 u40 40) u104 104),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u52 Z3086 52),Z4142⟩⟩,⟨⟨⟨Z167,Z4502,Z167,Z167⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5304 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2354,(R (R Z7247 u30 30) u94 94),Z2354,Z2354⟩,Z3317⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4700,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1402,(R Z5752 u96 96),Z1402,Z1402⟩,⟨(R u52 Z2667 52),(R (R Z7708 u30 30) u94 94),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3633⟩,⟨⟨(R u79 Z645 79),(R Z4981 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u34 Z1822 34),(R (R Z6818 u30 30) u94 94),(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R u113 Z2940 113),Z3880⟩,⟨⟨(R u22 Z875 22),Z5159,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u34 Z2141 34),Z7032,(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R u63 Z3125 63),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4232 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z972,(R Z5234 u84 84),Z972,Z972⟩,⟨Z2235,(R (R Z7127 u30 30) u94 94),Z2235,Z2235⟩,(R Z3199 u30 30)⟩,⟨⟨(R u65 Z238 65),Z4554,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1304,Z5549,Z1304,Z1304⟩,⟨(R u112 Z2492 112),(R (R Z7348 u30 30) u94 94),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3451⟩,⟨⟨(R u65 Z452 65),(R (R Z4773 u84 84) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5801 u106 106),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u22 Z2769 22),(R (R Z7781 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3719⟩,⟨⟨Z706,(R Z5019 u76 76),Z706,Z706⟩,⟨Z1920,Z6870,Z1920,Z1920⟩,Z2998,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4374,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1071 u86 86),(R (R Z5263 u84 84) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2262,Z7173,Z2262,Z2262⟩,(R Z3229 u94 94)⟩,⟨⟨Z291,Z4600,Z291,Z291⟩,⟨(R Z1339 u94 94),Z5586,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2532 113),(R (R (R (R Z7437 u30 30) u40 40) u94 94) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3498⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4884 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6719,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,(R (R Z7829 u40 40) u104 104),Z2806,Z2806⟩,Z3794⟩,⟨⟨(R u15 Z735 15),(R Z5054 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z6971 u30 30) u94 94),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,(R u127 Z3045 127),(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4468,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1156 88),(R Z5283 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2330,(R (R Z7227 u30 30) u94 94),Z2330,Z2330⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z331 79),Z4646,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1388 u95 95),(R (R Z5710 u96 96) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R (R Z7642 u30 30) u94 94),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,Z3594⟩,⟨⟨Z579,(R (R Z4932 u76 76) u84 84),Z579,Z579⟩,⟨Z1798,Z6760,Z1798,Z1798⟩,Z2855,Z3860⟩,⟨⟨(R u79 Z786 79),Z5118,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,Z7014,Z2083,Z2083⟩,Z3101,Z4152⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4512,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1262,(R Z5312 u84 84),Z1262,Z1262⟩,⟨Z2358,(R (R Z7276 u40 40) u104 104),Z2358,Z2358⟩,Z3324⟩,⟨⟨(R u88 Z385 88),Z4724,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1406,Z5758,Z1406,Z1406⟩,⟨(R u52 (R Z2673 u50 50) 52),(R (R (R (R Z7714 u30 30) u40 40) u94 94) u104 104),(R u52 (R Z2673 u50 50) 52),(R u52 (R Z2673 u50 50) 52)⟩,Z3641⟩,⟨⟨(R u79 Z656 79),(R Z4990 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1853,Z6825,Z1853,Z1853⟩,(R u113 Z2952 113),Z3886⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5172 u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2149,Z7047,Z2149,Z2149⟩,(R u63 Z3138 63),(R Z4196 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4209 u84 84) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z925,(R Z5212 u84 84),Z925,Z925⟩,⟨(R u34 Z2154 34),Z7067,(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R u127 Z3154 127)⟩,⟨⟨Z194,(R Z4522 u96 96),Z194,Z194⟩,⟨Z1285,Z5511,Z1285,Z1285⟩,⟨(R u112 Z2376 112),Z7289,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3392⟩,⟨⟨(R u1 Z414 1),(R (R Z4734 u76 76) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1411,(R Z5769 u106 106),Z1411,Z1411⟩,⟨(R u113 Z2731 113),(R (R Z7723 u30 30) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3665⟩,⟨⟨Z669,(R (R Z5002 u76 76) u96 96),Z669,Z669⟩,⟨Z1871,(R (R Z6838 u30 30) u94 94),Z1871,Z1871⟩,Z2961,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4248 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 Z980 52),(R Z5245 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z2241 u111 111),(R (R Z7154 u40 40) u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3208⟩,⟨⟨Z262,Z4570,Z262,Z262⟩,⟨Z1322,(R Z5559 u106 106),Z1322,Z1322⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z7378 u40 40) u104 104),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3458⟩,⟨⟨Z472,(R Z4819 u106 106),Z472,Z472⟩,⟨Z1493,(R Z5821 u106 106),Z1493,Z1493⟩,⟨Z2787,Z7803,Z2787,Z2787⟩,Z3737⟩,⟨⟨(R Z718 u94 94),(R Z5024 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u34 Z1930 34),Z6900,(R u34 Z1930 34),(R u34 Z1930 34)⟩,(R Z3012 u106 106),Z4042⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4432,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1083 22),(R Z5269 u84 84),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R Z2292 u76 76) u106 106),Z7182,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z298 u86 86),Z4614,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1366 u31 31),(R Z5607 u96 96),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2537 113),Z7481,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3538⟩,⟨⟨(R u15 Z518 15),(R (R Z4914 u76 76) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z6737 u30 30) u94 94),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u63 Z2826 63),Z7839,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩,⟨⟨(R u79 Z747 79),(R Z5063 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,(R (R Z6983 u30 30) u94 94),Z1977,Z1977⟩,(R u127 Z3057 127),(R Z4112 u76 76)⟩⟩,⟨⟨⟨Z158,Z4482,Z158,Z158⟩,⟨(R u88 Z1165 88),(R (R Z5293 u84 84) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2342 u111 111),(R (R Z7239 u30 30) u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z343 79),(R Z4668 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,(R Z5724 u96 96),Z1394,Z1394⟩,⟨(R u113 Z2635 113),(R (R Z7668 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3615⟩,⟨⟨Z589,(R Z4966 u76 76),Z589,Z589⟩,⟨Z1812,Z6777,Z1812,Z1812⟩,(R u88 Z2900 88),Z3868⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5148,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2121,(R (R Z7021 u40 40) u104 104),Z2121,Z2121⟩,Z3116,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4216 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,(R Z5225 u84 84),Z960,Z960⟩,⟨Z2204,(R (R Z7111 u40 40) u104 104),Z2204,Z2204⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z221 65),(R Z4534 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,(R Z5540 u96 96),Z1290,Z1290⟩,⟨Z2383,(R (R Z7321 u30 30) u94 94),Z2383,Z2383⟩,Z3412⟩,⟨⟨(R u65 Z437 65),(R (R Z4744 u76 76) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1418,Z5777,Z1418,Z1418⟩,⟨(R u113 Z2739 113),(R (R Z7729 u30 30) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3682⟩,⟨⟨Z693,(R (R Z5009 u76 76) u96 96),Z693,Z693⟩,⟨Z1899,Z6855,Z1899,Z1899⟩,Z2978,(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4336,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u52 Z990 52),(R Z5255 u84 84),(R u52 Z990 52),(R u52 Z990 52)⟩,⟨Z2246,Z7159,Z2246,Z2246⟩,Z3215⟩,⟨⟨(R u22 Z267 22),Z4586,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1329,(R Z5569 u106 106),Z1329,Z1329⟩,⟨(R u113 Z2525 113),Z7387,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3464⟩,⟨⟨Z483,(R (R Z4852 u96 96) u106 106),Z483,Z483⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5845 u106 106),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2796,Z7811,Z2796,Z2796⟩,Z3756⟩,⟨⟨(R Z722 u94 94),(R Z5034 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u34 Z1943 34),Z6912,(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R Z3016 u106 106),(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4440,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5274 u84 84),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R Z2318 u47 47),Z7190,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z305 15),(R Z4624 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1375,Z5615,Z1375,Z1375⟩,⟨(R u113 Z2572 113),(R (R Z7586 u30 30) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3561⟩,⟨⟨(R u79 Z551 79),(R (R Z4925 u76 76) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1765,Z6747,Z1765,Z1765⟩,(R u127 Z2840 127),Z3830⟩,⟨⟨Z758,(R Z5068 u84 84),Z758,Z758⟩,⟨Z2015,(R (R Z6988 u30 30) u94 94),Z2015,Z2015⟩,Z3068,Z4132⟩⟩,⟨⟨⟨Z164,Z4492,Z164,Z164⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5300 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2347 u111 111),(R (R Z7243 u30 30) u94 94),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z374 u24 24),Z4688,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1399,(R Z5745 u96 96),Z1399,Z1399⟩,⟨(R u52 Z2664 52),Z7680,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3619⟩,⟨⟨(R u15 Z621 15),(R (R Z4972 u76 76) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,Z6791,Z1817,Z1817⟩,(R u49 Z2920 49),Z3876⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5156,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2134 u106 106),Z7027,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R Z3122 u116 116),Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4224 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z965 u84 84),(R Z5229 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2218,(R (R Z7122 u30 30) u94 94),Z2218,Z2218⟩,Z3182⟩,⟨⟨(R u65 Z232 65),(R Z4548 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1298,Z5545,Z1298,Z1298⟩,⟨(R u112 Z2390 112),Z7341,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3436⟩,⟨⟨(R u65 Z447 65),Z4759,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5797 u106 106),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2753,(R (R Z7777 u40 40) u104 104),Z2753,Z2753⟩,Z3703⟩,⟨⟨(R Z697 u30 30),(R (R Z5014 u76 76) u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1912,(R (R Z6867 u40 40) u104 104),Z1912,Z1912⟩,(R Z2990 u50 50),Z4016⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4360,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1063,(R (R Z5260 u84 84) u96 96),Z1063,Z1063⟩,⟨Z2256,Z7166,Z2256,Z2256⟩,(R Z3226 u94 94)⟩,⟨⟨Z284,(R Z4594 u106 106),Z284,Z284⟩,⟨(R Z1336 u94 94),Z5579,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2529 113),(R (R Z7427 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3489⟩,⟨⟨Z502,Z4866,Z502,Z502⟩,⟨(R (R Z1629 u30 30) u31 31),Z5872,(R (R Z1629 u30 30) u31 31),(R (R Z1629 u30 30) u31 31)⟩,⟨(R Z2803 u86 86),(R (R Z7822 u40 40) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3773⟩,⟨⟨(R u15 Z728 15),(R Z5045 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1960,(R (R Z6939 u40 40) u104 104),Z1960,Z1960⟩,(R u63 Z3025 63),(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4460,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5279 u84 84),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2327,Z7215,Z2327,Z2327⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z318 15),Z4640,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1382,(R Z5690 u106 106),Z1382,Z1382⟩,⟨Z2594,(R (R Z7638 u30 30) u94 94),Z2594,Z2594⟩,Z3589⟩,⟨⟨(R Z562 u76 76),(R (R Z4929 u76 76) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1789 u33 33),Z6755,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u127 Z2849 127),Z3848⟩,⟨⟨(R u15 Z763 15),Z5105,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7010,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u52 Z3091 52),(R Z4146 u96 96)⟩⟩,⟨⟨⟨Z174,Z4504,Z174,Z174⟩,⟨Z1235,(R Z5305 u84 84),Z1235,Z1235⟩,⟨Z2355,(R (R Z7258 u40 40) u104 104),Z2355,Z2355⟩,Z3318⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4704,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1403,(R Z5754 u106 106),Z1403,Z1403⟩,⟨(R u52 (R Z2668 u50 50) 52),(R (R Z7711 u30 30) u94 94),(R u52 (R Z2668 u50 50) 52),(R u52 (R Z2668 u50 50) 52)⟩,Z3635⟩,⟨⟨(R u79 Z646 79),(R Z4982 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u52 Z1828 52),Z6820,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u113 Z2943 113),Z3881⟩,⟨⟨(R Z888 u50 50),Z5162,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u34 Z2144 34),Z7041,(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R u63 Z3127 63),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4234 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,(R (R Z5236 u84 84) u96 96),Z973,Z973⟩,⟨(R Z2236 u111 111),Z7139,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3200 u30 30)⟩,⟨⟨(R u65 Z239 65),Z4556,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1308,Z5550,Z1308,Z1308⟩,⟨(R u112 Z2493 112),(R (R Z7349 u30 30) u94 94),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3452⟩,⟨⟨Z455,(R Z4774 u84 84),Z455,Z455⟩,⟨(R (R Z1471 u30 30) u31 31),Z5805,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u22 Z2773 22),(R (R Z7797 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3722⟩,⟨⟨Z708,(R Z5020 u76 76),Z708,Z708⟩,⟨Z1922,Z6873,Z1922,Z1922⟩,Z3002,Z4026⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4384,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R (R Z5265 u84 84) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u112 Z2273 112),Z7176,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z294 u86 86),Z4602,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1340 u94 94),(R Z5598 u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2533 113),(R (R Z7439 u30 30) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3505⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4888 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6720 u30 30) u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2811 63),(R (R Z7832 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3797⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5055 u76 76),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R (R Z1973 u98 98) u104 104),Z6973,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,(R u127 Z3049 127),(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4470 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1158 88),(R Z5284 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2331,(R (R Z7231 u40 40) u104 104),Z2331,Z2331⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z334 79),Z4648,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1389 u95 95),(R Z5715 u96 96),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u52 (R u49 Z2598 49) 52),(R (R Z7653 u40 40) u104 104),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,Z3595⟩,⟨⟨Z580,(R (R Z4934 u76 76) u84 84),Z580,Z580⟩,⟨Z1799,Z6762,Z1799,Z1799⟩,Z2859,Z3861⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5138 u96 96),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2084,(R (R Z7016 u40 40) u104 104),Z2084,Z2084⟩,Z3107,Z4153⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4514 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1264,Z5429,Z1264,Z1264⟩,⟨Z2365,(R (R Z7277 u40 40) u104 104),Z2365,Z2365⟩,Z3351⟩,⟨⟨(R u88 Z391 88),Z4726,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1407,Z5759,Z1407,Z1407⟩,⟨(R u49 Z2701 49),(R (R (R (R Z7716 u30 30) u40 40) u94 94) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3642⟩,⟨⟨(R u79 Z657 79),(R (R Z4991 u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z6827,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,(R u113 Z2953 113),(R Z3946 u106 106)⟩,⟨⟨(R Z914 u84 84),(R Z5175 u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u34 Z2150 34),Z7052,(R u34 Z2150 34),(R u34 Z2150 34)⟩,(R u63 Z3140 63),(R Z4200 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z4210 u84 84) u96 96),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z939,(R Z5222 u84 84),Z939,Z939⟩,⟨Z2155,Z7095,Z2155,Z2155⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z199 1),(R Z4524 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1286,(R Z5532 u96 96),Z1286,Z1286⟩,⟨(R u112 Z2377 112),Z7295,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3395⟩,⟨⟨(R u1 Z415 1),(R (R Z4740 u76 76) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1412,(R Z5771 u106 106),Z1412,Z1412⟩,⟨(R u113 Z2732 113),(R (R Z7725 u30 30) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3675⟩,⟨⟨Z671,(R (R Z5003 u76 76) u96 96),Z671,Z671⟩,⟨Z1873,(R (R Z6849 u40 40) u104 104),Z1873,Z1873⟩,Z2965,(R Z3984 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4250 u84 84),Z35,Z35⟩,⟨Z984,(R Z5246 u84 84),Z984,Z984⟩,⟨Z2242,(R (R Z7156 u40 40) u104 104),Z2242,Z2242⟩,Z3209⟩,⟨⟨(R u22 Z263 22),Z4572,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1323,Z5564,Z1323,Z1323⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R (R Z7379 u40 40) u104 104),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,Z3460⟩,⟨⟨Z475,Z4824,Z475,Z475⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5840 u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2790,Z7804,Z2790,Z2790⟩,Z3738⟩,⟨⟨Z719,(R Z5026 u76 76),Z719,Z719⟩,⟨(R u34 Z1931 34),Z6905,(R u34 Z1931 34),(R u34 Z1931 34)⟩,Z3013,Z4044⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4434,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1086 22),(R (R Z5270 u84 84) u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2300,Z7183,Z2300,Z2300⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z299 u86 86),Z4616,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1369,Z5608,Z1369,Z1369⟩,⟨(R u113 Z2538 113),(R (R Z7567 u30 30) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3539⟩,⟨⟨(R u15 Z519 15),(R Z4919 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u50 50),(R (R Z6741 u40 40) u104 104),(R (R u34 (R Z1735 u33 33) 34) u50 50),(R (R u34 (R Z1735 u33 33) 34) u50 50)⟩,⟨Z2829,Z7851,Z2829,Z2829⟩,Z3826⟩,⟨⟨(R u79 Z748 79),(R Z5064 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1993,(R (R (R (R Z6985 u30 30) u40 40) u94 94) u104 104),Z1993,Z1993⟩,(R u127 Z3061 127),(R Z4116 u76 76)⟩⟩,⟨⟨⟨Z159,Z4484,Z159,Z159⟩,⟨(R Z1181 u95 95),(R (R Z5295 u84 84) u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2343 u111 111),(R (R Z7240 u30 30) u94 94),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z344 79),(R Z4672 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1395,(R Z5730 u96 96),Z1395,Z1395⟩,⟨(R u113 Z2636 113),(R (R Z7671 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3616⟩,⟨⟨Z590,(R (R Z4968 u76 76) u96 96),Z590,Z590⟩,⟨Z1813,Z6781,Z1813,Z1813⟩,(R (R Z2906 u104 104) u116 116),Z3873⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5150 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2130 u106 106),Z7022,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R Z3118 u116 116),(R Z4164 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4218 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R Z5226 u84 84),Z961,Z961⟩,⟨(R Z2212 u47 47),Z7112,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z225 65),(R Z4536 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1292,(R Z5541 u96 96),Z1292,Z1292⟩,⟨Z2384,(R (R Z7332 u30 30) u94 94),Z2384,Z2384⟩,Z3420⟩,⟨⟨(R u65 Z440 65),(R Z4749 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,Z5787,Z1424,Z1424⟩,⟨(R u113 Z2743 113),(R (R Z7732 u30 30) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3684⟩,⟨⟨(R Z694 u30 30),(R (R Z5010 u76 76) u96 96),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1901,(R (R Z6863 u40 40) u104 104),Z1901,Z1901⟩,Z2981,Z4010⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4340,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1023,(R Z5256 u84 84),Z1023,Z1023⟩,⟨Z2250,Z7161,Z2250,Z2250⟩,Z3217⟩,⟨⟨Z275,Z4588,Z275,Z275⟩,⟨Z1330,(R Z5570 u106 106),Z1330,Z1330⟩,⟨(R u113 Z2526 113),(R (R Z7416 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3465⟩,⟨⟨Z484,(R Z4857 u96 96),Z484,Z484⟩,⟨(R Z1499 u95 95),(R Z5850 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2800,Z7813,Z2800,Z2800⟩,Z3763⟩,⟨⟨(R Z723 u94 94),(R (R Z5036 u76 76) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1948 u40 40),(R (R Z6921 u30 30) u94 94),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R Z3017 u106 106),(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4444 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z5275 u84 84),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R Z2319 u47 47),(R (R Z7191 u30 30) u94 94),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z308 15),Z4628,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,(R Z5632 u106 106),Z1376,Z1376⟩,⟨(R u113 Z2574 113),(R (R Z7587 u30 30) u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3572⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4926 u76 76) u84 84) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1770,Z6749,Z1770,Z1770⟩,(R u127 Z2841 127),Z3832⟩,⟨⟨(R u15 Z759 15),(R Z5070 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2016,(R (R Z6990 u30 30) u94 94),Z2016,Z2016⟩,Z3071,Z4138⟩⟩,⟨⟨⟨Z165,Z4494,Z165,Z165⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5301 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2348,(R (R Z7244 u30 30) u94 94),Z2348,Z2348⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R Z375 u40 40),Z4692,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1400,(R Z5750 u96 96),Z1400,Z1400⟩,⟨(R u52 Z2665 52),(R (R (R (R Z7698 u30 30) u40 40) u94 94) u104 104),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3620⟩,⟨⟨(R u15 Z622 15),(R Z4977 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1818,(R (R Z6807 u30 30) u94 94),Z1818,Z1818⟩,(R u49 Z2921 49),Z3878⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5157,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2135,Z7029,Z2135,Z2135⟩,(R Z3123 u116 116),Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4225 u84 84) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z5232 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2223,(R (R Z7123 u30 30) u94 94),Z2223,Z2223⟩,Z3188⟩,⟨⟨(R u65 Z233 65),(R Z4550 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1302,Z5546,Z1302,Z1302⟩,⟨Z2394,(R (R (R (R Z7346 u30 30) u40 40) u94 94) u104 104),Z2394,Z2394⟩,Z3437⟩,⟨⟨(R u65 Z449 65),(R Z4761 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R Z5799 u106 106),Z1447,Z1447⟩,⟨Z2767,(R (R Z7778 u40 40) u104 104),Z2767,Z2767⟩,Z3716⟩,⟨⟨Z702,(R Z5015 u76 76),Z702,Z702⟩,⟨Z1918,(R (R Z6868 u40 40) u104 104),Z1918,Z1918⟩,Z2992,Z4018⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4364,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1065,(R (R (R Z5261 u84 84) u96 96) u106 106),Z1065,Z1065⟩,⟨Z2257,Z7169,Z2257,Z2257⟩,(R Z3227 u94 94)⟩,⟨⟨Z286,(R Z4596 u106 106),Z286,Z286⟩,⟨(R Z1337 u94 94),Z5584,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2530 113),Z7432,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3493⟩,⟨⟨(R Z506 u76 76),Z4867,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),Z6714,(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,⟨(R Z2804 u86 86),(R (R Z7825 u40 40) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3774⟩,⟨⟨(R u15 Z731 15),(R Z5046 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1970,Z6941,Z1970,Z1970⟩,(R u63 Z3030 63),(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4464,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5280 u84 84),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2328,(R (R Z7216 u30 30) u94 94),Z2328,Z2328⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u15 Z320 15),Z4642,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1383,(R Z5691 u106 106),Z1383,Z1383⟩,⟨(R u52 (R u49 Z2595 49) 52),(R (R Z7639 u30 30) u94 94),(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,Z3591⟩,⟨⟨Z568,(R (R (R Z4930 u76 76) u84 84) u106 106),Z568,Z568⟩,⟨Z1796,(R (R Z6757 u40 40) u104 104),Z1796,Z1796⟩,(R u127 Z2850 127),Z3854⟩,⟨⟨(R u15 Z764 15),(R Z5108 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2028 u104 104) u111 111),Z7011,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3094,(R Z4148 u96 96)⟩⟩,⟨⟨⟨Z180,Z4508,Z180,Z180⟩,⟨Z1259,(R Z5310 u84 84),Z1259,Z1259⟩,⟨Z2356,(R (R Z7273 u40 40) u104 104),Z2356,Z2356⟩,Z3320⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4706,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1404,Z5755,Z1404,Z1404⟩,⟨(R u52 (R Z2670 u50 50) 52),(R (R (R (R Z7712 u30 30) u40 40) u94 94) u104 104),(R u52 (R Z2670 u50 50) 52),(R u52 (R Z2670 u50 50) 52)⟩,Z3637⟩,⟨⟨(R u79 Z647 79),(R Z4988 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u52 (R u34 Z1832 34) 52),(R (R Z6822 u40 40) u104 104),(R u52 (R u34 Z1832 34) 52),(R u52 (R u34 Z1832 34) 52)⟩,(R u113 Z2946 113),Z3882⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5163,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u34 Z2145 34),(R (R Z7042 u30 30) u94 94),(R u34 Z2145 34),(R u34 Z2145 34)⟩,(R u63 Z3128 63),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4236 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 Z974 52),(R Z5237 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z2237 u111 111),(R (R Z7145 u40 40) u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3201 u30 30)⟩,⟨⟨Z244,Z4560,Z244,Z244⟩,⟨Z1316,Z5556,Z1316,Z1316⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R (R Z7351 u30 30) u94 94),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,Z3454⟩,⟨⟨Z459,(R Z4775 u84 84),Z459,Z459⟩,⟨Z1490,Z5809,Z1490,Z1490⟩,⟨(R Z2774 u50 50),(R (R Z7799 u40 40) u104 104),(R Z2774 u50 50),(R Z2774 u50 50)⟩,Z3724⟩,⟨⟨Z710,(R Z5021 u76 76),Z710,Z710⟩,⟨Z1923,Z6880,Z1923,Z1923⟩,Z3004,Z4030⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4413,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u86 86),(R (R Z5266 u84 84) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u112 Z2274 112),(R (R Z7177 u30 30) u94 94),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u63 Z3233 63)⟩,⟨⟨Z295,Z4604,Z295,Z295⟩,⟨Z1341,(R Z5599 u96 96),Z1341,Z1341⟩,⟨(R u113 Z2534 113),(R (R Z7440 u30 30) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3528⟩,⟨⟨(R Z510 u106 106),(R (R Z4904 u76 76) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6724 u40 40) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),Z7835,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3799⟩,⟨⟨(R u79 Z742 79),(R Z5056 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1974 u104 104),Z6974,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u127 Z3050 127),(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨Z139,(R Z4472 u96 96),Z139,Z139⟩,⟨(R u88 Z1159 88),(R (R Z5285 u84 84) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2338,Z7234,Z2338,Z2338⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z335 79),(R Z4652 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1390 u95 95),(R (R Z5718 u96 96) u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2632 113),(R (R Z7660 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3596⟩,⟨⟨Z585,(R (R Z4935 u76 76) u84 84),Z585,Z585⟩,⟨Z1800,(R (R Z6768 u30 30) u94 94),Z1800,Z1800⟩,(R u52 Z2860 52),Z3863⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5139 u96 96),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2095,(R (R Z7017 u40 40) u104 104),Z2095,Z2095⟩,Z3109,Z4154⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4516 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1265,Z5464,Z1265,Z1265⟩,⟨Z2366,Z7279,Z2366,Z2366⟩,Z3352⟩,⟨⟨(R u88 Z393 88),Z4728,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1408,Z5760,Z1408,Z1408⟩,⟨(R u49 Z2706 49),(R (R (R (R Z7717 u30 30) u40 40) u94 94) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3644⟩,⟨⟨(R u79 Z658 79),(R Z4992 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R (R (R Z6832 u30 30) u40 40) u94 94) u104 104),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,(R u113 Z2955 113),(R Z3976 u76 76)⟩,⟨⟨(R Z915 u86 86),(R Z5176 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u34 Z2151 34),Z7056,(R u34 Z2151 34),(R u34 Z2151 34)⟩,(R u127 Z3151 127),(R Z4204 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27782 ok27782)
