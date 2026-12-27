import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s18233 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963880277192015896) (lf 155653) (lf 155653)) (node (lf 837765199679471754) (lf 6051162634893771505672) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135158341) (lf 972878681830260792) (lf 64327135158341) (lf 64327135158341)) (lf 3359031)) (node (node (lf 109960827576454) (lf 981897974504865832) (lf 109960827576454) (lf 109960827576454)) (node (lf 64325255864341) (lf 8117513223126915891208) (lf 64325255864341) (lf 64325255864341)) (lf 1827031) (lf 927831143100301328)) (node (node (lf 46732801187861) (lf 9298239990318203011150) (lf 46732801187861) (lf 46732801187861)) (node (lf 516143) (lf 828743699323617300) (lf 516143) (lf 516143)) (lf 7584210991) (lf 900827139535339566)) (node (node (lf 221199) (lf 1004410480183771174) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 9002893903664964468772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980598971) (lf 900799095143464976))) (node (node (node (lf 1597579) (lf 918820090991149084) (lf 1597579) (lf 1597579)) (node (lf 1351139265865924620) (lf 9002677715489687502856) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 9076798002144061571270) (lf 8117540277710028996676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162443)) (node (node (lf 1946296333) (lf 7379517383576880857140) (lf 1946296333) (lf 1946296333)) (node (lf 9002839869819446395028) (lf 747674507984289804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1892547) (lf 109964249595928)) (node (node (lf 5838921751) (lf 1004413776705437704) (lf 5838921751) (lf 5838921751)) (node (lf 97926681115943859833552900) (lf 7969876226739257507860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852679251) (lf 837769597188259894)) (node (node (lf 270365) (lf 1004411580500721714) (lf 270365) (lf 270365)) (node (lf 59928551661581) (lf 828753598149492774) (lf 59928551661581) (lf 59928551661581)) (lf 16980590812) (lf 7896107262643771342864))) (node (node (node (lf 10000375941) (lf 8855355975473992138780) (lf 10000375941) (lf 10000375941)) (node (lf 1974417) (lf 7969741112153366380552) (lf 1974417) (lf 1974417)) (lf 12765696388745191309338) (lf 3285391)) (node (node (lf 5301985295) (lf 963869282075836468) (lf 5301985295) (lf 5301985295)) (node (lf 1107986675685179542) (lf 7969876222341210996748) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16443547845) (lf 918823944650850332)) (node (node (lf 6107144219) (lf 1004421473555382284) (lf 6107144219) (lf 6107144219)) (node (lf 8486466154191170060422) (lf 6789149506826970382372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 112434676543674628493180980) (lf 1135017068199903304)) (node (node (lf 2751766533) (lf 122610042732604) (lf 2751766533) (lf 2751766533)) (node (lf 1071978770998050958) (lf 828755797172748330) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3187075) (lf 918820090991050776))) (node (node (node (lf 11208417415) (lf 100061195714600) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 8117396129536604045320) (lf 1482805) (lf 1482805)) (lf 8389369941) (lf 3473789)) (node (node (lf 3422724115) (lf 8855365006862502707272) (lf 3422724115) (lf 3422724115)) (node (lf 102816283967642) (lf 6789149498030877360148) (lf 102816283967642) (lf 102816283967642)) (lf 1876169) (lf 109964249595944)) (node (node (lf 85837127663781805736280076) (lf 1099000914557960212) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490512009) (lf 9002812838871671652388) (lf 13490512009) (lf 13490512009)) (lf 2023669) (lf 1135039060579942512)) (node (node (lf 1035927981531652258) (lf 1099000917913403462) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033618231379) (lf 972875383295377458) (lf 50033618231379) (lf 50033618231379)) (lf 3490079) (lf 927840484519739416)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927853678659469336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695749628042) (lf 630578718649188360) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672078421) (lf 107759387836476) (lf 64327672078421) (lf 64327672078421)) (lf 3473723)) (node (node (lf 5033517067) (lf 131948912214056) (lf 5033517067) (lf 5033517067)) (node (lf 64324987297813) (lf 6789068428839538032652) (lf 64324987297813) (lf 64324987297813)) (lf 843877) (lf 981891930814890000)) (node (node (lf 83418980840616371454885892) (lf 1080983764853276756) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 581699) (lf 7748461254658811691028) (lf 581699) (lf 581699)) (lf 16175194319) (lf 878301994975412276)) (node (node (lf 1319063) (lf 1004423674323501094) (lf 1319063) (lf 1319063)) (node (lf 7315497035) (lf 972867686713983012) (lf 7315497035) (lf 7315497035)) (lf 16846250171) (lf 1080943082922639376))) (node (node (node (lf 1409359877) (lf 1134992876326158364) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 6789140484234552836104) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 9003002007648207601732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162451)) (node (node (lf 112709673787531) (lf 7379535397975390371892) (lf 112709673787531) (lf 112709673787531)) (node (lf 30239992635415) (lf 7231889365801174908940) (lf 30239992635415) (lf 30239992635415)) (lf 1990819) (lf 117660831105048)) (node (node (lf 14429642887) (lf 122604674187272) (lf 14429642887) (lf 14429642887)) (node (lf 1026930679425286276) (lf 9002902902068126203924) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16846332147) (lf 1080963977066709046)) (node (node (lf 1319069) (lf 122607492759602) (lf 1319069) (lf 1319069)) (node (lf 121509793849485) (lf 1098969576328626214) (lf 121509793849485) (lf 121509793849485)) (lf 14093889000144529899582) (lf 918813494458548240))) (node (node (node (lf 13221666949) (lf 1080949679992766492) (lf 13221666949) (lf 13221666949)) (node (lf 32439284424723) (lf 6789167505832317108232) (lf 32439284424723) (lf 32439284424723)) (lf 9224371956933029675210) (lf 3482023)) (node (node (lf 13892706443) (lf 9298239976024551850036) (lf 13892706443) (lf 13892706443)) (node (lf 31339772813337) (lf 7969903243938975268876) (lf 31339772813337) (lf 31339772813337)) (lf 1958119) (lf 981891931620196380)) (node (node (lf 12550643867) (lf 1004392886789505044) (lf 12550643867) (lf 12550643867)) (node (lf 48933166964805) (lf 747687705345048612) (lf 48933166964805) (lf 48933166964805)) (lf 16980549861) (lf 113262784577614)) (node (node (lf 125356406513826) (lf 1004411581708681284) (lf 125356406513826) (lf 125356406513826)) (node (lf 647241) (lf 882798992701292586) (lf 647241) (lf 647241)) (lf 3211529) (lf 1134992876326060056))) (node (node (node (lf 1122313) (lf 927843783054671912) (lf 1122313) (lf 1122313)) (node (lf 64325255864371) (lf 891787497708158984) (lf 64325255864371) (lf 64325255864371)) (lf 8389369885) (lf 95668450910254)) (node (node (lf 10403094675) (lf 927853679062138956) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 9002758786880050085908) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7315742763) (lf 117658683621416)) (node (node (lf 121506572230805) (lf 1004403882979688484) (lf 121506572230805) (lf 121506572230805)) (node (lf 972888033719779464) (lf 7969822192339821985828) (lf 972888033719779464) (lf 972888033719779464)) (lf 2007257) (lf 900799095143333904)) (node (node (lf 31338833174565) (lf 122609103372362) (lf 31338833174565) (lf 31338833174565)) (node (lf 1089990970954113218) (lf 972878680487854136) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3326245) (lf 1135006070465789976)))) (node (node (node (node (lf 1335429) (lf 963883575726948376) (lf 1335429) (lf 1335429)) (node (lf 4093992973) (lf 6567707497755597504520) (lf 4093992973) (lf 4093992973)) (node (lf 64327403610133) (lf 1098997064119550012) (lf 64327403610133) (lf 64327403610133)) (lf 3178821)) (node (node (lf 13624254603) (lf 1135039055815114792) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573477) (lf 6125057699778824273932) (lf 134702322573477) (lf 134702322573477)) (lf 106994141370981130044981282) (lf 107212852920344)) (node (node (lf 85771907383428) (lf 1004384089891045384) (lf 85771907383428) (lf 85771907383428)) (node (lf 1630403) (lf 891794094777925652) (lf 1630403) (lf 1630403)) (lf 16040911055) (lf 927848737702264884)) (node (node (lf 1269903) (lf 1004410480452206634) (lf 1269903) (lf 1269903)) (node (lf 6241755205) (lf 1098968476817391652) (lf 6241755205) (lf 6241755205)) (lf 68727329366077) (lf 810727103401459728))) (node (node (node (lf 4630618117) (lf 810733700471226396) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 7969732104954111623176) (lf 16040452267) (lf 16040452267)) (node (lf 5973401625) (lf 9003002015344788996178) (lf 5973401625) (lf 5973401625)) (lf 3391835)) (node (node (lf 112710479093893) (lf 8855337974269622157364) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407757334) (lf 7231952416195958210572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315693637) (lf 783715955829489692)) (node (node (lf 48929945329673) (lf 1004393985764278284) (lf 48929945329673) (lf 48929945329673)) (node (lf 118211393167559) (lf 8117513229723985657876) (lf 118211393167559) (lf 118211393167559)) (lf 16577880243) (lf 900822190994817082)) (node (node (lf 352291) (lf 1004413779926663224) (lf 352291) (lf 352291)) (node (lf 990904631520952460) (lf 9002956955159259398182) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023663) (lf 9298086833846011674640))) (node (node (node (lf 4764803079) (lf 819754091852234792) (lf 4764803079) (lf 4764803079)) (node (lf 102816619602099) (lf 7969795155348894924808) (lf 102816619602099) (lf 102816619602099)) (lf 9224371956382669815962) (lf 3252619)) (node (node (lf 1187857) (lf 1080963973643927606) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 1098955282677858316) (lf 12416639157) (lf 12416639157)) (lf 16040911047) (lf 95668450738216)) (node (node (lf 14698111115) (lf 1004403881905946644) (lf 14698111115) (lf 14698111115)) (node (lf 48933166964745) (lf 7969759141945038684196) (lf 48933166964745) (lf 48933166964745)) (lf 7986667575) (lf 1080977173353726030)) (node (node (lf 1368103) (lf 1004423676336767044) (lf 1368103) (lf 1368103)) (node (lf 630857) (lf 9002839868166017318962) (lf 630857) (lf 630857)) (lf 3195157) (lf 113254932480024))) (node (node (node (lf 40134926082057) (lf 963880277192015912) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 7305793433487435923464) (lf 29140480991253) (lf 29140480991253)) (lf 139103053766813) (lf 89619861667856)) (node (node (lf 14161207443) (lf 1080976068271833164) (lf 14161207443) (lf 14161207443)) (node (lf 8389107771) (lf 765693307761541140) (lf 8389107771) (lf 8389107771)) (lf 16846250187) (lf 131952334995496)) (node (node (lf 720662262378037388) (lf 1004413778584485924) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129206509478091) (lf 882795691481989156) (lf 129206509478091) (lf 129206509478091)) (lf 135256306548920) (lf 1134986279256260624)) (node (node (lf 10920724715757726105608) (lf 122609640243282) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8929206034056095482002) (lf 7305793459875714990136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3375405) (lf 963870381587218456)))) (node (node (node (node (lf 1335431) (lf 131948912214040) (lf 1335431) (lf 1335431)) (node (lf 7315365925) (lf 7748299118475156291592) (lf 7315365925) (lf 7315365925)) (node (lf 64327135043605) (lf 909834884116725828) (lf 64327135043605) (lf 64327135043605)) (lf 3342661)) (node (node (lf 13624500363) (lf 7896107279136445759534) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 7231862344203410636812) (lf 134702322458773) (lf 134702322458773)) (lf 1876163) (lf 98966985670680)) (node (node (lf 98966516703364) (lf 1004403881100640264) (lf 98966516703364) (lf 98966516703364)) (node (lf 97926681115943860034904130) (lf 990873288056471572) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1974385) (lf 981891933230809140)) (node (node (lf 1826959) (lf 1099000916034355242) (lf 1826959) (lf 1826959)) (node (lf 6241755149) (lf 765703203366191142) (lf 6241755149) (lf 6241755149)) (lf 114852675792886373586534460) (lf 837748701165731856))) (node (node (node (lf 9463472261) (lf 7527172387765978988572) (lf 9463472261) (lf 9463472261)) (node (lf 1071952929991475342) (lf 6272640657369000624136) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 14564384969) (lf 3440993)) (node (node (lf 918820095354028164) (lf 8855355988668131672116) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669479) (lf 882782497342455820) (lf 135802102669479) (lf 135802102669479)) (lf 6778560549) (lf 819744752848519196)) (node (node (lf 84628054252200188107210772) (lf 122604942229516) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 118211393151111) (lf 9002983966861419020308) (lf 118211393151111) (lf 118211393151111)) (lf 9224480056519836713138) (lf 1135009371618508858)) (node (node (lf 1400995) (lf 1099000916973879352) (lf 1400995) (lf 1400995)) (node (lf 131405532717255) (lf 828755793951522858) (lf 131405532717255) (lf 131405532717255)) (lf 8658067569) (lf 1134986279256752144))) (node (node (node (lf 11208302727) (lf 98961684070440) (lf 11208302727) (lf 11208302727)) (node (lf 8929061901273753084066) (lf 7231952413996934955016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 8389369947) (lf 3375485)) (node (node (lf 9731940489) (lf 7600977402648716738632) (lf 9731940489) (lf 9731940489)) (node (lf 94905178124558541550600218) (lf 738671706776043540) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15503777959) (lf 100066497314856)) (node (node (lf 15944730714125) (lf 1004413777510744084) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286921) (lf 801730897652367396) (lf 5973286921) (lf 5973286921)) (lf 2023607) (lf 131954482479188)) (node (node (lf 88858040197222780681601030) (lf 1004418178912763974) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 598033) (lf 97863783120946) (lf 598033) (lf 598033)) (lf 3424537) (lf 138546786926616))) (node (node (node (lf 79174032212100) (lf 927853678659469352) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538930286613) (lf 882780301003620360) (lf 33538930286613) (lf 33538930286613)) (lf 138553297944732) (lf 819744752043212816)) (node (node (lf 1220629) (lf 981897974504915022) (lf 1220629) (lf 1220629)) (node (lf 68723570810909) (lf 7231925398996240449556) (lf 68723570810909) (lf 68723570810909)) (lf 8389533805) (lf 810743601377476654)) (node (node (lf 990878240020267148) (lf 122606553235492) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8634058124478226456770) (lf 1098968476816998436) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 8255135803) (lf 702640712344371216)) (node (node (lf 3959775243) (lf 122610311331932) (lf 3959775243) (lf 3959775243)) (node (lf 48933972369429) (lf 9002893914660080746552) (lf 48933972369429) (lf 48933972369429)) (lf 3440943) (lf 102260219002904))))) (node (node (node (node (node (lf 286725) (lf 981894675969933336) (lf 286725) (lf 286725)) (node (lf 1053944579064422562) (lf 6124949611188743929864) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 46734814781461) (lf 9002983986652628320312) (lf 46734814781461) (lf 46734814781461)) (lf 3473719)) (node (node (lf 109960827576452) (lf 1080977167783411752) (lf 109960827576452) (lf 109960827576452)) (node (lf 33538661720085) (lf 9002956938666584981512) (lf 33538661720085) (lf 33538661720085)) (lf 1827023) (lf 927848735286345744)) (node (node (lf 83417800140907063963435012) (lf 981902372551442516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515681) (lf 7231952420594004721684) (lf 1515681) (lf 1515681)) (lf 7449731119) (lf 1080971124630487086)) (node (node (lf 516111) (lf 1004413778718703654) (lf 516111) (lf 516111)) (node (lf 1679437) (lf 7969885242734605287460) (lf 1679437) (lf 1679437)) (lf 16846315739) (lf 918813493921382416))) (node (node (node (lf 1335443) (lf 927827290380107804) (lf 1335443) (lf 1335443)) (node (lf 1351139265865875468) (lf 6125057697579801018376) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 8191327264458147414166) (lf 972885278900027460) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195211)) (node (node (lf 5167521805) (lf 7527091336166825705524) (lf 5167521805) (lf 5167521805)) (node (lf 1098979476296204436) (lf 7969741114352389636108) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1990891) (lf 113262784528408)) (node (node (lf 12282159251) (lf 1004418174752014344) (lf 12282159251) (lf 12282159251)) (node (lf 125907840344261) (lf 8117450179329202356244) (lf 125907840344261) (lf 125907840344261)) (lf 7852679219) (lf 900827140072210486)) (node (node (lf 270361) (lf 1004413779524010034) (lf 270361) (lf 270361)) (node (lf 59929625468941) (lf 882796790993616934) (lf 59929625468941) (lf 59929625468941)) (lf 16980541660) (lf 8855337954478412857360))) (node (node (node (lf 11074117765) (lf 9298077833243826683932) (lf 11074117765) (lf 11074117765)) (node (lf 16107552912) (lf 8117315064743311228936) (lf 16107552912) (lf 16107552912)) (lf 121510733439131) (lf 3375473)) (node (node (lf 9731956875) (lf 1080962874132299828) (lf 9731956875) (lf 9731956875)) (node (lf 1107986125593821334) (lf 8117450174931155845132) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16443547813) (lf 927848736091652124)) (node (node (lf 6107389979) (lf 1004423672578670604) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 747687702123823140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13724936101521842143284) (lf 927853686511222860)) (node (node (lf 6778331173) (lf 122610311200828) (lf 6778331173) (lf 6778331173)) (node (lf 1071978770998018190) (lf 972870983906459690) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3219847) (lf 85767544340504))) (node (node (node (lf 13355901063) (lf 963870381587218472) (lf 13355901063) (lf 13355901063)) (node (lf 33538930286643) (lf 828737105475076104) (lf 33538930286643) (lf 33538930286643)) (lf 6241820701) (lf 3359103)) (node (node (lf 5570207763) (lf 963880277192114248) (lf 5570207763) (lf 5570207763)) (node (lf 137451504287914) (lf 747678906030800916) (lf 137451504287914) (lf 137451504287914)) (lf 1974473) (lf 113262784528424)) (node (node (lf 85837127663780156267462668) (lf 1004393987374891044) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14564270277) (lf 828752495416639524) (lf 14564270277) (lf 14564270277)) (lf 16577896633) (lf 702640708586242064)) (node (node (lf 1035923583015338118) (lf 1004418179181199434) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438002440724053245970) (lf 9002983983354093436978) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3195173) (lf 98961684070424)))) (node (node (node (node (lf 1106053) (lf 112155823800344) (lf 1106053) (lf 1106053)) (node (lf 4093992997) (lf 7969624018563054534664) (lf 4093992997) (lf 4093992997)) (node (lf 51133264076821) (lf 1098986069003108412) (lf 51133264076821) (lf 51133264076821)) (lf 3506491)) (node (node (lf 9597722763) (lf 138546787287080) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 666609714691473420) (lf 101716973740181) (lf 101716973740181)) (lf 876647) (lf 1080953530431176720)) (node (node (lf 99516339626131) (lf 1135026961187029076) (lf 99516339626131) (lf 99516339626131)) (node (lf 614467) (lf 828743702544842772) (lf 614467) (lf 614467)) (lf 16175194287) (lf 837768497676632116)) (node (node (lf 1319055) (lf 122606687453222) (lf 1319055) (lf 1319055)) (node (lf 5167996941) (lf 9002983975657512042532) (lf 5167996941) (lf 5167996941)) (lf 16846119099) (lf 6715425569931664982032))) (node (node (node (lf 2483101701) (lf 7527055294175667142684) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 738665109706276872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1777753) (lf 1098986069003436100) (lf 1777753) (lf 1777753)) (lf 3359063)) (node (node (lf 86321394720901) (lf 837768492375031860) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633258023) (lf 7969759128750899150860) (lf 65424633258023) (lf 65424633258023)) (lf 1597603) (lf 131954482479128)) (node (node (lf 14429905047) (lf 1099000913752653832) (lf 14429905047) (lf 14429905047)) (node (lf 1026932878448541828) (lf 7969903248337021779988) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16443662547) (lf 1080971125167358006)) (node (node (lf 1319057) (lf 1099000916571226162) (lf 1319057) (lf 1319057)) (node (lf 121509793800333) (lf 7748515307749944885286) (lf 121509793800333) (lf 121509793800333)) (lf 2056439) (lf 8855355968876922372112))) (node (node (node (lf 13221798021) (lf 1134992876326518812) (lf 13221798021) (lf 13221798021)) (node (lf 63225878470707) (lf 765686707470549000) (lf 63225878470707) (lf 63225878470707)) (lf 8191345281055680184474) (lf 3178869)) (node (node (lf 13892706439) (lf 7896107283534492270646) (lf 13892706439) (lf 13892706439)) (node (lf 31339772715033) (lf 909804097791148044) (lf 31339772715033) (lf 31339772715033)) (lf 2023655) (lf 1080953531236483100)) (node (node (lf 14698127515) (lf 1004393986301149204) (lf 14698127515) (lf 14698127515)) (node (lf 40136939708425) (lf 6789167521225479897124) (lf 40136939708425) (lf 40136939708425)) (lf 16980549813) (lf 963883583041880142)) (node (node (lf 125355399856260) (lf 1004413780731969604) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302198289) (lf 972870985248866346) (lf 5302198289) (lf 5302198289)) (lf 3260681) (lf 98959536488472))) (node (node (node (lf 22541666230281) (lf 918844280247222312) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661834789) (lf 972852292208787464) (lf 33538661834789) (lf 33538661834789)) (lf 68725718556701) (lf 89619861536784)) (node (node (lf 12013707411) (lf 8855365009061525962828) (lf 12013707411) (lf 12013707411)) (node (lf 4094124085) (lf 6789167512429386874900) (lf 4094124085) (lf 4094124085)) (lf 7181262891) (lf 117660831105064)) (node (node (lf 88521223348365) (lf 122606552842276) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 8117396144929766834212) (lf 1663051) (lf 1663051)) (lf 2007225) (lf 927820693310210064)) (node (node (lf 22542605918217) (lf 1099000918181838922) (lf 22542605918217) (lf 22542605918217)) (node (lf 981902380672499858) (lf 990893079265771576) (lf 981902380672499858) (lf 981902380672499858)) (lf 3162407) (lf 900819985864507416)))) (node (node (node (node (lf 1597573) (lf 1080977167783411736) (lf 1597573) (lf 1597573)) (node (lf 7315365931) (lf 6789068426640514777096) (lf 7315365931) (lf 7315365931)) (node (lf 64327672045637) (lf 120953527566396) (lf 64327672045637) (lf 64327672045637)) (lf 3195205)) (node (node (lf 11476787339) (lf 7379508373079091216430) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573461) (lf 6272631652368769122316) (lf 134702322573461) (lf 134702322573461)) (lf 1892581) (lf 10939072536)) (node (node (lf 98966516703378) (lf 1004392885984198664) (lf 98966516703378) (lf 98966516703378)) (node (lf 1663171) (lf 909808493555843092) (lf 1663171) (lf 1663171)) (lf 16040911023) (lf 98966985932852)) (node (node (lf 1826971) (lf 1004418177033715754) (lf 1826971) (lf 1826971)) (node (lf 7315497029) (lf 6789167522324991524902) (lf 7315497029) (lf 7315497029)) (lf 68727329235005) (lf 7896017190651223769104))) (node (node (node (lf 2483200005) (lf 8855247889082935050268) (lf 2483200005) (lf 2483200005)) (node (lf 11745419407) (lf 8117306057544056471560) (lf 11745419407) (lf 11745419407)) (node (lf 5973385289) (lf 9003002018643323879512) (lf 5973385289) (lf 5973385289)) (lf 3318163)) (node (node (lf 702640716170477700) (lf 9298059832039456702516) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957927) (lf 7969822179145682452492) (lf 101717107957927) (lf 101717107957927)) (lf 7315693605) (lf 878297595318222876)) (node (node (lf 48932092846101) (lf 1004396184787566604) (lf 48932092846101) (lf 48932092846101)) (node (lf 113812943986823) (lf 9002956945263654748180) (lf 113812943986823) (lf 113812943986823)) (lf 16846315731) (lf 900827140340645946)) (node (node (lf 417827) (lf 1004418177973239864) (lf 417827) (lf 417827)) (node (lf 120960037978252) (lf 972868786225610790) (lf 120960037978252) (lf 120960037978252)) (lf 2023647) (lf 963849490866536464))) (node (node (node (lf 4765048839) (lf 900818886352863272) (lf 4765048839) (lf 4765048839)) (node (lf 100617462112403) (lf 801715507710803976) (lf 100617462112403) (lf 100617462112403)) (lf 1810525) (lf 3449251)) (node (node (lf 1140957193) (lf 8855401025763917086774) (lf 1140957193) (lf 1140957193)) (node (lf 1515703) (lf 6272631656766815633428) (lf 1515703) (lf 1515703)) (lf 16040911015) (lf 107214061027368)) (node (node (lf 14698373275) (lf 122605479100436) (lf 14698373275) (lf 14698373275)) (node (lf 5973286981) (lf 8117333094534983532580) (lf 5973286981) (lf 5973286981)) (lf 2023667) (lf 1135020368882270286)) (node (node (lf 30239724216359) (lf 122608700719172) (lf 30239724216359) (lf 30239724216359)) (node (lf 925773) (lf 882803388063383602) (lf 925773) (lf 925773)) (lf 3277077) (lf 5637472280))) (node (node (node (lf 79791760605864921497911300) (lf 981894675969933352) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64324987412517) (lf 7748515291257270468616) (lf 64324987412517) (lf 64324987412517)) (lf 139103053652125) (lf 107212047712272)) (node (node (lf 12013756563) (lf 1135019264605585484) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 9002776801278559600660) (lf 68723570860061) (lf 68723570860061)) (lf 16846250155) (lf 131954482479144)) (node (node (lf 8117288054694580748428) (lf 1004418176631062564) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 113813212455051) (lf 972867685371576356) (lf 113813212455051) (lf 113813212455051)) (lf 2056315) (lf 6641530507245635469328)) (node (node (lf 1333096278779019300) (lf 1099000918718709842) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 51133264076883) (lf 7748515317645549535288) (lf 51133264076883) (lf 51133264076883)) (lf 3391789) (lf 1080963973643681816)))) (node (node (node (node (lf 1597575) (lf 138546787287064) (lf 1597575) (lf 1597575)) (node (lf 7315169293) (lf 7969660047360073564168) (lf 7315169293) (lf 7315169293)) (node (lf 1761367) (lf 7969939303522319876164) (lf 1761367) (lf 1761367)) (lf 3162439)) (node (node (lf 7453250302387237781643) (lf 918829987132964910) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 828761849185206420) (lf 7969732107153134878732) (lf 828761849185206420) (lf 828761849185206420)) (lf 1876131) (lf 100066497314840)) (node (node (lf 1237015) (lf 122604673794056) (lf 1237015) (lf 1237015)) (node (lf 97926090784102505085681668) (lf 81371108704276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1657395039200723052) (lf 1080962877555081268)) (node (node (lf 999887088542466190) (lf 1004403883919212594) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7315496973) (lf 828753594928267302) (lf 7315496973) (lf 7315496973)) (lf 139105067245789) (lf 7527172381168909221904))) (node (node (node (lf 10000343173) (lf 7600977378459460927516) (lf 10000343173) (lf 10000343173)) (node (lf 1433745) (lf 6567788562548890320904) (lf 1433745) (lf 1433745)) (lf 14564376776) (lf 3514795)) (node (node (lf 918820095555379332) (lf 9298077846437966217268) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 828762948696850582) (lf 972854491232043020) (lf 828762948696850582) (lf 828762948696850582)) (lf 2007269) (lf 878301993364799516)) (node (node (lf 84628054252200188107210760) (lf 1004410478438940684) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8486466157489772093634) (lf 9003001981259928535060) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2007157) (lf 918844288233209928)) (node (node (lf 1466531) (lf 122608700391484) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 7231952432688632627242) (lf 113813078204559) (lf 113813078204559)) (lf 1056893) (lf 9298140877041540218896))) (node (node (node (lf 13355786375) (lf 1080962874132037672) (lf 13355786375) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 7305739390291907379208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6241869853) (lf 3391869)) (node (node (lf 10805715085) (lf 918844280784126024) (lf 10805715085) (lf 10805715085)) (node (lf 138001260109995) (lf 7969732111551181389844) (lf 138001260109995) (lf 138001260109995)) (lf 1974503) (lf 107214597963816)) (node (node (lf 33537050976269) (lf 1004418175557320724) (lf 33537050976269) (lf 33537050976269)) (node (lf 119310502125765) (lf 7231925407792333471780) (lf 119310502125765) (lf 119310502125765)) (lf 16577880279) (lf 138551552344148)) (node (node (lf 88859811084653856798556166) (lf 1004421477447696454) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 925713) (lf 1098976173398392882) (lf 925713) (lf 925713)) (lf 3391773) (lf 95663149137944))) (node (node (node (lf 900799099506311300) (lf 112155823800360) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325524332597) (lf 9002893888271801679880) (lf 64325524332597) (lf 64325524332597)) (lf 1135028616763637916) (lf 837759150552727568)) (node (node (lf 29139004497941) (lf 1080977167783460942) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107741) (lf 7748434233061047418900) (lf 8389107741) (lf 8389107741)) (lf 7584194637) (lf 819750800632234030)) (node (node (lf 990879889489035404) (lf 1099000915631702052) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8043708269824413548682) (lf 7305793448880598712356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16980599027) (lf 8855139796094808195088)) (node (node (lf 7181131819) (lf 1099000919389798492) (lf 7181131819) (lf 7181131819)) (node (lf 51132995625029) (lf 7969885253729721565240) (lf 51132995625029) (lf 51132995625029)) (lf 3457327) (lf 918844280247222296))))) (node (node (node (node (node (lf 90119) (lf 1080973869248479256) (lf 90119) (lf 90119)) (node (lf 1053937981793255562) (lf 6272523563778688778248) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327135158293) (lf 990893080339775544) (lf 64327135158293) (lf 64327135158293)) (lf 3522871)) (node (node (lf 1006739467) (lf 1135020364117164072) (lf 1006739467) (lf 1006739467)) (node (lf 64325524299813) (lf 972852293551194120) (lf 64325524299813) (lf 64325524299813)) (lf 761945) (lf 107212048072720)) (node (node (lf 83418980732527781374738436) (lf 1080981565829988436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1507488) (lf 7305739396888977145876) (lf 1507488) (lf 1507488)) (lf 16175194347) (lf 1135002774548742190)) (node (node (lf 10551816850932691550222) (lf 1004418176765280294) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 5167996997) (lf 7969903257133114802212) (lf 5167996997) (lf 5167996997)) (lf 16846315707) (lf 927820693310341136))) (node (node (node (lf 1597587) (lf 85767544438812) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 6272631650169745866760) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 9002983993249698086980) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211601)) (node (node (lf 5167620109) (lf 819754093865517108) (lf 5167620109) (lf 5167620109)) (node (lf 1499191) (lf 6789167508031340363788) (lf 1499191) (lf 1499191)) (lf 1925315) (lf 13086916632)) (node (node (lf 14429642899) (lf 1004421473286946824) (lf 14429642899) (lf 14429642899)) (node (lf 112713432342661) (lf 882786898073387028) (lf 112713432342661) (lf 112713432342661)) (lf 7718199347) (lf 107214598209590)) (node (node (lf 270353) (lf 1004418177570586674) (lf 270353) (lf 270353)) (node (lf 121509793849541) (lf 972868784883204134) (lf 121509793849541) (lf 121509793849541)) (lf 1056891) (lf 9298059812248247402512))) (node (node (node (lf 13221601413) (lf 8855364982673246896156) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 747672312182259720) (lf 1466419) (lf 1466419)) (lf 138003542139083) (lf 3408241)) (node (node (lf 9731956871) (lf 1135006070466052148) (lf 9731956871) (lf 9731956871)) (node (lf 1515577) (lf 882782500026875916) (lf 1515577) (lf 1515577)) (lf 15369543845) (lf 107212853379100)) (node (node (lf 10537361555) (lf 122604942622732) (lf 10537361555) (lf 10537361555)) (node (lf 1646665) (lf 7969741127546529169444) (lf 1646665) (lf 1646665)) (lf 16980549875) (lf 112161125466188)) (node (node (lf 88255274414891845003001860) (lf 14966161468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781650092016033906830) (lf 990885382684377130) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3293443) (lf 981870486713761816))) (node (node (node (lf 13356032135) (lf 1080963973643681832) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579237) (lf 9002839845076273135624) (lf 31339638579237) (lf 31339638579237)) (lf 8389369933) (lf 3383707)) (node (node (lf 5570453523) (lf 1080973869248577608) (lf 5570453523) (lf 5570453523)) (node (lf 137451504287898) (lf 7231871355800711905300) (lf 137451504287898) (lf 137451504287898)) (lf 131956832239816) (lf 10939433000)) (node (node (lf 85837127663781805736230924) (lf 1004396186398179364) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13490495625) (lf 7231952429390097743908) (lf 13490495625) (lf 13490495625)) (lf 2023641) (lf 79167521751056)) (node (node (lf 1035927981061849222) (lf 1004421477716131914) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133605092909203) (lf 9003001997752602951730) (lf 133605092909203) (lf 133605092909203)) (lf 3260709) (lf 963869282075574296)))) (node (node (node (node (lf 1138821) (lf 963882476215304216) (lf 1138821) (lf 1138821)) (node (lf 2885984269) (lf 630578721870413832) (lf 2885984269) (lf 2885984269)) (node (lf 64327403610181) (lf 972886377069330492) (lf 64327403610181) (lf 64327403610181)) (lf 3350935)) (node (node (lf 10403029131) (lf 1080981565829988392) (lf 10403029131) (lf 10403029131)) (node (lf 134702591025331) (lf 7969660049559096819724) (lf 134702591025331) (lf 134702591025331)) (lf 942183) (lf 1080971122617221136)) (node (node (lf 99516339626117) (lf 1135039055815114836) (lf 99516339626117) (lf 99516339626117)) (node (lf 680003) (lf 9002839851673342902292) (lf 680003) (lf 680003)) (lf 16040943823) (lf 900827139937992756)) (node (node (lf 1826977) (lf 1099000915765919782) (lf 1826977) (lf 1826977)) (node (lf 59928551710789) (lf 990882085223497764) (lf 59928551710789) (lf 59928551710789)) (lf 9298289549712696230074) (lf 7379508356586416799760))) (node (node (node (lf 4630585349) (lf 783712102706954268) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 7231862342004387381256) (lf 11745452199) (lf 11745452199)) (node (lf 5973401685) (lf 8117540285406610391122) (lf 5973401685) (lf 5973401685)) (lf 3424599)) (node (node (lf 112709673787525) (lf 900818887158333492) (lf 112709673787525) (lf 112709673787525)) (node (lf 93694038668630720082395158) (lf 765688909715030028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8929278100447367282850) (lf 89620666974236)) (node (node (lf 963870385950048390) (lf 1004384090159480844) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217785703672605851654) (lf 9002920916466635718676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443662515) (lf 1135007172595253302)) (node (node (lf 303139) (lf 122607895019576) (lf 303139) (lf 303139)) (node (lf 120960038027460) (lf 7969876236634862157862) (lf 120960038027460) (lf 120960038027460)) (lf 2056431) (lf 927820693713305616))) (node (node (node (lf 7231862348606289805445) (lf 9298140883638609985564) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92487031301390908245950482) (lf 7969759126551875895304) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 9224371956933029675162) (lf 3277173)) (node (node (lf 13892968591) (lf 918834385179476022) (lf 13892968591) (lf 13892968591)) (node (lf 31339638497305) (lf 972854492574449676) (lf 31339638497305) (lf 31339638497305)) (lf 1892551) (lf 1134996726765027356)) (node (node (lf 12550627475) (lf 1004396185324437524) (lf 12550627475) (lf 12550627475)) (node (lf 5973286983) (lf 765702100633337892) (lf 5973286983) (lf 5973286983)) (lf 16443547829) (lf 981897981551394894)) (node (node (lf 1026919682161262724) (lf 1004418178778546244) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 925775) (lf 990885383758381098) (lf 925775) (lf 925775)) (lf 3326217) (lf 109955994943512))) (node (node (node (lf 40133852274697) (lf 927851479636181032) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538661834773) (lf 990866690986704904) (lf 33538661834773) (lf 33538661834773)) (lf 139103053766861) (lf 107212047581200)) (node (node (lf 14161191059) (lf 963882476215369804) (lf 14161191059) (lf 14161191059)) (node (lf 33539064504349) (lf 765693304540315668) (lf 33539064504349) (lf 33539064504349)) (lf 16040943819) (lf 119857706909736)) (node (node (lf 121506840682645) (lf 1004410480049553444) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291179273090748661770) (lf 828752498637864996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16443449529) (lf 79170474541072)) (node (node (lf 31338833174537) (lf 1004421478253002834) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089988771729391762) (lf 101162318004280) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3375401) (lf 927841584031383576)))) (node (node (node (node (lf 1138823) (lf 117653516222488) (lf 1138823) (lf 1138823)) (node (lf 7315218445) (lf 666607515668217864) (lf 7315218445) (lf 7315218445)) (node (lf 51132995510293) (lf 1098999263142838332) (lf 51132995510293) (lf 51132995510293)) (lf 3260741)) (node (node (lf 13624270987) (lf 7527082325669036064814) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 6789140486433576091660) (lf 101716973625493) (lf 101716973625493)) (lf 1925349) (lf 13086556184)) (node (node (lf 98966046916740) (lf 1004393985495842824) (lf 98966046916740) (lf 98966046916740)) (node (lf 1728707) (lf 945837291111677972) (lf 1728707) (lf 1728707)) (lf 16040714415) (lf 107214463991860)) (node (node (lf 1237135) (lf 1004421475568648234) (lf 1237135) (lf 1237135)) (node (lf 5167947789) (lf 765703200144965670) (lf 5167947789) (lf 5167947789)) (lf 114852675792889672658288700) (lf 8855247882485865283600))) (node (node (node (lf 4630683653) (lf 9297969746852769595420) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 738665112927502344) (lf 16040452263) (lf 16040452263)) (node (lf 5973385241) (lf 1098997064119713880) (lf 5973385241) (lf 5973385241)) (lf 3375457)) (node (node (lf 918813498284261508) (lf 7600977391653600460852) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107957911) (lf 8117396131735627300876) (lf 101717107957911) (lf 101717107957911)) (lf 7852564549) (lf 810737553593761820)) (node (node (lf 48932092846089) (lf 1004400582834143244) (lf 48932092846089) (lf 48932092846089)) (node (lf 127008023060679) (lf 8117540251321749930004) (lf 127008023060679) (lf 127008023060679)) (lf 16846315699) (lf 918836589504331834)) (node (node (lf 1351843) (lf 1004421476508172344) (lf 1351843) (lf 1351843)) (node (lf 1695823) (lf 801734196187250730) (lf 1695823) (lf 1695823)) (lf 1958111) (lf 981863889644453904))) (node (node (node (lf 9597689991) (lf 918833285130780712) (lf 9597689991) (lf 9597689991)) (node (lf 133603213615283) (lf 9002812823478508863496) (lf 133603213615283) (lf 133603213615283)) (lf 6241869909) (lf 3187075)) (node (node (lf 9731956877) (lf 918836584202731578) (lf 9731956877) (lf 9731956877)) (node (lf 1515701) (lf 6567779561946705330196) (lf 1515701) (lf 1515701)) (lf 16577781959) (lf 98966985670696)) (node (node (lf 8043618171440365453450) (lf 1004410478975811604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4899512329) (lf 765702103854563364) (lf 4899512329) (lf 4899512329)) (lf 2023655) (lf 117660831105108)) (node (node (lf 30239321546759) (lf 1099000917779185732) (lf 30239321546759) (lf 30239321546759)) (node (lf 630801) (lf 972875381952970802) (lf 630801) (lf 630801)) (lf 3326229) (lf 117653515862040))) (node (node (node (lf 79791760605869319544422404) (lf 1080973869248479272) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64324987412501) (lf 7969876220142187741192) (lf 64324987412501) (lf 64324987412501)) (lf 138553297944780) (lf 810737552788455440)) (node (node (lf 14161240211) (lf 9298140910026889052236) (lf 14161240211) (lf 14161240211)) (node (lf 4094074909) (lf 6789203541226405904404) (lf 4094074909) (lf 4094074909)) (lf 15772246187) (lf 138549404860456)) (node (node (lf 990879889489084564) (lf 1004421475165995044) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129207314784459) (lf 990882084149493796) (lf 129207314784459) (lf 129207314784459)) (lf 8389615707) (lf 7526974222785304559632)) (node (node (lf 1400875) (lf 122610042896472) (lf 1400875) (lf 1400875)) (node (lf 48933972369477) (lf 7969876246530466807864) (lf 48933972369477) (lf 48933972369477)) (lf 3457325) (lf 1135007169977434136)))) (node (node (node (node (lf 1204363) (lf 1080981565829988376) (lf 1204363) (lf 1204363)) (node (lf 7315365901) (lf 8117233999950018412552) (lf 7315365901) (lf 7315365901)) (node (lf 48934106587207) (lf 8117513256112264724548) (lf 48934106587207) (lf 48934106587207)) (lf 3211591)) (node (node (lf 1155085) (lf 963865983540953134) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319140) (lf 738667311950757900) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1925351) (lf 102265520603160)) (node (node (lf 3691192343) (lf 1004410478170505224) (lf 3691192343) (lf 3691192343)) (node (lf 97926681079912863791333380) (lf 1098959680723976212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1974511) (lf 1135006073083625524)) (node (node (lf 1318945) (lf 122607492366386) (lf 1318945) (lf 1318945)) (node (lf 59929625468997) (lf 7969822193439333613606) (lf 59929625468997) (lf 59929625468997)) (lf 139105000128732) (lf 7600959357463881646096))) (node (node (node (lf 11074084997) (lf 918820091528314908) (lf 11074084997) (lf 11074084997)) (node (lf 1974447) (lf 6789149491433807593480) (lf 1974447) (lf 1974447)) (lf 51133398278219) (lf 3162467)) (node (node (lf 1171471) (lf 927840484922605620) (lf 1171471) (lf 1171471)) (node (lf 1107986675685277862) (lf 76973062193164) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1876165) (lf 837759151358033948)) (node (node (lf 1269787) (lf 1004411577950584844) (lf 1269787) (lf 1269787)) (node (lf 7896134315035445444742) (lf 1098959680724369428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 68727329169461) (lf 927851487487967304)) (node (node (lf 1351717) (lf 122608834625596) (lf 1351717) (lf 1351717)) (node (lf 1071978770998051014) (lf 7969822195638356869162) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1056881) (lf 9298239956233342550032))) (node (node (node (lf 11208351879) (lf 1135006070465789992) (lf 11208351879) (lf 11208351879)) (node (lf 8929061900174174208146) (lf 7453313342881852227592) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 51133398294557) (lf 3416479)) (node (node (lf 10805715081) (lf 8855355999663247949896) (lf 10805715081) (lf 10805715081)) (node (lf 138001260109979) (lf 738671709997269012) (lf 138001260109979) (lf 138001260109979)) (lf 1892553) (lf 102265520603176)) (node (node (lf 51131384569877) (lf 1004423673115541524) (lf 51131384569877) (lf 51131384569877)) (node (lf 13490512069) (lf 7969795170742057713700) (lf 13490512069) (lf 13490512069)) (lf 16577781975) (lf 1080981571400237142)) (node (node (lf 127005875364007) (lf 1004423676470984774) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716463577138528272) (lf 9002893911361545863218) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 3490077) (lf 900818886352863256))) (node (node (node (lf 900799099506311300) (lf 1080976068271767592) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638464533) (lf 7969885227341442498568) (lf 31339638464533) (lf 31339638464533)) (lf 138553297830044) (lf 900809545336029200)) (node (node (lf 46731190542357) (lf 1135020364117213262) (lf 46731190542357) (lf 46731190542357)) (node (lf 516155) (lf 7969795161945964691476) (lf 516155) (lf 516155)) (lf 8389501005) (lf 878301994572759086)) (node (node (lf 270363) (lf 1004396186532397094) (lf 270363) (lf 270363)) (node (lf 8634004080183119200394) (lf 7969876235535350530084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16980599019) (lf 810727101253877776)) (node (node (lf 102816082649227) (lf 134155384815724) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045651) (lf 7969903268128231079992) (lf 64327672045651) (lf 64327672045651)) (lf 3506479) (lf 927851479636181016))))) (node (node (node (node (node (lf 155659) (lf 1135017065582231576) (lf 155659) (lf 155659)) (node (lf 1053944578863022218) (lf 6789032397843495747592) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133264076869) (lf 972885277557686332) (lf 51133264076869) (lf 51133264076869)) (lf 3359035)) (node (node (lf 5033271307) (lf 117653516222504) (lf 5033271307) (lf 5033271307)) (node (lf 64325524299797) (lf 6272559594774731063308) (lf 64325524299797) (lf 64325524299797)) (lf 1585337443753328672) (lf 963877532305375248)) (node (node (lf 83418980840614172431630340) (lf 1135024762163740756) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 565315) (lf 7453313349478921994260) (lf 565315) (lf 565315)) (lf 16175194343) (lf 819754099167117364)) (node (node (lf 1319067) (lf 1004421475300212774) (lf 1319067) (lf 1319067)) (node (lf 6241755211) (lf 9002956954059747770404) (lf 6241755211) (lf 6241755211)) (lf 16846250203) (lf 79170474672144))) (node (node (node (lf 7158066364012550996100) (lf 1080949679992406044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852390) (lf 6567779555349635563528) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061472918) (lf 990899677409542212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244369)) (node (node (lf 86321394720907) (lf 7896026217641687826484) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339772796967) (lf 765688906493804556) (lf 31339772796967) (lf 31339772796967)) (lf 1990851) (lf 117658683621400)) (node (node (lf 12282159239) (lf 1004423672310235144) (lf 12282159239) (lf 12282159239)) (node (lf 8412634141899923931268) (lf 9002893894868871446548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577896691) (lf 981884785264377910)) (node (node (lf 10805813393) (lf 1004423675128807474) (lf 10805813393) (lf 10805813393)) (node (lf 112713566560397) (lf 91266713354278) (lf 112713566560397) (lf 112713566560397)) (lf 974959) (lf 7600977371862391160848))) (node (node (node (lf 11074183301) (lf 981870486714220572) (lf 11074183301) (lf 11074183301)) (node (lf 32439284441139) (lf 9002758780282980319240) (lf 32439284441139) (lf 32439284441139)) (lf 138003407855819) (lf 3457393)) (node (node (lf 13892722831) (lf 8855401024664405458996) (lf 13892722831) (lf 13892722831)) (node (lf 31339772813353) (lf 9002893890470824935436) (lf 31339772813353) (lf 31339772813353)) (lf 6912794663) (lf 963877533110681628)) (node (node (lf 10537361547) (lf 1099000914021089292) (lf 10537361547) (lf 10537361547)) (node (lf 4899528773) (lf 8117315080136474017828) (lf 4899528773) (lf 4899528773)) (lf 16443662517) (lf 1080976073842098252)) (node (node (lf 98967120789636) (lf 134155384815676) (lf 98967120789636) (lf 98967120789636)) (node (lf 647245) (lf 93465736609834) (lf 647245) (lf 647245)) (lf 3178761) (lf 1080949679992307736))) (node (node (node (lf 7305658333200028598407) (lf 1135007169977434152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638579221) (lf 882780298319200264) (lf 31339638579221) (lf 31339638579221)) (lf 6241755165) (lf 3539327)) (node (node (lf 10134659219) (lf 1135017065582329928) (lf 10134659219) (lf 10134659219)) (node (lf 137451504222362) (lf 7748380189865518874644) (lf 137451504222362) (lf 137451504222362)) (lf 7315742795) (lf 13086916648)) (node (node (lf 86322065875085) (lf 1004400584444756004) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564270217) (lf 7748461263454904713252) (lf 14564270217) (lf 14564270217)) (lf 2023609) (lf 810727101253746704)) (node (node (lf 8486322024707295297670) (lf 1004423676739420234) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361344659) (lf 882806686598266936) (lf 133605361344659) (lf 133605361344659)) (lf 3309861) (lf 1080962874132037656)))) (node (node (node (node (lf 1204357) (lf 113255335444504) (lf 1204357) (lf 1204357)) (node (lf 7315218469) (lf 6051198663690790535176) (lf 7315218469) (lf 7315218469)) (node (lf 48933972254741) (lf 118754504278076) (lf 48933972254741) (lf 48933972254741)) (lf 3547567)) (node (node (lf 11476770955) (lf 1080983764853276712) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 9002677717688710758412) (lf 99517816152213) (lf 99517816152213)) (lf 942187) (lf 1134996725959720976)) (node (node (lf 810733704834072708) (lf 1004379691844468744) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1614019) (lf 882786895388966932) (lf 1614019) (lf 1614019)) (lf 16040943791) (lf 918833290969448500)) (node (node (lf 1269911) (lf 1004400584847409194) (lf 1269911) (lf 1269911)) (node (lf 59928551710733) (lf 9003001990056021557284) (lf 59928551710733) (lf 59928551710733)) (lf 2072701) (lf 7600869285471334072336))) (node (node (node (lf 1409392645) (lf 7527082315773431414812) (lf 1409392645) (lf 1409392645)) (node (lf 11745452175) (lf 7305649318299359805448) (lf 11745452175) (lf 11745452175)) (node (lf 5973401673) (lf 9002984000946279481426) (lf 5973401673) (lf 5973401673)) (lf 3359067)) (node (node (lf 112710479126669) (lf 7896107282434980642868) (lf 112710479126669) (lf 112710479126669)) (node (lf 93696104730989123407855654) (lf 828739301277106188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7852630117) (lf 107212853018652)) (node (node (lf 31337759285257) (lf 1004392886252634124) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217821732469624815622) (lf 7969939277134040809492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577880275) (lf 1135014320695902262)) (node (node (lf 319523) (lf 1004411580903374904) (lf 319523) (lf 319523)) (node (lf 112713499443340) (lf 9002893904764476096550) (lf 112713499443340) (lf 112713499443340)) (lf 2056415) (lf 8855364976076177129488))) (node (node (node (lf 2617319431) (lf 927837185984806952) (lf 2617319431) (lf 2617319431)) (node (lf 92487031319405306755432466) (lf 765686710691774472) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 9224371956933029609626) (lf 3309941)) (node (node (lf 7600842263877932630150) (lf 963870381587464246) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639157) (lf 990868891083964428) (lf 12416639157) (lf 12416639157)) (lf 1892519) (lf 1135014318951071772)) (node (node (lf 14698111123) (lf 1004400583371014164) (lf 14698111123) (lf 14698111123)) (node (lf 4899528713) (lf 7231889378995314442276) (lf 4899528713) (lf 4899528713)) (lf 1135041812513980596) (lf 1080977171206242382)) (node (node (lf 1026919682161262724) (lf 1004421477313478724) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 647185) (lf 828760191998033970) (lf 647185) (lf 647185)) (lf 3178773) (lf 112155286634520))) (node (node (node (lf 40134926016521) (lf 109956800512040) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325524299827) (lf 74774038937608) (lf 64325524299827) (lf 64325524299827)) (lf 121510733389981) (lf 878287698908119056)) (node (node (lf 12013723795) (lf 981896874993287244) (lf 12013723795) (lf 12013723795)) (node (lf 4094124061) (lf 7969759133148945661972) (lf 4094124061) (lf 4094124061)) (lf 16040943787) (lf 119859854393384)) (node (node (lf 121506572181645) (lf 1004411579561197604) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416455883) (lf 9002839860469435924516) (lf 120410416455883) (lf 120410416455883)) (lf 1777849) (lf 1080943082922508304)) (node (node (lf 31338833158153) (lf 1004423677276291154) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089990970752647314) (lf 1098979471933276216) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3424553) (lf 100061195714584)))) (node (node (node (node (lf 1204359) (lf 119852807913496) (lf 1204359) (lf 1204359)) (node (lf 4093943821) (lf 7231790284410349322248) (lf 4093943821) (lf 4093943821)) (node (lf 64327672045589) (lf 7969885260326791331908) (lf 64327672045589) (lf 64327672045589)) (lf 3293509)) (node (node (lf 11476885643) (lf 810743596075876398) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025317) (lf 738667308729532428) (lf 134702591025317) (lf 134702591025317)) (lf 1990885) (lf 95668450738200)) (node (node (lf 810733704834072708) (lf 1004400582565707784) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1613893) (lf 972858889278554132) (lf 1613893) (lf 1613893)) (lf 8855513644349823500462) (lf 963877534721294388)) (node (node (lf 1826967) (lf 122606955888682) (lf 1826967) (lf 1826967)) (node (lf 7315628109) (lf 7969759143044550311974) (lf 7315628109) (lf 7315628109)) (lf 114852675792889672121417788) (lf 819734302656217104))) (node (node (node (lf 4630814725) (lf 7527091322972686172188) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 9002749773083725561864) (lf 131403384971407) (lf 131403384971407)) (lf 5973286937) (lf 3408225)) (node (node (lf 918820095555379338) (lf 918833285667848244) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135802102669491) (lf 828739304498331660) (lf 135802102669491) (lf 135802102669491)) (lf 7852564517) (lf 878300893853155356)) (node (node (lf 84628054144109948558278664) (lf 1004403881369075724) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 118210990497927) (lf 972858890620960788) (lf 118210990497927) (lf 118210990497927)) (lf 16309182643) (lf 1080966176089964602)) (node (node (lf 1368227) (lf 122607895412792) (lf 1368227) (lf 1368227)) (node (lf 5302214727) (lf 7748434245155675324458) (lf 5302214727) (lf 5302214727)) (lf 137455464202462) (lf 1080943082922999824))) (node (node (node (lf 10134560903) (lf 927840484519739432) (lf 10134560903) (lf 10134560903)) (node (lf 6863008549520194945170) (lf 828737102253850632) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6241869901) (lf 3219847)) (node (node (lf 9731956873) (lf 1080966172667183162) (lf 9731956873) (lf 9731956873)) (node (lf 94905178124558541550665754) (lf 6789140490831622602772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16577781927) (lf 107214463729704)) (node (node (lf 1286173) (lf 1004411578487455764) (lf 1286173) (lf 1286173)) (node (lf 48933166948361) (lf 6789203550022498926628) (lf 48933166948361) (lf 48933166948361)) (lf 2023639) (lf 119859854393428)) (node (node (lf 56628540153895) (lf 1004413780866187334) (lf 56628540153895) (lf 56628540153895)) (node (lf 925769) (lf 990889780730888242) (lf 925769) (lf 925769)) (lf 3375385) (lf 131948911853592))) (node (node (node (lf 110510650499205) (lf 1135017065582231592) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538930286629) (lf 8117450172732132589576) (lf 33538930286629) (lf 33538930286629)) (lf 121510666272924) (lf 878300893047848976)) (node (node (lf 14161436819) (lf 963883575726997582) (lf 14161436819) (lf 14161436819)) (node (lf 8389107765) (lf 801722101559345172) (lf 8389107765) (lf 8389107765)) (lf 68727060930637) (lf 138551552344104)) (node (node (lf 990879889489084556) (lf 1004423674189283364) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 120410282221707) (lf 90167201726500) (lf 120410282221707) (lf 120410282221707)) (lf 8389615675) (lf 7600761199080276983824)) (node (node (lf 3959808043) (lf 1099000919121363032) (lf 3959808043) (lf 3959808043)) (node (lf 64327403610195) (lf 882806689282687032) (lf 64327403610195) (lf 64327403610195)) (lf 3359023) (lf 900822184887795736)))) (node (node (node (node (lf 1335435) (lf 1135026961187029016) (lf 1335435) (lf 1335435)) (node (lf 1351139265865924644) (lf 666607518889443336) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 12618104419557713788950) (lf 9002956971651933814852) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3227975)) (node (node (lf 1946263563) (lf 1080959575597416494) (lf 1946263563) (lf 1946263563)) (node (lf 1098979476296319124) (lf 6272640659568023879692) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1990887) (lf 109962102112280)) (node (node (lf 5838675991) (lf 1004411577682149384) (lf 5838675991) (lf 5838675991)) (node (lf 97926681115941660810297348) (lf 7748515297854340235284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1990771) (lf 1135014320561684532)) (node (node (lf 2214830105) (lf 1004410480989077554) (lf 2214830105) (lf 2214830105)) (node (lf 51132458639373) (lf 8117396146029278461990) (lf 51132458639373) (lf 51132458639373)) (lf 16980590836) (lf 900799095949033488))) (node (node (node (lf 13221568645) (lf 8043699236229295472668) (lf 13221568645) (lf 13221568645)) (node (lf 16174669969) (lf 747672308961034248) (lf 16174669969) (lf 16174669969)) (lf 12765696388745191374874) (lf 3309923)) (node (node (lf 3154255887) (lf 8855364995867386429492) (lf 3154255887) (lf 3154255887)) (node (lf 1107986675685277846) (lf 7453367388276404027404) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1876133) (lf 900827138327379996)) (node (node (lf 3959660571) (lf 1004418175020449804) (lf 3959660571) (lf 3959660571)) (node (lf 8486430125394151096454) (lf 6272640672762163413028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13724904574675183108148) (lf 1080973874818842696)) (node (node (lf 3557105701) (lf 122609640030268) (lf 3557105701) (lf 3557105701)) (node (lf 999912930287337614) (lf 8117396148228301717546) (lf 999912930287337614) (lf 999912930287337614)) (lf 3162371) (lf 85764591550488))) (node (node (node (lf 13355835527) (lf 900819985864507432) (lf 13355835527) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 7969822176946659196936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 68725718605853) (lf 3441021)) (node (node (lf 720655664502898824) (lf 927851480038883400) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001260044443) (lf 9002749779680795328532) (lf 138001260044443) (lf 138001260044443)) (lf 1974501) (lf 109962102112296)) (node (node (lf 85837127663781805736280084) (lf 122605479493652) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14564270279) (lf 8117369123332002562084) (lf 14564270279) (lf 14564270279)) (lf 16577650871) (lf 1135039058432458864)) (node (node (lf 819750800901554310) (lf 122608834936902) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728595) (lf 9002956961756329164850) (lf 1728595) (lf 1728595)) (lf 3359007) (lf 918833285130780696))) (node (node (node (lf 109960357789828) (lf 113255335444520) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864357) (lf 7969903241739952013320) (lf 64325255864357) (lf 64325255864357)) (lf 1827035) (lf 900827137522073616)) (node (node (lf 46732801155093) (lf 9298140911126400680014) (lf 46732801155093) (lf 46732801155093)) (node (lf 516151) (lf 9002812830075578630164) (lf 516151) (lf 516151)) (lf 7584211023) (lf 837765199141748782)) (node (node (lf 221207) (lf 122606687060006) (lf 221207) (lf 221207)) (node (lf 8634058123378647646346) (lf 882795694166409252) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16980599003) (lf 819734300642836496)) (node (node (lf 129205167055019) (lf 5460866824533992112136) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995624981) (lf 9002956965054864048184) (lf 51132995624981) (lf 51132995624981)) (lf 3162419) (lf 109956800512024))))))
set_option maxRecDepth 524288 in
private def p18233 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2c1b642ad85fe0aba113c2ff055907161808226835b06b40e2424f8366093a18ec3070639183601a8c3886330c1c18c4321860e0c821f1c30d07c50cb6184832c8c0b183c30241858c7606122eec63b0bb917a630685e88b9b18342e640098c660022320c6490c8d17ee32485fa8beb19242fa462d8ca618b231fc65d0cb518c632e86308be719742f945e18cca17822e2c6650b8918be332862e8c57199431546078cca181a300c6650c0118f6320864c8c4f194431346258cae1892248c655092116fe32a85be8c53195431445a98cce16a22f0c6630b51124631e84908bbf18fc24841858bc206122e2c5df030900262e280088b7f16fc00442d785fa0b5a16cc2fd05b133ae0dc8cea807f0c3c01f4cd1836e3342195c30f065533760dc8cdc998302bc6604cd7862a335a0e3c1b5038d325e1898c9687e314dc1f84c8f8626323a637c30718dd04660da811886fb0c4c1be4c838612320a193c30f064d33a625e8002852b011c14a41c9836a07221e2c483078908060dc8200840b06e410242038372080a61bc313186d112623f844887030c4c1c0437b86260dea1bcc31306f131160dd8c44877f120c1df43bd89060ef21e1c48307850fa618a83e883cb06dc0f241e1836e07820f3c1b703cd081e0dc820684af06ec12b425b8376096a1f5c31507d5077e0db81de86830c441a04429890210a2213c481084d1096240842484bf06ec12f42598376096212ec1bb04b908260dc820886870c441a1433f86220cfa19dc31106750cf6188833c86ff0c4c1bf43ef862a0fba210c4810841108e240842288a311fc228444d88fe1132225c47f0895113e23f844e99b30c446744ccf862a333a65dc1b9197512ae2558cd8994f130c6534cb5836a32d2635c48118d505ee0dd817a99a700ec669810e99e704e4678c6390bb3194c2ec45ef899e0792249c6530bdd07360ef81e10016124c0e64cef8a7e33b618f86170c9d2ba60708bb095cb2b945744ceb845e024c10245ed8bee17b2674c06509b20d0a18fc307063d339e009849903953256250801b03c52eae1e98c9495cf2b9c1fb8411081a2c7a573cae7080a10045904ae7965e106460d43ed862a0fb2572cae515ce10645d54ae5880a10045724ce5836a133c627800b03c9141e2028c1c887f0f8421f43298b020b8a01fc03f0651141628385050959338e0d08463090d32be2628cae99c32c9c61283f9183d337e59d8c29080630c25d8c307006a041c658831e87db14dc1f64baf8902157419a842695d32ba45d88403175d0fb607b83ec99bb0c4c27a84ac99b701040414cd98942006c0f2432b808a0caa66bc0ed07dd3356009801b00f1334e00b807899a301640f24ccf88fe12041f44ccd89ae134c2db424d83660932665c31501da0fb2664c58105c9331e18a83ec998b06dc26781e0998702fc1154cc1834e11cc65e4cbf8b020b9a65ec14902ed32ee27a8099040d144e289850f09590c6e183831a99731e6c0508838951b2a3409a813115112a36559812f15192ef65248aeb02622ef265bc03109620c8230bc6330c2d32d6262804b039932ce28e85b6838f010c0e34cb18c32175630685d4995f012c0e54c4789b2311a653c1b50532329a656c307072612c418e4cab8af616da654c5670b6d17fe32a85fe994f011c0e64ca5818e037a651cca3096e12cc6154ca396fe12bc5c043f181ee0fc2650c5c90c25327e216843110153276016831c99370c4402f80cd0685326621684311035325e048837a992b0f6c1e687a68bef19942fb4c938c6e176e32e85da8af715f42bd84ac817713b428b40b7816e003405d41e3836e078a1bec09106f9311e0db8c46992315fc23885a08783120c06683c0991f02441bf4c8d897e322e02181ca991314142db4c8788fe162c2db417b8a6e03dc12d417982f2061c0bd4c8584ea106407081089907131c029832e8b93195c2e44c8196d2300463fc21917d131f606c807898f72fa425f8b690432300263cc5c10c2131de1ca8ab298eb02cc0b3816b033531ce24d8495040931c62af812b057d188631086550c2131be25a803508320c82195c3ab065531b620280e3021131ae2af812b084931a60d08185090e177c33286348bcb17942e9c6410ba5319e2b085b6864f01141934c6586ce020208cc4bf0391044e08c800f0225020e04780b28103020c005808098c715942db4c5986263162630cc5b021d316627a809906f9000e187836306510006001800118b1317e047822d04093176087801d18b6036c0594c5b81d2039c0cd43c18a2a0f025a9c21316a5310e0dd829318853166291824c98af120c1e04c55845a090a311c51909c9187632a86208c370c3c19545c18b82186a2e1c6230b86187214ac1b5052a071a629c30f065131460758116839706d40e545eb8caa17aa627c1b5097e072a0e7c1b5039d31360da84bf039d312e0928129004d31260938123004d311e03281e48307060c0c0857705b2165c30386650cb1311614580eb04b5310e075852d04b531060c4818f02ed2d5e0c5819102ed098e1318c4118862de41328bda84c72d5c13d826304ee2d82621c26904fe2d62620cc4116af310c137828516ad310e5b7826b17a131065b18bcf04e62fba61fc3db0f3530f61ea87a2986f011461b4c3b8082045a61cc307081e0c6a61bc3a70655) (ReplayFast.packedGroup 6 0x199606386649b8700dc18e40b9808a0e9c05c4dc1896a0d5c18f43378952129c6258027066e109a6dfc37301920efa302c55f0c09132e26484cb0b6d35762678d5c8f3b36fc3ce4c179b820d541a78c169b8329f41a38a749b7f0f641eb83c90f5d36f623783ee80bf017c0cd4dbb87a20f641e487a69b730f641eb83d10f55239e6dc88e7086a201a6dcc433086e206a6dbcdb715fa09ac56d4db7850609b45ae4db5886621626d9c53104b91aa624180c703351a9e35386a9095929465188a5104d629aa6d8c50d095936be04782069b5b069c0578ca49b5706a41824da587f210442078da513a935c66b8893a933327ac6bc89989b53148c1264da7851209d44b340e5883a03926d2cd6f139924ce10789329b4721fc1e688889b4336844b3828313393686138826d12d5367e47d83cf0f6d35ee2608d7a9b07130c6c14d9d8986072a6cdc59f08f1362e24084831b15361e24084831b0d36661ad8d889b2f1f5421687d2839700f40e54d5581c60fe46aa47a3852e1e8a66cc431118124562408483123e336448a4d6b8902120c6b5481f8516207a6cac0eb00820452684c0371a1123fe047820491f323e423088fe9b27016401c8c7c9a7b01146294043808634f26c8c01d001a04426c7cca713f9265e10d820d132d363613081149aff0edc6bf458f82ae163a6c5c96319b225ba6c4c4810875361e4c08cd91391361607689cc9313262466c89dc9b070a5c0e44d818752325a6bfc053098e0cb26beccf3090d35ee2d7847f0756167c23a4107820e1862425c47f1096116c4854d7988fe120c323c09909ea0e02186c52d04b904161d28378805f00bc071830d08060414323458f8b1e11e26bbc01501650dee06983b70ed50de623f848306f60de400684950c3535d6240847f07e1207e075811488cb119422d8469103d34060608d00902312042418811079a2072082ccb1020935ce1fa893f01db120423f80ec9ae3100449f4d6f8a56333a076c0ed07d535b649f893507e30c541f84d6b927a3364498433d80b60cf2423c84b0f8b1164423464f8b16054c1734001896a192c32785ff0c2e000418f446588ca1f1264ec1871939356e2678d5a944f08345274a11942209cc13a8a0e942328441448a269ad3133419f4d67842e29ba6b2c5ad0891358e2bf84489ac315742564d5f893a078a042c0850309357611681e2871f021c273838e9ab70acc0f244678b02167a1c7c38f055d041e2ea810683af157c2334009835e07540eb80089ab312ec2a74d5781da04420edc5eb03b5355609981068b87170c1574d538a56331a001c4bb000517a60d685e906393546016831f194201ca6a7c63d0a7d2ba620c8ae89a9b014403a4d4b8016005c08a4d099a1206b26a4c4eb055d351e06081849a8b04d403a4d4380b60d02260c4c10655350607b853704bd34fe25e80450c3533a60248ce89a7b130c0e54d3b808e313a61dc16f18751496266834081cb149407283e29a7303b408a403f86ca12f401f4cd78a56335a3d1c03d0986073a3cec7a307b60f343ce47a38f460f3c4704d3787ca10a2298c5350a61165e2bb8596888304f42204177815e069c0bb444d82a6162c22645a98b7616a269ac0c3018a009a699c55102420ac267ec2fb03ee33f2698c7d909f21f5a697c469111534b625c831e82c304fc179816119f9094e624802704a60afa63aca6302622c2a3e4c1a10282116c63a848685fb068417e459989f21662233c12b0851119622c87c88277068c09d40f5828a05c2078c0f501e2066a22bc46508ce115c4264d2b8292066a227c14905cd0dd60a58375089d344e102850d1a2534a628a80cd0785349e02481149a4b07dc17582471769348e1e383d507a21e722bcc149199105460a8815319ea0b9a17ec13f0af2116c16c816185fa0582690c0390165347e2ba85968c7f03ac12b46058256109a2d4c4870c7e1652225c6050b51060e0fb818286ef0c54189844a82a30ddc0a8844e8bbb14f40808b3a85fb177430542d7808202ca08dc2fd0c0e171416b811b048a0afa68ec191089d346e62d81149a33304458b8419180d345e01d805580aa01e268ac63f090d344e27a8c569a230ccc1df4d0f94de2e9c0f58b769a1b00ec08a4d0b8986072267ac205040213d467a4c73989a07240068c728c6318c431b4d098bd20c7a67dc13f19f5051e0a28147004d33ee1798cfa9a0f052c0bb4d05829232fa681c55b0b6d14c629885b69a03140c1144cff808e073a67ec13f19f715dc16c45e98bd2186267cc58b08a133de007825a99eb054c2274cef9556086c5e54ce1899e01640f14cc3899e078a65bc14b089d32760c880de99130dbc1e041838aee165c0c186590bee08a2642c331078616c42134c759926058205cc0910171317e2df861082e703e40b9443f828215d421f422b8a0608aa62ec4cf19a130e624385970c7f18fc31b4667815e05ca2efc0471899015602a80570335002600485de8ccb14241e14663807202cc00a80788cbb12d4677465b83a62d0232bc331084d195601e8c4c8ca716ec23484868ca3010462e464d808231d22f7c1b70bdd19265738ce08c8f0e8465b463b8afa3222319c3011985183e1838c9c86db00d4642432f8372317a114c30104510c2e184832e85630bfc15841db835e076a0ecc1af03b108ae180822a855f)) (q (ReplayFast.packedGroup 6 0x15fc2284e758a1237fa68ec3bd077e16b468e4cf982a633e2739c5830b0e12b2738c0c707850cee266833a9a8713346a146278022008c088461f8c4e187a6b0c55b1ac139be00b8110816b024405a4e6d82de0b5a70bc0d918c9348e02c8d5c8117022c0488c56807b00f403f461b897a186a5d7c30f06462eba46cce171a460f3c46c4e6b8a8a15242884e698ab216da733c1bf09f22db2732c4df09b612b2731c77d00da1f2a730c7dd00d61e3272fc07100de1d9a213c55d084d397629882588a5f14cc29785b68f371fec3cd806b10d5149e29485270b6d08ae060822a9cb7063418249b5936a066a2aac5550aa612b2728c2d51b5515ee26e84e10af5393e1988d289c9b371406f42b183a60ac2717c557084d0f9e1f384509a8f01142f2c4bd18a5135626a85b6835b13146294103836e08e2019c033035a1794081405b80b601f269bc4df09b615ea2afc4cd06c2139226cc02d1a8d11c62bf84708257157c095406589b20192565c1251a6d0dd62c38374957f2afc5654c1998320e4c1cd8ab098332fdc1ca8ab6969f086c5a54aa9952638ba553c44302a92a6654c821b042a2d3a54ccaa9041e2a62549ca93154d2b2e565838b072a3062565cac5070a2b2a549c21d042608645494aa79c9a2a5c1078aa69c9b086c728451787ae0f441e488ea8993132428b4deb8c922b9c20783f5166517a625c80370bd133b65488211167d2e1e5c38ade8a8712d401a841919da150a0bec17d07a6393a677ccef1c99134e26981e0903b37ac40c842d103937ae21a8dea9cb3132472bc4bf09c9395610b8aac97430b547214a45948a2db472a8a34948b2e8472a81e914892e8653181eb174139560f781ed1691394e5b68ab7041a2f02728c215043a2d32502ce51140933be6778b51042a2a6a0bec17d1105394610a821b14492afe1c4839b07262afa727c3cd10f139365e58acd041a2e22725c86d079a21d2724ccb71009389e71388dc9a9302246a44e4787f2102c6184e45882210241fb8b30953f085c1058a9e9c8706ac18248e991e20f3447446e98d2610c43744e2596062c342008b0897ff0a8c712829c97f3134c0f14bf389a608d40f14b93805a1972541ca830832100c5ff4a8397f210145f94a7b9742083c5c94a2194f6285c50c8401144129ee53d841908062a0a53dca7b080a29ca5c3c403170d39061c98e0c9c7f14842a04e3d8c420aba71dc8e5079a237a71cc3c710d92e7652f8b6903d62e72647c50d191e3852470c3c711c12816502820f1401289e5068a27146933be1078cee9c6f10c44074e3595b604bc5b443b9877202ea719c20b181d386601a84190cb914de29b8e18896712cc0d64e318962328a524ca49041e28a25ddcbbb041e2d92680c4ef0a2d17ee30485fb1a0138be55e8bc7041a2dda716c83d086a1f021f5c0f107d5384e0fb8d00825316c426881291c2538ae5988401164538a61db873c9c4f0f3446c4e2581d60442320c6410a35388e0988b009c43152c2b84e1f815202b46244e1d8312065406f4e1b86220c3c1b445b58b5a05342da82e89bcf13446f34baf975e12b2301c5fb0c05386607b83ee9c2f348c6dd879a9c1f28c41a78b829c07383c39e83d10e8532de1eb8e0294ab11a465b45b58b6a03bc52a4e15818e0efa033c0c500cd384e268833a97a309b45e84e1197de2c0413a8bce9bdb37cc6f64e0b81d6382a707c3c9078e1cea705ce0b1a6938362588ca09c17129c12d408d811a022c0cd4e09808a02ca703c48514653816277820498d3025c0cd415f81fa11ac2dd843502bd050622d814118d1015e02b812c917713e427d88ba9c070f343fe4e018b5a167a6fcc5bb1bf137fe26484e488bb127c2518516827f04fc22e4dfd857e0af409381e29b830b8c6e082e49bf716ec07d846902bd37e60d1843501fe11846be4df7836e06ec15e4db189de23fa0afc19f090e18e431b85d90bb6057c09c45118a2236c26fac041022104a6212842102520cfa6f9c315062210826f8c1bb062a14dc2564cf3850e2e2a671c435034603f46798ce29bdb312c2134dd7884e37b42104d158126081265bcd150b2d058e07e816288e311c465b40cf803a005c0674d338242107a419cdd71a6620ca6ebc0fb01fa230a699c0ff109105960b28dd688970bfc2a8844b1a6537be2dd8461090d37b609283ee8587063c1614deb886224126f4c0370641379e198851694ab03cc0cd412b82560b02508c037035905fe07883ee82fb0f1c43e4165837a2844510827114a9058e0b1817d02c9057e0bf815e9bcb22fc1e787948f0b1e241e687849bc701840f24de18fae10d44444dcf9b9e2dfc1ca8a9c9bbf23c427c88f29bbb37741ac835314593776518835516f9376e0a982e880cb01940f14dd9809e32826ebca11146d1ebe3d783c70f55234e08f811d11a537561028dd3801a005403f4d77801635da5bdcdd316f628b41a48a2e96f70d441ab8b7a9ba728c45be834b17053746075825a994300b46504d6986c2016c6b44ca180e632843074cf799ee0b926e7c39307362a626e6c08f0169372e0d381709b9303846d44dc7802a08126e0c09704090cde2ad83368b3316e42cc41518b1605422eec46b0bb9351e2068dc088bb0c046a3443f88ba10fa0e6c1b50399370e25c8dc29a6f156c69b437588de0dd26e2c03d189d) (ReplayFast.packedGroup 6 0xf6c35546838d0608f41e28a1694ef061c1824683847a0f1434183cd0d1929ce336866f19c61a1250cc49909421392344c46308aa19bc1bb8688942f0f3c1ed875093f70c4c18a8d628d7f11a423086c480f71b1403d86be93df10e44eec5571be521b605983ae878b14541888313019a0f1240dc18f031205d240bc18b0471203e6168c21080230ca3fcc69118262f141078b748d231a445a98b8c8fdf0c3c18a8c2d1842100c59a4691841608645e6407b8d220d1400d830f002619bc03d806d0fde1fe453b840314391fe61ff83fb142d1fbe187831514322a0420a8a7286ef052c1bb47db8a120ef23e3c4310f8e155c3aa47c7885610c46f987548a670a145ae412785a6156415f82bd032e049c5f985b687d314cc1f447c38f860a1411147c38f862b7c1378ad48f8709b41438b60888f16dc22382ac8cc30f34436465f84fe09dc608464590661f1c08087e68c870f3c44140f781ee31aa1f2c12507c919062a28549095917ce68c85f3161e103458e45f3881e104460545f1964e102459145ed8bda2cdc2068b3c8bdb103c20c8c348b4b0814100859989e60b92212c39500620c721f2c55708490cd61888335024a10941f284ac8b2f0e141ca8ac88afb12e46844563879e204a28dc1351a9913de02781ed1a890dfe278844506fd124e26f855485b3026427a8204855b14bc1f7422984e60a141448af68447088c138828317b5088e58e826b15fd087e24a84a30a9d07d62408d0283e714c412f41f1818e32141988e1d06d20e9c70a41df845a357c1974181831e0b92017c181103200bc3b684e313b907362a5859e830300bc16c414d8b02168207ac4f9014707cc68f402f835639fc11d87d30fc603d440d81bf005e1f0c17a80a303ea06ac3ed81f70ff232fc1948305029a0b4c12d87ef093e125c0e981e103922d0a07ac1810fa61f8c0df802f0f860be40d581df058a0b4c3f780f5039a074c0f840f589f216e43f1802f0f860be407a80a303ea165c68f87f90c9e205a0f8c4f90cbe196433084930bee17d40f8822b044601a4407809d1949077e11d87db0a0200bc27c85b90f861f8c17c80f50226077c0f9c6410cc1077e27c87d30fc606fc2cc811915ba0a0473340a3814606ac1698304838b0cc470a40a38146060612088188147028c40d87ef035639fc3f187d3058e06fc0ef81810b4e07340e981c50bda07ca0efc1ab1cfe1f8c12282470ff216046648329060a064c04b823b1c0a16dc2b1859e83031f4c3f781ab1cfe1f8c1638181039b08ec3ed41818a02074c15681c481eb00bc23487c28147090440c84f90b721fbc3e9823b0fb6074c28081c50bee190c28d402f8146206411e8181101639443f187d3037e087c40d82f70fb609043b681a91cfa36ac3f781d309ee00bc0e38cc5168500be0178a93168607840ef849d1b8d00be0ab8295196a31340e48229039a05e407a8ae31746003424a8497098605245508ba91b7a095c0178205042a09d45db44f78fa61f6c3f781d30fc606fc27b857d039a2e9a2beca971686077c02c80d3145513de3f187d3037e071c5bb40a39ca21f8c10f881b0fa615f4405818109ee08ec3b682f7037e028c5bb81c7157915f62be83cd101d15f63e98e510fc6087c40d83db0eda36b432a82f709f206fc5bb42d987b61db20c0c1a9060a060472887e28303087c40d84fd0fa61f6c16c87f903ee060440c824107aa1db216cc7d3037e087c40d82f704c213f40d4814916ee08a614a81c702e1087e0d483051ca21f8c2be876d0476090440c89ef13f5060628081bf05d6087c2f885f30bee181c322822903020b642d2851a93df1f4c0df87db08e602bc0bb8cc1188205e40c989f9052a27ba2bece510fc606a454e823d0fb61f4c0df83d5101611cc65e85a30b4215f41018d0b13dd05fe066852f02fd2a761ed8818953311cc2d149fb87a6202a4fcc201012631a24f7cd050ff2279e17581f716990ab630182ac93bb0f643ff49d1950638924e1c9c315a20e4c563439987320e5c56249c3872a0e6c61549a7953a082c55641ad872606b24c4c21d152925de1cd83931581257627d84fd1219250e1db8e3c820706e408149278c0a019409545cf8ab20afa2dfca9917922dfc1068ac48367323472641ad872a0e44567409f93f225dc25f85cf13a226240d689430062269c49385bf0c32175462781c9008e09846ca895d17be06cc04f8108934f27e46e289768b7f173c4e881ad128600c44c489f912ee12fc2df860f063612d46ca89fb1ade33fc4f74989872a279c4a145cf93f232bc4bb45bf868a27e44bb89dd009627420d9cd9504c20c1c5ef81b313f631bc30c85d50212056c4e141b397be09844fc89770522269c4e181b302b604242e785bf131237144934d9593f225dc6ca89fb053235bc4f7c95d080627ba0d6c9f9191a25da025c04b03593a0e240848306ba0cea4f3c47f09060e0c1c28c9713cd365620c84011b2a25724c4c4810906013c028898893bb120c1a3835513ba35a44934e3d870a38f46e14d9581da27ba4fcc9c3043227e25efc0e301c2269c6ba89ee95f72f7c57f840115f52f7e20c840317bd32f62bc8149197a36540ba4e818aae108273fc2d5060939f61698daa9cf3054c67c83ed1cf139ee0a98e798b160b9232bc5570872195a73bc169022111c6238811288a3))) (q (q (ReplayFast.packedGroup 6 0x385439e89ef02761d242298455022e1d320b2c3d7003504ee00d831106260f341ed8755028204ec33b868482831d2c54b86868277006c2de807b0d4a068c08f80ff1af90486353873e822f0c4c4fd837706223474130801b094e009424c8013022e153c1e687490d8617743a940218932004c0e784a7004a0b4c2b6825b19aa059200dc12109c6048409d80210036090433f401b80361a94009824100fa097a090ca1902820484395413b8542138c15d82a102431a944f7823f004201ec3ae86ab0aa2048409d86830bae1c0c30082b085770a840a084e30e550a86068802100360504009807d05760a8439142bb8026006c068807d047e00840a084a103ca01ec16082bb147a074c1e242bb8d4a004c00d80d100fa0aec25081e5094e009424c856d0d061c0416a81d304b6073c3868a47144609cc51d42c18042004c00d80d100fa0a86352825f857601ec18783110ade107a11fc02102821bcc36d823f0ce60b0437083cb04bd08fe17f807b0d4a0c44332823f0dc61b4c06082a113de1bac34a811f0aa204ec0d186e70bae176431585c50c72277409e8def0dde114437b42a18622199437186a50036004c03f82bb0ade0a821d8c4530d1100860348021058210f454b84e30ea20ec41e387468763138c35586a50576068c4f7814111a61d6403d8025061e004c18a85690ade2a0c4e88139022217641d886391bde1d8221ec4e30d5601ac34642c189c61bca010c141087a10fc50c8021069e0b02010c01b0942079411f807b0042129437087230e02074c673820514f62d0221fc6a500d215bc15d443d887e1a5421e86a082cb00941878013062a045451081650e2910fe21f867f00d61b8221fc07100da19ca0a0c2d3028110f6037866c883f29641a38a5a858301ec187831106aa2fc2150c07b06220c4c52d83b714b90506341814083af292453141d18d4a1a0c399407b80f607441a28a1880f701ec12081d70cd9097e3ed86e283af074403d87db07961a8a0e8ca7500f61a84271807b142e19b203dc07b058a129c01284a103a209740eb85590d0637f20e8c07b004a129c160825f0d4a074415d82c50026339c6d581110ad20a82160c683058a05020f3c1890609074600d801300fe074406c84e3062207441898e15061e0c4c55f83af0e8507460e886830f8d075e0eb86d705921b6a0ebc2cd05961c220e8c68304860b143ed8021061e004c1898dab10da380a05fca05144d01ee1628683060a06ac0e8814100f619cc05f86d282830c140c48c95033901ee0e882c50d0629fc6d5807b0d8a1bf4392811d062a0c4c67c86f70d4a050437741d1858a1a0c6d5807b060a06241658c950e4a06762ac82c0830316ec243407b858a29fc18a831319f21a94012830f002604440eb87ef08f210f403d80fd16622c8c200856919bd01ee35280250026044453f8315062633e423c843d060a06ac0ce86830d9e1acc364807b0cde37bc21c86390c6a1b1c31685f707c2047c20f85a70aa218cc35d81d10301075e1628a7f0d060c541898cf90622079c0eb843f01fe0b3401280130222129c24c854f0042129410281cf0dee0c3c1888313062a14f45938b2d16522bcc5c384eb01120d1c4a1443f8e3e1adc38c843f0e2d079e25382c514fe12642a7802500260444341801b061e128418a825b03ce2b9439782c9054e1adc57d80fd15f11cbe253802504b60b1453f84990a9e004c088872f0d761c2429e80fd15fe09940e78ade94ff1a0c01084a50b020c140c3820505cd29f654b874894eb0b1472147ef88aa118c364407b804a004c088807a8e871fbc3a14a11953e33b24eec3e11a651fbe1e687468e7f19fc1e783db0e7a1f6c39f47558cda2a5c35146a786220c4c1e68e150e791a9635286a708562772353c755094e126425284a10d4d1f1e27182428d4b10b43e386a48d4f10d4353475b8ab215c23abc1930b6d1cee10d8b72887b0c3c18a843d0fde0ffc20a8c1a8d7f086c559443d861e0c4c18a8b2116562cbc59a843d07f61afa399c021094a081467382bb19de036466a46218972284215ec55905790e3e1a383b7084a18841c7471182920b8235fc75713f60ddc35f875a8cef38543a44597850a0a0c59c41418b7605022bcc67709572a5c38843c58d061c0215dc30f0622305c1e2418184a20af415d85ab03010f163998e1b09320c3c18983c50e4612ac2bc8c8b075e165c39d45798932386c25084e50af21b8401084a50d4201ac33f823f0e0208140e98b97168a083c5d943c5878a15e61898a7f062229f470d8499094229d21e2c57919ce0b3c70d8ac50dc20c441898bfd17f62e7464a83c51c512b16370849909420c4418981ef170a2e0c53ac4e50fb638a2399c5791c360c3c53a86e1158a2fd40f78732958b0b44370830f09562eb40f5873399ce2df22bcce1b158a1c342538025158e2b24391825b16ba091c3998b7316ba09bc6db857917152b2670d8ac70e1a2b2470d86a1059a1b82564cac505a62da22bcc4a7004a1264009854f0af2045a563ce1b0e1a06fc3704ac58932004c0e74ac18b5615c254ecb39080630ba37ec2ff06021bf254bc31106263852228c313062a1142318c42b1bd5060e1788182887f11a40d085bb085a10fc31884868fb70c4418987da8d0708ec34143b1861e0c4c057847307612a061148222942f) (ReplayFast.packedGroup 6 0x4436e80790d3a01ac1e2407d803e01f40578023062501f60dd81b900420ca412087370e6a008c27d83f28047008c00f807f015e00840dd81b90652090407a82eb049601f203fc023003e008400c8011044e028c239817700fe3272051c1b503722a4c010802303760ca412080a30011089e0da81b91526008401181bb0652002411382410147028c07a4227803e0084011847302ee32741b283b28447031c62b40f58e6e0f4c39a407d8e360f4c387402381ea007c0048019036a06dc0dc8011004619c40fb82eb0cea0ac403c867903a62cfc03e8314804703d401182eb03f7092c36a4023803e03d400c8011049639f403c802305d61c1a011c00903ee0bac011869881eb007c0dd81b900420ca40048019036a06dc008867b049639f436e869d00f21c2c39081bf00d6074c51140b38c06089a051c1f70145008e00481b70372074c0358a38803f008c0dc81b5003e004405980f5041e0ba40dd81b900420ca41f940f5816600240fb81bb0372008419481b7036a2d0c00486dd03a6070c39040b3837606e401083290445008e07a81bb0372008419481b5003e004401180b307622a4c5564023837606e4010832903560c1436e8223001206dc0dc8b9503a6008a07ac1fb05de03d412081ab060a0b141248023837206d45a68023037e08a4087c24b0e0d008e0dc81b5169a06ec5da802300221b6416786d5021e09c4576424983720bbc0dd8bb5036e2e5400481d305521bc42de869319c61b920fdc1bb0372008419481fb0447092c12441fb801206dc0dc8b950d5a074c11486b881eb06e40da801f002202cc5498313014706d40dc8e5516a901be2dc80a2804303d4187806f001206d40db81b9004207ec27c83f30622074c15541fb804203d400481b5036e06e437a873903a607dc5ca8b9904322cfa010c0f5061e00240da81b70372008437a81d3083e03d41878021037606e438886cd05ea092c38e4021837606e417185730e22008415280090a0206d40db85b909f207ec11182ab9692082c5cc41fb80120c040dd81b7174e2f640e982ab0dda1ab42f0845f0cb2347a07ac009061e14040dd81b903f6008438882c30e4e1ae4396845f05f616e407a41fb861e01bc0fd872d06ee13e41f94229836a06dc0dc8b95169a07a41698bb883f701bc00481b5036e06e421e86f50e7207dc1148aa9172a2d340fd82e0887b01bc18784f907e608a6125822887e700240da81b703722aa45d38b77178e03640fb8a6f03d61b72187c06f048200240da81b90de21d7c1f981d30e520b0c39b81f705e22d340fd8aa905c307a406c830e858706ec0db81b905c60b842d582c287e706ec0da81b703720fcc39b87110d960bec20fcb951686083c5d343f3801206dc0dc81f705e22e521e5c1a91a0d01be004822500de090a1e2c1b50372292c515820f14dd0dde39682f10e410c560da81b70372288c1058a388447002418882fb03a61ae2037c4e300dd07ee0da81b703722e540f58b4c80fb06dc0dc820b043207ac5cc406f80fa07ec03786df00d61a7a037c07d03f601bc036869283f719c40fd867c80fb0c54008801900fa007c1bb80b304450ec635e80a10cf50dde0dd81b90e22004400c807d06ee1cc41ec867a86ef00240dc82f103ee292a18ac68f07b21d02189c1b503722aa2188c1bb03720bec17886dd0e221ab2187c2d314ad0ba60598aa8858307b45a2424b9ca206ec0da82d50c4e0a6a124c24905d60bd435e42498e160bbc35a422984521c2c178871c84530bdc17587388013002411e82290496002408183db0491092e004822902061a2c1e7874e84930f34340422984760022111c1b5037202fa0fdc06f00e219aa081c0cd0a2a040a0fccc1516ea09cc5eb40098da21a5c0e186fb0582088c37f86690596002416082d504521be2004c1bb036a06dc0dc8b63179e2ee40048b9a83870b4c0e0c1bb036e0af2004c1fb03f2092c12481c303820022160c2230dfe0b0417586f885830b540dd81b505821be414d8dab0c4d0b0611186ff05da36ac35842298da206fc11186ff037606d416986fb048e2d62111c1bb0372088c17081871cfd088e0dd81b90e221ac4254849b0df20ca41708705030e06440c982f904520b042a781bb036a088c5bc42c180223182114c6b10df20be40dd8023036a004434b810f01f608a456c402182a6008215dc50f04710ac61678daa8543004c69b8cb284bf16ac53b82e4847f004c64e80ab028d07462fa86088003148c000853e839f0b9417084f311fd05963f384f90fd105061ed879082772b9c32486311539045e60b8353022d048600985850b12399208bc359069a29c203dc40d07ee3072012c409080e0fcc60f4021837606e42c582e8803732740b84013822e006c03d81210b7a04ec4f780130dae1bac3738e51023e338c357401382ca07440108121003601ec012830f00260c5403581411ca204442b489d10d0a0f3453e414182ca04ec4f7801b0b7a048408b807b0e2e1c5408f8ce31b561ada010c01b0a32126425084e50042048400d85bd00f627bc1e683db0282047c0e78e511c8629ca0e7c1170af1008600d81d1022e0b5401083cd095505962b781d08277126425086230035048600d8121079a1d52090c3db0035045e08b8165003604841ed89ef0d0a0ec409d411780360f340b283110626)) (q (ReplayFast.packedGroup 6 0xd2e0fe896d0bc215a44b7897b069619c62e28e1888030a5c48981fd129219a42f0856919d225bc4bd896d0b8a10041a58b928c9335e410a89908c470b3c04f847f09063602304c6230ade192414b860912e915562aa89408c1327d410c89c086770d1419d860913b519ae1a2866a8cdf243c336c21b12510c2614b8913123a00dc184466b86760d3448f46498c460b54324466992e603b44a44667937e35d44ce46659b4a19944ea896107ea03b44f946659b4a10341fb8d8512a91926324865d83fa120446084310b5d192621a85ae8c8310b421a88008c7f238c21887fe864f0eac19346398b6635bc2b8462b802a39b2311c29712d226b410c89b684eb12d413a45f79256248c200891c852f0a5c72d45af83fa120426cc7e3085a1f9225bc0e101c617741c689f0852f323414b438792aa25641c6895e852f046414b8295031a064c0b882cf013e16bc23f8d9a86930b5408c430983fa247432e892a860f35d44c7426d860e0c244e441fd83fa15ac1c341fd8c8207f44bd89c7043227f20fec387069207f42b789c083fb0d24136899d0c8225ac144895301d6098468681fc84e301646ad41fd84e20fdc1a482cf013e0664240818d123607f44dd8e831af626f449c80df083a034c3d941fd870e0b4c1a4864112d60a244a9891b06ae136430885c104e20fdc136899d01d612dc130863f04b6127c0fe81e112fe17dc2fa804f1aa226f406887c7067507f62d7819305ce0b3c04f81fd047639b44e2821b12710f7e015804f03d601d21a4c2710c820a141ef896d08020a1c4a4826d12ce0e1c31c83490c22170431189631ab6002c3154349896a09b44b38261059e027c24184d9122600ec6b48c5112de05bc1a4892f00620c7a311c641050a0a1c31c827107be2524315842b001600ec311896f16f617d231cc3870ade25d2315c641050a0a1c4a4826d12ce03ac6c643df850a0a1c4a4826d12ce03ac1308d2684e31904138897313e60a144df427187be35bc07682708b4f35d44d543878c7209841c389b9135a0a1414389690bbe25422bdc01d040d0e1e31c847f090209b44cd83f113660e1c4a881930332065c0c68569136a0fe4130862b0caa15ec01743878c7209b44cd8261059e027c0758ca7187626dc4b4821b126d09b631c838704de09b413586490ad6169c4a846498c9225821c3c24504c20e1c08c8da0870f09141c3464993720a544bd43878c7226b44a98649070e0a544b546498c7215ac4d6464184c2046231cc2c51cb518ce4b9841d1b1509d613a8ae88c63148c25a8c6f1a9e1852316cc8d129118ae315862d12a209dc4a9462d84fa0a0c4d6462b92d2252413c896a8c4712042418622820f04cc01a81070c19189e0998bb08c4713341a14609869a0d3c492460387e227621c3c387138e09ac4d54601899e139219dc48109060cea2fdc9f10bea277a2fbc97f03d6246a084c035021232c418d45f5883a320a1c3c273050a2672138c47f090209c41f8838712b51786240848306be0cea2e2c5210a4617144b945dd890211fc4d183f113c5175e240847f13520fc44f845c59aea259a2d3cca712d115ee098813312310e7e1b18d88859f0e7c167457993460edc4d042cf859e15ec2bc884a8af7115423f846308c221322bcc2cf08fe11a43e2451f8a3e14842918ccf1349155610d89f48aa3003400e8114859f0e7c2298193059e05dc241855108aa116447e83cf0f71154623f84830aa20f3c47c45518f6a11843dd453d842a2592167c39f059d0e764bc8965042a24ba167c2cf08fe0e721d1cc9f101a10d4476439f88a616bc2d0439d873a118422a88f4872f0e5c4218459107d0e76479845911dd0e5e22d846911e90e1e4f9828912e509c61388961129209cc4a742719b4e26ac138897a86f3148429189cd1aea267a167c2cf072e0e1c4f442cf88fe120c64b8379059e274c1d1893a859f0e741cf894482ff1454241817e84bf14142b8420d94222e54550820d1685079e167825f03ce0afa289c1e70b9d144601c80548a0b15342a3824887c7038c20183e288a31144092842289ab054c2c5864f05ca0b64256c17b19f112ae2ab8570894f07dc2fd8cfc893711bc0a5849a894b22bc21688ac80bf018c02f44a189c21374124449b834e199a24ccb7904ea2d62249c0cb004d121e22c887288bf02bc6e54451884218142ad825a86fb0e9c1be8495186d10fe5428355184510f62bf859e815302a406f441f809234e20dbc4cf036e12ec633852709e60922204c4d109a9004e009864087e7004c24943e7802639ca1e2c0131ac1051e00981468763004c2bd438f802634da1bbc0130aa90c560098e6a8627004c73243118026387a187c0130a210ba60098d3484a7004c12942e18026144a161c0130a090ac60098caa8557004c624424b8026312a013c013004d092600984ac84530dbc111422786be13920fdc307084a00c462f414f9522085459f410f821e1a6c1668706821f0b2c163869880fb068403e407b881201ea07ac4b1071d028e6dd88d880ff053c1f3407d8b76295203ccc8f1ce1008e0dd8e0a80430be46fd401f8822391a00cc20f149900460088023001206ec0db81b9003207dc5ca8bb503a6091c0fd4019803e39f40088023001206d40dc86d903ee2d340df810e802306ec0dc8021065201f433d80230032) (ReplayFast.packedGroup 6 0x64c05189eb13c20e141db800513ee0d9c46f40a38052028c1c9838513d1028e2b48029000e100c24180031ad2064c01a81fd0636184430c85c10c52175405189e513ae35542fa80e51362260c13889a2814707f40148035000e100c0c9831b0c32175424180031ad2028c6aa80050ad626ba002c029000e100c01a819306361844314861d0b8210741db800507c5028e0148007080600d40c9831b0c2218742e085690906000c6b489db076e35fc6a489871a462652003c0850906000c6b48193005200d418b81fd014605642588cad0c22170430e818d01c235bc4ec89e3076e35fc2738005055e26140b0800718ba15a44d282b3061226cc6d2862681c306340148035032605646568611010a028c4f589f301c2169a0c6c159010a0dac311818d1332066610a8946831b188c6bc81591ade264c10a893e82b302140c689fc81c303840428483000635a44f083b7032607f42e085ff0c3a35fc002898d02b209320c6cd6f13e10016247848d000905860708483000635a44ec819303fa17042ff8d7f049a26140acc2a518b9028e0148393070a06cc4fe8d6f13c502160148293010a0e140d981590bb9021604281590bad021601484b5032600d420c831f0c22187424180031ad2120423f80850526028c0ac81610c4635b20b0c48108fe17746a48579076e180a0acc029032607f40cc40a3810a00a425a8193006a106418f86150c7a18642ea86110bfe07f416780a30a4609d4070836d049e15040cf8160814700a40c981fd031a150a002c2af000a0cb2042c21b042a028c0428159031b0a4c1364159805212d40c9803508320c7c30a863d000607f40d88540810b06bc01484b5032600d420c831f0c2a18f430c85d50c2217fc0c681fd0a4609d40708da906da0aa41278541033e0bfc0ea815919f607ec042860a852700a40c981fd0a423862051c215014509b62c88666836337142e240a3805212d40c9803508320c7c30a863d0c32175430885ff0906000c6b481fd014606c407a826d18ba0a946e485dd1af20c1c4c941b380520e541c98623128906360d9818d032600a401a829306361834637840306120a5c2b4897a861327dc6b789ec8527120c1c1817d09c60a4a168c029072625e2149c4831c7106ce0d986190baa0634014803503fa0a5c4bd8d6f0ad215ac4b989751aaa25a20d9c0031b8a06ca136c9831af225f20d9c1fd032600a40c68670836300a425a86150c7a18642ea819303fa028c4ec8d75134206662918e18832700a400181fd090211fc2418345068e0d4c0c9833d13b615a44f084b5083231bc3188615134218f41f889d90a4214fa0c6c029000607f424084830c42179c30b818d068a0d1c1a9833d13b6064c2b48c6f13c1064e241848100060d1419e8029068e0e4c4ef418d83fa00a431085e70c2e12e401a8cad084a17a44a283850c4627a2051c029083200d40fe82cf013e11fc636858f1c7d00ce7288478805300a40018033139e385c01989cf0326274c0d88199031a120c49d83af0436028c0d9896c83630d9c00141938c4624ec32489d2820b127c24b84e48067120c0018d69139209b4019866513aa0de40fe8105076e272c6bc899113a606c427484af03261974168853f18ba192c4c084c70921064e019842b0695041624084831c6e23da019c18d0ad60c12014c03f00070b3c04f800300522474184833b0982243a014c1050c120b142d98571005200dc0018609032607a448a8105124a00cc0fe8d6f12460fd469686110c3218a42ea80e51aaa245c48882930cb9064e0018029032619ba19dc0030cda00a2184c10506f5064e00182cf013e188c49081931af624720c9c003006600a40fe85e9071a24a2082c5691b1200cc00181fd12560d8c48e810501da35d4488851f1c310416001892b0066248c2fb8521061100ce1a28d89000619ac492400380660d146c480028067182401481ef0066000c24084830876138c0be40338c1200a40f781fd070617a401989d3043226ea019c39f000716cc30482c50ae2182401481ef03fa0b3c04f847f020a00cc00185690676273c2f4838308ee05bc2aa4003859e027c02484c100061552019c10500520b3c04f8193006613042b48554832712041a2843b067500ce167809f1ade182401481ef03fa06340c9847f07f212e42f4838308ee055c0b88623070e04bc25b803287f304142b489ce820b041421583590052182409a82c5059e027c6b781ef005607f42d9847f0b5e388423a83830bd20fe42608e83080213dc28d8d6b0436277a200c609005207bc01581fd0b9617242e985e30966257c6aa89f087f307f44e683f912aa172c2e98d54820b10ac1ac80290c1204d425d82c503de07f4167809f0b6611fc2d78e2108ea11e41c1816f0bd2041449d821713750fe627b851b1b0d041630482c5031a10ac2d782cf013e11fc2d98e2108f204340b7819918a6138c06f8de107b61d92014c609058a0a5c167809f0b6611fc489810512ea04d401489490cd20fe42d78e210a9a11e4086802f07ea25b47418c5309c625bc20e881087f304141bdc609058a0d2e2d9857080530a5c4898029020a25d41ac8609026a0b140fe84810c7225cc1fc8d550ba2172427b86331029041614b89130c120b3c04f8199031a120c200812f069636646bd810512de24bc06f837b12e1)))) (q (q (q (ReplayFast.packedGroup 6 0x10262d1843d08ed0bce66f84090a0e0a4a083c107002507d60fa803480fb0bcc03e405d80ba078a2aec0a70156009a086c10b021a009a2aac1a7015e037a0bbc177015e32722a1c54303de07b45a14543945607a451f4541942a2b8c0f58ad889e30e4c1cd8ab8869f13c41ac834f181914fe29682c2869b0d4c1a68bf088eb07bc0f48a40889b11341f684748a7b14742b382ae8a6334bc412423f802208fc0ba452f8b7630e21a1cc9d194a0d0a115c1d30455149e231846110510c461888e1c8a4711e41d944f789ee28d2290c455109913de27b8a4e89872ee45b1820f17d906d60da84c30a0a072228fc51f144a084c515451f841e086452542179552269c108821716a90ab654d82ad1575146e5528213155d14461aa84b889ef082c53744b786aa12da278ca69069a29aa25cc4b903d63762275ce33179513a60568026867b35fc1db833c811313ac04444e784262d8a044c089076e170c6bf44cb9782082c5f644b7809e07ac72044b59c1e0d641a68a2e840713cc101414f87f202fc0f781ed029e2912259ca8503de2e22154cc0f05522e22257c217156d127e10c821b155d12662b281b9055e07cc2798dae89231f342188870891f123c10e82111781123e5f6821517710fe672983f9042a2d3a1fcca95041e2a921f5cc010d7e2da219bc3f907d50bfe17f87d4866b0cdc19a8aca891b16242c284a0891712d425c8e311721122609d802e89070cfc59d44818b6215c223fc4b9194103de07b8c70884f1334213443f887e0d641a98a7888eb162c6ed44578efe0b243b2434380020d0a228c1af198d0dce1b98c56889720cc3228818889313e44724447856e00d2212c0f503c910760bd84508817105414944098526106466f41f583ea15741244403879a1eb2200c37b143e04cc54243f9951a27fc0998a0a87e303c466343eb951a281a1f1cd290c8d0e7e20c841718410cfe2078411081630a2138c271067d0e5e5d58396873b13c401a439787aa1eba1c6c5ed18450e1e5b28b6b082a2b5a1c2c18d1889073e04781cf04010e0651f8ae302622e921bdc135025e2cda1bccc011616102c602436d94d604bc58b436794ae388c5f4434b90a60bdc43b43478322062c0ba41db805a013c0ed41418282230a0edc0731942171c24481da867b187c1ee433b97de0a24580432185022de218fc0eb004d036e06d80d500510c6e18d831f0ece04043b1431f81fa03fc3b9431b8eda1e4407d877882470c3412c812303390c661f382b286130f9c224430781de04b217fc42f08621f32174c28918210b460c6825a859f14746ff42b389e20e02158c2df040d082616f8208855f048401a42ad84320aa610b8acc854b074c22542a185d2037a14cca8109322b62128c25107ae1e04738866084a321d43c483c91ce2220a0f3c25103cd0a5e66e83ae80c308b416c405d80c2017401440e180760382149c293052e2ccc2098b1e852f0fec1fe8b26852738ac59d405f80be0a3e147813502622b5a147ca290266283a02fce3514610006000805e80ab000402a4275800214420dbc001036d09c6000840884db0004150424f80023972126c001088d07f600082ac83f7000468d41f38002318a0efc00113f1075600081f2836700041f541b1800236ca046c001011906be000852e833700042934199800239a20cbc0010995064e0008cb2831b00042984161800234aa078c00101e105660008d16821300043264107800218ea07ac001199903b60008ca881cb000415840e38002319a070c00118c1028e0008c5a813f00043284035800216da014c0010335001e6cb84350862221a002c3c11a25000e22b83968003120c0018029000235a401a8005052e25bc07a89711af214f2002c035000616cc002800712f2195414a82990ae1021624582ae800b00144af4035800a000401a821b12bd00d6000821b000e00d44fa802900020e54042821b006212e419086110b82265c0768483000635a42fd8d231315021607680290002001c10b89c107ea26fa01ac483000635a4014834706a6276a003c0030902001a000c00500520c5c0008035125a03b46b98d71128215a44a34035800a00a400184830c4635a4042895912ae0e141a383b7006a370c30885c10c3a35fc6a4894b129a01640ef4035800a18b2003c367087500060008623000e00d4042c00300720b3c04f80d90c5631f201ac02909720014001848312b235a41c289571bd20d1c1db86110b8218746bf8d491296348c4a64007800a00a400384b1096a257c6c78978800f00a400184831ad2001c1a38084800f120c0018d690c4600a40038059191a0b444b7897106320edc308861d1a92077c4b240078906000c6b48035000e0216646896e806b32344b140078c46323401482d112e20c6463c8d7e80030014014800303fa065c2d98483125a001c49782950caa35a449b8ca7051e24f44a382bf126a0d1c25a8c5d12620a9c0004007928a086449c4005800a35e43118007132e24cc4a24007800e00143118d790739001e04285690052001c2018035032600140d9831b0c2218a407181fd0212188c24180031ad2195414880a302b624d44a080e51279028e00180850f4615a400281b3000e038c0148403032607f44e0810713590216002862306d602144cc819913f9001600380290806021424180031ad2) (ReplayFast.packedGroup 6 0x233a08dc1bf1a160a3c041cdab022501b6041811b0242046c03681190106066c3108626823701b408c84811582020c0cd811b055a048c09482410c7504a61eb87e6824701c41658123048206641ec878a824728c423a85c90966086c1078a0b065e293208dc06d02321204560819b0c4e00d40cc864880db020c08d806d02430f643be824107ae216a036c11b010601b40cd411b8106066c1c7824d0022342c25d8561090e136c321812901ca14a46ac4083833602f42ac80830ae102f63168615058e0b343f540838236066c041853b097602f436f88530f9a0b240d1885f0242136c29f859b0695048622b8e430f0102f629d811b0232066c04184530c7202f400887dd0c5a14fc0d185730b36048445988a905e216a208dc19b02362b0424085710332155c316859d0921046e3198629017b066c0418e43002212ec2b0853b08a60b1c16687eb0ed2048c0d284db0a7e15cc2d685290b3604841f38249100e1fdc401839d05ee16ec0a185950cb2046c1e780bd18ae1ff20cdc19b039331ec0e48c80833709b4310819a84db066c1368ac10902046431e81bf085e10862ab803484db12d40cd424d837e0ab20cdc6290336093425584a4849b066c12685710aae1712126c19b023206fc514806b023206fc2408ac1086215c40cc855711961e8411d8cc50cb622620cdc24d0022158425d82cf04da066a0f5cc6b188e108421184d71bc5041e53081eb173d020e32581070106342c640824d0c52090421381bf0fba1e34035848514c1109e2428b6a849b342c6408561097637fc08284e5099e13343268433032e13b4126880509f2201c2bf87ff1bae102a126c28f0ca213342b084bb084e3a040928cd70a9e09342384651886a10c447144ed89da08640f58b9a8c9b342c3148c808c97020c08384b48c8b155c00344b59a1632043108d0b055a06fc31e42bd81ca066e0cd8d58820f020c08382bd071f342c31c80110c890af625a8083020e004431982c7059a1fac091838f0a7d048e25d8d0b1bfe04142728433100a038c26784f9057a201c2c081228c93155c2ce44b5896a0ab2322c643071f14a41c78d58885f10bc21b87e48c8715840c944b58106041c68581bf06b2381a094c4bb058639d42958129096918e6321863908e9190e51881ed168a18e625d8600886712ec27284cf14890ab621982ac890f12ec27284cd0969041e041853b0c62390c00881070f02214c3e681a50592217c25d845709b614fc1c7834b90ee0d2c243453f8976038c29f8126890f15cc1f384870b51115e1ed8874820f390c31c808300db390c318806d07b21d92036c5610022342c03684db020e12ec2a78529032501b625d8dff020a1394071854f099e16040918a51057a01b422b463d86b228a231dc3d90ecd18e61ec877c8c671f7421a88ac8c631884314c7cd086a21ba310c43708661f4a30ac7cd0592217a2cec2cd058e1fac21787f085830b04518434f869e0b24698434f90ca13e443340839c860464041834f0ae2155c2768c81094a397c6da44ed9452295c10c8a62869f0464560859d0c4215c42ab88e7000e0bdc0df8b62810718a456084811c86066431683050316061c2b885570aa6065c6d5811909da020c11e8cc50552027c6bb861506820d3a316c8a10fba0b2c429434f869e086425a4083833204642e48243055235dc21282391b5e33dc04144ed9c8618a42b88557094a0f64276462b950a29ac10c8a308c53046431385710aae001c20585d08c4f197c5b9827b17150cee19d8b628c472dac5f58219180918865b48be9050a300a12ec0ef04b9187e7218dab016d185e5578b6304362fb230aca4508021f2a290c46308c21482304c48d05c511161ca8c08880f101c19f439983220b9a179ccbb07810ace1d983af088a0aca156c4370fc50aa61548609055906b6178852e82db06b41cc8c2707362b0a0b4c2f3079a0f6c3d84055807605b40b480548c1b10e4302460b887238ba304c21d0e75180e0d784a0842f2a4c10b449d8762167a15dc49d19a20aea044caed15c62c440448b128203040407f87c08bff17fc142826b17b917fe5c0826f16b50a663e182988ba7103c1fa8b148443326448340a5814a08822b1c90708b2240a1f9c5d307b6158a179c7bd079e2402149c2f30526105c1f945fb805e10c444e44ed8ece10c43c940f38fce10c446340ef81e603bc014439d89da0e721e4ce49196e0f2440945f797561eac1e788ea8be30f541e987888bcf145c71345e3916a0f3445c45e19bca0f6c1e6878e8bbb215c1e6885a8baf0f1c45f45d5917a0f344614425833210922e9c76f079a1daa2e8c2cd005d170e2e182d884a7156412945cb893a125425182968b93127424a84e48b8b1ffc216880088ef10dc23b45c39a52316229cc5b10b5a14e418743fb87f630ba2dbc7a907b623c22d9c845079e1dea2d7c7850c860f6c3c245a7861e0f0a2c8c87d07b61e0a2c7c841079a20ea1cfc411073d02a606180a88b130684329451385a6144a241c3611a8501fe2c1807e84a737dc12941dd98e207746f8428385060a14586440d92ee308c1ca8acc880f101c206433f89060cfc2f844839842309420b8b20881b1034241457987ea103c5844507850a09bc5af440b8866190215fc2bf1bee0aaa1f9c3ff0816307a12fc4db07e6097a23bc4331015)) (q (ReplayFast.packedGroup 6 0x1c083824d189e003c69d84bf0022004c5608481053e0a9c72185710332090c1bb81ff03a90a9e7218305102e090a136c007020e09340098ce504da0a44289426d800e041c126875b19c9093610b824d024f29142a18127043a28040f68a90849b08b40e041e989f2066a0dbc3770ae1049e0f481ef0436280a091cd290485046e242811b146607a4521411b83de07b45a34109842608645a54107849a042400982bf020e32bc6278c8d05220034007826505820a3c2a382071cf60fbc2bc802e820f0afc25d8109000e004c2a581070866139409384cf09d9041e15f8013049a0a6c29681b700221284083808f01ee09b2083c107000e0afc0088013049a0a6c29684a1021e04245dd82ad020e137415f80130a9606dc12684bb002204247288e43054e090c6bb83e7046a1092083c007057e15840088013049a0a6c29684a1073a13742a581b7097604241ae81070982048c3118e5102360c2423242c195622f9c10e8bf6857f093400982a3189e0034646826501ee003c6578109091215c42ab8450857b07fc12142ad89da00bc2078ad6854f00bc23c846506f20e1c1078bbe851f13bc136c4f301c5048e306812284cb123c28d8ab684a701045ff424d9a76004c119c1b71ca208866fa8d9101d2039c06d82d68387132c5b641b7836e185c2578b6c824f18f440284f9100d04260848127191a070a093cd3b02130424147819b04320d9a083c32b020d04460328368821310d421b80070212049c08884330892239a093c435086210dc5608481022210844714111800e0444005804107f206dc6ae8a44822313740848435000e004c7288d570222049c1f28a45044207c627c881c83cb39445ff41dd809217920e4c22d1989041e242810716d5070e19b819b043a0d9a026c325015a01320dbc617093e26220cdc40118e9049e6c88111002e094c0f2411b9aa60fb4007801d002e0afc2f7410f96da29145f6820b178213bc0db4109802603ce71085ab039901b672887be800f18c400383db1bc1001e003806d0fae0f4c3e7406d886a21ec1e98de0800f01b407987d7000e0f343e840f380da10d40038da280db1d9421a8786800f07c4003401981aa027a009c01900da138427184dd01e6043c00986d50236158408480e5062a1772084c4e302361f2c271885b10ba13e420086d509ba042409381c2821304644288c4317c20a9c5d985ef198a378c1168233002a08ec0848cee82372b042cf885b0f96217427c80830801004e08780f300da137427184e10232006408d8561033636ac08980130d261f5c07283cd062a1f42009c4dd00be09f41328a1b15fa0dec0dd81c3041e004c2778aee833701b400c80f3021e046c271819b0fae1f6417b84f9181d066e2b084e109c6137408c819b1bee0484093c5611bee1384271812683370d3c5c4840104ca310c5f0411b8232189a087c0f3039103de1188e0481e700640cd811b00da137427184e10032043c0798545000e378407b81dd0d2609320eec2c9086a2182087c11b00da138c27081190032043c0ee87d7000e0f6c1e983cd0eca1f3c0f887d083bb138c09a81dd069e100451a8c4304ca294a0eec0f7000d043e56084810ae206642a985570dd20ddc0ee810f0fad0776164843110c5046e00c811b03371f2c21a88588237066c03684dd09c6138400c81dd0d261f5c08d8545049b043c009411b80da138c00c81dd0fae1a4c0cd800707b6046c11d876483bb066c2b0806d09ba138408c8019086a09346d586e50226209400980e500be03ec27781dd15d5093603684e30032378421a801911160bdc27c8bec83bb083c585419b803203ca087c3db07a60f343b287cf0fa20dc408740f38c8a15c200cc0f3023201b40e4812909c6390c121822d096605940f7801882cb2d441098b72828708ec6bb412988ea0b0208dc4dd09c613846ac821f024214ac6f38e80821f0c3c11140f380da138c079806d09c2137408d8561028604a408781dd0fce066c0a180f3023201b426e812903ba0594522812309b1077616584351149070e26e84e10241050e08d856100da1374270811901e60b1c1668129021e1fcc0a1854501ca0c3c1e687ec82871fcc0df81430fe904a608d81c300da138409481278b5a049c29682e10383390c121414385ee13e45bb412980da13840e184dd0241046e0798ac1090215c40cc8557023613641658431114d046e0cc8557058e0b343f8842d0ba103ce03684e301e6046c03681290d321f9c0a185490fc610b43f2855709ba066e07283cd062a1f820a1c11b025205940798d0b00da137452284d901ee048a094c0f31a16046c0368431086a04a42a285491b561c4c46081130aae03dc02f84dd0942039409184ef148a083c5de4129886a10c40798d0b023601b426e88c101ee048c4618a4509f2231207bc4e1038204ac4938c7101ee31ac0ee830d0a1e123407140f3823601b427185710aae03cc0948e4307b61d9a094c5710aae10d466c4123988e378c717411b80da138c036811b1a16390c12181bf0022138426e812104622d2c2738b6c8243158415e411b823606fc560848102322dbc01a85530aae00bc1fb841116ce332c56b411b837e046c5608481023228a40358121006a155c21884350f6504860df811b02321204560823b033200d46628557168210c421a85fb03a6) (ReplayFast.packedGroup 6 0x7f60fe859719e62b6a084c1a30211084658c8b75051230520fecb1705d22dca0b9c1fd02e622c20ebc3c100ca075a0cdcdb90335081e59a8c33080a30b2100c5571bd907fe06483c283fb0f5c1ec879483f3009c064837283eb2c3c0988a6683e312b412c41eb891a0b920f4cc5703a9079629385308337066c1e98c3c83b7179c1e988e083af0efc1de80cb17f107561cb85f6838706440c5817080f70ad415b807b0eae00a20dac4570f0106c61ec83d70f1106862f8859081930324249419b9b7230fc46e4199879a1dda0c2c50109fe213a0b9c3db0f1901fe03f82568137026c125416d96e22f4c1398c0a827b14d4227407b80520b7412e402580f600940b68413027905b601283fb184901ee407807b18520fd461841658b02093a0a7c14f03f1056e12c845d049d053e2838b8f04d62f920a1c143029e09bc299414f97c609ac5c5414398222f541398b72821f34a4623810e827b0ff460d4139812e0ac2099c4f305b615ec0ea4127824e0a041348af6824f2c741338bda81e703ac0d840e58bf217f42ec8185027204f40b940bf87262c6a05eca2103da2b92036c2db00d9027e28f84f6801f004415781b08007001c27180f31b56147400880070aca0abc00784e3000602f408c8035047a080c05f851d048200440038565055e003c26f84db01ca0c140c58569049e046413184e3000602f401a83e7016e027c23c83ad073a0c4c0d7829307b21e42007c0030a3a00440038565006a137c26d83e701ca15a47288133024e313c69d800f0a4611ec0b681fd052621ec46682cb005d04ae0d28180824f001c0998e510a3a00442b282af006a08f410184df09b60f9c07284e3028611ec0b6814f017e21aa079c12b0875000e28e8011000e15941578035047a080c001811907f214740038003023212640794003800e394409984df0022136c28e80070aca00d41f380e5028611ec00181268287137c00884db0aca00d41f380e50a4504ce7288569191a07fa05fc5bf06aa02fa094c82305f62212093cbeb156a0874602412184de0a1c57a411b87760eb2084c1a503421d8a04cc4f501320c640fa40f38386042426140758c8218fa036c4f30b19017e077825a80872bb454582151635004e0dc828f0a0a0482003c043195e001c1548043008a32bc0038013002204d402f8caf03c9017e25e8547051e128469e40438026010c0718007036a001c009804301c6323409a40438086001c009814300be0aa407981271a7601d46078acd08022cdc0ad806c80eb04cc698405f8026001c0218143191a01d4315805f191a18ac1aa807480bf017c1c1861e80bf04a413085e900be2e2203ac11b16f9017e0e08225026a04a4130802d0bd212c45b98b450c1e013c0ed861901a2173403a8e5119b6017a0a1cc0102ca050c5594165991a31fc5b44133866e08741b6412f80c6092c1834127824e04bc10e8a8503da2eca097ca6b03da2e92093ca0b03da2a8a08dc11b1845043e28a81328087010c0038013024e043c65782a8824f038c0da410f8026004412f84df09b6138c021800704c2049c6278d3b0016059408781170682155c2b8828f0369043e20684e3021e066c0cc81ed025e1f32087c01104be128c26f84db09c60a5c3fd810f066d049e20684a30482049c6778129052e21ac1ec87828087004c6468007026a3234008825f051e010a097ca8d06f604bc10a8aee836b06d40eb8bcb0422303a0ebc21d042a2f0a0dacaab159a084c55d419b950a282c10a8a4c83332e5c5d98215154505966468ab31802050e10e8be8826b04d42758219041e2f0a09ac1651711049e5fa8c77024d04ce066823880bf100410c805e824f297c5b48b9d17ea0d542f4411b8432301a087c241047a36ac16c83af1971038e1168d5d039200540f38200808736ac0ff4033843628a2003c0070026004412f80430ac2138c0718ca70a9a322c6578033073a0ebc08d8abf08ee1fea071c0070022004c021854d0a96158412f80e309c634f426d82410022064c1ce83e71ca211e41d680b681c70a3c10b4043800e15c427185530aae010c6578c4f1a76003c663813b091210dc31f4043800e138c2b88557026a1204560819909b600cc0098e5103fe04cc0934033800e004c01980e30086004412f828f04c9038e657857109c6136c6278d3b0aa6155c005800f0682331c09d834d0c7d00ce00382410022004c0a1854d0a8e0b0c2a584e309b6158412f80e311ce0e74147819b07ce0fe40eb86291a7a043c27e879b00660eb20cdc28f06b2075a0a1c01304660a8a09ac491086e0bfa099c23d03c1046e09a813303360cdc10e8a148003005400b8aa70001041e0058e6e800f001c00981b5191a0044079811b097615842a38107148a070417080e3054e023c14785050942081c26688e705b639ec6eb81f0820f004c08d8547097603cc00881b5191a133c124828f038208d407183e71ca2041c0038013044211e414d853703d607a4232869114da07bc5ba411b802606d46468107000e0a8c0a181ff02de046a0ffc2530545050e00981b509022b047288199028507a62188435026a04cc2b18a1c828717bc0a18cc4836b001c083824d189e003469d84bf002603cc008826d03fe15842a3829103820b84153828f036a128410384cd11ce39ec6eb840b103a07a401741ff84da))) (q (q (ReplayFast.packedGroup 6 0x32ec16c8e7b07c502766578b0e812b13cc0764043991a010c109821d150d01fe04e8011047606ac1208349007a17242b7809500fe0d6404f409d869208ec0d5809d0ade025204ec2411c7610d41e440958022090404a813480ff01fc102409580fe1724102406f869201ba03fc00d003a374c04782a080df01bc06e823b0356090404a809d007a0b542ee807f01be36c447f807b043e0a6203fc2d9032203540618ceb046e169422f83af0562087c0f28265088e01fa037c2c50482085c06a80d900de02742aa8095079a1f5c413888911220bec0af409d848205f204ac56b0476167c233820305d200441d8856b0b3d01be120809d00de221404a81311b062a640be406f80de0bdc06b406f8482220c27c809d0476061442780dd03562f1c0fb88690c9e0524440817508a601ba04ec24111061f4406e8823013a04a444284f9163603ec06bc2d510ad027611d884f0fa203741778095178e2c6c0fb80fb05190256120888301ba06ac27d84f910f2221404e8217056a32bc01e8d83075e037c04a80d6813b090444184f9110a13ec43c85bd0476213c3e880dd013a0364057882305de053443481f705fa22042b5843c829b02743278467029a0ca444084c10a6e1f240fa85d310fd04c63e881a30482220c2de823b109e085c06c809f013a03740be80af035a04c458d8af104162b720d6c823035a0bcc177c2ef05ea0a36434885708ce0a3419442f38f922f1c44081f705e506b64118129110a1f2423481ad11020bce327886885d315bc10b80d9013e04d41ac82411c950a0e500828314690b962d2821685c301441a8832c84bb128c12e419f89de067a16fc2b119e90b4623082d0850b16c414240e79b06039a16ec03d0aa902a601e80a8813306e404c425d895209720f5c01103d504ce2d6813285af004430440138976004a168c1a3086a060214dc3d305350b361e983c71089060e2dc8182836b1da41ed8804836306c40da42c784a611840b442c3803e081a128c363000d0846068825080c32cf458e821d151e323410c8ade80af0184197822d03ae015a0f8c1f301da001a03fccb504220a6423e8479074a05ec0f88cf900fd0b062ba84590a5d021630e85c100a20edc042832c8573198c00342b78006090a14bc16f0b45024e0498237056203b214ac3bd046e0efa0cfc2310991063644b81d3114901ee0c6807a8307140427c8182827f067c09f428f897e18020f0c1ef08fd03d62d580f503c10a1615b82d084fb0b4c3ad42758f3e0f5446d427187423832136c3570af9099e1ca80d30a21016e01e836100b508361b0808083fb00f463241df807a0202090c12117a22c320edc0110939049600883b10399042e1ec87a880f701ec02f40e981b209d2073cd9d000d01de01d8077021615bc07340dd85aa037407480d516ae044a074c2d50135037616a80dc803305bc00c40e78076038669c83e50229037601d81ab01d2044c40f811502de028c073823b052a0a5c10b409b807606ac0fd409783be0b7c04b84ef1b8101de16a8114808f0ac401a403b80760104023800d0016026c06e823b0356090413e833100ee085a06ec23b01ba0ac410b40dd8356329413840bb85660ebc05d80348137010411d8047001a090404d85c9040a085a06bc59f0566102204dc03b009215bc1b44077840a015e2798208807b090406c80571ad20d8424183390b9200f411d8dd5042d015e02b82d31b8a0364160826d00ae29d415c860507460faa02bc2c104da015c1d18057058209b400882b901ae090406e84bb0136169c0ed855700221284147807681bb0ae42558dc5041a098415c856b01ba38bc09282671a1a0a6206ec057058209b41d140579b8a08341308a750572037406b80d907d615ac0fe814301460384133823300ae0582106cba118ba09b416080d701b2090411d820d0b860efc13b426d94ea00fc06c8c19157e0b5411d865504d909a66e789c3050a09a204dc52b1d020e8a03bc2b901b201dc250839d01350b0601f80d91b8a08ec15fc26d075d0ae62b78e4281c708b40718c72856b11cc0bc41e18572078212cc2590b490ac6279820482cb38040b2859e852308cc02f81490b0a0a4417342af811e344a156c0af0037069c00d42a989a20ee2031c06302590a9e4ae8dde80db0634036803485370f1c47d42979a2a16640ef420989ba34040764097812e1d5c2798208821f0bcc087429191fe073c251805e8513122c651428786c6351a141c21d145509fe1e2842881df03bc13f428186a60d6453341178a4a045a13fc05f08ba0b42106c855112a228c0e9820c84fb13341a142778bc60f4c2eb42738712352202ac05519a509be0a7839102d90446670811084db0b6410b426b990e0adc73d426989e2111455e42678c0a10720b6c5ff02d9099617a82f7105106b62bb81ac83ff002c00b81fe8137026c717425f8856101a0edc51703b503a60748e768197032c688423789de08da0ddc1bb063d097624b8334847f069c11f425b8a42211a12cc0f70495094e6cf83db080507e628a81f903ff0ccc0ff409b831e065404d41998b660f6c0cc85b2849b08c4121413d81d6374409e8256849704cc01a4237846e3452124c24b049209341908ad8849b09ec13c8ade84970cec1418b6f050e2b5a124c27d04ee09fc58e4127824e3842119c0ef04ad) (ReplayFast.packedGroup 6 0x90403f4097830e025a055c345022d029e08181f8806f00dc730885280f3029c05580c70356193c0b0871100f20aac09740d189c6077a067c12303a9023e0478e08816b02d4141821b1acd0256277809481930e342f68b25082230aa04ec03d1949022e10080748027004c2b8407f8a161424067405f99e2060200cc349000b006411d807f05b2031c15780051ba6035a00cc1df00fe031c0d58241020a0b4c16a805f0ad6035c6a3856f04760064045822301da04d424287f907520dfa00cc2410b5a167c1718135013a12143fc80190532224c45988b1030622a2038c77100e21e9205fc3bd019203ac29c409b84920a8c0b940918022336c047816702d606ec01381cf045e028a030c27b04f2018203dc5870b06128202dc03f04a1013e41980398226005201bce5f1cc500d6130807b049100c60378e428007000c5818031151200fc143800680632c2c01b8003195e2c0a001cb0b072600d450983550962183c30880030a320c5c04d8ad7189e323425f80bf001a2a240188215160a2bac0278043033e2c1c2e182b303e100d600183930a3200f401a8dc504862b5c6e186110b8218740688a890072016c5828091160e35fc1db8ae104e608b45754091812236ac69040d19b8a00da001c00315122c2c6468ad701370864580400380062bac10a8b0a8007026c0688a1301a60d541ca8317097e038c0038c4f15c2000c006803101ee2c14021833d160e32ec323858b03e503466e2809b961600de10d8ad680631334113402d806200b401b8a0080bb38b406c877501be034442086c105aa0b4c0d5882f106e20841eb8839007a026c11d8ca5105601740e381d3037e15bc5a240df9c861dd406cc0d107b62102068c2410eea138c1ec8838818704645bb40bf9b8a001a05aca0d14020864504409d885610fc6ee82190501026e166858e8127001c01e8242811300f400340878ad636aa02bc25f067e037c02b8b34810b09d41e8810a80f701ec14c4073917622e427e88c880bb017426981fe809f021c1c58084809b0bd400a402b989e0a8a011c03d0099006e027883c801300f40158ba11c8639f400485df038e006a004cba1047600240398d4b0aa2026c01d814701aa008c17240738482227c15683d3113500ae5d0823b112e00bc41680fb02260bd4015401f80e6007c722806080e7007c103806107fa2cba036c25b08b6118c234890a80af105402b406988ba06ba032c3050ada168a02ec06517f239c202cc05d0462016202ec28b01da03cc2c0828b01d60a141c280f304d601b2007c51d001d016614581b901260b4c181809b046614f4121405381f60052027c157009e202c08087de809f03ec07e88b6808f0b5414f40439a520b6414a4015802a2c3c25e80431a7a0054587804306c62c5c0278015161e014c0238b1b16260e241b28a1503ae0d7458883b7005621e43d3806b1011014e00a8b0f008612f461b4047802a2c3c02180450056011c1d380b4808f00545878043008a2c6c0158b130712011c1a2836306ba2c5c0448dcd009f0eac2428b18808f00545878d4700872a2c58d804304362b62021c09d002b2c6c00a8a15008601646ae8aed042a364c5454043802a28546e28ae3008e2c44263805300862b6402786110b820c2c20d8d7f1626017400a81fd1429017658b85f5162a0fb458d820f01862bb2027c037195a2c6a023c015142a00ac1064043802a285401ac34503bd00561aa801515b22c6c01a80e3008500d600a8ad915c60d2401a81ed160100d6571804f002a2b6458d8c8d1516034c1384015963600d400a81ac806b011c0348006802b00540238b17037a01a40158243045e08b411883030a820b540de831700f615ac2f9829904d90056023806916361474003820f15da005457182671516159c0478035047a0ac2023c1bd00d22c6c1aa805d0a3a01cc0f78541160206b400acd5d045a005407a804680e702fc2f4856f037a15a4124405d963602fc1aa802d195a184402e820f15da17a430c85cd0bd600ac1218c55044a2b8c02783df03b20b242b78b0080bb06f4034802b16361504121822d0359015e209806080a312f4266835d09c900ae58d802b07060e6c1c98a8b1a7e2c3a015c0d100ba00f450a834503222b640158b0f09722b8c0e58241163601cc1af8b1100a2078402b8b0080e708ec088402b8396017401e8a1503222b64015834501a20d8c1ae8b17162201440f28ae30a82131c03985c70b820b846bf80d883cb01740c881cb06c62b6401e82411636001c02bc0570359072e58d819115b2086c545419180ba00f450a834501a22c6c6578b0f191a2a2c10a8aed01c62b8c02781f504e103661da837d1625017658d805d03220364545821b15b213140e5419180ba090425e8601097a09046578dff09ca1504266821080bb2c6c58784b1032200f450a824101a207945458c9d042a2bb402e8ae3096e013c56c8ca103eb07b41a48b0083cb2c6c01e8a15048203446468ad909722b8c3008495065e06b61078aec83232c3c1aa803d14290616114836f1ac90176267822d00ba06ac121417d853623a20b8c2d5038d057e120800309c602020a6c14d0432082c578414d95ba084c56940c981920efa098c2410fad04a60d48170803f0b0c00f841707fe30ba06fc33f073e097c20a8c3281af0c0c652807e8187)) (q (ReplayFast.packedGroup 6 0xda4032805507650056271824309c213742af8c9b0146018c0148217046202fc0f8400d9c9e085c0ea823101320eba002c56f0006004401e8005035600ec26e8369004a0a841a18d3907c9000e001800d05aa32bc18180250092085c00a81fa801b00346a3802e801b00c4001803f0ace0b4c2b7856b195e138c1ae800d003608ec662801f1036019c11f401f801a006c0d580d50476011416a82d3002202e470a80ef053209dc0548ded0baa007c03483f08037168c16a80331c1202dc6df801a806706a403a83471036182c00481b3003d00362d182d505a605e400682431a52006a006c01104760032018c003007e159c1698caf097a0044018823b065600360068c9d04b2085a018c4bd0656000c2b5803106ba138c2b382d505a632bc1218d290bc20a6410b8231049500c625e8327005f000c00c803f05aa15ac65784bd06060b3c05a8037042e00d400ac09519d5000e65784bd1c86004c01f805b000e33a403c82490546000c01b802f064e0052017c01314ca295c6d58a610b2605742d18834804305cc2f0835f1a51004e2b5856900ba004c2b585690125004e01884dd097600842af8d29002615a42b58089005e36ac15c8216802715842b5856901a6004a018c56b0ad2077c003402f8ad2039a010c56b0ad2001a00eca2d043229e200dc5e1033205a402983f2802b281c531804b006500260108031002a1ee4004831b003a00e2004c2d500621de400a87b9005e042400482fb09f20f4c12983d700361e7c18281890cae1ecc218807d05821e643da836f1cf1005600a8581039a00c43bc8113063601343c8401580621de43cc80150012152c0ed83d70f3d0056089831b0f220bb400a403180421e1c01080091ca21e440df8e7d00621ee417b84f9018500c63cb8791010e119c54c81650f32006c175824709f62f62010c3db001100763bc82f90f2100260188849004200243db801d121a152c0ed804e803b00c442482fb00121edc1ec88e504a616ec00e801b0062212412180a11c9e322440e87c9121100c600487b70062013e1ec88e4806306a4048890d00121edc0478031009e206403582531c9e0f04644881d06d6242406b805f08b215d431a80f90c5e01dc2208128812300243db83d50036021c54c405f80121edc0d28e4f120a322408f8909026e116402f408f8012090a03bc0b1019a14540538c57028a0ea40ba404f8036007600483d50f6d00260278e7d0062013c72888c3037e0074004890d054e0bdc6d5834916ed0026468804f1ca2230c0048225010e119c0b2859f11ae080c692405985e207dc67e81d10149007600e8077009f21245d080219186044c225804c803b243400e8ba1118500762dd881904c20bdc0108059121215d401885d1009e00c401e8009015e0b746d688fb0a0636ac169801d11a20a944824021811e00640108dab1091008640c80210ba200c2047c819086e239202cc0591032002400881ab103a00c4047846f08da212448685890c6a181c67e88d7012223ec05988c30ba20082048c153015200f4114836f018e1aa407b85b501960c44096408f835620640d18059103a02a4482811f0012089401e801105be113446b808f11f606141b780c7194a03c406584e8811f002418088190182384c2fe813f109202bc53a80e480b300c402c88fb011e11bc2368849121a0244059c8190012129c46b81e71cf62344122811d059608ac0e980b28123243442488191186044c029408f80220244424808f11f603144868009044a054425388d6818b15fc2d04091834e0b74057849b06ea02a40ca80c507660244086841f06460d6c13f408f86620dbc68e4025804a044a042c057001101e61628caf000e33a412482a3006e36ac04f808f0169014e17c805280bb0344003401b8036021400d88db04820f5c478401b8036138c2db401b848205f403f887b003606fc0d58009047609843a280c7013a071c157807913ce235200dc26100ba006c089804c80ff22dc27188f117420f6c3d44065807a066c1b080ce80a301fc127403180a21f5c444803110ca047406c885b059237e2018c7d700a2036442d888905a218dc2ed80310f120bdc0328e7d104d036602887d7111200c43c48e51104e0b4417d8c9300cb11ac050816280a322440288031024a06c2028c89100ca209c3eb805110b5019644480310352324444784551bc206840d885af08e6090c06c817f111a0f840328c2c81b3393c2d740d788b204aa018c1311742216c44480ff0062209c028c2f5009d00c66d5823b00a203740b8803101aa0abc0a6801480ff095c03f8232817f13cc09c40ab941e106451b4091864a035c5d74077807a11cc0bb401d80ee070a006c01d001a06ac01e82a080c30184093408b820e330a03ac1a902960f2c012817480df12340f8405986de0712028ce430356027403740419cfa016409e40258ad605ac0208e5103f603542b78d39022a0f94646816701d2352c40f808b02de009414b816b008239440fd80d51a723234008816f00a2186c25e83a7017e0362012c0ab004a05040a1826f00ea094c1d1811b06d1022e2b7804101163944070408b81be05ac0208e511a961544120816702b232342b7801109c6077404880ab011604d206fce511a96138c29240d9858e053c2f0406180c2048206bc55b04b9034e28e819e80ff) (ReplayFast.packedGroup 5 0x13000a000418281890316001c001823d001204641478e571cb2011c0ce82390266065a004c0010006001c721823d000a004c04d400380020c140c480050026000c0ce85cf0ab2133c0f1800b002e0024015800e801300040e040038002001c0ef8e430006331415b40078002390c27182430012144c27084e300020c140c58dab1c86004c0018011001a001c0db82b900ca172c15d400d802600140048047000201842718e430041002627084dd002600440068019001237c46a0850f04fa07cc21c807b07d10026000801309c6076c6d58e43000a000c008801503fa0d7c694800913a20a4c23c807b03e608d405e85ae8033000427181c0801b000400984e309c2137418281871c8600140018011091a0b9c00682bd1be100362718015049a07ca000c01300220b4c16a800d09c6076c00c803d03560d2411d800100361354246806f003a03bc1048398803b06ac04e80c70a1a23fc148847900da1fe200dc15b018e08ca000c019035608ec001800d0ade04441a4803d0026076c16a82d3000a0a6400d8001091204ec42c88ab031a23141788380800315bc01e836909c6159c0088001073a0aa4301400186920a642b7803d06d2076c26e84e30ace004400e801f00460ab405483ad0002009c05d80d501e1007e14c8276803b071404e80c7019603c42ae806301b602340aa8027088602b402b808500e601fc455883100b2231200cc00d09c60064004401b801a159c00882d703d612340c78097046203b200cc003002600142b782d305aa003427183490032076c09d805702f6006c73d81eb029211e200dc4e30486043c2f04019853205ec00ac13b0011003616a82d30ade00140098003002200641a4800d053205ec181813b001214f4028400d8006004c1a4801903be0b542b78005006e003406485f3043202ac00e400d80320b5401b834903be002404f80b5047a025447f40059a76004c00282d51ca2000c110800d02be08f4045400d8026001416a83050316390c001800d042e13bc2e584f503d10036009800505aa390c10b800d00ca066c0ea800706be010a006c21705aa390c009829d000600441d782bf197608c412a82db094202040f8400581060054169800500060c0c2b78025001a077c01b80b4800b00147214015802a020c0208112802b098c2898005000605b42b7814306a60a242b3801106060094134800d03be00b418e86130c4a0054121853d0326080c10b4015847a1e740d881b5016a085c1da8515021e01ac0e483dd03e2160403884f905ee343a006c4e309ba1384121800d002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18233 : (runProg 6 (evenMask 217) (s18233,get4 s18233 0) p18233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h76 h84 h86 h88 h94 h96 h104 h106 h116 h118 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u96 Z3297 96) 124) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s18233 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5015 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1070 u86 86),Z6714,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2144,(R Z7680 u118 118),Z2144,Z2144⟩,Z3572⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z5287 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1304,Z6870,Z1304,Z1304⟩,(R u127 (R u79 Z2446 79) 127),Z4018⟩,⟨⟨Z478,Z5836,Z478,Z478⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7107 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z2815 63),Z4332⟩,⟨⟨(R u15 Z732 15),Z6256,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,Z7256,Z1923,Z1923⟩,(R u127 Z3154 127),(R Z4774 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5064 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z6747,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2236,Z7759,Z2236,Z2236⟩,Z3661⟩,⟨⟨(R u22 Z261 22),Z5511,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1338,(R Z6921 u94 94),Z1338,Z1338⟩,(R u113 Z2532 113),(R Z4084 u76 76)⟩,⟨⟨(R u15 Z531 15),Z6000,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1737,Z7132,Z1737,Z1737⟩,(R u49 Z2920 49),Z4422⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z6416,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1943,(R Z7341 u118 118),Z1943,Z1943⟩,(R (R (R Z3227 u94 94) u118 118) u128 128),Z4862⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5162,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z6774,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,(R Z2319 u47 47),Z3823⟩,⟨⟨(R u15 Z320 15),(R Z5566 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1392 u95 95),Z6996,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2575 113),Z4154⟩,⟨⟨(R u15 Z622 15),Z6084,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1815,Z7176,Z1815,Z1815⟩,Z2990,Z4586⟩,⟨⟨(R u22 Z876 22),(R Z6516 u94 94),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R Z2027 u104 104),(R Z7432 u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3318,(R Z4912 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5240 u84 84) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1288,Z6825,Z1288,Z1288⟩,(R u48 Z2360 48),Z3877⟩,⟨⟨(R u1 Z414 1),Z5765,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1494 u94 94) u95 95),Z7056,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,(R u124 (R u116 Z2687 116) 124),(R Z4216 u84 84)⟩,⟨⟨Z695,Z6168,Z695,Z695⟩,⟨(R u116 Z1854 116),Z7226,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u124 (R u116 Z3099 116) 124),Z4728⟩,⟨⟨(R Z965 u84 84),Z6600,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2084,(R Z7625 u118 118),Z2084,Z2084⟩,Z3465,(R Z4971 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5021 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1075,(R Z6720 u94 94),Z1075,Z1075⟩,⟨Z2148,(R (R Z7695 u94 94) u118 118),Z2148,Z2148⟩,Z3594⟩,⟨⟨(R u1 Z213 1),(R (R Z5295 u84 84) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1308,Z6889,Z1308,Z1308⟩,(R u49 Z2509 49),Z4032⟩,⟨⟨Z484,(R Z5844 u106 106),Z484,Z484⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7112,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2840 127),Z4372⟩,⟨⟨(R u79 Z743 79),Z6280,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1927 40),(R Z7285 u118 118),(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u127 Z3165 127),(R Z4781 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5072 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1153 u24 24),Z6752,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,Z7765,Z2241,Z2241⟩,Z3697⟩,⟨⟨Z277,Z5522,Z277,Z277⟩,⟨Z1355,Z6936,Z1355,Z1355⟩,(R u113 Z2538 113),(R Z4100 u76 76)⟩,⟨⟨(R u79 Z556 79),(R Z6024 u118 118),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1762 u106 106),Z7144,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2943 113),Z4458⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z6444 u118 118),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1959,(R Z7352 u94 94),Z1959,Z1959⟩,(R u63 (R Z3247 u47 47) 63),(R Z4869 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5175 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1247,Z6781,Z1247,Z1247⟩,Z2342,Z3830⟩,⟨⟨(R u79 Z341 79),Z5585,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1397,Z7011,Z1397,Z1397⟩,(R u116 (R u113 Z2621 113) 116),Z4172⟩,⟨⟨(R u79 Z647 79),Z6104,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1820,(R Z7186 u118 118),Z1820,Z1820⟩,(R u124 Z3002 124),(R Z4624 u106 106)⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z6536,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z7451 u118 118),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,Z3352,(R Z4920 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5250 u84 84),Z141,Z141⟩,⟨Z1292,(R Z6830 u94 94),Z1292,Z1292⟩,(R u48 Z2364 48),Z3915⟩,⟨⟨(R u65 Z437 65),(R Z5789 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1499 u95 95),Z7067,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u49 Z2707 49),(R Z4230 u84 84)⟩,⟨⟨Z704,Z6188,Z704,Z704⟩,⟨(R Z1866 u104 104),Z7233,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u124 (R u116 Z3111 116) 124),(R Z4741 u76 76)⟩,⟨⟨Z972,(R Z6624 u118 118),Z972,Z972⟩,⟨(R Z2130 u106 106),(R Z7638 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3496,(R Z4978 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5030 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1084 22),Z6735,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2152,(R Z7726 u94 94),Z2152,Z2152⟩,Z3632⟩,⟨⟨(R u65 Z227 65),(R Z5311 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,Z6901,Z1323,Z1323⟩,(R u49 Z2524 49),(R Z4052 u76 76)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5960,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7119 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2849 127),Z4392⟩,⟨⟨(R u79 Z748 79),Z6312,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1935 40),(R Z7292 u118 118),(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z3195,(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5108 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1159 88),Z6759,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 Z2249 48),Z7839,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3735⟩,⟨⟨Z291,Z5548,Z291,Z291⟩,⟨Z1366,Z6972,Z1366,Z1366⟩,(R u49 Z2547 49),Z4130⟩,⟨⟨Z580,Z6040,Z580,Z580⟩,⟨Z1796,Z7159,Z1796,Z1796⟩,(R u113 Z2953 113),Z4474⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6464,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1975 u118 118),Z7387,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u127 Z3257 127),Z4882⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5222 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1262,Z6813,Z1262,Z1262⟩,Z2347,Z3854⟩,⟨⟨Z353,(R Z5635 u106 106),Z353,Z353⟩,⟨(R u124 Z1424 124),(R Z7036 u118 118),(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R u113 Z2632 113),(R Z4194 u84 84)⟩,⟨⟨(R u79 Z659 79),Z6124,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1827,Z7197,Z1827,Z1827⟩,(R u63 Z3037 63),Z4640⟩,⟨⟨Z917,Z6556,Z917,Z917⟩,⟨(R u48 (R u40 Z2041 40) 48),Z7577,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,Z3413,(R (R Z4929 u76 76) u84 84)⟩⟩,⟨⟨⟨Z161,(R Z5271 u84 84),Z161,Z161⟩,⟨Z1296,Z6839,Z1296,Z1296⟩,Z2384,(R Z3982 u84 84)⟩,⟨⟨(R u65 Z447 65),(R Z5799 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u22 Z1509 22),(R Z7080 u118 118),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u113 Z2743 113),(R Z4242 u84 84)⟩,⟨⟨(R Z718 u94 94),Z6204,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1900,(R Z7238 u94 94),Z1900,Z1900⟩,(R (R u124 Z3120 124) u128 128),(R Z4750 u76 76)⟩,⟨⟨(R Z991 u24 24),(R Z6668 u118 118),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2135,Z7643,Z2135,Z2135⟩,Z3527,(R Z4985 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5039 u76 76) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1094 22),Z6742,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2156,(R Z7746 u118 118),Z2156,Z2156⟩,Z3641⟩,⟨⟨(R u65 Z239 65),Z5467,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1334,Z6907,Z1334,Z1334⟩,(R u113 Z2528 113),(R Z4066 u76 76)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5984,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1733,(R Z7124 u94 94),Z1733,Z1733⟩,Z2859,Z4404⟩,⟨⟨(R u79 Z755 79),Z6348,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1939 40),(R Z7305 u118 118),(R u40 Z1939 40),(R u40 Z1939 40)⟩,Z3203,(R Z4842 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5148,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1181 u95 95),Z6764,(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u124 Z2276 124),Z3760⟩,⟨⟨(R Z298 u86 86),Z5556,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1376,(R Z6982 u94 94),Z1376,Z1376⟩,(R u49 Z2551 49),Z4138⟩,⟨⟨Z588,(R Z6060 u94 94),Z588,Z588⟩,⟨Z1809,Z7166,Z1809,Z1809⟩,Z2961,Z4510⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6492,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2015,(R Z7423 u94 94),Z2015,Z2015⟩,(R u63 Z3266 63),(R Z4888 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5228 u84 84) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1283,Z6819,Z1283,Z1283⟩,(R u48 Z2351 48),Z3873⟩,⟨⟨(R u88 Z391 88),Z5753,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1471,(R Z7042 u94 94),Z1471,Z1471⟩,(R u113 Z2636 113),(R Z4202 u84 84)⟩,⟨⟨Z676,Z6140,Z676,Z676⟩,⟨(R u40 Z1836 40),(R Z7216 u94 94),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u127 (R u124 Z3051 124) 127),(R Z4664 u106 106)⟩,⟨⟨Z938,Z6580,Z938,Z938⟩,⟨(R u48 (R u40 Z2048 40) 48),(R (R Z7586 u94 94) u118 118),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,Z3434,(R (R Z4936 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5277 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1300,(R Z6846 u118 118),Z1300,Z1300⟩,(R (R Z2397 u106 106) u112 112),Z3998⟩,⟨⟨Z459,(R Z5818 u106 106),Z459,Z459⟩,⟨Z1519,Z7097,Z1519,Z1519⟩,(R u22 Z2768 22),Z4314⟩,⟨⟨(R Z722 u94 94),(R Z6228 u118 118),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1918,(R Z7247 u94 94),Z1918,Z1918⟩,(R u63 Z3140 63),(R Z4761 u106 106)⟩,⟨⟨(R u22 Z1031 22),(R Z6696 u118 118),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2140,Z7651,Z2140,Z2140⟩,Z3539,(R (R Z4995 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5016 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1071 u86 86),Z6715,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2145,Z7681,Z2145,Z2145⟩,Z3577⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z5289 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1305,Z6873,Z1305,Z1305⟩,(R u127 (R u79 Z2447 79) 127),Z4020⟩,⟨⟨Z480,(R Z5838 u106 106),Z480,Z480⟩,⟨(R u96 (R u88 Z1649 88) 96),Z7108,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,(R u63 Z2826 63),Z4360⟩,⟨⟨(R u15 Z738 15),Z6264,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1924,Z7260,Z1924,Z1924⟩,(R u127 Z3162 127),(R Z4775 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5065 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u22 Z1102 22) u24 24),Z6748,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2237,(R Z7761 u118 118),Z2237,Z2237⟩,Z3663⟩,⟨⟨(R u22 Z263 22),Z5512,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1340 u94 94),Z6927,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u113 Z2534 113),(R Z4092 u76 76)⟩,⟨⟨(R u79 Z550 79),Z6008,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1750,Z7133,Z1750,Z1750⟩,(R u49 Z2921 49),Z4432⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z6420,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1944,(R Z7343 u94 94),Z1944,Z1944⟩,(R (R (R Z3229 u94 94) u118 118) u128 128),Z4865⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5164,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6775,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,Z2328,Z3826⟩,⟨⟨(R u79 Z328 79),(R Z5569 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1393 u95 95),Z6997,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u113 Z2576 113),Z4160⟩,⟨⟨(R u15 Z634 15),Z6088,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1817,(R Z7177 u94 94),Z1817,Z1817⟩,(R Z2991 u60 60),Z4592⟩,⟨⟨(R u22 Z877 22),(R Z6520 u94 94),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R Z2028 u104 104),(R Z7439 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3320,(R (R Z4914 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5241 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1289,(R Z6827 u118 118),Z1289,Z1289⟩,(R u48 Z2361 48),Z3880⟩,⟨⟨(R u1 Z415 1),(R Z5768 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z7057 u94 94),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R u124 (R u116 Z2690 116) 124),(R Z4224 u84 84)⟩,⟨⟨Z696,Z6172,Z696,Z696⟩,⟨(R u116 Z1858 116),(R Z7227 u94 94),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u124 Z3101 124),(R Z4733 u76 76)⟩,⟨⟨(R Z966 u84 84),Z6608,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2107,Z7626,Z2107,Z2107⟩,Z3489,(R (R Z4972 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5022 u76 76) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1081 22),Z6726,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2149,(R Z7696 u94 94),Z2149,Z2149⟩,Z3595⟩,⟨⟨(R u65 Z221 65),(R (R Z5297 u84 84) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1317,(R Z6890 u94 94),Z1317,Z1317⟩,(R u49 Z2514 49),Z4038⟩,⟨⟨Z491,(R Z5846 u106 106),Z491,Z491⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7116 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2841 127),Z4374⟩,⟨⟨(R u79 Z744 79),(R Z6288 u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1928 40),Z7286,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u127 Z3166 127),Z4813⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5093,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1154 u24 24),(R Z6753 u94 94),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2242,(R Z7768 u118 118),Z2242,Z2242⟩,Z3716⟩,⟨⟨Z284,(R Z5525 u106 106),Z284,Z284⟩,⟨Z1356,Z6941,Z1356,Z1356⟩,(R u113 Z2539 113),(R Z4112 u76 76)⟩,⟨⟨(R u79 Z557 79),Z6028,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1763 u106 106),Z7147,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2946 113),Z4460⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z6448,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1968,Z7356,Z1968,Z1968⟩,(R u127 Z3253 127),Z4873⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5177 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1248,(R Z6782 u94 94),Z1248,Z1248⟩,Z2343,Z3842⟩,⟨⟨(R u79 Z344 79),Z5611,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1402,(R Z7014 u118 118),Z1402,Z1402⟩,(R u116 (R u113 Z2622 113) 116),Z4178⟩,⟨⟨(R u79 Z648 79),Z6108,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1822,Z7190,Z1822,Z1822⟩,(R u124 Z3004 124),Z4628⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6540,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u40 Z2037 40),(R Z7481 u118 118),(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3355,(R (R Z4923 u76 76) u84 84)⟩⟩,⟨⟨⟨Z158,(R Z5268 u84 84),Z158,Z158⟩,⟨Z1293,(R Z6834 u94 94),Z1293,Z1293⟩,Z2367,(R Z3974 u76 76)⟩,⟨⟨(R u65 Z440 65),Z5793,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1505 22),Z7070,(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u49 Z2719 49),(R Z4232 u84 84)⟩,⟨⟨Z708,(R Z6192 u94 94),Z708,Z708⟩,⟨Z1871,Z7234,Z1871,Z1871⟩,(R u124 (R u116 Z3112 116) 124),(R Z4743 u76 76)⟩,⟨⟨Z973,Z6628,Z973,Z973⟩,⟨(R Z2131 u106 106),(R Z7639 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3498,(R Z4981 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5033 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1085 22),Z6736,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2153,(R (R Z7728 u94 94) u118 118),Z2153,Z2153⟩,Z3633⟩,⟨⟨(R u65 Z232 65),Z5421,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1324,Z6902,Z1324,Z1324⟩,(R u113 Z2525 113),(R (R Z4054 u76 76) u84 84)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5964,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7120 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2850 127),(R Z4394 u106 106)⟩,⟨⟨(R u79 Z750 79),Z6328,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1936 40),Z7295,(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z3196,Z4820⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5112,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1161 88),Z6760,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 Z2253 48),Z7845,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3756⟩,⟨⟨(R Z294 u86 86),Z5550,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1369,Z6977,Z1369,Z1369⟩,(R u49 Z2548 49),Z4132⟩,⟨⟨Z581,Z6044,Z581,Z581⟩,⟨Z1798,Z7162,Z1798,Z1798⟩,(R u113 Z2955 113),Z4476⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6472,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7390 u118 118),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u127 Z3258 127),(R Z4883 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5225 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1264,(R Z6816 u118 118),Z1264,Z1264⟩,Z2348,Z3861⟩,⟨⟨(R u40 Z366 40),Z5640,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z7038,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,(R u113 Z2633 113),(R Z4196 u84 84)⟩,⟨⟨(R u79 Z660 79),(R Z6128 u94 94),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1829 40),Z7198,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u127 (R u124 Z3045 124) 127),Z4648⟩,⟨⟨Z922,(R Z6564 u118 118),Z922,Z922⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z7578 u94 94),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,Z3417,(R (R (R Z4930 u76 76) u84 84) u106 106)⟩⟩,⟨⟨⟨Z164,(R Z5272 u84 84),Z164,Z164⟩,⟨Z1297,Z6842,Z1297,Z1297⟩,Z2394,(R Z3984 u84 84)⟩,⟨⟨(R u65 Z449 65),(R Z5801 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,Z7081,Z1510,Z1510⟩,(R u113 Z2744 113),(R Z4244 u84 84)⟩,⟨⟨Z719,Z6212,Z719,Z719⟩,⟨Z1901,(R Z7243 u94 94),Z1901,Z1901⟩,Z3124,Z4754⟩,⟨⟨(R (R Z992 u24 24) u52 52),Z6672,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z2137,Z7646,Z2137,Z2137⟩,Z3528,(R Z4988 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5041 u76 76) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1095 22),Z6743,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2189,Z7754,Z2189,Z2189⟩,Z3642⟩,⟨⟨Z244,(R Z5474 u106 106),Z244,Z244⟩,⟨(R Z1335 u94 94),Z6912,(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R u113 Z2529 113),(R Z4070 u76 76)⟩,⟨⟨Z512,(R Z5988 u94 94),Z512,Z512⟩,⟨Z1734,(R (R Z7126 u94 94) u118 118),Z1734,Z1734⟩,(R (R Z2881 u24 24) u52 52),Z4410⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z6404,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u40 Z1940 40),(R Z7332 u94 94),(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z3209,Z4859⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5157,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z6766,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3763⟩,⟨⟨(R Z299 u86 86),Z5558,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1388 u95 95),(R Z6987 u94 94),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u116 (R u113 Z2569 113) 116),Z4140⟩,⟨⟨Z590,Z6064,Z590,Z590⟩,⟨Z1812,Z7169,Z1812,Z1812⟩,Z2965,Z4556⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6496 u94 94),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2016,Z7424,Z2016,Z2016⟩,(R u63 (R u48 Z3267 48) 63),Z4897⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5232 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1285,Z6820,Z1285,Z1285⟩,(R u48 Z2352 48),Z3874⟩,⟨⟨(R u88 Z393 88),(R Z5754 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1491,Z7048,Z1491,Z1491⟩,(R u124 (R u116 Z2678 116) 124),(R Z4204 u84 84)⟩,⟨⟨Z688,Z6148,Z688,Z688⟩,⟨Z1846,Z7217,Z1846,Z1846⟩,(R u127 Z3056 127),(R Z4672 u106 106)⟩,⟨⟨Z940,Z6584,Z940,Z940⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z7587 u94 94),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,Z3452,(R (R Z4959 u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5278 u84 84) u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1301,Z6847,Z1301,Z1301⟩,(R Z2398 u112 112),Z4002⟩,⟨⟨Z471,(R Z5820 u106 106),Z471,Z471⟩,⟨(R u22 Z1520 22),Z7101,(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u22 Z2769 22),Z4318⟩,⟨⟨(R Z723 u94 94),Z6232,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1919,Z7248,Z1919,Z1919⟩,(R u127 Z3151 127),Z4765⟩,⟨⟨(R u22 Z1032 22),Z6700,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2141,Z7655,Z2141,Z2141⟩,Z3540,(R Z5012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5018 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1072 u86 86),Z6716,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2146,(R Z7683 u118 118),Z2146,Z2146⟩,Z3579⟩,⟨⟨(R u1 Z195 1),(R Z5291 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1306,(R Z6876 u118 118),Z1306,Z1306⟩,(R u48 (R u40 Z2465 40) 48),(R Z4024 u106 106)⟩,⟨⟨Z481,(R Z5840 u106 106),Z481,Z481⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z7109,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,(R u127 Z2834 127),Z4366⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z6272,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1925 40),Z7267,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u127 Z3163 127),(R Z4776 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5066 u84 84) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,Z6749,Z1129,Z1129⟩,⟨Z2238,Z7762,Z2238,Z2238⟩,Z3690⟩,⟨⟨(R u22 Z267 22),(R Z5514 u106 106),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1341,Z6934,Z1341,Z1341⟩,(R u113 Z2535 113),(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u79 Z551 79),Z6012,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1751,(R Z7135 u118 118),Z1751,Z1751⟩,(R u49 Z2932 49),(R Z4444 u106 106)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z6428,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1955,(R Z7348 u94 94),Z1955,Z1955⟩,(R u63 Z3232 63),Z4867⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5169,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R Z6777 u118 118),Z1235,Z1235⟩,Z2329,Z3827⟩,⟨⟨(R u79 Z331 79),(R Z5571 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1394,(R Z6999 u118 118),Z1394,Z1394⟩,(R u113 Z2577 113),(R Z4164 u106 106)⟩,⟨⟨(R u79 Z645 79),(R Z6096 u118 118),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1818,Z7183,Z1818,Z1818⟩,(R u124 Z2992 124),(R Z4594 u106 106)⟩,⟨⟨Z888,(R (R Z6528 u94 94) u118 118),Z888,Z888⟩,⟨Z2029,(R Z7440 u94 94),Z2029,Z2029⟩,Z3325,(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5244 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1290,Z6828,Z1290,Z1290⟩,(R u48 Z2362 48),Z3881⟩,⟨⟨(R u1 Z426 1),(R Z5771 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1496 u94 94) u95 95),Z7058,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,(R u116 (R Z2696 u84 84) 116),(R (R Z4226 u84 84) u106 106)⟩,⟨⟨Z697,Z6176,Z697,Z697⟩,⟨(R u116 Z1860 116),Z7228,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u124 (R u116 Z3105 116) 124),(R (R Z4734 u76 76) u84 84)⟩,⟨⟨(R Z967 u84 84),Z6612,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2125,Z7629,Z2125,Z2125⟩,Z3493,(R Z4973 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5023 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1082 22),(R Z6729 u118 118),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2150,(R Z7700 u94 94),Z2150,Z2150⟩,Z3613⟩,⟨⟨(R u65 Z225 65),(R Z5300 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1318,Z6896,Z1318,Z1318⟩,(R u49 Z2515 49),Z4040⟩,⟨⟨Z502,(R Z5851 u106 106),Z502,Z502⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7117,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2846 127),Z4384⟩,⟨⟨(R u79 Z746 79),Z6292,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1930,(R Z7288 u118 118),Z1930,Z1930⟩,Z3175,Z4816⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5095 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1156 88),Z6754,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 Z2243 48),Z7833,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3719⟩,⟨⟨Z286,(R Z5544 u106 106),Z286,Z286⟩,⟨Z1362,(R Z6944 u118 118),Z1362,Z1362⟩,(R u113 Z2540 113),(R Z4122 u84 84)⟩,⟨⟨(R Z562 u76 76),Z6032,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1788,Z7151,Z1788,Z1788⟩,(R u113 Z2947 113),Z4466⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6452 u94 94),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1971 u104 104) u118 118),Z7357,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u127 Z3254 127),(R Z4876 u106 106)⟩⟩,⟨⟨⟨Z87,Z5186,Z87,Z87⟩,⟨Z1259,Z6788,Z1259,Z1259⟩,Z2344,Z3847⟩,⟨⟨(R u79 Z346 79),(R Z5618 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1408,(R Z7029 u118 118),Z1408,Z1408⟩,(R u116 (R u113 Z2623 113) 116),Z4186⟩,⟨⟨(R u79 Z656 79),Z6112,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1823 40),(R Z7191 u94 94),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u124 Z3006 124),Z4632⟩,⟨⟨(R Z914 u84 84),Z6548,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z7484 u118 118),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,Z3359,(R (R Z4927 u76 76) u84 84)⟩⟩,⟨⟨⟨Z159,(R Z5269 u84 84),Z159,Z159⟩,⟨Z1294,(R Z6835 u94 94),Z1294,Z1294⟩,Z2382,(R Z3976 u76 76)⟩,⟨⟨(R u65 Z441 65),(R Z5796 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1506,(R Z7071 u94 94),Z1506,Z1506⟩,(R u113 Z2738 113),(R Z4234 u84 84)⟩,⟨⟨Z710,Z6196,Z710,Z710⟩,⟨Z1894,(R Z7236 u118 118),Z1894,Z1894⟩,(R u124 Z3113 124),(R (R Z4744 u76 76) u106 106)⟩,⟨⟨Z978,Z6656,Z978,Z978⟩,⟨(R Z2133 u106 106),(R (R Z7641 u94 94) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3508,(R Z4983 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5036 u76 76) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1086 22),(R Z6737 u94 94),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2154,(R Z7729 u94 94),Z2154,Z2154⟩,Z3637⟩,⟨⟨(R u65 Z233 65),Z5422,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1328,Z6905,Z1328,Z1328⟩,(R u113 Z2526 113),(R (R Z4056 u76 76) u84 84)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5968,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7122 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2852 127),(R Z4396 u106 106)⟩,⟨⟨(R u79 Z751 79),Z6332,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1937 40),(R Z7296 u94 94),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3200,Z4823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5114,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1162 88),(R Z6762 u118 118),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 Z2255 48),(R Z7848 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3758⟩,⟨⟨(R Z296 u86 86),Z5551,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1370,Z6978,Z1370,Z1370⟩,(R u49 Z2549 49),Z4134⟩,⟨⟨Z585,Z6052,Z585,Z585⟩,⟨Z1799,Z7163,Z1799,Z1799⟩,(R u113 Z2956 113),Z4478⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6476,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1977,(R Z7412 u94 94),Z1977,Z1977⟩,(R u127 Z3260 127),(R Z4884 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5226 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1268,Z6817,Z1268,Z1268⟩,(R u48 Z2349 48),Z3866⟩,⟨⟨(R u88 Z382 88),(R Z5673 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z7040,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,(R u113 Z2634 113),(R Z4198 u84 84)⟩,⟨⟨Z669,Z6132,Z669,Z669⟩,⟨(R u40 Z1831 40),(R Z7200 u118 118),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u127 (R u124 Z3049 124) 127),(R Z4652 u106 106)⟩,⟨⟨Z925,Z6568,Z925,Z925⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z7583 u94 94),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,Z3420,(R (R Z4931 u76 76) u84 84)⟩⟩,⟨⟨⟨Z165,(R Z5274 u84 84),Z165,Z165⟩,⟨Z1298,Z6843,Z1298,Z1298⟩,(R (R Z2395 u106 106) u112 112),Z3994⟩,⟨⟨(R u65 Z450 65),Z5810,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1517 22),Z7095,(R u22 Z1517 22),(R u22 Z1517 22)⟩,(R u113 Z2745 113),(R Z4250 u84 84)⟩,⟨⟨(R Z720 u94 94),Z6216,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1905,(R Z7244 u94 94),Z1905,Z1905⟩,(R u63 Z3127 63),Z4759⟩,⟨⟨Z1023,(R Z6684 u118 118),Z1023,Z1023⟩,⟨Z2138,Z7647,Z2138,Z2138⟩,Z3531,(R Z4990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5044 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1096 22),Z6744,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2191,Z7755,Z2191,Z2191⟩,Z3644⟩,⟨⟨Z247,(R Z5488 u106 106),Z247,Z247⟩,⟨(R Z1336 u94 94),(R Z6915 u118 118),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u113 Z2530 113),(R Z4074 u76 76)⟩,⟨⟨(R u15 Z518 15),Z5992,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1735,(R Z7127 u94 94),Z1735,Z1735⟩,(R u116 (R u88 Z2892 88) 116),Z4418⟩,⟨⟨Z758,(R Z6408 u94 94),Z758,Z758⟩,⟨Z1941,Z7338,Z1941,Z1941⟩,(R (R Z3224 u118 118) u128 128),Z4860⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5158 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z6767,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,Z2300,Z3765⟩,⟨⟨Z300,(R Z5559 u106 106),Z300,Z300⟩,⟨(R Z1389 u95 95),(R (R Z6990 u94 94) u118 118),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u116 (R u113 Z2570 113) 116),Z4142⟩,⟨⟨Z618,Z6068,Z618,Z618⟩,⟨Z1813,(R Z7172 u118 118),Z1813,Z1813⟩,Z2984,Z4560⟩,⟨⟨Z864,(R Z6500 u94 94),Z864,Z864⟩,⟨(R Z2024 u104 104),Z7429,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 (R u48 Z3272 48) 63),Z4902⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5234 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1286,Z6821,Z1286,Z1286⟩,Z2355,Z3875⟩,⟨⟨(R u88 Z396 88),Z5758,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1492,(R Z7051 u118 118),Z1492,Z1492⟩,(R u124 (R u116 Z2681 116) 124),(R Z4206 u84 84)⟩,⟨⟨Z690,Z6156,Z690,Z690⟩,⟨(R u116 Z1847 116),Z7222,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u127 Z3061 127),Z4684⟩,⟨⟨Z961,Z6588,Z961,Z961⟩,⟨(R u40 Z2053 40),Z7596,(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3456,(R Z4969 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5282 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1302,Z6851,Z1302,Z1302⟩,(R (R Z2400 u106 106) u112 112),Z4010⟩,⟨⟨Z472,(R Z5822 u106 106),Z472,Z472⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7102,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u22 Z2773 22),Z4320⟩,⟨⟨(R u15 Z726 15),Z6236,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1920,Z7252,Z1920,Z1920⟩,(R u127 Z3152 127),(R Z4770 u84 84)⟩,⟨⟨Z1063,(R Z6712 u118 118),Z1063,Z1063⟩,⟨Z2142,Z7662,Z2142,Z2142⟩,Z3542,(R Z5013 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5020 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1074 u86 86),Z6719,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2147,(R Z7692 u94 94),Z2147,Z2147⟩,Z3589⟩,⟨⟨(R u1 Z201 1),(R (R Z5292 u84 84) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1307,Z6886,Z1307,Z1307⟩,(R u48 (R Z2477 u47 47) 48),Z4028⟩,⟨⟨Z483,(R Z5842 u106 106),Z483,Z483⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7110,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2837 127),Z4370⟩,⟨⟨(R u79 Z742 79),Z6276,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1926 40),Z7282,(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R u127 Z3164 127),(R (R Z4777 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5070 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1151 u24 24),Z6751,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2240,(R Z7764 u118 118),Z2240,Z2240⟩,Z3691⟩,⟨⟨Z275,Z5515,Z275,Z275⟩,⟨Z1343,(R Z6935 u94 94),Z1343,Z1343⟩,(R u113 Z2537 113),(R Z4098 u76 76)⟩,⟨⟨(R u79 Z555 79),Z6016,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1761,Z7136,Z1761,Z1761⟩,(R u113 Z2940 113),Z4450⟩,⟨⟨(R u79 Z786 79),Z6436,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1957,(R (R Z7351 u94 94) u118 118),Z1957,Z1957⟩,(R u63 Z3241 63),Z4868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5173 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1236,Z6778,Z1236,Z1236⟩,Z2338,Z3829⟩,⟨⟨(R u79 Z335 79),Z5574,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1396,Z7000,Z1396,Z1396⟩,(R u49 Z2610 49),Z4168⟩,⟨⟨(R u79 Z646 79),Z6100,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u40 Z1819 40),Z7184,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u124 Z2995 124),Z4612⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z6532 u94 94),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z7442 u94 94) u118 118),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,Z3351,(R Z4918 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z5246 u84 84),Z139,Z139⟩,⟨Z1291,(R Z6829 u94 94),Z1291,Z1291⟩,(R u48 Z2363 48),Z3886⟩,⟨⟨(R u65 Z434 65),(R Z5773 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1497 u94 94) u95 95),Z7062,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R u49 Z2706 49),(R (R Z4228 u84 84) u106 106)⟩,⟨⟨Z702,Z6184,Z702,Z702⟩,⟨(R u116 Z1864 116),Z7232,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u124 (R u116 Z3106 116) 124),(R Z4737 u76 76)⟩,⟨⟨Z969,Z6616,Z969,Z969⟩,⟨Z2128,(R Z7633 u94 94),Z2128,Z2128⟩,Z3495,(R Z4976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5029 u76 76) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1083 22),Z6731,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2151,(R (R Z7725 u94 94) u118 118),Z2151,Z2151⟩,Z3620⟩,⟨⟨(R u65 Z226 65),(R Z5304 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,Z6900,Z1322,Z1322⟩,(R u49 Z2518 49),Z4046⟩,⟨⟨(R Z506 u76 76),Z5956,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7118 u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2847 127),Z4386⟩,⟨⟨(R u79 Z747 79),Z6300,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1934,Z7289,Z1934,Z1934⟩,Z3177,Z4818⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5106,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1158 88),Z6755,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 Z2247 48),Z7836,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3733⟩,⟨⟨Z288,Z5545,Z288,Z288⟩,⟨Z1363,(R Z6971 u94 94),Z1363,Z1363⟩,(R u49 Z2546 49),(R Z4124 u84 84)⟩,⟨⟨Z579,Z6036,Z579,Z579⟩,⟨Z1789,Z7158,Z1789,Z1789⟩,(R u113 Z2952 113),Z4468⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6460,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1973 u104 104) u118 118),Z7361,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u127 Z3255 127),Z4880⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5214 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1260,(R Z6791 u118 118),Z1260,Z1260⟩,Z2345,Z3848⟩,⟨⟨Z349,(R Z5632 u106 106),Z349,Z349⟩,⟨(R u96 Z1421 96),(R Z7032 u118 118),(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u116 (R u113 Z2624 113) 116),Z4188⟩,⟨⟨(R u79 Z657 79),Z6120,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z1825 40),Z7192,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R Z3016 u106 106),Z4638⟩,⟨⟨(R Z915 u86 86),Z6552,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z7567 u94 94),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,Z3412,(R (R Z4928 u76 76) u84 84)⟩⟩,⟨⟨⟨Z160,(R (R Z5270 u84 84) u106 106),Z160,Z160⟩,⟨Z1295,(R (R Z6837 u94 94) u118 118),Z1295,Z1295⟩,Z2383,Z3980⟩,⟨⟨(R u65 Z446 65),(R Z5797 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u22 Z1508 22),Z7077,(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u113 Z2739 113),(R Z4236 u84 84)⟩,⟨⟨Z715,Z6200,Z715,Z715⟩,⟨Z1899,Z7237,Z1899,Z1899⟩,(R u124 (R u116 Z3117 116) 124),(R Z4748 u76 76)⟩,⟨⟨Z984,Z6660,Z984,Z984⟩,⟨(R Z2134 u106 106),(R Z7642 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3510,(R (R Z4984 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5037 u76 76) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1093 22),Z6738,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2155,Z7736,Z2155,Z2155⟩,Z3639⟩,⟨⟨(R u65 Z237 65),(R Z5424 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1329,(R Z6906 u94 94),Z1329,Z1329⟩,(R u113 Z2527 113),(R Z4062 u76 76)⟩,⟨⟨(R Z510 u106 106),Z5980,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1712,(R Z7123 u94 94),Z1712,Z1712⟩,Z2855,Z4400⟩,⟨⟨(R u79 Z753 79),(R Z6344 u118 118),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1938 40),Z7302,(R u40 Z1938 40),(R u40 Z1938 40)⟩,Z3201,(R Z4831 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5118,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1171,Z6763,Z1171,Z1171⟩,(R u48 Z2260 48),Z3759⟩,⟨⟨(R Z297 u86 86),(R Z5552 u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1371,(R Z6980 u118 118),Z1371,Z1371⟩,(R u49 Z2550 49),Z4136⟩,⟨⟨Z587,Z6056,Z587,Z587⟩,⟨Z1800,(R Z7165 u118 118),Z1800,Z1800⟩,(R u113 Z2958 113),Z4502⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6488 u118 118),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1978 40),Z7417,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z4886 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5227 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1282,(R Z6818 u94 94),Z1282,Z1282⟩,(R u48 Z2350 48),Z3868⟩,⟨⟨(R u88 Z385 88),(R Z5690 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1470,Z7041,Z1470,Z1470⟩,(R u113 Z2635 113),(R Z4200 u84 84)⟩,⟨⟨Z671,Z6136,Z671,Z671⟩,⟨Z1833,Z7215,Z1833,Z1833⟩,(R u127 (R u124 Z3050 124) 127),(R Z4656 u106 106)⟩,⟨⟨Z926,Z6572,Z926,Z926⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z7584 u94 94),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,Z3432,(R (R Z4934 u76 76) u84 84)⟩⟩,⟨⟨⟨Z180,(R Z5276 u84 84),Z180,Z180⟩,⟨Z1299,Z6844,Z1299,Z1299⟩,(R (R Z2396 u106 106) u112 112),Z3996⟩,⟨⟨(R u65 Z452 65),(R Z5817 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1518 22),(R Z7096 u94 94),(R u22 Z1518 22),(R u22 Z1518 22)⟩,Z2767,(R Z4252 u84 84)⟩,⟨⟨(R Z721 u94 94),Z6220,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1906,(R (R Z7246 u94 94) u118 118),Z1906,Z1906⟩,(R u63 Z3128 63),Z4760⟩,⟨⟨(R u22 Z1025 22),Z6688,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2139,(R Z7650 u118 118),Z2139,Z2139⟩,Z3536,(R Z4992 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5050 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z6746 u118 118),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R Z2212 u47 47),Z7758,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3645⟩,⟨⟨(R u22 Z255 22),(R Z5491 u106 106),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1337 u94 94),Z6917,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u113 Z2531 113),(R Z4082 u76 76)⟩,⟨⟨(R u15 Z519 15),Z5996,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1736,Z7131,Z1736,Z1736⟩,Z2912,Z4420⟩,⟨⟨(R u15 Z759 15),Z6412,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1942,Z7339,Z1942,Z1942⟩,(R (R (R Z3225 u94 94) u118 118) u128 128),(R Z4861 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5160,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1218 88),(R Z6768 u94 94),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R Z2318 u47 47),Z3773⟩,⟨⟨(R u15 Z308 15),Z5563,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1390 u95 95),Z6993,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u116 (R u113 Z2571 113) 116),Z4152⟩,⟨⟨(R u15 Z621 15),Z6080,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1814,Z7173,Z1814,Z1814⟩,(R Z2989 u60 60),Z4580⟩,⟨⟨(R u22 Z875 22),(R Z6512 u94 94),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R Z2025 u104 104),Z7430,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3317,(R (R Z4904 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5237 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1287,Z6824,Z1287,Z1287⟩,Z2358,Z3876⟩,⟨⟨(R Z401 u104 104),(R Z5761 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1493,Z7052,Z1493,Z1493⟩,(R u124 (R u116 Z2684 116) 124),(R Z4214 u84 84)⟩,⟨⟨Z694,(R Z6164 u118 118),Z694,Z694⟩,⟨(R u116 Z1852 116),Z7223,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u127 Z3063 127),Z4726⟩,⟨⟨(R Z964 u84 84),(R Z6596 u118 118),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2083,Z7622,Z2083,Z2083⟩,Z3460,(R Z4970 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5285 u84 84) u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1303,Z6858,Z1303,Z1303⟩,(R u127 (R u79 Z2443 79) 127),Z4012⟩,⟨⟨Z475,Z5831,Z475,Z475⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7106,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z2814 63),Z4322⟩,⟨⟨(R u15 Z731 15),(R Z6252 u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1922,(R Z7255 u118 118),Z1922,Z1922⟩,(R u127 Z3153 127),(R Z4771 u84 84)⟩,⟨⟨Z1064,Z6713,Z1064,Z1064⟩,⟨Z2143,Z7677,Z2143,Z2143⟩,Z3553,(R (R Z5014 u76 76) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18233 ok18233)
