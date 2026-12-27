import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 7748434245155675324458) (lf 57349)) (node (lf 8117414157133615939732) (lf 900803493190074392) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393151111) (lf 108858027065352) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974385) (lf 14496399455) (lf 1974385) (lf 1974385))) (node (node (lf 5033287691) (lf 3375481) (lf 882808888305942588) (lf 5033287691)) (node (lf 10994736881380318609451) (lf 95661001654316) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1728595) (lf 765693306889125908) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515496) (lf 1098976173398310920) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1204243) (lf 105564055535660) (lf 1098993765584797778) (lf 1204243)) (node (lf 64325524299797) (lf 11677630510) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 1004418177033715754) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 972875385442549772) (lf 974959) (lf 974959))) (node (node (lf 10330320810210796666888) (lf 14631329882) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33538661785629) (lf 119859653066816) (lf 33538661785629) (lf 33538661785629)) (node (lf 958565) (lf 990899682979577924) (lf 958565) (lf 958565)) (node (lf 3490073) (lf 846758101054357524) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597575) (lf 3359055) (lf 882798992701292586) (lf 1597575)) (node (lf 1319067) (lf 138548666662936) (lf 1319067) (lf 1319067)) (node (lf 118760746303684) (lf 7248535560) (lf 118760746303684) (lf 118760746303684)) (node (lf 7718199347) (lf 134153237332072) (lf 7718199347) (lf 7718199347))) (node (node (lf 24740152582155) (lf 3408255) (lf 103361341620284) (lf 24740152582155)) (node (lf 7315365933) (lf 837769590141796396) (lf 7315365933) (lf 7315365933)) (node (lf 1089988771729391762) (lf 945860935041040404) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615675) (lf 118760543928328) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 102265520603188) (lf 14161240211) (lf 14161240211)) (node (lf 1499289) (lf 1080966172666970164) (lf 1499289) (lf 1499289)) (node (lf 68725718605853) (lf 1004411580500721714) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 891789699281633292) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 684626313834856464) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 13825114190) (lf 516155) (lf 516155)) (node (lf 62129454243913) (lf 122610043633734) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227941) (lf 972892978165727252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 7231970451485188653106) (lf 4630683653)) (node (lf 2214830097) (lf 1134992876326256668) (lf 2214830097) (lf 2214830097)) (node (lf 1810635) (lf 846753702135431180) (lf 1810635) (lf 1810635)) (node (lf 66528305913909) (lf 76973061799944) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140973579) (lf 10939924496) (lf 990899677141106756) (lf 1140973579)) (node (lf 1433745) (lf 109956800512044) (lf 1433745) (lf 1433745)) (node (lf 12618104422856248672326) (lf 122606955348006) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727732084845) (lf 134148204101640) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 83418980840616371454885892) (lf 1080963977066709046) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399648939) (lf 14630469684) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 882810542942093372) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 801722100888158228) (lf 3187075) (lf 3187075))) (node (node (lf 51129237069845) (lf 95667175669776) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105537) (lf 138552827412566) (lf 2105537) (lf 2105537)) (node (lf 16040943819) (lf 990902981514461258) (lf 16040943819) (lf 16040943819)) (node (lf 3440943) (lf 882798990016725030) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 972888582132416562) (lf 13355901063)) (node (lf 160535408902148) (lf 7600959364060951412764) (lf 160535408902148) (lf 160535408902148)) (node (lf 13893197967) (lf 990896930777956364) (lf 13893197967) (lf 13893197967)) (node (lf 8121147479) (lf 103358119854088) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 837759151358033948) (lf 108858899759174) (lf 13892968591)) (node (lf 11289920815357093109778) (lf 16643981356) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 136903762043081) (lf 14496292902) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224719037) (lf 891789696731234316) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5838659591) (lf 13423108168) (lf 5838659591) (lf 5838659591)) (node (lf 35738222026805) (lf 8855301948771138011194) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892515) (lf 103361341546556) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 765693307761541140) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230805) (lf 131951059927056) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490495621) (lf 76972189384712) (lf 13490495621) (lf 13490495621)) (node (lf 13429788193594314358828) (lf 990907373118521426) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3359035) (lf 103361341259814) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 7453331375972059414570) (lf 155655)) (node (lf 270363) (lf 105563317338136) (lf 270363) (lf 270363)) (node (lf 8486430125394151096454) (lf 115455096930312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657386792662171752) (lf 120959097700444) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9597722763) (lf 3506553) (lf 909830485801779260) (lf 9597722763)) (node (lf 129205167055019) (lf 927837185984806956) (lf 129205167055019) (lf 129205167055019)) (node (lf 63228026216531) (lf 1004400583371014164) (lf 63228026216531) (lf 63228026216531)) (node (lf 1693423836756623464) (lf 945859281344233480) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5570207763) (lf 119857706909740) (lf 14496399464) (lf 5570207763)) (node (lf 30239992635415) (lf 9298276001523035996206) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 1004423674591936554) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 972880883000770572) (lf 2105595) (lf 2105595))) (node (node (lf 1261025489527668744) (lf 16107724912) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 95509714816837451367415836) (lf 113263120072776) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892455) (lf 107759119622212) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 7748515297854340235284) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3162451) (lf 909820590197129258) (lf 1335443)) (node (lf 1826977) (lf 10469343260) (lf 1826977) (lf 1826977)) (node (lf 58829174300683) (lf 134155384815624) (lf 58829174300683) (lf 58829174300683)) (node (lf 16443662515) (lf 134148204101727) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 8117459212916736180292) (lf 9887580933094851559428)) (node (lf 1433647) (lf 864793387331960876) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 122610043224084) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255135803) (lf 118761349333000) (lf 8255135803) (lf 8255135803))) (node (node (lf 29138736029715) (lf 1335348) (lf 29138736029715) (lf 29138736029715)) (node (lf 2040001) (lf 12885426228) (lf 2040001) (lf 2040001)) (node (lf 1567320846287716380) (lf 118760075051058) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658067569) (lf 945832894541742092) (lf 8658067569) (lf 8658067569))) (node (node (lf 85232590957988797898440714) (lf 702640712344371216) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564859) (lf 136353267253326) (lf 1564859) (lf 1564859)) (node (lf 66528037642313) (lf 108858631249990) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 9002956945263654748180) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3293533) (lf 8117414167024857743410) (lf 13221666949)) (node (lf 4362346513) (lf 7379535384781250838556) (lf 4362346513) (lf 4362346513)) (node (lf 14832722061) (lf 1004410478438940684) (lf 14832722061) (lf 14832722061)) (node (lf 112434528969722038816768052) (lf 846758097832804360) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3154239499) (lf 1134996725959720976) (lf 1098986069003403332) (lf 3154239499)) (node (lf 1974417) (lf 1080973869248479276) (lf 1974417) (lf 1974417)) (node (lf 135804250415315) (lf 105015977410598) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329366077) (lf 6936642381429482881036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 702645114753925252) (lf 13087752250) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 138001394393259) (lf 102266795671606) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 1004413780195098684) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 945837291111497748) (lf 3260675) (lf 3260675))) (node (node (lf 51129505521677) (lf 7896026197850478526480) (lf 51129505521677) (lf 51129505521677)) (node (lf 614467) (lf 136355548954736) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 111057654505546) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 1098971775351734310) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 118759202062386) (lf 13745036271621)) (node (lf 56628540203047) (lf 9150485866255372320796) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717255) (lf 76972794044428) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130791) (lf 891806189405683720) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 10469531676) (lf 118760812675146) (lf 10035172900632860393480)) (node (lf 837769598262853778) (lf 864786790262145070) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354006221000) (lf 12818645030) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153060609606975676) (lf 1098955282677284876) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12282175639) (lf 13825065027) (lf 12282175639) (lf 12282175639)) (node (lf 33539064504365) (lf 113262180548666) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990851) (lf 1099000917242314812) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 7305712375291212873748) (lf 3440913) (lf 3440913))) (node (node (lf 88521223348365) (lf 7084252369413516525592) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834058006599) (lf 122605478772744) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960495) (lf 115461539594322) (lf 7449960495) (lf 7449960495)) (node (lf 3506491) (lf 107759387836454) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 846770195413827626) (lf 1106053)) (node (lf 221207) (lf 113259898847256) (lf 221207) (lf 221207)) (node (lf 57729259987013) (lf 14967046152) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974511) (lf 120953527591004) (lf 1974511) (lf 1974511))) (node (node (lf 11476787339) (lf 3375485) (lf 9002956967253887303740) (lf 11476787339)) (node (lf 1053944578863022218) (lf 105557411659820) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438002440724053245970) (lf 882810540257738772) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130777) (lf 103361341259784) (lf 16712130777) (lf 16712130777))) (node (node (lf 5570453523) (lf 136350381572140) (lf 1098999263142936668) (lf 5570453523)) (node (lf 11437512784544503480342) (lf 963870381587218484) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956933029675210) (lf 105014769844266) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 7305793435686459179020) (lf 2105535) (lf 2105535))) (node (node (lf 10805780629) (lf 16913031292) (lf 10805780629) (lf 10805780629)) (node (lf 139101174472861) (lf 8043744296414825070664) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274535) (lf 122608700719172) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 882786898073387028) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3424597) (lf 990910676686569514) (lf 872488965)) (node (lf 1826971) (lf 95667980976156) (lf 1826971) (lf 1826971)) (node (lf 12175328519691862294538) (lf 105012756004876) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315699) (lf 765688905285599240) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652997286160605188) (lf 734172510832263184) (lf 972892981386952772) (lf 9887652997286160605188)) (node (lf 11142328850567594852366) (lf 1135009369000722476) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 105013293416468) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980598971) (lf 14496366600) (lf 16980598971) (lf 16980598971))) (node (node (lf 46731190542357) (lf 138546787147828) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 1135017065582231604) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 990889780932476978) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969217) (lf 118756651925516) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698127515) (lf 864770297587662864) (lf 14698127515) (lf 14698127515)) (node (lf 1441187619047702560) (lf 14630469716) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 13282196226605860028488) (lf 122608834936902) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162411) (lf 1098997066267262996) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 7305793456577180106802) (lf 1543577607)) (node (lf 10805780625) (lf 9150422815860589019164) (lf 10805780625) (lf 10805780625)) (node (lf 14832672909) (lf 909804096918732812) (lf 14832672909) (lf 14832672909)) (node (lf 1135043461982863588) (lf 945837291111350280) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301985295) (lf 13087473688) (lf 8117513257211776352326) (lf 5301985295)) (node (lf 30240126951443) (lf 13825065004) (lf 30240126951443) (lf 30240126951443)) (node (lf 135804116164807) (lf 122608700391462) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 8117234002149041668108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85772108734596) (lf 900825489529700416) (lf 85772108734596) (lf 85772108734596)) (node (lf 138001260109979) (lf 12214501430) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 122610043551804) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 81371108524052) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569869) (lf 9298023783451228373008) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 122605479125012) (lf 1663171) (lf 1663171)) (node (lf 62129722662957) (lf 122609103372362) (lf 62129722662957) (lf 62129722662957)) (node (lf 3424565) (lf 118759201587238) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143286557491204) (lf 3457393) (lf 1098976173398753330) (lf 9740205143286557491204)) (node (lf 1324114369164197927) (lf 981870486714220572) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1695889) (lf 122604942622732) (lf 1695889) (lf 1695889)) (node (lf 16577880247) (lf 1098971775351734280) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971768328) (lf 10939170860) (lf 1098989367538286666) (lf 1224996691971768328)) (node (lf 8929061901273685835922) (lf 1135002771930906670) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1117012018962432152) (lf 134153237332006) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153060609204125884) (lf 972870987395973132) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12282159239) (lf 688195) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860077) (lf 136351925076026) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 909834883244310596) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 801722104512135188) (lf 3178773) (lf 3178773))) (node (node (lf 121506840682637) (lf 83566373732376) (lf 121506840682637) (lf 121506840682637)) (node (lf 98530627489893313900199942) (lf 93464864047112) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194319) (lf 1098993765584724050) (lf 16175194319) (lf 16175194319)) (node (lf 3375425) (lf 111057922768934) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 7748515309948968140842) (lf 1597573)) (node (lf 778263) (lf 119856968712216) (lf 778263) (lf 778263)) (node (lf 13490512069) (lf 12818645000) (lf 13490512069) (lf 13490512069)) (node (lf 7852679219) (lf 1099000919389798492) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 3506557) (lf 1098997068951617596) (lf 13624500363)) (node (lf 7315234859) (lf 117653515960364) (lf 7315234859) (lf 7315234859)) (node (lf 133605092909203) (lf 1004411578487455764) (lf 133605092909203) (lf 133605092909203)) (node (lf 17249018073) (lf 990899676335603720) (lf 17249018073) (lf 17249018073))) (node (node (lf 14161191059) (lf 95662008336430) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161174) (lf 864793387331960884) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956382669815962) (lf 860290894866645042) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 882782500026875916) (lf 2056383) (lf 2056383))) (node (node (lf 972865490711134356) (lf 1135043458626453624) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1135012671898730652) (lf 136352864600136) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911047) (lf 909835982755938374) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 891794097328144404) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 990885383758381098) (lf 1409392645)) (node (lf 1564815) (lf 900805692213329948) (lf 1564815) (lf 1564815)) (node (lf 14698504331) (lf 1004396184787566604) (lf 14698504331) (lf 14698504331)) (node (lf 66528306159669) (lf 891789696731021320) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10537279629) (lf 819744752043212816) (lf 990910678431400004) (lf 10537279629)) (node (lf 16040452239) (lf 1080969471201902636) (lf 16040452239) (lf 16040452239)) (node (lf 64327135043605) (lf 81371108990996) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 120953527566344) (lf 16846250171) (lf 16846250171))) (node (node (lf 46732801187861) (lf 107214598209590) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924949019) (lf 688180) (lf 67623924949019) (lf 67623924949019)) (node (lf 778331) (lf 105015306715186) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 9003001976861882023948) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111115) (lf 9664036880) (lf 14698111115) (lf 14698111115)) (node (lf 1441222253865320480) (lf 16912449620) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315742763) (lf 1004418179181199434) (lf 7315742763) (lf 7315742763)) (node (lf 3391789) (lf 81371109064724) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 9002893911361545863218) (lf 2617434119)) (node (lf 1466531) (lf 105563585773596) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 1004418175020449804) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 138554908754148) (lf 81371108376584) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222795) (lf 85766403620892) (lf 118760544239686) (lf 11745222795)) (node (lf 32439284424723) (lf 14362001452) (lf 32439284424723) (lf 32439284424723)) (node (lf 8191327264458147414166) (lf 122609103093798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067245789) (lf 765688905285812236) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3691192343) (lf 12885450816) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 7379562422871689527354) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 103361072848956) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 7231889370199221420052) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663780156267462668) (lf 113259361976336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953868501719538221060) (lf 14497079391) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 110016824881924623630630956) (lf 118761350226002) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3424567) (lf 891816085010481190) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1812045835) (lf 3277173) (lf 7748515319844572790844) (lf 1812045835)) (node (lf 32438747504683) (lf 119857237147676) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646737) (lf 105013292875796) (lf 1646737) (lf 1646737)) (node (lf 9150697582724241866934) (lf 909824986230177800) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805715085) (lf 100060054863916) (lf 1098997070428012626) (lf 10805715085)) (node (lf 7852171315) (lf 7600959373956556062766) (lf 7852171315) (lf 7852171315)) (node (lf 67626206978123) (lf 882810541734133802) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056863) (lf 9002776796880513089548) (lf 1056863) (lf 1056863))) (node (node (lf 1253401) (lf 981902379597906006) (lf 1253401) (lf 1253401)) (node (lf 68723839311925) (lf 9298059838636526469184) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852630117) (lf 1004418178778546244) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 7453331363877431509012) (lf 3375385) (lf 3375385))) (node (node (lf 121508719730837) (lf 981868287690637336) (lf 121508719730837) (lf 121508719730837)) (node (lf 127007486189767) (lf 122608163454984) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911055) (lf 122610312216668) (lf 16040911055) (lf 16040911055)) (node (lf 3506497) (lf 134154915053606) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 9002812842170206535722) (lf 90117)) (node (lf 8117414157133615939724) (lf 83568521281560) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023044231) (lf 111063492804616) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856946281) (lf 14967046252) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885902347) (lf 3408249) (lf 9002893916859104002108) (lf 2885902347)) (node (lf 10994736874783114616842) (lf 819750793317302316) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 50033618231379) (lf 1004396185324437524) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259515496) (lf 882808885621522440) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1543675923) (lf 105557613084716) (lf 120960775422044) (lf 1543675923)) (node (lf 7852171285) (lf 131953073193006) (lf 7852171285) (lf 7852171285)) (node (lf 121510733439179) (lf 118760074985514) (lf 121510733439179) (lf 121510733439179)) (node (lf 974943) (lf 801717706465624076) (lf 974943) (lf 974943))) (node (node (lf 1261025489527685140) (lf 1080983768276009050) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 68723570810925) (lf 131954281152576) (lf 68723570810925) (lf 68723570810925)) (node (lf 827461) (lf 990899676537126980) (lf 827461) (lf 827461)) (node (lf 3522841) (lf 9002857866071852417044) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1204363) (lf 3440975) (lf 9002893906963499352106) (lf 1204363)) (node (lf 1319063) (lf 85765396987932) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 14966161416) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 134148204068959) (lf 16577896691) (lf 16577896691))) (node (node (lf 24740152582149) (lf 3441023) (lf 1098981670956892220) (lf 24740152582149)) (node (lf 7315234829) (lf 900819985864507436) (lf 7315234829) (lf 7315234829)) (node (lf 1089990970752647314) (lf 1004418175557320724) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255332443) (lf 108858899480584) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161436819) (lf 105564055535668) (lf 14161436819) (lf 14161436819)) (node (lf 2039991) (lf 1135009369000722484) (lf 2039991) (lf 2039991)) (node (lf 68725718556701) (lf 909832140035276850) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 909804097522712588) (lf 1958079) (lf 1958079))) (node (node (lf 3959644179) (lf 83572547584016) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 117661569302606) (lf 516151) (lf 516151)) (node (lf 66527500755017) (lf 990900776048754758) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260709) (lf 8117513229723985657876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 565253) (lf 3178845) (lf 7453331380370105925682) (lf 565253)) (node (lf 4362346525) (lf 7379517370382741323804) (lf 4362346525) (lf 4362346525)) (node (lf 1663117) (lf 1004406080392364044) (lf 1663117) (lf 1663117)) (node (lf 68727329169461) (lf 1098955282677071880) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1140973575) (lf 13087408144) (lf 990899677409542212) (lf 1140973575)) (node (lf 1974447) (lf 963880277192015916) (lf 1974447) (lf 1974447)) (node (lf 12618104422856248672278) (lf 105015306240038) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889558125) (lf 666609713215078412) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 86321931657363) (lf 1135007172595253302) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916399648923) (lf 16107044916) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 882808887433527356) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 846758097832951828) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025421) (lf 864770297587728400) (lf 33537051025421) (lf 33537051025421)) (node (lf 17248559265) (lf 131956025983066) (lf 17248559265) (lf 17248559265)) (node (lf 16040943787) (lf 990902975072010314) (lf 16040943787) (lf 16040943787)) (node (lf 3457327) (lf 891806189405683750) (lf 3457327) (lf 3457327)))) (node (node (node (lf 108861718642823) (lf 3244397) (lf 9002920932959310135346) (lf 108861718642823)) (node (lf 160535408967684) (lf 900805693018800156) (lf 160535408967684) (lf 160535408967684)) (node (lf 16040714439) (lf 990868890211549196) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 7248068616) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842263877932630150) (lf 864780749122306076) (lf 1098987168515031110) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 16912449580) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441666201) (lf 14967046182) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304224522429) (lf 909804095509151756) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5838921751) (lf 13422362691) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026797) (lf 9150449853951027707962) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 122608163848252) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 9002776801278559600660) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186381) (lf 136349106503696) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369543813) (lf 122604941836296) (lf 15369543813) (lf 15369543813)) (node (lf 7584211051) (lf 1004423677276291154) (lf 7584211051) (lf 7584211051)) (node (lf 3391803) (lf 1098981670956531750) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548871) (lf 3162439) (lf 7748479281151949111338) (lf 548871)) (node (lf 270359) (lf 9298023787849274884120) (lf 270359) (lf 270359)) (node (lf 8486466154191170060422) (lf 122609640030216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657395039200723052) (lf 120953259155548) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10403029131) (lf 3539321) (lf 9002920938456868274236) (lf 10403029131)) (node (lf 837765199679471754) (lf 11677319212) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618214931) (lf 860290892853379092) (lf 50033618214931) (lf 50033618214931)) (node (lf 1693423836756607080) (lf 118759872757768) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 3422740499) (lf 1335340) (lf 134154915053672) (lf 3422740499)) (node (lf 65424633258023) (lf 837769590141796404) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 105014769811498) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 846753702739410956) (lf 2105591) (lf 2105591))) (node (node (lf 10268893333) (lf 16644333688) (lf 10268893333) (lf 10268893333)) (node (lf 106115557187741) (lf 13422461000) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449944167) (lf 122608700686404) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 972885281584218132) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3227987) (lf 909820590465564714) (lf 1597587)) (node (lf 1269911) (lf 1116978477548273692) (lf 1269911) (lf 1269911)) (node (lf 12175328519692063694914) (lf 860268902083624972) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880275) (lf 134155384815724) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652990688889487364) (lf 89620667195420) (lf 891820485607211076) (lf 9887652990688889487364)) (node (lf 25841409253391) (lf 900822184887795756) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995624981) (lf 990896931314827284) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599027) (lf 990907372917112840) (lf 16980599027) (lf 16980599027))) (node (node (lf 46730922074131) (lf 1597492) (lf 46730922074131) (lf 46730922074131)) (node (lf 16711688345) (lf 1080969471201902644) (lf 16711688345) (lf 16711688345)) (node (lf 1567320846287667228) (lf 118759201955890) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 8658067521) (lf 9002956940865608237068) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 85771570872336) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 138552290541646) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044900) (lf 122608834904134) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211559) (lf 990910675210174484) (lf 3211559) (lf 3211559)))) (node (node (node (lf 107762072780933) (lf 3342685) (lf 846774593460338738) (lf 107762072780933)) (node (lf 10805813401) (lf 837755298235498524) (lf 10805813401) (lf 10805813401)) (node (lf 1810629) (lf 891817738975625228) (lf 1810629) (lf 1810629)) (node (lf 112434676543674628493180980) (lf 882786895388639240) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301723147) (lf 89620398571544) (lf 1098986069003436100) (lf 5301723147)) (node (lf 131954281660560) (lf 1117002666804314156) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441748119) (lf 122608163455014) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329235005) (lf 7231790286609372577804) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85772108734610) (lf 1080966176089964602) (lf 85772108734610) (lf 85772108734610)) (node (lf 138001394393243) (lf 105565330604086) (lf 138001394393243) (lf 138001394393243)) (node (lf 942183) (lf 945859282216828988) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 118757188222996) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 100065222246416) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 138554572243056) (lf 680003) (lf 680003)) (node (lf 1126030764498567338) (lf 122609103339594) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3227955) (lf 846774590507466790) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 1098997068280528946) (lf 40133852274697)) (node (lf 56628003266567) (lf 9298059818845317169180) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092016033906830) (lf 122604942589964) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 118758664650760) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224988445433233416) (lf 13087506460) (lf 1098997069891141706) (lf 1224988445433233416)) (node (lf 1089973376620322978) (lf 95663149187118) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311374549144) (lf 14966128678) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445872513900345000124) (lf 6936741460621285212172) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429659287) (lf 13826023502) (lf 14429659287) (lf 14429659287)) (node (lf 33539064504349) (lf 12482936890) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 891820484734795844) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 7453286327881157722132) (lf 3457297) (lf 3457297))) (node (node (lf 103914654638229) (lf 7379400274593406222360) (lf 103914654638229) (lf 103914654638229)) (node (lf 56630687948871) (lf 12818104328) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 115455969452114) (lf 7449731119) (lf 7449731119)) (node (lf 3522875) (lf 1098986069003108390) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 846770195682263082) (lf 1138821)) (node (lf 221199) (lf 10201235480) (lf 221199) (lf 221199)) (node (lf 40136939708425) (lf 120959097602056) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105585) (lf 122610311331932) (lf 2105585) (lf 2105585))) (node (node (lf 13624270987) (lf 3391869) (lf 990910677894529084) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 109955995041836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 882786897200971796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303956283609) (lf 1098981670956531720) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10134659219) (lf 136352529055788) (lf 134148204101736) (lf 10134659219)) (node (lf 12282388631) (lf 12214255668) (lf 12282388631) (lf 12282388631)) (node (lf 8191345281055680184474) (lf 122606955888682) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 7748515293456293724172) (lf 2056439) (lf 2056439))) (node (node (lf 119307817394325) (lf 1117024659922944112) (lf 119307817394325) (lf 119307817394325)) (node (lf 105565801365660) (lf 117661166649416) (lf 105565801365660) (lf 105565801365660)) (node (lf 7449927719) (lf 1098986074036666436) (lf 7449927719) (lf 7449927719)) (node (lf 3408159) (lf 9002893894868871446548) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 118758665158698) (lf 1409359877)) (node (lf 1237135) (lf 819740897712701468) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 76972189597708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 801717702841434120) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720907) (lf 89619861700624) (lf 8117513256112264724548) (lf 86321394720907)) (node (lf 11142328850567594819598) (lf 900825483422728236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 81370840555540) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 14496399368) (lf 16846315739) (lf 16846315739))) (node (node (lf 29138736029701) (lf 138551552344116) (lf 29138736029701) (lf 29138736029701)) (node (lf 33539064487979) (lf 113255335444532) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 1004423675128807474) (lf 16980353181) (lf 16980353181)) (node (lf 17249050873) (lf 1098997065730392076) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627475) (lf 900799095143497744) (lf 12550627475) (lf 12550627475)) (node (lf 1441222253865320508) (lf 1135026961187029076) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1925227) (lf 1099000917913403462) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 990873288862040084) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 972885283597484082) (lf 2617319431)) (node (lf 12953329817) (lf 9297996768450533867548) (lf 12953329817) (lf 12953329817)) (node (lf 120959836651660) (lf 1004413776973873164) (lf 120959836651660) (lf 120959836651660)) (node (lf 1135043461982863588) (lf 118757188075528) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956875) (lf 1080953530968047640) (lf 9002956972751445442630) (lf 9731956875)) (node (lf 63225610018867) (lf 688172) (lf 63225610018867) (lf 63225610018867)) (node (lf 118211661586583) (lf 108864469516326) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 666609717644263436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 927847087293972544) (lf 1237015) (lf 1237015)) (node (lf 138001260044443) (lf 117659958689846) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 990896933999181884) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 1098959680723795988) (lf 3350935) (lf 3350935))) (node (node (lf 85835946946058649289785356) (lf 7600959357463881646096) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 14965792806) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 1098989372571549770) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506485) (lf 97863783039014) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205143287027277828) (lf 3482023) (lf 1098976173398786098) (lf 9740205143287027277828)) (node (lf 1324114368627269638) (lf 10469670940) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13893181585) (lf 1098983321835044876) (lf 13893181585) (lf 13893181585)) (node (lf 16577781975) (lf 846774590507466760) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 4496719916) (lf 990910679370924114) (lf 9731956877)) (node (lf 4094074931) (lf 100067235512366) (lf 4094074931) (lf 4094074931)) (node (lf 136354006106264) (lf 134155384815654) (lf 136354006106264) (lf 136354006106264)) (node (lf 1056891) (lf 8117333081340843999244) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 1597524) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 138550948364346) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 1004413780731969604) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 801722104780570644) (lf 3277077) (lf 3277077))) (node (node (lf 121508719763613) (lf 864774695634173976) (lf 121508719763613) (lf 121508719763613)) (node (lf 98531217785703672605851654) (lf 105015306240008) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194287) (lf 1099000918718709842) (lf 16175194287) (lf 16175194287)) (node (lf 3408193) (lf 1098993765584617510) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 972885283060613162) (lf 1138823)) (node (lf 516111) (lf 9298140881439586730008) (lf 516111) (lf 516111)) (node (lf 119310502125765) (lf 6980100104) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986896979) (lf 12818677864) (lf 7986896979) (lf 7986896979))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 990895279094595644) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 426028) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361344659) (lf 909832138022010900) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153058410315284696) (lf 107759119400968) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013723795) (lf 11678277678) (lf 12013723795) (lf 12013723795)) (node (lf 1581239) (lf 900822184887795764) (lf 1581239) (lf 1581239)) (node (lf 1810525) (lf 1004406082942500914) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 9002893890470824935436) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 5756068777307456864272) (lf 1269787) (lf 1269787)) (node (lf 138551351550108) (lf 138551887888456) (lf 138551351550108) (lf 138551351550108)) (node (lf 16577781959) (lf 1004413780866187334) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 9002902902068126203924) (lf 3522847) (lf 3522847)))) (node (node (node (lf 106501) (lf 3391835) (lf 93465736970282) (lf 106501)) (node (lf 8191210140627507527822) (lf 85767544537116) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 860285394758287372) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727329415221) (lf 909804095508938760) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537246853) (lf 864780748316999696) (lf 118760409989188) (lf 10537246853)) (node (lf 131403384971407) (lf 1116998268757737516) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308438262509879316) (lf 122605479493652) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846119099) (lf 1098999263142838280) (lf 16846119099) (lf 16846119099))) (node (node (lf 83417800140907063963435012) (lf 981884785264377910) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665770) (lf 131948912214068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778327) (lf 122607492759602) (lf 778327) (lf 778327)) (node (lf 17249018049) (lf 76973062553612) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698373275) (lf 1116971880478507024) (lf 14698373275) (lf 14698373275)) (node (lf 1581245) (lf 119861129461846) (lf 1581245) (lf 1581245)) (node (lf 7449960523) (lf 118760813355082) (lf 7449960523) (lf 7449960523)) (node (lf 3457325) (lf 1098959680724336660) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 972886383109128242) (lf 4764917767)) (node (lf 6778429485) (lf 8855301932278463594524) (lf 6778429485) (lf 6778429485)) (node (lf 12322920488879339913230) (lf 118760074739724) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138555110105316) (lf 1098959680723648520) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13892706443) (lf 107212853051420) (lf 1098997069622706246) (lf 13892706443)) (node (lf 63225878470707) (lf 14630469676) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061571222) (lf 115461539381286) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067245757) (lf 801717702841647116) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838675991) (lf 13087801408) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 864793388674187322) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 105015977771068) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 972870987932844052) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736230924) (lf 9664364560) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940559313576148996) (lf 122610311200831) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429734148749317144620) (lf 118761349439570) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3473719) (lf 118759872757798) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2885787659) (lf 3309941) (lf 972885284268572732) (lf 2885787659)) (node (lf 58827831877675) (lf 131951865233436) (lf 58827831877675) (lf 58827831877675)) (node (lf 1974417) (lf 81370236108820) (lf 1974417) (lf 1974417)) (node (lf 2039929) (lf 118759201587208) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 102265520603180) (lf 990907373722501202) (lf 10805715085)) (node (lf 64324987412501) (lf 109962840309806) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398212635) (lf 1004410480452206634) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007735) (lf 6936777489418304241676) (lf 1007735) (lf 1007735))) (node (node (lf 13745439023113) (lf 14362632278) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738221912093) (lf 113262583201856) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315693637) (lf 118760410701892) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 972880883537641492) (lf 3408153) (lf 3408153))) (node (node (lf 121508719730829) (lf 10200907800) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023060679) (lf 107764957872136) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911023) (lf 14496366687) (lf 16040911023) (lf 16040911023)) (node (lf 3522881) (lf 7248609318) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 7231970447087142141994) (lf 155653)) (node (lf 8117414155484147122316) (lf 10200973336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486466157489772093634) (lf 111057050353672) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 70926084186217) (lf 134154915668084) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033385995) (lf 3424633) (lf 8117459208518689669180) (lf 5033385995)) (node (lf 10994736881380184383498) (lf 837765192095219756) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 47834460741651) (lf 860285395295158292) (lf 47834460741651) (lf 47834460741651)) (node (lf 1693423836756623476) (lf 891816085010481160) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1812111379) (lf 10939433004) (lf 120960775454812) (lf 1812111379)) (node (lf 11363716799950764785684) (lf 136351119769646) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 138003542139091) (lf 990896932791222314) (lf 138003542139091) (lf 138003542139091)) (node (lf 909407) (lf 9002812825677532119052) (lf 909407) (lf 909407))) (node (node (lf 1261021641035644936) (lf 1135026963804553306) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 68723570810909) (lf 136352327729216) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547845) (lf 1004423676336767044) (lf 16443547845) (lf 16443547845)) (node (lf 3244315) (lf 7305793440084505690132) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3490127) (lf 891806191687614506) (lf 1335435)) (node (lf 1319055) (lf 900805692213264412) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 134153237331976) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 134155384815720) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740957921293) (lf 3473791) (lf 1098981670956924988) (lf 24740957921293)) (node (lf 59927477723149) (lf 963870381587218476) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206034056095482002) (lf 118760074805268) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332411) (lf 1098987168514752520) (lf 8255332411) (lf 8255332411))) (node (node (lf 7748434236364146507923) (lf 13086916660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711606425) (lf 900825483422728244) (lf 16711606425) (lf 16711606425)) (node (lf 1567320846287716436) (lf 909824987639660594) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9445859000902036996286) (lf 972892977628856332) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959644171) (lf 702640710196887568) (lf 3959644171) (lf 3959644171)) (node (lf 516143) (lf 119860592590926) (lf 516143) (lf 516143)) (node (lf 66528037642341) (lf 1004423676470984774) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 945837292588253204) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3244381) (lf 7748479285549995622450) (lf 10000375941)) (node (lf 2214797329) (lf 100066027552796) (lf 2214797329) (lf 2214797329)) (node (lf 14832722117) (lf 882810539720867852) (lf 14832722117) (lf 14832722117)) (node (lf 112434676557187077582389332) (lf 81366410756104) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3154255887) (lf 1080953530431176720) (lf 9003002007648207601732) (lf 3154255887)) (node (lf 1581201) (lf 981894675969933356) (lf 1581201) (lf 1581201)) (node (lf 12618104422856248573974) (lf 122607492284454) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889492573) (lf 6272559594774731063308) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 86321931657349) (lf 864793393975787578) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001394393267) (lf 16643981364) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 1004410481660166204) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 882786895388786708) (lf 3219847) (lf 3219847))) (node (node (lf 33537319477269) (lf 79170474770448) (lf 33537319477269) (lf 33537319477269)) (node (lf 565315) (lf 136354072559706) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 1004423676739420234) (lf 16846250187) (lf 16846250187)) (node (lf 3506479) (lf 93465468026918) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13745036271623) (lf 3309933) (lf 990910677223440434) (lf 13745036271623)) (node (lf 1315106070263595012) (lf 8043681221830785957916) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 13893165199) (lf 1004423672578670604) (lf 13893165199) (lf 13893165199)) (node (lf 7986667575) (lf 846770192460890120) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 927831143905607708) (lf 9002956974950468698186) (lf 1187857)) (node (lf 133603213631667) (lf 1135043453861691436) (lf 133603213631667) (lf 133603213631667)) (node (lf 136903762043033) (lf 120959097602086) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104664395965) (lf 118756651352076) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268893331) (lf 13423370312) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026781) (lf 9298023806540972556346) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 1098983325056270396) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 6936777493816350752788) (lf 3375377) (lf 3375377))) (node (node (lf 121506572230797) (lf 138548129792016) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026930679425286276) (lf 105013292728328) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584211023) (lf 115455701016658) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 945863679390810150) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 972880885014036522) (lf 155659)) (node (lf 270351) (lf 900803493995544600) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 14497079304) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200723048) (lf 122610311299164) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476770955) (lf 3187075) (lf 972892980850081852) (lf 11476770955)) (node (lf 1053944579064422562) (lf 100059182432300) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020456222141603906) (lf 846758100181942292) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775554777) (lf 990895278289027080) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3422773267) (lf 1597484) (lf 134154915053676) (lf 3422773267)) (node (lf 65424633159703) (lf 864791188308672564) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855771) (lf 93465468461098) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 846753703007846412) (lf 2105583) (lf 2105583))) (node (node (lf 119307280507029) (lf 16644595832) (lf 119307280507029) (lf 119307280507029)) (node (lf 139101174472891) (lf 1117002666804412488) (lf 139101174472891) (lf 139101174472891)) (node (lf 7986815079) (lf 107764958199876) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 8117450179329202356244) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 945849387216158762) (lf 7158066364012550996100)) (node (lf 1269903) (lf 1134992876326191132) (lf 1269903) (lf 1269903)) (node (lf 12175256455500754599946) (lf 666609717040283660) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880243) (lf 666609712007053320) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652997286160605194) (lf 10939293740) (lf 9002902928456405270596) (lf 9887652997286160605194)) (node (lf 61026049810471) (lf 12482723884) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158341) (lf 990873288258060308) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599019) (lf 1098993765584617480) (lf 16980599019) (lf 16980599019))) (node (node (lf 46731190509587) (lf 131952334995508) (lf 46731190509587) (lf 46731190509587)) (node (lf 2039961) (lf 109956800512052) (lf 2039961) (lf 2039961)) (node (lf 16980353243) (lf 122610043469874) (lf 16980353243) (lf 16980353243)) (node (lf 8658034801) (lf 990910674673303564) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 79168327221264) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 9298276019115222040654) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040712) (lf 108864469827654) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309863) (lf 118757188763668) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3318163) (lf 846774593728774194) (lf 1105927)) (node (lf 10805813393) (lf 102265050841116) (lf 10805813393) (lf 10805813393)) (node (lf 1613965) (lf 891789698409218060) (lf 1613965) (lf 1613965)) (node (lf 139104933028083) (lf 891794094777597960) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154239495) (lf 107212584615960) (lf 972888583474593862) (lf 3154239495)) (node (lf 1466419) (lf 1135017065582231596) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 107764957872166) (lf 135804250415303) (lf 135804250415303)) (node (lf 68726792364093) (lf 7748299120674179547148) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 83572884127876) (lf 1116994973108994106) (lf 83572884127876) (lf 83572884127876)) (node (lf 102816351084699) (lf 109963377180726) (lf 102816351084699) (lf 102816351084699)) (node (lf 843843) (lf 1004418178241675324) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 990873288056291348) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 102264245534736) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 138555109113976) (lf 1614019) (lf 1614019)) (node (lf 68727060930667) (lf 111063493083210) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326259) (lf 882803388063301670) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 9003001997752602951730) (lf 9739988966106397196292)) (node (lf 56628540137479) (lf 927827290783072284) (lf 56628540137479) (lf 56628540137479)) (node (lf 1695945) (lf 105012756578316) (lf 1695945) (lf 1695945)) (node (lf 16712130743) (lf 93465468026888) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971784716) (lf 1080953531236483100) (lf 990902975675990090) (lf 1224996691971784716)) (node (lf 1089971177395601554) (lf 11677368366) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136354006220952) (lf 12818677798) (lf 136354006220952) (lf 136354006220952)) (node (lf 1153060609606779068) (lf 7231889365801174908940) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12282159251) (lf 117660831105108) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860085) (lf 119859250413626) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 1004411581708681284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 972875385979420692) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682645) (lf 7600761203478323494936) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834057990151) (lf 14965587976) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194347) (lf 122609640243282) (lf 16175194347) (lf 16175194347)) (node (lf 3277117) (lf 118760543928358) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 9002857878166480322602) (lf 1204357)) (node (lf 778267) (lf 1134990677303263256) (lf 778267) (lf 778267)) (node (lf 57729259986953) (lf 120952655151112) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990771) (lf 1098999268176199772) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 3416479) (lf 118759873118268) (lf 11476885643)) (node (lf 4094009387) (lf 113254932578348) (lf 4094009387) (lf 4094009387)) (node (lf 102158438020456222074355730) (lf 1004410478975811604) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17249018101) (lf 945863679390810120) (lf 17249018101) (lf 17249018101))) (node (node (lf 10403094675) (lf 138549404860460) (lf 10403094675) (lf 10403094675)) (node (lf 16577388723) (lf 1080963973643681844) (lf 16577388723) (lf 16577388723)) (node (lf 9224371956933029675162) (lf 1098983323848310826) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 972885281047347212) (lf 2056431) (lf 2056431))) (node (node (lf 14563877013) (lf 1135039058432458864) (lf 14563877013) (lf 14563877013)) (node (lf 138551351550138) (lf 119860189937736) (lf 138551351550138) (lf 138551351550138)) (node (lf 7986798631) (lf 1098986069003329604) (lf 7986798631) (lf 7986798631)) (node (lf 3440927) (lf 972886381095862292) (lf 3440927) (lf 3440927)))) (node (node (node (lf 73733) (lf 3424599) (lf 118758665191466) (lf 73733)) (node (lf 1564823) (lf 837755296490618908) (lf 1564823) (lf 1564823)) (node (lf 14698537163) (lf 122604942049292) (lf 14698537163) (lf 14698537163)) (node (lf 2007157) (lf 846753699786227720) (lf 2007157) (lf 2007157))) (node (node (lf 10537246859) (lf 79169333854224) (lf 945863680867319876) (lf 10537246859)) (node (lf 11745452175) (lf 105558753935404) (lf 11745452175) (lf 11745452175)) (node (lf 51132995510293) (lf 122605479460884) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 134154915053576) (lf 16846315707) (lf 16846315707))) (node (node (lf 46732801155093) (lf 837769597188259894) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439015923739) (lf 13825065012) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553297944732) (lf 105015306682418) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050865) (lf 990868890815528972) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111123) (lf 927820693310373904) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 16107044948) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255283307) (lf 945866985240674378) (lf 8255283307) (lf 8255283307)) (node (lf 3244331) (lf 990873289130475540) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 882803390479368242) (lf 4764803079)) (node (lf 864779649611399312) (lf 7379562406379015110684) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1695823) (lf 945860934504169484) (lf 1695823) (lf 1695823)) (node (lf 138555110105330) (lf 990873288056143880) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9731956871) (lf 1134996726496591896) (lf 990910678565617734) (lf 9731956871)) (node (lf 32439150206995) (lf 136347495596076) (lf 32439150206995) (lf 32439150206995)) (node (lf 135804116066455) (lf 122608834625574) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852565098911132447113276) (lf 666609717912698892) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910035) (lf 981890282822516800) (lf 1677910035) (lf 1677910035)) (node (lf 7010609527555859234970) (lf 131953610063926) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 990895278490615868) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 6567806583544469602324) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 109960827043856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 107764958093380) (lf 1613893) (lf 1613893)) (node (lf 68726792429613) (lf 1098989367538212938) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359031) (lf 1098976173398310950) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138699) (lf 3506545) (lf 7305793462074738245692) (lf 1138699)) (node (lf 1324114369164140550) (lf 1080949679992766492) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 16174932113) (lf 1098955282677751820) (lf 16174932113) (lf 16174932113)) (node (lf 16577781943) (lf 882803388063301640) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956877) (lf 13086654508) (lf 118761349513298) (lf 9731956877)) (node (lf 33538661834773) (lf 7600923345159537033262) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 860285396771553322) (lf 1794139) (lf 1794139)) (node (lf 1056887) (lf 765688909446594572) (lf 1056887) (lf 1056887))) (node (node (lf 14429905047) (lf 136352529055828) (lf 14429905047) (lf 14429905047)) (node (lf 35738221977645) (lf 7600959383852160712768) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047258181) (lf 945863686705791044) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 9002812830075578630164) (lf 3293461) (lf 3293461))) (node (node (lf 103914386137229) (lf 900803493190008856) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821732469624815622) (lf 122607492284424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943823) (lf 120960776134748) (lf 16040943823) (lf 16040943823)) (node (lf 3440961) (lf 14496366630) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 8117450191423830261802) (lf 1204359)) (node (lf 778255) (lf 131951596797976) (lf 778255) (lf 778255)) (node (lf 14564270279) (lf 14966128648) (lf 14564270279) (lf 14564270279)) (node (lf 7986896947) (lf 7248609375) (lf 7986896947) (lf 7986896947))) (node (node (lf 1155085) (lf 3359103) (lf 990895279363031100) (lf 1155085)) (node (lf 59926403964941) (lf 131948911951916) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970954113218) (lf 909808494965243924) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2056315) (lf 107759387836424) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 13087653934) (lf 14161207443) (lf 14161207443)) (node (lf 12953510041) (lf 102260219002932) (lf 12953510041) (lf 12953510041)) (node (lf 68725718605909) (lf 882810542271004722) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023647) (lf 972886380558991372) (lf 2023647) (lf 2023647))) (node (node (lf 1946378251) (lf 684626311150501904) (lf 1946378251) (lf 1946378251)) (node (lf 1564735) (lf 9298276015816687157320) (lf 1564735) (lf 1564735)) (node (lf 135255904018630) (lf 945864779774967878) (lf 135255904018630) (lf 135255904018630)) (node (lf 3178789) (lf 909808495569223700) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 1098971775352242218) (lf 4630618117)) (node (lf 1318945) (lf 10469408796) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 801717705861644300) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867093) (lf 118756651139080) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 702640716170477700) (lf 900809545336029200) (lf 118760410021956) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 1135012667535654956) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308434414017740820) (lf 1098983322371915796) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9298289549712696230074) (lf 7248609288) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83418980732527781374738436) (lf 12215148598) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 14362001460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1098983324385181746) (lf 778319) (lf 778319)) (node (lf 1157563659344281792) (lf 1098955282677825548) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 8043618171440365453450) (lf 1134986279256424464) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248559293) (lf 131955757547606) (lf 17248559293) (lf 17248559293)) (node (lf 8255266891) (lf 118760812568650) (lf 8255266891) (lf 8255266891)) (node (lf 3359023) (lf 1098959680724369428) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 891810589734125618) (lf 4765048839)) (node (lf 160532187676676) (lf 9150449837458353291292) (lf 160532187676676) (lf 160532187676676)) (node (lf 13893198023) (lf 118756651819020) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 93461307244552) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 89620667072540) (lf 990900776652734534) (lf 11745222791)) (node (lf 11289920815357227335731) (lf 1117012562409111596) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 9076798002144061472918) (lf 122609640030246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067049149) (lf 846753699786440716) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3691175955) (lf 1080969474624847936) (lf 3691175955) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 8043645209526441345082) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 122608163815484) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 8117333085738890510356) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 117657408552976) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 14966128703) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429788193594314407980) (lf 122610043732050) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506487) (lf 990895278289027110) (lf 3506487) (lf 3506487)))) (node (node (node (lf 5033271307) (lf 3342709) (lf 8117450201319434911804) (lf 5033271307)) (node (lf 32438747488267) (lf 136349911810076) (lf 32438747488267) (lf 32438747488267)) (node (lf 16174882961) (lf 122605478920212) (lf 16174882961) (lf 16174882961)) (node (lf 66528440393833) (lf 97863514603528) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1187981) (lf 102259078152236) (lf 9003002015344788996178) (lf 1187981)) (node (lf 4094074901) (lf 9150485876150976970798) (lf 4094074901) (lf 4094074901)) (node (lf 67626072694859) (lf 909832139498405930) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007727) (lf 7231925394598193938444) (lf 1007727) (lf 1007727))) (node (node (lf 18143619751945) (lf 14362894422) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723839311917) (lf 12885590080) (lf 68723839311917) (lf 68723839311917)) (node (lf 893029) (lf 118760409915460) (lf 893029) (lf 893029)) (node (lf 3424537) (lf 8117414150532183326740) (lf 3424537) (lf 3424537))) (node (node (lf 6936696433977169445004) (lf 95667712540696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118210990497927) (lf 107758515421192) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040714415) (lf 14967046248) (lf 16040714415) (lf 16040714415)) (node (lf 3547567) (lf 134148204101670) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 7305757423382114566186) (lf 90119)) (node (lf 8117414157133615890572) (lf 102264782405656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7896134315035445444742) (lf 122609103093768) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13577380161132323242088) (lf 134155385634932) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 3449251) (lf 891816087292264508) (lf 5033517067)) (node (lf 102816082649227) (lf 900815587817930796) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026200147) (lf 801722103908155412) (lf 63228026200147) (lf 63228026200147)) (node (lf 1693419988264583272) (lf 909830483788398600) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3422724115) (lf 117658683621420) (lf 1098999269853921372) (lf 3422724115)) (node (lf 1499191) (lf 138550143057966) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 990885382885965866) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138689183988937637950) (lf 7231970430594467725324) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1261025489527685128) (lf 16107462768) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 68723570745373) (lf 138551351017536) (lf 68723570745373) (lf 68723570745373)) (node (lf 16376438980) (lf 107764958167108) (lf 16376438980) (lf 16376438980)) (node (lf 3391773) (lf 7453367392674450538516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3539279) (lf 891806191956049962) (lf 1597579)) (node (lf 1564833) (lf 85767544471580) (lf 1564833) (lf 1564833)) (node (lf 50033081278475) (lf 134148203995144) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662547) (lf 134153237332076) (lf 16443662547) (lf 16443662547))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 972886384317087812) (lf 80999653353768227677749252)) (node (lf 11068532865973856059404) (lf 12214255660) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51132995625029) (lf 118757188689940) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255266875) (lf 118760812396552) (lf 8255266875) (lf 8255266875))) (node (node (lf 1220629) (lf 119857706909748) (lf 1220629) (lf 1220629)) (node (lf 1581209) (lf 105558753935412) (lf 1581209) (lf 1581209)) (node (lf 1567303803656110108) (lf 1004413779524010034) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 8658067577) (lf 8117513225325939146764) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 7084252365015470014480) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 131955220676686) (lf 1581247) (lf 1581247)) (node (lf 66527500738633) (lf 108864469794886) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326245) (lf 945837292856688660) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3277149) (lf 972880885550907442) (lf 13221601413)) (node (lf 4362346521) (lf 7084387479601361141788) (lf 4362346521) (lf 4362346521)) (node (lf 13624713357) (lf 882782499154460684) (lf 13624713357) (lf 13624713357)) (node (lf 112434676557187077582389300) (lf 801722100888010760) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5301739535) (lf 1116982327450206224) (lf 107759388131396) (lf 5301739535)) (node (lf 1974465) (lf 13422362668) (lf 1974465) (lf 1974465)) (node (lf 119311441748167) (lf 103358321360934) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329366109) (lf 6567707499954620760076) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 702645114753925252) (lf 12483584058) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103916399583387) (lf 16912449588) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 909830485197799484) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 891794094777745428) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521685) (lf 9664102416) (lf 51129505521685) (lf 51129505521685)) (node (lf 581699) (lf 138553095848026) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 111063493050442) (lf 16846250155) (lf 16846250155)) (node (lf 3522863) (lf 93465736462374) (lf 3522863) (lf 3522863)))) (node (node (node (lf 40133315338247) (lf 3342701) (lf 118759202029618) (lf 40133315338247)) (node (lf 30239724199943) (lf 109961632350236) (lf 30239724199943) (lf 30239724199943)) (node (lf 16040714383) (lf 105012756545548) (lf 16040714383) (lf 16040714383)) (node (lf 16712130803) (lf 882798990016725000) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143082815497) (lf 10940022812) (lf 118760812642378) (lf 18143082815497)) (node (lf 133603213598867) (lf 837765192095268910) (lf 133603213598867) (lf 133603213598867)) (node (lf 136903761928345) (lf 122610311200806) (lf 136903761928345) (lf 136903761928345)) (node (lf 1153060609606975708) (lf 76973062012940) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10268893319) (lf 13825761358) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311931) (lf 109963645616186) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 1098981670956818492) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 7231925398996240449556) (lf 3408145) (lf 3408145))) (node (node (lf 121508719730843) (lf 702645107706527768) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630279) (lf 81370235961352) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 122609640210514) (lf 7584210991) (lf 7584210991)) (node (lf 3473723) (lf 118760409694246) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 9518817189505810874372) (lf 3227975) (lf 8117414162626811232298) (lf 9518817189505810874372)) (node (lf 778273) (lf 109961363914776) (lf 778273) (lf 778273)) (node (lf 1646665) (lf 14496292872) (lf 1646665) (lf 1646665)) (node (lf 1657395039200706664) (lf 120959097733212) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624254603) (lf 3219847) (lf 945859282820808764) (lf 13624254603)) (node (lf 1053937981793255562) (lf 102258474123308) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102157552558725185994768402) (lf 1004406080929234964) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130805) (lf 103361072824328) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570256915) (lf 131952334995500) (lf 120953527664732) (lf 5570256915)) (node (lf 11437512784544503578646) (lf 100061195714612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 138003407790235) (lf 122606955855914) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105567) (lf 9002857861673805905932) (lf 2105567) (lf 2105567))) (node (node (lf 14563877015) (lf 16912769148) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021021) (lf 1135017065582329928) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274567) (lf 107759388057668) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 882786897804951572) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3293523) (lf 945849387484594218) (lf 1089541)) (node (lf 1564827) (lf 7379481341585722294300) (lf 1564827) (lf 1564827)) (node (lf 12175328513094792527882) (lf 1004384090159480844) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315731) (lf 76968364179464) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652997285959254020) (lf 1335363) (lf 909834883848290372) (lf 9887652997285959254020)) (node (lf 11142112669538808283150) (lf 1116994970222805036) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 46734814781461) (lf 1004423673115541524) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599003) (lf 120960775323656) (lf 16980599003) (lf 16980599003))) (node (node (lf 29139004497941) (lf 138549404860468) (lf 29139004497941) (lf 29139004497941)) (node (lf 136352328237208) (lf 13422362676) (lf 136352328237208) (lf 136352328237208)) (node (lf 14832853149) (lf 990896933328093234) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 118756651892748) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 819734300642869264) (lf 12550643867) (lf 12550643867)) (node (lf 1581121) (lf 14362001492) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004680) (lf 108858899685446) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326247) (lf 118757188796436) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 9002857882564526833714) (lf 1006706695)) (node (lf 12953329821) (lf 8855274910680699322396) (lf 12953329821) (lf 12953329821)) (node (lf 1810573) (lf 909832137485139980) (lf 1810573) (lf 1810573)) (node (lf 139104933028069) (lf 909808493555515400) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301723143) (lf 89620398637080) (lf 972892981521170502) (lf 5301723143)) (node (lf 32439284441139) (lf 113255335444524) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441649815) (lf 107758515421222) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658419772) (lf 972858892767887372) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85771907383428) (lf 1135009371618508858) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109995) (lf 113261912113206) (lf 138001260109995) (lf 138001260109995)) (node (lf 13060808272824844976194) (lf 118760075132988) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3318163) (lf 81370840088596) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 105562780467216) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 9298276037806919712880) (lf 1630403) (lf 1630403)) (node (lf 62129722712109) (lf 111057922941002) (lf 62129722712109) (lf 62129722712109)) (node (lf 3391797) (lf 891810587452260390) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 97863783481394) (lf 9740205138888510980100)) (node (lf 1324087980348203014) (lf 113260167282716) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1974479) (lf 76973062479884) (lf 1974479) (lf 1974479)) (node (lf 16577880279) (lf 93465736462344) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784712) (lf 1134996726765027356) (lf 111057923014730) (lf 1224996691971784712)) (node (lf 1089973376418857106) (lf 1080959575597154350) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1117012018962432152) (lf 14966161446) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1139548161054572732) (lf 7305676342096147333132) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14429642899) (lf 1335380) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 131953878499386) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 909834889686761540) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 8117369114535909539860) (lf 3522833) (lf 3522833))) (node (node (lf 103914654638221) (lf 85772107743256) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821735768226848834) (lf 105014769303560) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175194343) (lf 1098993770618060882) (lf 16175194343) (lf 16175194343)) (node (lf 3350935) (lf 108858899480614) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 7305793452179133595690) (lf 1335429)) (node (lf 188431) (lf 117657945423896) (lf 188431) (lf 188431)) (node (lf 57729259970569) (lf 122610311200776) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679251) (lf 1098999263142862940) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 3441021) (lf 118759873151036) (lf 13624369291)) (node (lf 3020251149) (lf 5637570604) (lf 3020251149) (lf 3020251149)) (node (lf 120410953375891) (lf 891794096455729172) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114393) (lf 118760409694216) (lf 16712114393) (lf 16712114393))) (node (node (lf 12013707411) (lf 138551552344108) (lf 12013707411) (lf 12013707411)) (node (lf 16577388695) (lf 1135007169977434164) (lf 16577388695) (lf 16577388695)) (node (lf 9224371956933029609626) (lf 1098971775352168490) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 882782499758440460) (lf 2056415) (lf 2056415))) (node (node (lf 14563942553) (lf 1135043456478969976) (lf 14563942553) (lf 14563942553)) (node (lf 1135012671898730652) (lf 131954818023496) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6912794663) (lf 1099000917779185732) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 891794097059708948) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 990885383489945642) (lf 4630585349)) (node (lf 1826967) (lf 864776894657495068) (lf 1826967) (lf 1826967)) (node (lf 15772377291) (lf 860280996711710732) (lf 15772377291) (lf 15772377291)) (node (lf 66528306159701) (lf 882782497342062600) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86321394720901) (lf 89619861766160) (lf 9002956971651933814852) (lf 86321394720901)) (node (lf 16040452267) (lf 12885426220) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045589) (lf 105013293449236) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250203) (lf 120953259130888) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004465157) (lf 864791194952532022) (lf 29139004465157) (lf 29139004465157)) (node (lf 67623924949035) (lf 1080977167783411764) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 122607492726834) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 990868891083964428) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627467) (lf 79170474704912) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 16643981396) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742795) (lf 945866978798223434) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 9003001981259928535060) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 882803390747803698) (lf 2617368583)) (node (lf 1400995) (lf 864776895999770652) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 945832893937762316) (lf 61028197556295) (lf 61028197556295)) (node (lf 136355885498596) (lf 81370839941128) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13892722831) (lf 89620667007004) (lf 118760544206918) (lf 13892722831)) (node (lf 63225878454323) (lf 138546787287084) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798002144061571270) (lf 111057050353702) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792886373586534460) (lf 9002677717688710758412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1677910023) (lf 12886237248) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150620029098) (lf 136351656640566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 1004423675799896124) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 6936741465019331723284) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 9150485859658302554128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042054213) (lf 14967046207) (lf 55531042054213) (lf 55531042054213)) (node (lf 13429788193594314408036) (lf 1099000918181838922) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408183) (lf 882808885621522470) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1006739467) (lf 3539313) (lf 7453367414664683094076) (lf 1006739467)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 1974473) (lf 1099000914021089292) (lf 1974473) (lf 1974473)) (node (lf 16577650871) (lf 891810587452260360) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187983) (lf 100066497314860) (lf 118761349546066) (lf 1187983)) (node (lf 3557187605) (lf 105564793733166) (lf 3557187605) (lf 3557187605)) (node (lf 51133398278219) (lf 860290894329774122) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056879) (lf 765688909715030028) (lf 1056879) (lf 1056879))) (node (node (lf 7896026202252887867526) (lf 138551552344148) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738221977629) (lf 109964048269376) (lf 35738221977629) (lf 35738221977629)) (node (lf 860261) (lf 945863680263340100) (lf 860261) (lf 860261)) (node (lf 3326229) (lf 7231970434992514236436) (lf 3326229) (lf 3326229))) (node (node (lf 121506572181645) (lf 83568521216024) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 105015977410568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943791) (lf 120960775348316) (lf 16040943791) (lf 16040943791)) (node (lf 3473729) (lf 14496399398) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 882798992432857130) (lf 1335431)) (node (lf 86441664369572614215221262) (lf 136349643374616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14564270277) (lf 12818677768) (lf 14564270277) (lf 14564270277)) (node (lf 8255332403) (lf 14966161512) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944059559947) (lf 3383707) (lf 9003002003250161090620) (lf 15944059559947)) (node (lf 4094009357) (lf 138546787024940) (lf 4094009357) (lf 4094009357)) (node (lf 981902380672499858) (lf 1004413777510744084) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615707) (lf 1098986069003108360) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 100066497314868) (lf 12013756563) (lf 12013756563)) (node (lf 16711688375) (lf 12482723892) (lf 16711688375) (lf 16711688375)) (node (lf 51133398294557) (lf 891810589130145842) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 891789699013197836) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 684626311687372816) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 963883575726997582) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 118760544133190) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 9002920916466635718676) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3490139) (lf 1098971775352274986) (lf 172037)) (node (lf 2214830105) (lf 1080949679992504348) (lf 2214830105) (lf 2214830105)) (node (lf 1663173) (lf 860290892316508172) (lf 1663173) (lf 1663173)) (node (lf 68727597867061) (lf 76972793364488) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171471) (lf 981874338628845584) (lf 1098997069488488516) (lf 1171471)) (node (lf 1581231) (lf 927851479636181036) (lf 1581231) (lf 1581231)) (node (lf 1761367) (lf 1099000914557960212) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 134148204068872) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840614172431630340) (lf 13087719478) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550600218) (lf 1080981565829988404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 1099000916571226162) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 1098955282677858316) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 7379481334988652527632) (lf 1286173) (lf 1286173)) (node (lf 1581217) (lf 136353804124246) (lf 1581217) (lf 1581217)) (node (lf 7181262891) (lf 122610043666506) (lf 7181262891) (lf 7181262891)) (node (lf 3408175) (lf 846770192460890150) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 9002902918560800620594) (lf 13355835527)) (node (lf 160535408967724) (lf 9298023790048298139676) (lf 160535408967724) (lf 160535408967724)) (node (lf 16040714443) (lf 122610043158540) (lf 16040714443) (lf 16040714443)) (node (lf 8121147507) (lf 97859890626568) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892706439) (lf 819744752848519196) (lf 9003002008747719229510) (lf 13892706439)) (node (lf 11289920813158069854226) (lf 16107044908) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9076798001593970114710) (lf 14497079334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719069) (lf 882782497342275596) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5838659603) (lf 1135012670153392192) (lf 5838659603) (lf 5838659603)) (node (lf 1548349) (lf 105565599039546) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 105015977803836) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 765693307493105684) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186389) (lf 119856431841296) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940565910645915652) (lf 105012755791880) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 990907379560972370) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522871) (lf 103361072824358) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2885804043) (lf 3252619) (lf 882808888037507132) (lf 2885804043)) (node (lf 58827831894059) (lf 138548935098396) (lf 58827831894059) (lf 58827831894059)) (node (lf 131955221397648) (lf 860280997248581652) (lf 131955221397648) (lf 131955221397648)) (node (lf 70926621122665) (lf 97863783038984) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1319057) (lf 107214866432044) (lf 115455969525842) (lf 1319057)) (node (lf 7852236853) (lf 113261375242286) (lf 7852236853) (lf 7852236853)) (node (lf 67626072694811) (lf 1004413778987139114) (lf 67626072694811) (lf 67626072694811)) (node (lf 1007711) (lf 7748434228663000907788) (lf 1007711) (lf 1007711))) (node (node (lf 10330320810210796666888) (lf 14631067738) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723839311901) (lf 117660629778496) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 122610043617348) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 846758100785922068) (lf 3473689) (lf 3473689))) (node (node (lf 8117288054694580748428) (lf 837753097467363352) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 122608700391432) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 14497079404) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178821) (lf 6936777505910978658346) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p34395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x131629d84c488b714f422d442d879210b2218c3c9086110ae1e4842a89270f2c249521b84ae486a909c3a92425054629f8150a3ab15048ea51f9875247e28f7c0b923dd480e1e99202a39b16fc8e651b58c6646d28b2c3c522c945e62be9178a2c709648b151a1874246828c9c3c7232544a62989128857b0eb415e446b8a8611aa145c25705150a3e12b828e851b095c14645118a7e144221ec3d10879196e12c865a86330eac18c449d87a612721aec3a906b90d5e1d4835686ab0ea41aa429184ae0a42174c25905d10bb612c82ec894b0f4c252449f87a6127a205c3cf0815137e2a084de89bb150426e44db8a82136a178c25905e10bae12c82ea85df0964177429384ae0a4a206c3cf081910261e78408880b0f3c2024407879e101a251c3d30945135e2a084d689b3150426c45198a7e146228ac53f0a29144e29f85128a2f14fc28b51ff87a647fa8f4c25723d1457e2a0915ea33309648cc522583f2052a3bec8870ef9488e10981d28f271e4c10f522180820f7290fc55d0ca548763ee8837909e20da3ecc8870fb13fce0d781fc90f719241ee880710f53d267a48ff2a4370ad4048828ea433037406c802c87bb0f141ee4fe59fca12c42568f8a9fcb3e8425c90b089430f4c2504f49a4323d2425c8fe4a43312c42568f44a16712c48595217897212c485a478f8ffa1e3a90ac1a70d52120c28052138d620d5a908c28906ad483e2a084e8a41b42ec7d684b5220517b62f785ed0ad922164438884a1fb3edc86284af21f9482e38587130dcd2abe1e28041027e471c1ee44a18c661282528caaf14ba29441b18a2aa413150433983fb09b93fce7a98ff3095e3faa903ccbf1be612bc6cb50919f06424425790828943048c2504b63884211742064aaf96c62aec1b28aaea40b01142f0435987520d62901c119094548062a084eca3ff14fc2a0849ca3fb12bc74b4b6386de0dec5b151fb87a6046425051f98d620d628cec735233947de1e984a0a3eb163c02a85af23e701c48a2c85d0eb321343ac47bda28a1ef28f8c0c5056547be126838f0a6647aa1adc3a906b547b61d486b106b547ae0d78202a3d3172404c8290a3cf1c9c31f86d0a3af475c8f151e58aea16ba2fbc5fb0bee15b21ecc3c507b1478e03d8284a3bf1084231840ca14f477c85d8415214d1ec614e87b0a3c3448421051df882e104c86b51dd93c6029453e51db882e15d41ee51d988be10f28ebd13f0eb947560b584daa3a700f48e551d1844208ac0cc51cf875218943148356a39b021c14251cb8af60f7a3d8c57b0b720f1403d803d050a1ec41ef4807909a201a3bac84d0ee947263728654a38f20243bbc7ef0eed3aee7558ebb095a3a628e2d1c5096e12ac75651c59d5612c475d51c3827207528e0c7370dd946fe2f383a5018a0ac2436c893112a21b21dac72b076946362bc8035231946f62bc86c90bbd46ee8d487330e4946e61e785430a8210328dbc08705051f2644687c8a19716042be90caa36b048c252430f87460c3a8d9c757100146c601b83daa35f0f3c02f80e1081946b62a0912d005a06ac11d51ab913e1ef23c3c8950f0d46a635686ab0ad9469e2e085fea34b084c07651a38d5e14c437651a18d52069c19e519f87521ae48cec5ed0e49466e29f83a90d761c928ccc63302460bb2103c6230ada19a432b4205840a0884103519785f612e40838140a32b15dc13151938b2e01741fa519184c2463e037888f8f3e1d5e4478756a31b0bfc1508264a31701140fa814ea31301540bc8070a30f1ac439251858e6a1b9a8c1c2610bba460643187a0a2ff0394037517d8d8e177a8bdc7410ffd45e601d82a304c945de2db85daa2eb16e414e85daa2e702f40ee81e9047545c61ed85df22df200c431c87f10c545a6364864a8f6345a43d8516d853209823a7c8070e9e45ae3d28260902b20548b4c88d0ffd459e40a888d0f3945962bf804109720f7a8b1c6310d760bba8b0c581060609928afc67702ea136a8aec7a30ee721a43b9515b815e456640a888d0eb9455e3c0884f111145561d181590cc60c4434491538faa227c44041518d5e14520a5c151002a052a2f0c08d017917762f085470bb945468a88191028d45468a5823b0316051a8a7c5b70bbd45362a485aca2970454089823aa23f135433c40018b22000442cc5af0f5321643d446f18a8617f423546ef8dde1c2437847af84b2447a3a9c7530f5d45263d68811909a20428a3c7070c1a22748a2c89f10d5202e44688148e831d0440540018002450e2c88272a283202c42cc88d10b144fe44687b0905b05ac11d474b8e9620b242dc58f07e51d163a2885a901b1d14406513d832a13ca89dc81910fe20aa1f2c3cd07c944e62ef8815111a218289bc7290c191eae44787aaa26b045c0a7481d8e9e20723d9c7ab111e1eca899c72d0d0944c60ca81468f9722343d447b58f9621fc3da512f8232053a3b5c8730ed544b60b78173005905c60b8816d005944ae0b38165005944a635781b10a29449e06280ee8437086c10986a1067e1b4c892c7e1113e22421dbc39f076d196e08b82ec8cab196c2aa8654a247448c1ba83611559448e5af8369156d4486205846d0819447e08b862905d94476111822b0405446e112822d04053a8620884171d41446677d82f91e1d445e022814ea22b00d401f803b1c59) (ReplayFast.packedGroup 6 0x102424c84dea53f18c494f53498d421b4a951c0d125454d1e0b58198a68b02e41268202a68701c49a0c88f04c54cfe029803700e246cc1ec533d83761aec28a40d381a60354016533ba46a0ee299cc6a106794cde33a8318862319940b18310a66b0e1c13c9286a667056c33084c2a6631f643f248578fc6215a997c5e50c154cb6438878aa65705643318310a653073c0e88ecea64f174c36b532582ea137a991c6610d092a960ac815b15494c860d581fc823b048408e823aa63f091c98ec37907694c6e1d481af04754c660d7835aa62f06c421b8516a62b01ac95d530b84f24c2a971c16325c54c4e1b1931184f2493a987c1eb22954c36024814ca6170b3c7ff5309867e0edc983c7e30fe54b3e96783daa5630e3c95852758a5a49d2982c1af23f14c0e3148656a387068428f91c2a60308b490d835aa5ff1aa496d51a584821db43c691a4a5fb14cc0d886af0406110c28b52b5a56a03b2959c241025e01ac9598188a3eb47d40e952efa5de06d417452fb80a609d297cc06b030d4bbe8cc92ef05d54bde2e38290a5eb04bc11f81d4a5e71a7c36952f1822e0bbc8b186330a294bbe3188514a5db0b3c8d052eb822e0ba2974c17509b94b9e18787df1139086e13c821aa5cb0f4c1e88512a5b709e48df92db067d4b8e332830ea5c310e496fc1b90a2d49e600e8146904749e441152dd8f1e075a96dc7e30f7d4b663be8784a5af06540a552d580a616448ce52d3808a02f2968c8190e8d4b3e2d792cd8e8a2002950c3a925414b2e84c8f7b097241ea964c77d0fea0ee2963c59b081549163579244a58b154c2b18656a4a30a3c14585c924a14b0e1db81d725831e343fc52bfa4d60f7295ec1ab035a00b295dc159030d4ae60d88202a56f189c8fd52b58ed61e52959d26f01dd4ac60d791eca537161432b47c78bce031441388210ede1f1c43591bf253603b2957c70b0e261bb2956c0af2557177c954c76310cd4a9e395836724ad4a963378724a54717ac22c52a18d6a0d6494fc62d0e494a762f582b0a5370a7430552998b5e4a5e3a2879ea52b00f405752938e7e1e741325291818a179c8c8528f833e0d940eb528d86fe0ed290ad21501d94a2e06280eca51309dc8df5287833e1a8419f52858b0a0f92416c54110594a0e39583b70da64a0643c87f2a4ff05140a1802ca4fb09e419f527b904a215293cc835098949de03580eea4eb1abc939c1b1248949c60529268a4ab1cc492a526f8efa1da2936c26324d71e9c4045269818a09e407691bf24cf46ac3b2526581a2116a931c5d32321498635d8518a4bf04c40c1525d8ed603b292dc66502c61312919c5e5246549660629257876e48d407642e78d6a06cc173835ca4ab48e4929d22d0c1549460dd85168f271e1c3c9478f8f1e226a927c1a70d520cfa778cef1054640d2926c1d723e347c4076524b844a08cc0cc51a5a34a075a924c1b10a2d491e2f28458a48b10d428b52438afa49061519179247f46042ef421b8d421b4c10d8891247b46ac158523b83761aec28b460f8e361372304c60f0dee182291cc243246f1cc41db52358eda1fe2919c0c708b148c6438860ca45f1abc28b522d8ff621da915c73f0ffd48a63c087f8a42b20843b252118bd60aca8fac0f123e31dac3c551db8e9620128ecc86d0da5472e00a91f6a36f02e40ff51b182b6060a8cec74d0f2d465e10f8854a32303b4305876f10ed45f606380eea2e7048c31982eea2e3004400e814ea2c301148b94b6387a22d8a890c3d123b122a61e29170914f10548fa48a5806a4642451c57922f9228629c9214913f0eb49084895806e476a449c6ad233922361d291f0876b0e7c1da4887878a472a43fc3c5236121ce2df91b690b70f1c42d484f807e4582426c041232d0ee61cf83b885630e941584433879210ca41fc249224d0fbe1e383ee87eb0f1c1fa431187460c42159c3a505650abe1d282ae885f0f24217433b87420cea1d9c39f07650ec61cf83b08ffb0f3c89043db878a0f6a1efc3c507bd12461e5849087e30f1c1f843f3878e0fca1fbc3c707ed12361e5848c892b0f2c24a448f8796123a22cc53d08b11e463fe87908ff71ff43fd47eb8ffa1faa3efc7fd0fbd1f1e3fe87c68f071ff43c1476f8ffa1dba10fc84f043d1e36427878c904b213c41247ef909e20fa3b6c84f0ed91e064278780801f1fbc00747a78fde1e9a3b1c7ef0ec51d6e3f7875a8f9b1fbc3e6474d909a1d32424c84d10911d864268760905f2134417487190e621c23e1c8730f851eee43987ba9063221c41847d1910e1f4241ac887106921e644a88929077225441d47e3912a1f8a3e7c8950f9d1ee644a87b890a3227c4284751913e1d42410c89f10411f8644f87e08fab227c3ea486990d221e2423c869108d1fb643487ec835321fc0d4484590fe211240cc87f10311d7e43f875e8f3722343cd473f911a1cfa414c88d10511c1e4528706913b22a4383485791421c1a42ac8a70e0d214e451870690a32274383454f90a6153a3cdc8510a9d1e6642b854e8f2f21542a7421f8f32087a3cac797043d1e463cd821e8f0b1e5410f47518f22087a0d4c7850351003e3a8800e8e9b1d3400747498e92003a3a3c747001d1d0e3a1800e8e7f1cfc007522788ba10f219ec3a106790cfe1d0833e8a0314e428044c18a761302261c53b0985)) (q (ReplayFast.packedGroup 6 0x89c1178cfd188a30ec61581fd0086160c179940504ca1e743d287a70eea07124ffca3b07520eb4a0841c5820e0f1451d8a33061650240e28333282630da0e2c3a9074e2c6458e84b9026207144ff541394760ea41d683a705b60d94574941184d2099c3cc873f0b6601d41495409820e0eac1d3813b109a05e46398ccd18b5501e1d483a7151e2a441b28a22a80b0a846364cfd994233f4a028295280d50166508d1d05e60ea49aa940519f1501e9aa8cf899fb0ea467e9407190a0bcc58e83332811501e1d483a705fa2c745938363152d33f667e8c85096a113c6974def8b72177a67ec2f3280e502425784b9096a160c02183a9074e33f46f782a10b6e09943d088630bbe2a3c9cfc367152137be7138de91bfe34443138697281a37ba67eccfd273e37bc6e98dbb0aa6158ca07c6970cad33f6682844919f950362a98656a8171a5c32a5409a6aa31faa03c2f307520a54a02c333151d07160bc832d02762d140e29400a8071fec44547cd85c21f343cc54018e5e4ffe342888b27fb1fec1dc53fb8e5e0ee29d7c1bf07251dce0a08773100a0f7a03fc07f00ae003a586c3a9074e0e62585c553275d28ce1d483ab074e2c2c586836514654fe608c8cd2a7ef13dc24952a784924a9a9fac75310114fc639f8770a7d71c4437453ab8f9609ca650c2cd1942160c2c093aa99434fac9f38ca119624fd4181804327e14fd69f68e20a7e716e42ed53f184c61e944039164a7df0f7c8b785daa7cb4f9413153ed87520eac67653eb9942361a9f4c303275545a6258861722d14f9e1d483ab25d54ea6134827f0f354e1e2dc85d890fb4e1c43e4def87520eb49d44d7580a601c2650c3a907564bac6ba935d07520eac6f78ca127d212b49f353e980860f1451d859107560e9c5f28053082e225440488010eb61d14038936123c94f9e6768cbc9bdf35d402193e7232a1e944039165008646549ae83a907564fa46768deea7d31e9440384af07bd4f9e6ba804326ba0ea41d583ad06060ba417580230ac618a41498d151bde12bc9f282610532389a9f2c7a5100e0f7a6bac2cd07520eac6ba92eb27560c0c6484d75a6ba35d41e58a3b0b220ea41d583ad05d24bac1758023192218542b1803f0526465467c879d0f3616e46c653e381fa4d9a9f0c2a304c1228e2dc88a2a7bf13dc21853dd882e0f6a9edd1810bb54f662ed93a310cd4f5e0578521229d4f5603791450b594f4e67c82991b194f4603e842ea79f15f401a8260a79b16e42db8d0b273e371a3dac3330f694f2e61b939f189d4f2620f83e4a78f163c2d653c580220f923dbc7b70ec2337a9e1c03f006a2f929e0c62723ed4efe131926b07b535be03d807d19f24e7c6b753bd806e0f748d9806ea77715dc2c18d86a7731f643c253b7882e47929dac1110e7d4ece0ad932322af455c0c147bda6a21ef444653b180aa01c29d7c5630ca54eb6008801d02994afe95f8262a7570ea41d58d9319da34729d4c08d05254e9e03d80aaa74b1d142d653a38f4e09829d0c4150f4a201c43f539f87520eb49cec5c901320a4a9cdc83710a94e6601a82f923294e5e2dc879aa72b16fc21753938e7e1e7413152998aee4a648ca53918b024e3e17c8262911f223c130538d901a1d0a618c10705ee30c29c5c5811c414e263a687a4a70f1e9c1315385a58207529c1c67b09e54e0603e937f8f4a1d8405743ef8b1e0fba9bec0870b7e10c29bdc07d015d4de626384eaa6ef07ec1d483a726eb1b941cc535d87520eac091863305e14d6635f8398a6af218c2ec4c7998f202aa3dac003000a0a143da82e0a6ab0ea41d68cda99e307d41c94ced8c520baa674c3a9074e0e4a66fc07b015d330e19985b923c531e63af87a094774d646618a3b05ee31e417c8cf119be33961d583a7032a333634b832e97d74d741314a3b99d215dc51d8ccd008646543d2880707b6105c5f54cd383ee445a51dcbeb1476103c674857707560e9c01a91950f4a1e7c3ac874519a619ec197817919c9334e20785af0b1e334a672c07100aa334e20c8cd2948328dc51a83671481336e046828a999316a45a24c31827e45748ca4a3b97d60e9c1d59357065e33a42bb93591986089c1178035232a1e743d1874110d233241f2844b0092011c67281ff18f230c40e68a3b096e337c34b8cf0999319ec6648cdb19d21c4438f85850d364dd42754cc987520e9c31093770b0a33c467686490c8e1b2425884a90d7e332463c935519c94dde113822f07ca01240238c791862112c67281ff0956073451d535799d205e41968beb006a46543ce87a50e821dd49ab8cf10b0a195432b83e50c4e01240238cdb18f230c4084813b0396073466486e519c94d5e674832d17d605e466f819518f24d5c09f84b119b613a49bac4bf098e334c9b9c4150b1e4dc602a83f4a6df00fc9b6c13f26d7457413153698822163c8f25367875a0e9c1655365898e47ea9b1c11902994d661d483ab074e0bac174919925d618a40808cdb18f233c42588303007e160413187a50f461dd4434813f26b24d860bc935f8cf60cba9aec64910d21e8a9adc6190c914d661d483ab05d61854314864919e14d5e1d483ab0202041c1748cc2a6ab07e41cb53538c4e480a9a8c5e70c154d3e1d086a110a14d361b381630cca0b3c18783b50faa1fc29a5c73124af092492b44998aba) (ReplayFast.packedGroup 6 0x150c04c85c908791ec670f9451079614fc3d884a7095a307470647b18b720a8c2be91d30f62200c19888630bbe1afc1dd8396a8c7045ca2ac62905dd36ae01c8109079612bc8e391d2983b389450ac6e50a691dc635f85348913006c05e43eb9bfa150427584891b960fac20e8daa89131104a2a43eb942e1dc46f38a151b16518c63585411bfa13ac2078e1f00fa00f41e5857b0b6e0f6c3ff88071016478c21883eb09121e5a50ac44b28a91dc63b8946318d51dc629f91ff0ac6150c2a0849f004610f46e583c90aba00748dc8dab289232d43138e25094234dc17d810128aa285435f8535037e00e403e813b0ee21cfc02a8c1ca8c7113ca2a4a1ba892379a50ad455142a32d42258d8b289e284a50aca170a7e51246f394631436120c50a5463a8aa14cc0a5546186820e52a29c67b28a55156a2a8cb51c1a281417b8d3728be379c2558a12a8bf150429f943ea8bb150429f8543080a101c2ad801b08795156a2a814aa8b70d041c9545786320cbaa2ad45503ea31ac70f82a313f5515611482311aba2814a2a9457040601141798d3728b3045c0a65457829651565028d5d05fa32d2a29c54109da37f294ec0d12539514621f8d8a942f150450b94530896362c5d79451289e32d2a29ce0d28a611342218d8b1b96150429f8bbb175e13dc25a84b31bce32d49a98e24a8a715046358ad90546387a8e3d1c7027946760848617233951460ca8dfca89f12e42578e25288a379aa26c7310bca0924918d2310771215e354885725d9512e39883b2a46348c43fb4a178a82285a940c40f01ca11fa3a9d2810da1169e20785410a7e150c6fe8c110b46169c20b84151afe3684203840519c6013400d801d0ab6157421e84a51b7e3774225844d079237e47018c5f09ee16dc018807d0862207c40e8753001e1e5c6bd81090222185c1838ca91a5a1ebc703543b98be50ec63554498a8214fca215447820e2abc0bc9200a88b189c8ff54438232127a43dc54110f619ec27654418d2e13b2a1fc3d3236950f61818262a87750ec021857507b620043a2943d0cf620243ad854109da05e45f1807100a630d2a1ec575186a16442d7943b882e2f8aa1cc6bb03760d6aa1bc5b727df15ec9f754358c3e1a8417051878e6a461aa19d2cd0b5950c602e8272a5cf09cc13a85e90cc64b9a9efc07d27bd213e151884ea85f1f8c19e542d852e39baa15c2f90606391aa14c563052145ae3b0916aa84f0d048f451838d8e460aa12c3bb0729508e17f829f04c950863578510a83f15dc130541da52e0982a0dc17909d90b6e16d82e0a8330194053541180fa02aa087c3cb021e01e439f53a989e64ddc39c8724a727065c0c7823aa6ef13cc33584eaa6eb3b0c9b5c59100a609ca992c34105dd478e03e91e2a587163c20a805507e5478e2db842ea27316e414e91e29b27105486c4d818d621ba26bdc59125f534f62c784150b5d34163d5874299d319dc9924cbd8086099263fc07d0b6e44e42174bd5807600d471b4b1d82220bcc17082db04c92bae8ed83de95d31eac3cf4ae787520e9c0fc93749467339462d49198c4e140c90148d98b06010c13144498e5e0edc13ed4030d09071665081c508923474648803f05ee041c13e88d90f3a4eec13148d994761f2c3e482df0a9609d40298bfa8b7f160430c826305be0b6e3e4879c84fb28cc6bd8c4526aa33e46508d1d05ee00fc5ea8a3b07520e741d683a7061609f42df8d930d2e24645738ae9168a0cdc16d872f1b1a1a142be85b91102098c428879d0b261e6a2dfc4b70b7e360213ecca11a3a28ec622935519f2041c17b803f06be0ea41d3826715d6364c2c08619096e098c6c0879d0f4207ec3e4886307320b8435f833504fa09e413f8d8d0e7e176446c8d0512052bae01f83a907560e9c34b8393065e06fc0bc813b27764daa519cca11a3a0bdc6228a331942347417b83ad15d528ce9aa8cf90752504458e4449838a32842248c2b1466328461d8c7f186e041c17b858300860f141d483ab075a2c3c58e8aeb05b6098c3ce87a713fd31fe08382f7146631fa642c7510fe131fe51d83a907560eb45878b1d27262baa519c4b50972318462d8c7311531a5c8e4444987520e9c5198449190a12d425c8d2f275234f2224ca3318fe112445484b5196122a65198c7f089238242dfc1fb19d1112651d8591258622a4655844926ee32f2224c58300860f1430c82f904c61e743cd85bf0892326a454c4b3197a22a465253e588de0b2a454c58300861a5c32a86bf196e2f9414c85b9082e22a2961c58300860eac1d382f7020e12d425c82630f4a1dd467481bf03f604ec70a8df502f2333268ac243258534161218731258531fe9aa83a9074e31fc25a84b91a0a4ea468a4a33a6aa160c0218a3319ea31fc17b93e4a72709f49c954178b06010c9f2526d8b06010c936541184f22a5a9c9c58300860f1413393929467504465b8d390b06010c17b8263078a28caa0ad36b028133f60888cfca827160c0218260a8230a64a044a3394661e72a04c58300861d3c1ef53a983f64dd267ec6210925071665081c51a3235046458c3f0086160c17b82630f4a201c6af888719fa4d5467b4cfd9916357c02185831a320bdc13187a110c60a642dc85df0d7e12e46b2940b1a9d28ce51d83a907560eb45878b1d15d60b6c9d441c59942))) (q (q (ReplayFast.packedGroup 6 0x98408087a50ec219f402493dd1b211a8e3ce941e8cfb053c0df80ae8b7b014c677415d80b6033c151815d053e358a0aed449007607e42dd844b1bda38ac30b80051b2215dc14b8d1302ba12b440288691c560eeca3283930d7e0d0432582f91a7516ee0fc853f142913062c885ac891715dc9d1415d8e1e150438e815d07b61a6c2078a2c82bb0f6c0ae8487881e483a0aecd7f1c0e377425683de819f016c64f80cf0896325401e80050aea10441ed8cbb00fa200c431853f02ba06fc29a86bf0546453a0aeccbb192a00f4002857508220f6c4048763054602ba067c05b019e112c64a40cf80b6327c0ae83c9000a362c2ba803d07e60f6c4038cbb0b6e1e5c30a91ff1946121c02d8c9f02ba00146c5803d0aea0f7c40383c90f2e1a8c06783f3882e2fa2067cd8b007a15d41ef880707921e5c3ff880b00fa10bc40087450b5a31f46c58bd10a6e180c30288010e8a1ffc3e585af0cbe2154412845b019e0344139415d889632540028be9007a15d463e807d0792362c5e8853700a6105c1f983db197e1ffc40094450f96202c39f8745194609d4218815d022216bc2d685bd0e5a4b9a1f9c57300a600c403e841707b61ffc40087cb10161d1413a8273086210b42d785ad0cc603442f385bd0cfe072693d845a80b7001429b875f0f6232bc64f8bd1197e0f2403e857317ba325401e84b307be1ffc40488010f96202c3ad87630e8a362c02d84310b7616f463e8be900a6105c0e4873f23ca01c413a815d0cfa19fc245818280b7362c2598573007a0f7c40288690ffe1d041e48bd10a8214dc29f84f709f2328c1e991b5191218646ae867d0cfe1e6c2dd842510aa20dc6d084c10986104402d83f29b4315042a18ba29b17164463e4d5d8c320be43244bdd997e001465485731aba328c30b841f1b1632642c78bdc9b1715042a184050b122f765ee85b7197535762a0853f23fe127c2aa8d37802a4f2265ac541145b065427547b1945a1d7c3d88cb52892286c70387170e1e14fc6ee84a909ee1b9c5d98e02997b06549004cb5943636fa635c67b26d1072601e81c901ce02a2245c78311390fb624583ed0e7d2f761e493df103a1e5a538c59119a114061e4884102221402516c09d08a637e450dc19505c11d7e50d875f0f630274229475f800a161402483e5081e107c20c8dbf288a0f2403e8df91bba28b47018c111b4215c42db803100aa163c9ef875f103e203c1fa8485001d1d7e40c875f0f6128b629f84f71761286ea22809d045208c429f8caf193e07fc65184f7143628b453884a7192a51bc6544a2d993e32bca228ca309ee029429f8ca913be11e434b920e943713dc50bc53f15b5213601d8260908313dc67e47b190c61ec241ec11705dd1ec603e85b708620a8c03e93d68e93160c65e407f910a214a002c07f000a05e42a094411bf9191602e859707e501fe03f8d8b1bfa00140bc82e08a031d2c3a442e18a82107c275407f9c4a286c0218e250afe0f7c402886900fe185c170850106061922280c00502f2514a170c00502f2514c65a8e2500fe185c2bf83df100a21a400281790c8a0b847068e1f0d9248946ae42e18d8e387a03fc2371c4a15fc1ef880510d21ffc3e48809000a2f742a085370a7e379c1e991b51a6e28b430c87770afe0f1417d884d020e192c324823f034250d417082df0a4214041b98159107a21043ec87eb0f224cac03f928687d720d43c242378a7e2ec2002c7b11b96387c2db82371b16285c7068c6b1bce13dc2538d0f07d6389430b8493001a00142188dab902a221a687c5b710561d2c40c88050862000c44343eb87d632d411b8d8b142e38346358de7094e1ec46e584f71c3e15ec2db8043110e1ffc401880b1052218c2188cfd010e34dc6878629022e0bbc1a08d5d0d9a0a842ef43eb846e362c50b8e0d18d6379c25387b11b9613dc70f85b707d6010408488870ffe202440588290eee10c467e8493027a021c69b8615037e073c6878d5d06820e4c18e82ea98d7285c7068e1f046e362c2a0853f07a646d469b9449196a010425a8107110e20243bb82f7027d285e70f87b11b9608dc6c585b7142e14fc2278c6b00fa00f4a388535037e36aca278cb5289207e46f38d5d09060a948ad84309b5714fca388535037e08dc6c5844f18d600f43d88dcb00fa387c2a0888710121ddc3b180af054a35740fc8cb51b5604f46f38101093d51c611b8d8b089e31ac01e87b11b96387c2bd85b70d7e51c43728e251436221c40188630546177a50dc4b9095a286c65a54718d7e08dc6c5803d0f62372c03e8e1f0af616dc50b87170e1e357437482a5288a177c6f3886110ca202c40384310906221a11bc44b046e379ca388e251c3e1ec46e587170e1e14fc70686e7095251ce27b8bb38d8e2eca11bd44907d608dc2a082290a7e127c8ff80150aaa0f9420f8198a8e337f4a37c697083e483aa36c58528d701249e4546988320f92a33c09d045208c429f8127039a07fc27b84ab14e151961dd839aa8a30f7c9358cbc945b512465a48a3853a228a3d8c5410a7e1ec46f38543145a10f4011849e945b1ec46f3856323fd1ec63d8844318d51ec670f82a30f6211046ae8e1f013a1c5c38782290462383437682030d9a074451647b18076387c151857d183a343c03d87b1037e45ac05747b1983a1ec46874c1d8a7e) (ReplayFast.packedGroup 6 0x10a401f85770b1a121c2a088a517fe105413188531afd2296a22803f0aee150425784111bba302c13188538d2e1e942768759231110a62c68cd1007e163409384870196150429f85430972481c1e991b5093e47fc69f8101004618542b182f7087a375c6148577078e0154131879d0e821cfc3cd8429258516362c6855523fe161422588a48b1b112c2c6885328de22964528e190962378a452c4b7095637ca429c58d0a8214fc69b849e907320443d2458d8b1a51146fc84b71c0d16366fc84ab1bb91296a2284ab28de3772243c48707e61294a248cdc894b0f2c243805b186a12942268cd0894b121c2528bed006a225440487a7283e121c1f9805b186a011467782990542330466580fd03ea1782252c3f32892337466a84a519e612b46718cd1083632d2252c3f32892337402d8c35008a129466884a7089e339a252ccd50b0a0f9420d8ce2890f2fb401a85770a82150c6718487094a337425884af095633cc2c68cd10836161433ed3c5080d16366b68da508a2111461a8d9b1b620a8c9f0807d0b6e19f2252c5410a7e127c8ff801d0aba46e466a4487894a338c243858c894b042408384a519ba18cc662458d99aa0f3c5f680350aee098c3cf87450f4621a43d288070a824db40bc8839081e13c433d869719e616343244839819615041ee85af19a219ec20d84f0890f338c5f68bd306060bf417b8cf3198a18a434b84a5199647246778ce710a6121c41c8179155d214e66a8bed006a15dca0f93e1053230d4660808d06820a44177855b003a46e241cc0350a6e1e943ba8759027a01cc0388241039a0704028804f256919fe20c847e894b150429f81010212129466e45b183ea4b4a2c6c5410a7e185c30c8cdd236a33122a6c03f287913fe2588648892707d40a540cb8b222fb4065859117d633cc249805b07e630d417c82ff198a045c6e544938b1e16445f58cf319c6286c5388417006e032c5e9858d0a8a152c29b84b905f60f743ff880910521ddc3ad8cc528be337424981091665124e2c88beb19e6032c17d8cc528be33746718a1b14e2105c01b854509720f743ff88290a9604a4249817d0b1e16446718a1b14e22fac67980cb097204a42a68bd302f614dc2c6854b082e00dc2a283dd0ffe20a417d8cc528be337424884c510721e4441a88010e8a162c27f88530cfe229430285b08a9b105c01b854507ba1ffc2a6804f0e7e03049de4beb8b1e16446718cbb1b161a5c50d8a71082e00dc5e9858d0a8a152c2a08537288a13b466e8179095e04241ee87ff101220a43bb875b16671244249813d034201cc038824100a2013c1f584c494372ccc50d83f2966716242d180cb0b1e16445998cf30d2e161432b862905ee3482599c30301952abe2a094408197163c2c8858919c6032c5388cd50b4715042a1841b0809032e2c88beb019612e42578dfd19e5032e5f580410b1e16446718bd30b1a15142a5854d0b1214dc2d18cf30d2e38341ee87ff101220a43bb8e25237201345f68e1f198a517c66e81090926124455781410e7e06840ad84c502fa2ccc06583ea9c4b163c2c88cd49c3f511c6714e0d8b22105c5f645a397d601042a285a297d71644671854507e6512465d804319ba33cc25685a3a57e15142a585a317d537f6a228cdc9bdb218c2eb4b338a862cca6f3c2c308fd372e8c58cca9b431f2c3aa4d63808a05326aec043257d34ee02985af0f5209ca65ec08d051d32ee34b8cbc98fb1d6c4094c53806a014c9a14c2f80864efa50ad43b18910fce65d805b185e34ec002805b185e28541f98d5c942b368450a8cbf18a600146c5857707921e5c4038c7d192a320e02183da98fb016c2268c2e942b016c6178005142a0fcc6b18585192928566d080050aee362c02d8c2f142a154c2c28c95078a010c1ed87ff10121f2c3cd87a71b96320ca0f82a1191e31f4131808d05220a3c154834119120b4c1384dcb8aee45b2047c53f0a86023c21e4da18b6e16e464f8c1d1905358e20783f3192a344e02383e4942b285402d8c2f000a344c6aec44d192934ee2218c9e9a2715dc6c583cb00860f6c3ff879b0c2a20043a291e50cf6195a629c5410a7e185c30c8ca3287e322261ccc39183a314a680c5b70f35308e2b89396980f0bb41ae4bdd830648a41db4bd19ba213dc6f64a2d83a202ba50ad44519451d7e2908bb08b7b4b348f2405b80b600142de875e914b1644677475f8aee3074067875f007609843d2880707b610fc6c847b18046051a3afc40f28ba36c420a8c228bb7014c45245bd8b7a016c60e80cf007600142bb85db19be1d843d293e08bb7016c2de85b900f63074067803b000a15dc2ed867d27c1176e2dc8c1d019e00ec2bb85430ebe176c2ef86010f6210fc6c282610f4a1d8440393a725020f6a3afc03b0aee1d7a3d8c53f0a422b6a2dec05b183a320c60e8005088210fc2de475f90ce1e9c9f045bd9a12344c01d857719f61ec43d2880707be129ca248d0082bb0af416540cf85460a5c689405b80b6033c0ae85bd000a15c401d875f00fa16dc50a867d8a7e1e943d087610cf9285600285bd0f6300ec2b893e08ebf00ec00285bd0ae24f840028c070f4a201c2b8844b1ae61a8e20b887e8cfb218c05785df037e1dc22dec5bd0062308a2dec0050b7a122c40445bd9846374400286a30b7a01f41e485770e7e)) (q (ReplayFast.packedGroup 6 0x148ca5854c9883a137aa63c22b06b950d6a1a81828beb17e42fa54c58e4e18f434254c182ea530467448578e62215aa61c1350c82455aa60c633063152fe0228148944f136c26b8173081127de1e983cf09ad279e12c83d30c6615b2466c8cb119a15b2489c911122615b2486c90b121a15b237aca2713e227dc09c89e68d17189c32b46878d161bd434354bd836207faa5dc63d0da152e6071823aa96f14b428b44bb8c8604e425d54b58df6479aa59c38f0dd1525626e949509ad2e76048828e971f2e745c786411661208e0688163104552c6368878f03a952be3218b44a95b190c7de54ab910a21e4a4dc63f2935208e1f48665104552a63ec830ea94f14cc37652498a6249228abd1570d0952961a0828ca94714e442b54a180460074071549f99c633bc20a9166a93b058c2614a75a93a29d451f549d825e04c459d4a75826a29d254bc2f91d8d289e54b8a2714452a5e0978131152d215e1d1885698fb01549b98c7d00dd526e36786fb0d0952661c682eea92f2044a1848239046116a303c72d0c0d52560b784a29f2b3e2c7ca84111f59348601181ad1a41524e11583188eaf056470647438eae1d0aa48c2cd1c19523e28b8511036a47daa46d22919a9522e33084c4a14f085c22d4459a14e1162a44c38114b54d069a0806ca90f163c94c548580860f7aa41d14b02ed4b6696c8182a903047c11d547f837606cc251547d806a46d420a8055231d51eea188ae904c551e69d5879ca8ef00d401d8e40a8eb3af4863841321c151ce38a870d28e30e3c37654478086511a9abd3570f4150c62cb9430a8cf209422d545d9e96514e17b8fd0a8a33eb417b9066a7c3047c9f0544f823a128aa23c74f1905510601d916b274d50f601d916b000550ae72c82f71cfd4b760d092dd25e50b6e30c82da9cbf0bdc72f5167a856396c17b8e808313062472b41dba2ce10c20ecc1d90412076aa1dc03f04c1062617b8e7c830b06241058184a86b08440ea541b8606506aa19c7d91c19506e25c8beaa83307ec1cd54158a5a1b9a8d9c1bb06b901ce8d980729d63014c98a4ea58b224dac750c7a90b591d1e1db94030d1111667588ea11d2d06a67528ebf08223a7a099c63f0e4e031c29e82450d0a22244408781104a087c9a788510306061c22c8105010a1a7c097813300ca06a43a353f780c2133c20553e186860bba9eec7d10f114f5e3be87d9110a38340c182fb0d094f267c78cf31f754f16393863f0d094efe3318159232d4e8e34b858689130044244534386822f4a8c9c04526851ece3d9827290231eb44089192a7430d1c1485397830608440e9536da296051a855c415082e42aa9b4d14500dd2b5e54b8ad70c7e2b529a1c1f5028e4c9e01180bca62f4dac7a84a27826a289a058c69709e502b63318688800702c400180aca62b00dc03792e9a36621fa973c1af06b101fe03f86888c0f181c34492cd910a21ba55ec8070d452ac655e837906c22ac255ecaa906da2af2572c6430c822b9295fc313251f046c176528d80a64dac6d0806ea50f50cc1ed52818f960c1c138527ba7ea0f6a939c095051d337601a8cdc963b188458e51218b82448292cc51b28cd45a618091688b7f0be42df52458af64e82618c03f18611ef62f387bca4431ca4993521d848a4c528ffc24924b12fae2c18beaa3e300ec9f0487b895621ea452c5751149461e1d49186a3cb00f41ef4cc38af6453a14dc29b1985474e124928a9907160c6414f9b853a3e6a8dcc37b247146d601a941e97ab010c5ea518b8a5e4c5a8c4c243251945b62969244a2b714bc939489f8d72227a894c3c523a522561e2889499d714fc89442e185c233aa898c3950736417e0d7835c8d4715d43514f9b80f616e41414f69879201f4a0c873e9c5707e40a74e25a296053a70fc67725d13836331830e9bfb06c428a4df980c2101a6e5c22b044607fa24cc01d02de12626d8c5c10879369629784a29b3716642044d8b8e461c6c2a0817309ba35b602f823a9a6f0bf41798f6c9a4305340ff4cf3896612e47d94cef99de0be417b8f9a99df3da4181905e99c7338c83883031ee1338e17c82f71f753376447806c99b34a7c17740d78a86035c11d4cd5848e060a668c1630cca0b3c261921d25c5332e1218249048e266a662ce7b05e63a2a660c4830a3e3e8a635c2cf060917d62fa856c986b174c394860a97db031c2f2845a97d7010ca284bd3811a0a42599c70d0e2a1b9a557c7330d3529c612180a5018e47c49474a1b8c320b7a452c411244121ee08493f690a718a43294487807e5052214c2f705fa346a170cce305c2016c1f98c35289233742148cbb19e612b42548cd108a2339a214cce305c20fcc02d8c350852512466e8577090e229467988530c2e05e450d8cd10822010c43d4a1b99e6512466e87170e1e14fc223845119b2339c67786e728e522961708ce319760fca429cce305c20fcc02d8c35085206545014429808a32ec67982f905fe3314665811703ea44c2170c48708520b8466885750822010c1ee88090eb6214c214848705c2334420880430aea0f74400874519c605e4635920090a74ec45f642e199c61504170841f065a13a22c6c67b283510a6243858d0852214c17e8135114a511425a84af1bba378c4548d4c914b511401f85771af22ffc6a284ab114e361433d91c890a7) (q (ReplayFast.packedGroup 6 0xee43fa877d106a221466a933309621a12a45c15b29154be612292f8a92b48a4a9746ab8d5e1aac38984e1155e193ca4a83fb2351569e39986e6ab4b1c0430655a38afa4aaaad0c66b09b9567e2a88555144e5254251801d0811567620294fd2b37166c3924b618aa6158c5b04ceb99d61abc95b86e6ab3305140a183ad243208ec0d6927e96c31ab45b05597840606b421e5595a3d20af2ac9c20503fe06bc1ca54e58b525394a9b559180be101aac7c5e72a6d56368e881feab1709241db5589864e0b2aa9bc72d2a6d13162f2872d0b5218344378875106a1312ac3c8850ed1561612480c72b074cec07652cd8b524b32ac0d079211e105c744515d807e098c8ae813aa16b430425590b4898b2094262557f8e5e495aabed1012191007e2b0801e96f32cc45498ab306f22b32598cb79164a0df45984b7986ea0e0c5bc55758bca55729a5c0c726954b36aba860c965716a43968b2b259a1832abdc51d0c7a43f29cfca8f273e2a7a96ec241070e029496e47d7841608243eb530986c609e439885e72af60ac41068213261155ee3df91ab0fc61fc419f8209246d55e694e92a32adf20943e252538e62494c1d95389a712097286dd10b082a436aa8fc3cf2add542ea8f950aaaef2f0c5e5852114f555d69668680a2d315e48b45519848a5462a84c72d2a11530633b94c0a4cb17ac93244998cde1262ab9c035232947c62be91f0a4931abc924518b8d6e462a982c38f26093da60188f6887db0f1c1f651e1aa4647828efd52323bd55c62318d9aaadf16642b6526ba4d645e2a9ed56d2a793bb615182991dd955b6150956caaab555479d556d85460a64775556b830e55a691483b0aacf0f7c2929561908a200a617c583185d3c4e2588f12a20344042578fba9de33bc4ab04fa39f4648b6916952ea7fb1cc412393fd10ed559614f8ef6aac715dc20a8055231d38c61518e30aac340d414b8f30aabf166423185feaa8b549caa2555da45a48daa92ce39082238fa871c4170826438a916d22d2a494e5604393949d5b12cc2538eac8e931d249358c82aab715dc8894487895e121aaacc5770afa160c8634d0f9a1e392c72884ad1cb5343e68784b9095e3ab2687ce9f09623a5267ecd0f19f9192e30b864a99bb014c66e555789e613a40b584de9c630a647185555852e40eaa16d42d1c81554e029918e9de30a64778518f806a463c131555188d2469aaa7d021052a4202039c87f006e01caaa6c295212d43de85e910d095a43daaa5cd9b289e00742515549854648fa323c6170c8d54563199514aa8f00fc72552ab8b720a7403d92ab01555516aa28a58aa870d944a45521aa862954559836f16b14b06a9092c0aa8b2d7c1b78ab6aa87550c1bd83651555550e512836314911d1e1218746aa83091ca97553f85463c2aa9ecf0d052e404aa9dc11d093d54e613c929caa6f16a4306544f8e36166451394fc9f47091c50747218e461c84a274f8d9f4612b47c65535977a4b8c5aa55338b063ac2a98c577288154be39883b896a719845a9552d8b06511aa95c37b07613c7e2098f1eaa4f549c5268363145154a62c89298aa4f0dec1b28aaca7ff1cbc33193fea8830a5ca205433a42650cc8fc55258e62182aa91c3cf079a1082a90c247048627baa8fd51f06ce0dfc526551f96e60d9453f54818e2a06cca40835c8faf1f5c70647eb8742198c167889d0fbe1fac108ce0d04220cf2099c66102b604caa8ec05d04e950be03581848faf50bc3eb54a98e0652a2a8dc5990bfd297e1b5836d14bd5436397950ca807031c0628afe8fb71f0c3ed5323a8064c8aa5ad4b527895466123823f134d2d7634f8b5caa2f102426f55158246128a3a3c6630e8d4e5e11f812f272d223e4478070939319844e443898d9a0e22a89cf1d082a3cbaa88c72d27b9543e01d8eceaa1b1c9c5c354818e461c8408d9480aa1729645af8373170d53a608c814896c3195c3734b2ba9d2338a52dc62905d928fe51f8b2b16c20dac52d55098e5e2e0aa83c2f91ee51d1e397874681ab0354031427d8cc209f2a82d0bf05f2414aa81d09520f6105c74555018b860a4aa7fc51f170153f62cc8404a1bf154486f47cf8f9e1fca529c36106ee0de45294fed8b223fb2960ca09047e29628efd1df0b32108286fc5530bfd43763958bcc96a7198c5a94b118cc22c42590c57b2629293e121837729a64b040e94a3f949e28fc1b28b20949f0ddc1b08a4ea18b4314888841121bd3ade2d48eb721ba104c86054fb8116022411d54f9808e02f2a7bc0110026038aa7ac11f06860ba2853c05f0811131633083e9214e1312a79c5c3051d53c604a823aa9df15ac25154ed93de04e450254eb882e38f2a74c6350d0d1d463a88778a9cf006c2044b6d8d3e2db2a72d2cd0d0d538e2e1828ca9c320dc3fc54df86f604c428f9434a7bb056c33094c298d7067c320813918d64f740e9525f847e497aa6ec65522194f5e0ac866327ad536e12c8318a9b30ddc8e154d7904a1fe200fc01f0811535608b8cd2a9a7090c1bb83b68ea306843a84a89818a2a22a68c55d0ac617faa67c12f06ee50d611f9435076d5336098824706fe148c1da94358fea1fe43be878d2869532e0ac866322ad236e1bb88daa9231f64a48527386ae49cc1ac5433836e0a3a3c2d4330f09531ea63831884fb4c7c31f827ca963) (ReplayFast.packedGroup 6 0x4fc25c8ca5096637d42568dd902324d7469482f90c3215ec1e28a3b17b20e742dc829904ca1e743d287a1227e1f243cd876110c6164c1368a1b05ba043419b93f918b6337c00585de84db28ec1348f9b19a6316a09fc57b078a0ea41d583ad17d6340c9ce8dbb0b6e4d5462d803d225201f43ff8809100a202c3bb88690862478c6828ca5027e0bec1808d291a9e0bac2b194a4827f20a42db8a3b17b20e741368d2926ba376430b81090922192c27e83ed0f36192409f866129161b0c2c9939a84db1f2430c81070f361cfc1368a1a9a0b1e9c1d483ab22f20be46824d098ac6128a5f5c3a907560a645f5830305f23294682d2eb1a5133e62a092a499e34a7c1784ce782ea19dc18c4c918b02508a106c4a701e3160c8f240eb81d6083407846898e5a1fd43fb888510e256943444791874605643c84c65883a11aa622c6b12381305e2a8855d0cb108461b6821097f70a2c04894f097b709049384b8faa2a33a2590c24725912a86a41823a951f0a5477b4a8d824253bc95e4a85971e416417b8f92950715ec2ba857f222523e612b82bc85bf3bb481082971e31042e6828272801700ec12e879d227e3e6c15585b90afa1e8443187c90f961e9ca2093f304821ca408582750016016459087988217152c2ca82df10aa042c10f48f3950a2a3c5508d6f007623e464888f319423472479ca3b07560bdc54188f3151923e6550803b1ade2a3c5428a3b07520eac9758d1d150623cc47c8a8d05aa361c5fd80531a0a35ea479c2d9059e099c479938895070eac1d68a81059e2a0a550ca8507520e9c6228ca1038a4d5468e8cf9066633c46a04a8f982e31149aa93d2950b2a140e28c1719220ea454782f727d12a165508a3b07520eac1d68bdb150a23f41338c651ade00ec9758a8f1a3a0b4439f879d27760982657d229030531961d48bdb188a328468e8c651a820bcc5474c6587520e9c6784bdb87522f6a550c3a907562a8460b81c507560ea45508bdb97b635041d3839303ea311460bc2a31b192f6e1508d8c964318748cb48238afa4f6c8f847b3848e09244d1449f8bd6208a042d2a919bd02060408085089a3612042c085182d020660b8c65007602042a0853f17b62c8470c85810f66371460e8d0900f609843ce87a5100e10fc6c283c52c2a0f7439f84ad0202127c6f147b3964238642c08c6500fa0f245ed803b010209843ce873f0f66016a590cb2117b7014c6734b2198ca1c5c1188b211b8a3074684807b010a36142c294451bc60f2c5ed81010f6604446998cae964331941e4807d17b61ecc5904d339a660124a318629029e0d6c1c7865897b700ec040874d0f4a46d40024b2180b63192042c0810b065854a234081a95636141e280430b06585c60b96191b8a0204632805b00fa1ecc43f961b24550206b0c8dc5182e585ca558d850b06010c1e28bdb0a6e027470982a110fe355c3ff88090eb6586c07e8071164205e41229193195e1ecc0bd873f010a020495a561b80a60b82b0ccc1d1a120a647095617a956361460b9615882e0012a55c44d18ca0a8c709487d8b0221f4325545f81fa4b4a3d9c109020e34cca2f8de2876b1cac1da87f529561fca141c07b2c2a151c2a287b30505585613094790f3a152489f8282a52f15dc8da92971a7951e6a3c826084230b3c33186a1042222049e247d7859e1f5a108c7d50fc20842b09c51d114120ee06292b4906720ec41947518ea2060ab08c3ad0bf61c92b07c62723a957d629692e0837306e4afa560d82d6582e1258198ac1357ec3674c8d9aaa350c25a8c8cac0f16143285605894e3792b01d51522bd58060978b3888771acc2b6843b0a2d57fe31286271bf957f60dd86bb06b157ee44d87fb076d57e66f584af1b1d57de2c283e5002e15b2afac1b5005949860dd9260a2a714e45d846b7815a454c3ab46b38d661adc2b655f389c22ea2af8c04907c9476e2bf91da8293005c01481488f63004c3d855ef8a7a2e82af6c4b31bed57aeae581cd1036211c29355e9901a0fbaaf3c03d2b9620541ed55e5898e3662421c42b1086573aaf1c7390cd61a6aaf0d3651bd5577e3d391f0abbb14e42978b94a37b0a848de55db98fe190c8bc55d98b7248faaebc3032ae5572e29e85392b9518e631c879a85bb186417c82dcabab12ccae7c5392b9d476e25683dd23b6574e29c853b0c2e1232ae8c01d23ed573629c853b095a185cae68886ab9f1b1c29255cda3b61232215c53d0a7216dc21543ef8a7a14ec1f755cb80fa10b2ae4c041095e0f64ae3d1db2b8557160e68526ab8714e429d8109091d570621688439016210a97bc05507e1068e89f8083050a068c39f47858b6e10c2082c4e52b41040e0828103020e1e1280bc64d0c9e17d2336c3ab0cda1c925c7c30305f23d9a5c6d017203e10547334acd959a2a4c31f8aca933319cc26e497786924bda4bad29f05d524ce5c794af165a18fc5c64925924a25dc4cc864112652496a5789750c7e2492a57c63d295d56fe317862b0e4956f633787250c5e137a892d125067d56ee31286230e4956e612493238e5e4c8c1dc55b784820e1c05281d6ab6b1ac41ae55b384920df41db55b1a60e0cea908c0d124211c063808688ab5f1e1c3f983b0ab5b0ee410b87f50efa4be290ec24925924872ad5d2c903054cee124933b01dd56a60ad86610e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc78a4aeb95d62102854c1af06a9125629d8539092910ce007881f0865427601d807d252523d63ae880b27bd236e46d88f49f630bfc17e8fb088ab180422a847e850700ec1415021806a15f49ec4fe5879a0f3c22c952312c93dd697480709edb165ca8e4f659fca42fc7d884af21f13c9638986e89def0b1c4ad4eed851e4ac26c6c52d1b19086e1b8821a9d5713ac9bb84de9d3314cc2294e1985f60bd2709c93f063a2342702c15907461e4c97a4dff879e0f4c0ac815b1beb24fc674897c9bc7053c32c8139295937662e993489b8b263439689889b770afc4ad4d8d87a20f4ca104d8791d6148c4b949f789c219ac4fb4d858272190ca584d81a11e426c253907e890b057c24284c29adf0f3c1e9816b09c613626aec5fd079e0f44070846a9aaf08ac11182009a9f25cc47582c708b5350687d84af1f65340e1e683cf1a0643141e783d3095a43442098eaa92db43cc85c84ad220d116e4b6845b1a0a103c2b48557079a0f4c4c089911a8225f46a78651131a55ec31e913d220d353e1e783d319d224fc4ad872b0b2619ac46884df048e056411582230402049cad54d41879e0f4c24190d107d234ce237896a92db1cd422d86ed0d6225b2694cd29213a0a648074d29852a0a8481c496d92b625242b485570aca157c486836312d9116e68285690aae15941e6855f079e0f441e989810a7214744c8873508a64abc376809d017211bc35888c3121a25ac4a480c70742069c163895b04920d8c07692b524ae1d940a986f71042137c22d83e912f9347625584a71c9534160d892e49a070f341e790c11d321054854496d879a0f3c83e908508263a32378c0e10de124e649c8ce912d933f6161828e994b4c1c8d04c5ba8aa45cc08f8150981b18bc24e4beb84964c6a5ecc24b29792c8e35095b0962f3e0418190a4961b0bfc17a4af18e4a142419b4ae788ca53da52fc3672691294e04b843c948353eca5c474f8b061d3a4f3c3fb22be279c6734a359f620be47b64a1b99ce048c8af49ff82de1762498c62709452466326864f0ad91d3e021874e8fdb1e7c2a493a48e9f1d3c1ee47c98e6e36023dbcfaf097244323bbcf25095a3cca361c28f0516171c1ac46c183ea52fa325c40d0ab610f22ecc66b09b517262ba8591250d16f60ba840c8b2b160c6ae459382d619ac27284da89fb105c2de86a289231edc89c444586da0b3c976933125c50fb622f91a6871345142d74099813217241474337ab7e128a180c5850cb10bee17c82ff06063d9217ac2f505ee0bf482742f59f060bcc7ba42dda46a03aa16ac15927721d5a136c3652471073e39b8391294d029e2a985630cb1002e6ff800b1a9e029c62d93551a060a642be81cf07520e9c1c9839503ea1afc652803f039348fc13040a7874e0eb416a8d0300f600ec6ff82a304da0b743d28761014e03941d4800b1a9e073c2be87a110c60b2c30081c90bb10b768f88dfe85ab37fc151803b0afa073c136800b1a9e0ea41d683a7273a36ec1ca807d0d7e4ab2136c00b1a9e0ea41d393ae839f0ea41d685b90b6e340c9ce8dba8017002c4798227045e0d7c1368ca505ba0b540e581cf18b611446fa42dd840211440fe42d585aa0ea41d38a35146e0d8ca0342d585aa09b465282f527da34a216bca4114a6297c52342d584da32941d483ab075a3814180803f0b020b54131879d0f461e9c4348dff0d9245a45918931162e2bc46ec935d1a52041c30c833305ad0b5638c835f27d509b61d483ab25d634a400588f305aa0b746fa8451088a37fc62d8dbb0afa00ec13642dd87520eac9758d2905e6146c16e8b470d9a37fa16ec35f0e321c4437642d793fe340a16ace0507520eac9758d2905e60d7c38c87111bfe1ba436482a1153d002e0058dfe84d7189c32c413f89664792005c3a90756002c702813f19da34a209fc26b227e1e7409f8d030af6010c14c82d504c909ae135809d027e340c2bd83d500860a640e282d504ca1e8c3f682d7037e07d40fb8d4f1bea0ccc1c442d7827e340c14c857b00860b5413287a110c609ac04e83d5038a002c7028def05321afc5868d4f06661b3458e91cd1bea376448c8dba85ab09ac04e83d5038a04fc6818299008615ec1d483a705e6353c0fa83970d7e0a6eaec826084d704fc68185b90af60f1451d8c5b007a0a7403d829b037e337c3ae8761227e1e9489c8f9b04d6099214dc13f1a06316c14d8d4f00f60a7401e85b90af60f1451d83a9074e0b7489f91391f3609ac9ac924084d70b5c16a879b04d61cfa16ec3a9074e21849ac8dee85370a6c179913f0f3a45e20e4c6bf072904fe09f803d26aa316a09fc13f1a9e0eb41d4939d1b76002c702857b03924d5462d826d80fa0a942db82f322f249043ce87a510161d8421880af09ea0dcc9a98b1d1bb1072609f8d4f075a0ea49ce8dbb194a041c9aa83c51476316c152807d039602bc3ae873f00a6303209fc3ad07524e740058e0507aa4d5409f8b0d0dca114a09fc00b1c0a0eb41d4939d26aa04fc113822f074e07fc3728394827f36ec0058e050e3208bc57385171bea4d4c6ec84f7094e33f2005c57b078a28ec5ec83a9073a0eb409f84ad1bb24d74694861905f2010c0058d03273a4d546dd8c5b0b6e01f48bc82a324821e743d286c10d86202c3cd876123c6165c2ca85930156031c0e4400b8086) (ReplayFast.packedGroup 6 0x1a34349872490af45ec1ed4753871e0802340c5910aee16ba332c71b0e1a1a6a2b4c6690b3915960208109238e0f722afc72b0ea60eca2abc51f0a462f1a23ec2430482273a1e9c25904ae1aec1ae43d18486090445d43cf99960ec21e6c73124610cae1958e83082a41fa195c41308223a3a015c247292a335200cc0191255009e9fe91cc804315fc1ee40199fca00841e988c30b26009c4be832b037e00642af802b09ce053c4c8896512e604e41e68d8d13023304241844f05463b321e6c021079a0f3c1e98f991f4e3e4434b8411095a4402195c027037e157c23e85690056155c00c86bf0ba6378c4b940278abe009c1c1847d0ba61a048d39252804f2644475802700421ccc1e8924906560e3c35891690dd90cae01088c3064a0f4c2c989790abe11f48d3891d12fa26044a4893f1b7619941b48856804f157c23e80270aca0f44154828f0656256c398837507661fc43f088eb24924ac44c0931312910cae461832b0041230e46886810abe11f43988375048e37fc5ee813512e5157e2b485570aca157c48647938e624872340c95b0652008223ec79308fa1a0403588c305922622340c8db0d0224aa46dcef713111a0649c893f0f26091c2b4893900560bb495d877d0fea4c7446d83750d01236e3c982472ad24aea3c9c02107a623442c989891a6611f449c893f12fa127c3c9468191b60d8448b930511fd11f64b28fe5131200842738681127211f4163895b127e25f446887b312e624ac0b18925026a32ba4b5c7390d3524e61918020924b15a42ab85650abe0ec448683751255215633292e48f270b0c48e4751851e3bc2340c9f70041130e718942c88af105c81243eb818a1e4cadb420b851e0d6a010c20b08ae25cc91c8dff1b1a26041f588c3048a465c26186811b7600844a48457004e159477688ea8d030fac461820b048a37fc4c68df512e61cbca61892a898714e426143eb88ae36344c0820b004225244b9898d0ad2155c2b2855f23de23ac1f5872f29be24321f5c4571b1a2604010894923de23ac0d0820b12e604c411f847112d614e46ff92391b76247406892d88417082c23c802112920fac22b897304162634013856525620a3c6dd88c30ea21a021f5c4571b1a082c4c68973247237d446888c311d626048cb86810342090429c8855127e4b940b183ea90ab230c4c6831d12b61d4649587438c8256e2340c8d11ade25f2328c0371ee9082e4b2820b131a0b246e28989234e16a4306898d1bea25cc43788850d021904495420b841625940df8457004214cc3288d4f071e2522328c457004e159423f8d5d1dda1d0a105c8eb041613a47f2420b8ca2009c2b283cf07a20f4c674816b09be1c6c389820b08fe35742358743045a0a3c2b4802b180d082e10583cf07a619440b584df0e261c2c22b8d8d1dee146c22b85690aae15942af90c50dd20d7c486898d0e5e230c93889808417115c6c68981041625ca3a1c0211291082e28f85690aae082c4b2465189e63f92261c1310ea1115e4c8897300420f441e984570a3a48aa22bc4c312e6263431e872700420f441e989491bea49844c0869f0da2115c44b44c38ad2155c2b2855f0986256c1be890c898726346fa92390e4e130c29e8973075e36ec48e85eb25262204a6244c3804226341e883d312d6252491c8df5132211bc23692610e4e26244b28981234e16a429c869f228d11ee33194c488b733a427443998cc61a120e7c2452995008601081cf11d50826104912480430e646828020873314bc010c399131a008449f82111255115e44294c4804325cc1e783d319d225e44c683990e4e1a842b48557004219441d083d10c7a25f46fa89812c26120c3f790e521a6215422b91a712d611bc4c44399804226420e7c021132206fc6c38373131a1c9c35080210732073c49286d1112e221434243998ad2155c0108651131a116c1e683730c7a0f4c84887270d421b4444887e1037e0cc423d83af073111ee6dd85690aae15942af891d266a243222dc1bf255100866c6802084a71d0c038420b8cae340a0e7c98d079e0f4c49c40219302082c198802b0042009c237847b08ee116c6dd895b01c60e9c0e78fe5037a13a427982531059116e23d88c308de25ac0d383310ad2155c2b283cd0abe0f4422d84530a3645a4538890c88b711ec1d7847712ca25cc4c6809d089e130c22d835f1ec5130e04e898d0e5e25cc47592410a3e34520e7c3cf07a6073c3899140841726244c08dc5074226341e783d30a721aa40d38df512e6469c42888550fe221ac41b92c9255a24fc674897d09064ccc261820b1c2654bc4ad52ad8a7237148d3898d1bea215441b885110d622744b992e512fa469c974847925594ba6461847f232e35bc46882450f214b96241949ca593469c23692adaa6e259249cc6610cc624e28a0d5571fc934f68a08d3ca55300ac00c814e9ec7230c8cb957f12b53d567aa82f91ec54a961c590a8a5270f441e98851269e1a7c9154f8387763e0a938c1a121f537d61e783d30cc2198c6fa49798a7614e44bc5197818e03148cb5241aa8623aa91fc72b267548e61cf83a51b762472915c98124c225228e6c7310c19469e2f285e7232f25ac6ae891ca2d314cc4755145a70a562a894c69f0e561b4287dc0a51a2943461188724a18b15a42ab865695d7010c2c18aea8eef)) (q (ReplayFast.packedGroup 6 0x16442bb80350f2e153c3a687ab05b24bea00bc025002e02f40d181a511cd082612b9564834b096412b836f1ffe3bac05288bb063622e416788b68347005c01280bd04b2095c014921312ca54f2014c8f904b2009412b801705ea068c1868653055a00a4104830b017a55b41848957128e13d4395827d04f20bec35087f10fe63ffc77591ab0fc221e401d929d266a0cfc36788ab11ca084c08681a50b7e10d41588267201217a4219430b855a068c47c894704f20b24329830d0346095c80985d3130d082612b865311f2068c104827900520c3417a82a92a7a404c04e80b90d8a0b2c23b846f089a007c8089005200e10444a891ff11790826156894680530ab44a382090ca6068c47c825704f2403c80982570ca623e40d1827904b23ffc0df830d0ad600a4ab685d503ee3d5c08382f708a236948028487201508261568653061a068c17a88f9004a095c00b830b11c6238413c86a1261223b4104890d2ad90826350872b14be0824941430b855a194c18681a305ea23e419a894504f2067c1854335855a0c340d188f923121fc43f09335128d0c2e99a87e90fce1f843c687c3112256dc37988bb12ba11d494e8952855b096412b8355035e0f4c18682ad06130c2447342ad84b2095c1aa81af0fbe0274156830d0e56066c3298d1511cd0c26290897e855b096412b8355033606bc38383d30ca60c340d182f511f20e94012801712aa24dc47185390a420ab445d80bd07a202941f58edd06123bea156c2f504b2095c1aa81af11c60c341e989550a4214e4383893706ae1a7432981a3066a194c18681a305ea095c15690130ba60b244ae42ad85ea23e4329830d03460e9412c82ad0592257439485d30da6413418588908fbf194c0d182572a79194e18681a305ea096412b837d070e24fc85488e2861b068c17a825904ae257c186836306f6253c85488ee861b068c47c856b04b2156412b892f061a253c13c8fff059e0be44a190150646194a186c92f03460bd44af825904ae0d540d7819b11de090c1d887f90f1a0c347ff82f703a60274a9e430d85ea257c47c825904ae0d540d788ef04860ec43f887f907a6261429c87071286066c1ab869d061a23241d287df065a265c397866310a2179c16489948fbf0bd44af88ef048624bc47c83a50052005c46a814702b204bc10f82ab1e850c3647c81a305ea095c4af830d129e0d8c13c87df12860c8c12c8fff0ad61564329892f05f240523efc8f903460bd412b895f061a253c1b1827904b224947ff430d85ea257c12488f9018a03940d183a504b2009412b801707a60d5438381af130a066c4a180bd11de14e41bd80a51dba3bec1848c85076109fe3f891ab0ff20e940628249111a0c3410f427d8e56562c8c488b083470bd448089150fbe09f446b91890fe21f843fc878d048623c40d188fb07a624248e1890484fb0bd448a87df12021cac44e88fb07661fc43f088f103471a8439588ad04b2068c47b8ce706460c84483891104fa232a0d1c8f904b2095c1678fff1f96412c19e8e7304fe099c8da803503461e7244ec25904ae42a23efc90104b2095c3ef837f06aa06bc46b430b861621423efc97912011ed631087b516391c1e12c825706ae0d543899492866b3efc14c8fe085f723e412b827906e23efa17ac2c511f2096412b831b14e20bd4163894105f64a9449a88f70ba60dc413c901285f729c417a831b11be009412b8017017a23dc1c3953c85eb29c447c83a5064e0ca446985e70e520bd445b8b45119e0314331824505f6237449086a112960854383889d0f861f7c8df83350ead252e47c85e7018a091446e892125b623c246ec8f9074a096412b83d306ae0d54657892685f729c417d88dd070e23c217dc25904ae0bea17ac327065215642b5865304b200a412b801705ea2c340a382fba54a27da17aca71064e0ca42ac856b0ca6234c12c825705ea4a9417d82110c7e23ec2e990a485f723e412c8257129a0b3c7ff827912210bd612c8029002e051c17d82f491a7252c16388d31189252e163892c91a723e4062825904ae0b1c4698993048a08444a583d3254a0d544c188ed033614e429083851c0929c618d88c912860c9c53882c7132929c646a82450652265c47c80c51996253c538891499971cb447c85e7074a096412b83d306ae0d544c28caf8d3a066c29c93be94e32354194899711f209e48df87c10fb21d5c492c2cf125d246e12792b891f3246c47c82bf12ad23e648d82c312360b044c3891b124a259c2f2890b11f22304124934b0546557247cc91b06be23e44a38a7112ae301e1b1890a94e30afc48d49f793ee23c44908371125d27de4fb836d070623ea4fbc91506d2253a082c16b0209264620f8e98931b5194ada839293131cacad94981818e4cea4bec25904ae417a4b9c97f12e6239a4bcc36711f525ce28f896e92cb259446b836511f525961b1837b11c1256e124952e9293339c277493f9202257c1b8894491f3096412b835506ae08b438a88f89273005c2ac83e492570924aba492581c217f447c491d8d52069c48bc2450e5a4efa419c8331141243616480bc91ff427c17c904891d71ca42e986ce8de71ca46ec42f584b20bd21e9c1bb07a51b5e397933a8dab1b5c37986d491b70e448e047bb834e1aa419f82a70f761f9a468c35906aa230e2e38cbc8d1b) (q (ReplayFast.packedGroup 6 0x1cac92b416191aa04f428d82310452033c0ff80b9013a1b340b0833d168e2e1c09a832714410cf61af85410a7e0e3c1c88b5f17022dfc59482f7026a468450487e5106a21541908b4a82c312ac2a0816113ca271c4ee838f026a27344d18cd10642272a0b0c35f0492058406380ed0ed61fdc1d8416186be14fc2a18ba517562cd41c782f716d232941d8413d8a7e2ec409e88d50a3608c411480cf03fe02e436684f909f6057e1af89db16722ee417b838f07222dac5be833d04924c1c1d8413d91aa00fc1e4851b046208a406781ff0172120c36681bf0a8214dc29f854313b62ce45d08bb1175e109c27d88dd16fa233c0ad816102be4fc409e48dd8a822ebc29f8bb107162dac222831b16a1235e06385e524c5235606783f291a7033c28d82310452110c0ff48c58a3608c411480cf03fe0fcc25b84b5089a365a067c6cd090651240fa81270a361c5c387853f00b6234c46280cf11aa16143738c77176631c246ad46b18bd231628d88c491a75124093805b18b212a462f8cbb18ed233e1cf80c7131209246424483919e2b4c50b851d0a361c5c3878229046207fc57184830dce511465184b5089a35e2467c6cd024e07d4a248483119b016c62c48c9864a1952366c2310a3608a4101853f0d9a120c466844d088635144648d488907150429f8ad915b6120c56948cd919a1b34467838311a6147459c48d38a7e2d02366c8cd0a3608a411882012892080c6a688d308862f4436682a115c5234e29f8adb178e0e0c5a048cf8a8214fc5e08bc709062ee2466c51b0e2e1c3c37648c989ee129c5d840cf9192233460e80ce919b0a8c5e848cb9a92349c0fa82f7193d23266388c59053213dc61c48c79b7e13dc6ee48c5845208c40ff8a15024e016a460c2f71a5922fe1818df2917b22f465f82f9191122f618182f71a7d22ee181950691730c0c76a48b79e7e0a5c81f48b383de1782458cd3d26e5135e26b816f09b122be0dd86bb28720d6404c919924c109fe15886fd24f90336066827e915b1abca0a483fa36a00d43ce87a50f3e1f2c3ac87e38e8a35ec18381d68f7f57648f843e999ce0cba066c46f01990f4e19482ca84ff005c47c82a902670eec16540cd819a0eec00b40cd91f204cc30080cc83af16bc9b080708267230413f813311f2005c1af890b128e239c05283d304824a2c4bf876703421e1c4b981d684ff230409988f912ce242c47382790482029494e9267251504ce09982c7130d04ce460801711f204cc13f898f12ce0e3c4a3890b04f255e494e84230f7e49243f1931312fd09fe00b835f11f2254c4af838f128a240413c9579253a108c3df92490fc64c444aa413384fe005c1af88f912ae259c39591ff2b161fe43f8876d104a46ac41f9265242200c412c893d19ce25ec1f488f90bd622bc1d28f6d06461eb44c58759276204cc494427f802e0d7c47c83a512ae259c395853d0bd647fcac587f90fe21fcc41291ab10f24a8c94e88ad128e25f41e9890b0d3a25fc14e885125e613ec13f48ad91f209e448548118a5e06c440848ab80c235b244ec52125b922360529256906717dc0ff4753835e1d4a408c24d236d1fa632f87968fbf3ffc14c904c81bf037c01647c3842e061a337c24b045607f405980b709e9135e26b8e1f0cde0bb23d5c13502b652341d8470780924d8a379c8111ed91b4e2cc959a8d9f4524a1846b390662152355c38323cd006600c89188d4f006454646a5803257da21dc0190875194e00c86b2837300640dc45f780324af22fac0190d5517b600c95988bd3006480b45d7803217d2069c01901a5175600c927e8b7f00642fb456d803217b22b3c0192375158600c91ac840f0064103454f803246a20b8c01902e113d600c912a890f0064896402d803200b223ac0190ad9114636385dc88670a641518ed887d73f1c14b8ee687a3091cab5433f845e434219ac24907710c362538aea8617037403143098d5e52da17dc03b192104fe2bf813e85b302344bb42ad80320aa447c921884fb1c9ca4d4209882a31f20d1c24329b100a62bd85d6802f095c47c82ad121609e41048017202254f423b846f089a007c80290070822258200bc90b04ae08240148017017254f2014c2ad0412005c01488f904b2095c0d18737234609f418d82d912824c2c496427d84fa005c01481a30e6e468c156820911f2096412b831b05b209e47ff82f512760b3c49342f5834e4bfa13ec1a311f223142f3832904fa1cb4463427d855a005c0148737234622fc354853904120ca418d88c711721fac45b420992160ab447c827904fa005c12b80b92ada0822156c25904ae00a4909894684fb09f460382ad04fa24041b4892284fb096412b802924260ab413e8944855b0b1c12c82570052484c4a38029002e068c39b91a3055a0da416cc8f9074a15ac2ac85670ac20ca4193831b1166243c4848913119a23dc06285e70a722472156c0170052068c39b91a311f20e9445b892d124e03142f38539034e1aa4194832706362d144678917123d09f6490837511f5099e1798f40834b179caae40179216005c12c82570052484c47c8279128d005e00b890a834723e4066c2a90595005e12c82570052484c4a38017058a239c1b7801711f20b244ab88af130e46e42f393090fe21a9c35291ab05620334064825704b23ffc7df90111cca) (ReplayFast.packedGroup 6 0x145a2a6c5810a9921f6363887c922300ec8b5803b2821243e3358a26921b0a8c2db882283b716dc0ed48b991723cfa485c303213124262a182ec8a1f143c4824907920e3c8414b9026920f0a641518eee920b171421e450d8a1a0cfa480c353052123ee329851685270d4c149400d80fa003247bc2a111e30a7c79848ef84521b9c1d4839691db28d418182f720d506ce0d9802c91cf135496346a783621a9a472c3ab02d2068a471c24d0a7d23861a0917291bf08a4001957091bb160ca4248d5855a0af2469c4170b29233e34b85510cad2336011814c919716340ee81a2918f359417c8d18918b23144638fa909663e22463c4a709523e4a462cf8d1f6d230604a81a2917b093c0d7838b03f922ae0d185f71179097e2be825e8007000c45546d380061b4a346c0030d1922fe0018974917b000c9b648a780062902449c00315e10cde00183369103000c5f547b580062a823b8c00327251d7e0018bfa8e4b000c678471d8006584238bc0032a751c3e00195bc8d9b000c66c45ed800617b233ec00329f519b600195be8b77000cadd45a7800656722d1c0030cd916360018e248acf000c8c3455780064ea22a1c003253d1506001930e8a7f000c98d411d8006047229bc0032541120e0019160888f000c44943f38006159a19ec003233d0b8600191508477000c8a5422980061c920d1c0030475058639394ba81e304c4a6540cb84860ddcad781a28107000c45584088103026491d405b8c524c92006d179007631e2002c5970f35000e0788003088e0012001c0f1006a0b8402d8003000a0fcc06581952402120c65a40038a6e0b8407880830102000c2258c488007020c040800308963642001c03500b615048bc82a30f4a1dd43b08161037e000c057800d027605e403584ed0cf60014065929882c3020c040844b0106020429f877100b645e43d088630afa05849218cfb0b6e30746b940f181060204114833d0a6e2f8c02d854324da03c219ec5370679150e25c84af1852511460545378106113c0404483881e19ec94c4447882e120a170c447182200d402d808301020b842c1844f07b6317c9358e028907016c61742e181060b8404044479822020c0408005082e0b862258d7e8453112c5ff40cf8aba195a02dc2290106020402d80cf027b07e496b40cf819e0c0c1f940cf85c20f9c02d80cf088e150438e8cbf007e00142bb813d2aae13ac33d8179114e120a09ec13d083e016a09ec447027a00141708cbf019e481c45288090eb620043a28c2905c210440658447197e00fc02d8541276e16349d842e180b6033c22382290a6e0b8400283f30906032c1818543027a481c44a8417267e1ffc40081790f961d146bd93b707760c1c9af45438a82150c2d1841b0aa219f229bc44719320c0c6d94483888e30a41818be8827b111c6cb83031929016e09e8083010234b42418ca9022e334c02d8c5e8907111c1818e06888f08a404180811152001424184471afe105c6084447888e020c0408229115235fc62f8e03094b0a8ca9644838452020c04088a90dca04f42c286590c5234b2223c083010214fc11486e503f614d2114c13d010602041148bf917ea0bf45f4811719a60cf602d8be284530cf41708005027a020c040822900b60fcc65d8d2d29aa317a114c33d019e04f42a082fd1a9a354434b920f09da08a420781790b0a10a46a2875b095e202444a433d867a35a417e813d1a7e32fc08b80830102334c02d8c76867b0bfc19e4429806a35d219ec13d1a360c0c64781170106020402d8cd31885033e24094452892033a199c1171c5508c60118290827b0bcc166813d085204f409382cd0106020445e88a9118104f6166813d04620fca11bc01124f108c617c8083010216ec0fc92d71c0d04f609e8c8f19763542114c0830102472432b86291a35058614c8dee827b04f46b482f31a7d057e19987b4827b0be417f8d1a819f14fc2a088bd287e22fc651408f8aea01041ef40838106033c34b920102c204f431a808f064e0c845be815f16721cbc1cc888b0ff6534c539415f827a2d42041c22902c2033c17080050196057c09e86350a6e169c6bf8bd718220f1444a857500a600dc99f87ff10024ef43e58745048a35ec9b585ad02b2198c062872d22ae1a14081888911021cfc10f91ab010646fa114c67b000a032c0af8d7f09fa30420b0c13d176d057e0af816107e610fc22680cf288a37746df925918bd05860b0804902be033c2c29445011e14fc2a1814f004608a419686570ac610f44634229827a08da0b0c08f0295057ea3780ce827b033c0af813d0956016c1f98cbb089a317a0afc13d094e12ac0678c95197635fa09ec0cf288a04f46bc84b5194632ec6ee413d819e511409e844d119904f625280cf8e1e1c5c28d86e7011e04f40678bb8827b14fc2ab813d0a3a29fa09ec53f0aae29e2067c08f14e614fc3af408f811e231459c813d011e234c6eb830311a9023e09e88d50a3608c411480cf03fe511404784ab096a36e42238d78811f023c46a851b046208a406781ff01721b3429f8bb117720e3c5b586a9034e057a047c51b046208a406781ff0d9a04f4241835f0d7e029c0478dd105322ce467f9343119504f646a851b046208a406781ff01720274366835f0a7e150c09e81610a3a2e945a089df018e04d450c83271702)))) (q (q (ReplayFast.packedGroup 6 0x37fe36c86af120a114a6c8c6db0cb133ce52d862919b3047c08d8cd905d5298e9e48cf31b2128365068b2d025e298a6fad4d10b753426684843c9be724146d885a29bdf04bc0c245c58b8217144a8491d8b7224726f1c6810aee50726eec6db1b71376636c8db89333171c2e189648c1f183c4cc4dbb808636ea679d3c919e612d48884dd78dfa4a0a6e8c22508d52a861d58aa09b8b3cb40e58faa9b7f14c41024dbb807600fc7654db98e261c2434d4db3894e43e26d0c5772879365e5c18a7b143a53345e54d91a19212dc8604d8d9b1a0bf41798f709b1b412c17b8f7e8217041c0854d87844607f26c2c035271d03c611f80f0911b0dec44644bb8a4612ea2b2c4af0ac935fe1238d6c85070a5c14145ed849617b26bcc2472b512fa62cd911e962b08d45f443998e5e0e62337c0170cdd02de31880b687b31cb458a430b80860f620b3c167061535d612091449ae70f2484e4d6f870a361216ac3a305a935b62f3922c97bb091c5ee41038746040a635c36b18d535a61bd90fa93cf279c70f4491853a1242411c2a3104533ae2988cea9abb092cac64d5185f23fe26a7d0b9217e12dc7c54d4d9e8a0bdc7e64a4985920334524437f9a9a353c1bc837f147929062558a41216d353e594838514b1353653f8b8706ee2d1a6a4c63328fe45ca6a2cb3524ca2bb269fc11f03451d1e5948b13168a1d1c51e4a439472290c534449985d212641754d379a6e3dec17b90469a7b2ee45b5836716f934ce39596089a5b34b47464bf9890e136a535d10321aa51f47574a498ada2fe2521ca4914d608445214a35a1fa28d485988c49a5b426c94b9084942f285c1144ab195624e7a1dac3790769349e39a86ec9a3725d417e8936816f0d1417540b3816602dc01648e38736238c1ca4d158e2a1bb2682caa503052b7625c84b120f12b5639783b295774cf42508be294572aec5158ad501962b72681c55b0ac619e419e4cff99ba3d2224fcaa715b2127c568491992320e523d5c2470f5533ee28e8ada922708bc4894a3786de28da519ca33038933e61d58171005a068c08f831893331c3c4cc84748ce719cc2ce449b89360542678c297203533661d481a299a3005c00c86e899970a8414c9010997f00d49a04cbb8b223a846bd4cb585320a847df4caf8aee2492648cc911cdd32a61518f2e994b010c2e44ca385320a8c77a4c9f85320a847324a8faa7a0a7c54741b38ebe02540d948f791ee3c2264cc551243d32562a983e499230a547484c8faa9a40d2644cfc7052a3f8208ec4c7023932162e3828c98fb01540298fd898f3171c11448f191e2425a62cc7390d361c7c62c4c7798520ea4267835312a1133e00184cf0345316639c869b2bc63162638d0811d22105c8504c5f94be115c14e894498b31c4c2d34c49880a37e499b4c43854638f261cceb32212558c86c434797a230a41d486d318520d1c0414b65928a0a8c52f42d785ae0dec1c3836f16c930a6146828b0ab6539a60ec7350dd1304627888ec867709e419d4c0b848a26aa603c09527412ffe1a082eb0ac62f4a5fdc4d104512fe62e58474967f02541484b37a7c2068a58ac72717952bbe5778b15166e127c59f4bf58b76195a5f5cb3307e5289e1d48229067a289a338c7130ce125564aa875e97a3171c5e846718b9619c25f4c11b12112f8e35d91b282ef006c0bb4bd7899a13c25e8c34905192ece33691f6971b000c2054b1d8b76195c2a88678961b09340ff4af18e260d1418c49838dba260a575d48f09392a863388228951b138cb064a5f94be549420b8f1e94e33acc85e84172211297e7888f17082a38da26bd19909ad290625a88c4946b231425c90fc944f1ad423a4a1799f219cc23a4a15a0ae0bdc7c849f789723cca4d4c51d170126866d08070933f544c71e4997882a3c724cacb7700d62822173c2e706ba1aec24e4993875a1b4c8d7498fa92e3e624c5cfb91f22105c72c4987895e12e4795411d823a47da4c2cecb1dae12b476649838dc608a24bfc1f304a925f612581fe92f712e425b90b892f31b4c204497592ea3e3c72b84131f2d25d64ba8417082239324bace4b082a3e12338c6750ce211d24b9c2a911f20eb4143834709ea068a178c56305e11ede3db90bc92cb1a3c34a822892bf2a148b3841719c505de0118176927b15040f581df127925762a1865a92af0d1c1c94955868e068a4a9c771065e25463488699045124be785892f1e0d239e03088e6929f092c0fe494d91e62fdc20b8d5a9297424c25a8f7a928f105c7354945a8ea250e8558e9d08223a8a22bcb8d1286115c73449438822104c7364937865624dc83a49419e5e53ac78a485f90be16b2468c59d0a9d02f604688d10515022e04580bc927f12cc85147558e661ba20f8c22d044a08020f2c1f103ca068a2a2c03700a601bc98a87550a8a4eaa49ec177034524ee2c88fd8926f421c20b8e848b2b12e41818594926b092c416492f882e38d2494c58f125124b627a8880899f133c20349298aea4a1a493c3031e1d2496029859127a9248e2fb81a281f3045c01640f381f203cc0d1426b8b0a09aa490c9211246267c09c899a924704c409a89a4924326844e2812f1351247e2bb857d1e7524768eb93a6923309340d781fe922f153c3734515890e137a0dcc1b90a2914463298510922b4dfc12e49138e32) (ReplayFast.packedGroup 6 0x42b685688c4a2d72c4c92d8b3c921345ac48449b5818a03444da471d8112038a33ac6750e3940360258dcb03fe403441951cd862a466a8e3ceb505f239ea8e1cf3305f23c028ddc53b0a7a2e8a8dcc4e70ca92db63508b6c8ca708a42ce8652a1fb42542c88fda9b0b36140e682f71df5361617b9048907f15dc41f451d96722d1c28e8b4091af1ca446b415f852a057a173c4a105cd126e2c08d84801b0a8c00641b5836a126a3e4c5f921f9143e1c687c88577170c15d4097812e143a07cc25901f146de120924c8f7f15f43df48cb808a232a0afc2f302bd33463998cd085cf048417350b3a16629ca8a0cf2d04613ce68a0855523f53c9e2f28afe813708ac119809a9da33b4479c84b11e4d245601d8914a367029451e4a478702549c1b48a46a35f3e5c16551ad9e5a08a278ec2ed1e3a0baa8d4d1a907020ddc55b51a994520dd452c51a7a9122ae28cfc1170cb6431417444d589aa068a118c2310451461e8c382caa1a7434c687519785da0bac08f91ec946f549c58c8a3715210aee15d8b9ca3130ae416546b396722c7c5a08b3d0d662c4a75dc83d0cb605a44404d6d9ada2ca274ace951d753ec608d82e892173ec44855187a35e0af284fcf7d0606427a485c90b1ef538ae7158b7c9eeb3dd48b951839c5a0c0c7215141a88606c48a050dba1b63ad24a4c949065d460618a8345045145be7bb8303210545ae1d482e8a2d33e3c17b9054877b0ef439e5163860625d2588c663162139de2088e76a293452410251618122455e02f80e280eb01d405751519d6a12b4754406380c600b25fdc66d17f5452e183832ea293053408a8202a28b37d432b4b5b8cae231252bcb2716b60dac52b5141a3f6510c2ae88faa25b131c250512b832a5162892c3e909d9447e9fa8d7aa22308b411281fca2031194210434384560d0c18c435186260c541a8833f03450c361d383a92a15037e186908e81b7036c06f4d6d968635b457650fd87fe19ca87dc5e724a543e60c581a283db07b40f081a2a1cb339c835915ea1c70bf417f8f92919b004c46650d599ce41ac6744bfba40614145fd8eac8137026c24350d398a63d22868c59128f1432e82082f92105431631893189aff2ca45768a051afe2d0a1a8c1a306a23c4283ec4c7201130363578c0ca0971a24aa04a839506432a789c2e9117e0bac08d846729a13ab633691fa861b4224825830d20fd25b6746907d082e426a317c62f12d924fe49f907e9d2b3ab474a84a91d3d36ce8b18dfc8c5f18bc2598f128c5f36cc85f436786ce0db61b6837906c22dca1b3c36716510d5ea1c951506ae0d54317947ea17306c428949a993522e1a859ca7f0a3a29e20b2c65b05da05940cc506ba0d65452858c4172a5941aea1c917291ff41ac47f483b874a20ea856d1991c3141ae17f82f320d9411e82382ff05e641aa823d09905f2411a66cccd905d93c4e25490b0920355f490b8fa5095a3e3a0d4c1a921c642b420a90c88e4b29cc05289da869f025448042318b8e0d3c1188724930f14cc0ff4985930a261c7898f1aa017014c2c8900aa1570a8c4a2509d88ca020a843c0030346020c06d802c80c713d403148c18122230212fc5dd2302097a6f6cded0f41421600a9326a0f302ec05a84f4831b063483ac67d25a5417e08b86cc805312cc3638028a0af13244494c9f803a038c08d4a89928a0a6422b493b8402113c0fe43f987f20ffc27546bd8b1e24ea334c34f0d7903be8be8a8901dd199e33486669923327c648503f8132114a813cbf7184a1b2460f49f79ca612e475a46cf93ee3b3a014c029110d1916367864498f34d5463c8bd2a0370cd491a91d2a02f1ac41c9501585860262809c59d144d403e12089a2805345bc014500d845a018a805d1f30b59251e819894720354026336849ca00f426483d84ad2119400e2be91829fff4d5c13046bd8b8e1af250bc11b05d9183e0b58a170c1e1c6cb07951e8b1b01242c64b1d8db62c741144fe5882e1292333c7130cce29227ecc5b91045120e12b8045011a4d5427a84829f9b0ff40314fc78bfa1bc407095949f7f4dac55ecabd0f593ea61518f149f2f17f47cb4fa7882e42f27d0c2c9091211bc2044c8f991e0a8414c900c9b2744246c98eb2932f265c71e4f9781c20af27c6c46f08093e2611486d30cf13e1623880ff01053dd691d95148f6352fc3d88115022603cc9694f638ba62e6a44ec5d30e522272475c7f710e223aa7abcbed018e48527aac08d1e5b0adca794f1f8ba62d1a37ec3830dfa30d2475c5d30c111bf637e88ea9e3b047c1ad4f1182360bba77bc2ed233227fa1b2ca7316fa0d945b54eefaa5e0ee4776d50917910d9e58f8367168d3a6674c8f8a9dd70bdc8204ea19eaa0bdc18190029d330bdc8294e6f9f163e842538faa9297252c83d4e6b853e3cea734cf2f05464422732d53f214123de78b82a3218d0db65af836d170d23c647882a311ed393617b8fd29c633ebc17b906891a32ccc4684e2b96962e045bf86b316bd2a3eab68a8e86930d241ca4e25a60e493a709c3130686068a703d11305463cf26ddc2ff05e64162132cdbb04c938161199337235d361e1158d869c0707cc0f381a28293005c0fa81489a7f07bc0f181a28ce31c6c3384b8f971e13b2520c2ef29a21b3208dc11b1a7d28d611d814c918b28d446284b71481)) (q (ReplayFast.packedGroup 6 0x2b1a2b5c59104e9156645689050dcd1476268859b0c5619e2128cb330ad22faa11cc2c915bd08d69b485ae803f3394005400d803e002c0ca800d003e08bc11a894f013a11340e24235801a02e400f8235001a08bc5868239074e14cc471416983be43e20afd03f1de1007e07e8479001a094400f8145028615acaf88b2b089615bc2a985550ab2034c75d8169031622040d181df035a06c437792030522057c823851c8ad7007c07b8169001a09440c588810346077c23c825105820c9c3af8a8f15362b1c891950282d3065400fc32d001a094400f934724963574238881108961c5c0068251033205a433782c91aba0cfc925817901ca47241608f65142e15aa353cae319f62b4a06ac70d0e2a1ba200fc18f001a09441608321003e253c99081af05d21d7c10285330caa2a3c70c8a9a803f0c9c12883210582063c23c800d059203dc44088e312aa3ec400f8471248203545a28b2f20b62a6a06acce31d4222e45158ac6803f094423c80f7064200340c788811f620c9c4718e0303460b040bc82c901ca012c23884e901aa007c26384cd1066100c35386e10db6114caa882288d4f23142b5d24316710356025800d04a2403406a86a70ab215ac5ad896e94470d047d846e3967e0af204ac57d2a9247c2006c095001a002a105cfb10cb618c42b1820a8d771b4c205449f99ce4cdc2064115880a53f42cd8292812b03f4006832104a211e423882c1012a045407b858d268e1b8a08ac479012a09441608471065a0c9c006832105920d7c07b839b0b1a49049a3849f1de2516c5774095858211c423c811501ee003407286bb04a20b04196800d0642288c8e8809522e20a3c2ad85530ac6102432b90ca944720b4371c8f1093d1aeeaac8a8f158e48744a043098c5e2e2a08ac47908e203dc193839b065a0c84128817901ca556408a89550132255ca2d816b0316114c1848df9093e1c5c8e48b6519fd045623c847101ee0c9c1c98331001a0c84128817901ca04540b2919929ea157431691d503463e1424f818b18be294208ac00d131a47448b88393036e04545f1839b0d6205e407286bb0e161b8c2298a231a12475235dc6bf12f21aec5288ac6867f1b8c1de4293812a0cfc2e3829295cb01f43c246878b521a1a54fd4af15ca2a7a006c0fd0019407665e80bd0ac6336245dc8bb20e60bdc7de5017853240726fac2791d4133e606a8cf89a3b0a6481b4cffa43e434c59c4b2b8b0a57c2186c30d1c3214746a94a5189860b7c2c18072948f26341aa4a3f8dce405c37746bbaab21aea51bc4c305be105c65140cf8aa2033a35dcbd52421146635d851894572b7c4b6c5a915c1146699e84410a311d1e1cd839306961b9a24cc095069a50a478843cd8b0a4c0a0d9d4ff14b10036160832d064e0c8407b8747243225b40ca825102f203942388479088213a4aac800d2332126467983a90ee248ac5478ad319fe343a006c471031e0654164800d0caa14b436f83cd036654845238a3f14a228dc5958a8a836755641288179059203940d9875f11e6253490b43cd875250cc6fa940c83672a3c54d8ac7145648d46c6400d89d2005c0ca804b031e094416480e51c320f345a28b2f16722d0c54785a9120200342638a4701aa0ea40d9496da4320b0407b8747065a0c9c190896c8367063c0d9877092db11e485686550d7e13a40ca911501ca55642298099151e2b1c5459211098e25b466ec629232d25b654d817905920394909896d147e2944595c5e7165525b6569896d2b02129c68e8cdd1a9942b60ca845301322a3c54d90ad15a548660ca818f04a20b0407b8747065a0c9c1908179059203941c9921907521dc4a7a9239239211e492183cd168a416c59752439506257c90f5239864e0e4c07b83a90ee206ec19094f5036e09440c782c124321d1c196835f032a11c423c845324724b1421e4747865a0c9c19092430896107c274818f032a09441648471249a1bbc3a3873d09320ea450bc11b142d49362c2865507ca195c95780110aba189ca8b474785921bbc70c837f0e8d490e0c78251072648641d4877129ea06ec1c983a907360d7c20f8195059211c491c92418dc237d494d523985921d1c6718ea111722b1c51592358b522b7a3a3c747165d48c645c8ea099f3536c67c522b869a3ec2512ca55144a0ddc5594a5586ea0e0452a521f950a01cc8b34a17942e5344484521da882251a90cc39307522552865c45921962cba90bc07317ed485615e8f9729f9317e52f89750072247662f845714be24744a25211928a297c9558456a1e708bc116811b14b5291e5238a36a1b7297c14f8936a0cb328c2618415120d0bc61a082f12949416e65185a9168522e614b8299117139fe73f82f91d8140c686d920f05f239ec20a905a82bf40c48499065220a43cc2dc815ea41f0be48335207a0ca0be48834a239de2127e24f8ac68d1316a4344449f893e2a2a3a3cb450e8e2d0a1e6ca9d14462a4c5488a81168a179c2d482430799328e6519554a4033afc1818e5695df23b45a28b2f15de1d1e2d487469e3b285c5ce8f1c801b4224850800d1e1547b63d991ed048a273a4e4c6631391403e11f900ea3e7289c82f4ef985323be24b9c2b512e547b63d98a08a3af0a648024aad848a20ea1b9ca2915c60dcc55644d79c3e135a865d0470cb6242a6ddcdbb2195) (q (ReplayFast.packedGroup 6 0x75c827503f854241ca7eac4171d01075e021857707b620043a288090eb61ffc3e58fd50b22014c6bd83070776075a782c44d1e0a0a8c839502b8aee504c4269059203b1134782418d8326063280bc7b11c310636006818ca01b07bc84e8d3e9fff464c0fa8191031641d27faceb51fdb42fc20b910a9f8345cc6734f8584521a34962820685bb0b744ad4f7b883a13ca792c5bf2a013aee3148ebb28b13b168f680ec8f671ecc1dc4df58e163c926e2c72f0d05365e871916e9aff014c4474d6d8afa3ffa3a1cac1158626cc55987431595351635894709a3b156c2a992c5122d33fe5e98cfe9a2b405c8614d099f820a647f44cff980e07fa677c5bf05952c6eab083de8b870d8c58d43f385220a2c2ad85c3075a0fca672c03b27022132668c6972605137626e84d90e161c4c28b83369953090405291f48dd71c4438c86ea8dc708b40d786e286a30d4466c4a2b840a28ac5144c77a3324cf497749778dde25dcad34c5f8d12256a61cc641280130461239322963b2c7432a4beb848a01ac39795ad26752f5e83382f321290d4e3af83530526170c9394b65950208a25adc2e905d6008ca144b3792ee46b2142c5b905092c3676282991da92b2625c94168a2b19ac28a41478e1a345205cc045001a02e40a34a23a1be45124f8c4a711b925be25a9416927b08a418a88be911f00d444744f584ae13d4148828f055a220248ec533040919ce26386728e2f1c5c7f690d68d8701ac4fd4559a6d63a5a128d1e908a508e627994c909d9009e7f08fbf210100960128b0d02be009a105ce932106105c851415f8a661bba013c025166e2c3412682c1004e0c8c1628239001a03dc0af81e103da23340a9820b0d862a3c1aa8a9b156225ba0afc025166e2c3412682c1004e0c8c11c934523d629440d892eb151e2a6c35388fe804b08e458681f902be482c01387330d36077c238824d166e003423c80f70a82133c986858708a609440128558871357c4229415f804e0b141ca833104722c340fc8b37049a0b04238835f064619ec093800d08f203dc2a0853f02a623349d6814d127a00bc02484530132057c20484d30ab64cf4913415f801a0b24072891d071227d45118ac8804f0b1459b823905820034164847901ee13cc0af88f1004e27c456f415f801a052c126823b029a01242798471065e48940ef815f0346009c5638175062637e48184b37817208e400687b0961b08e4006814a95530a3c14585c725cd2a062e3828e94a344748f5875e924f249c7644a2b94564ca46e24a2b9ef63c240e69092942f28640658a1292df00341648aa913f520ce56f813514451ad67d88cd9035e1ad480e835a8e8f02f40d78cda8b332ddc1bd8a6686871664aa842f19a3a443a172c2c5058225ba11cc2c501ee0b0407e80ff05ca08e4178834308f22a3c47882c908e231dc2e1951a86870d0c20e88f086872a3c006832f14562a02178c23905ca03fc16080f7058a0bc4191801705922a6c70c8fb119b215742b185550d6a557c668883312150bc6178841d12162a6a178c00d06862a6a11cc47905ca03fc07e82c101ee0b1411c8a5106460bc42388733059203941a38a171de2133c3a38b0d16862c0c6fa8b6e8e8f08ac6518577098614fc358874712f2112c0268a37262a0b7a586c733068e0d7c5868b2916be37d457b4b0d87ce512c3fc882524623512178c8e308e20e6c1ca81af1b9637e4267844b02de134c7788f6505e223b459c4a5184720b9407f80fd058203dc1628aef08e229444aa8a2b1bf12bbe006832e94a32944778423986be0b04162800d059208e41918a9b154e27ec0ac8aa995be288c09a8ad294472adc316c73117b908e6511823885cb03fc07e82c101ee0b14172862d064611e45548aef11e12a466c38a910ebd2bbe554800d05921a642388a171c322cbc5b2844b040a1bbc9608d6d16723c7c6cb4aa99536242c70c82c90d3211c450b4a919b0e14fa316c2e501fe03f407b82c5001a0cbc3168a8f145611e454049078626241a540c4f111e128ae6738175120f12640d1462d953611e4006834389e6242a172c0fd01fe0b0407b82c5001a0b24316832315220d0c483847305ca2a02483c9070626068c4aa93e11de25304278434385922aa42398a2b05cb0964189831505ca068c4aa833f06863bc41c9841f201928ae00680e5224a28aa554c00d01ca2cbc832895502ea13c45154a91847211e45114a81801a44944764a23953627c654585e715c22b1c569864129c9241e6738c1085cb0c4c08d8a4105ca2cda013c00d05922d145408a9115262a744f885a90bce009a316c0fd222a03fc16080f7058a0034072832f0cf618b41c48a2317a22554554822b120e11e42258b65165d25be00682c91afd241e0ff95a707350e26832890719460e24261462d88f20034197867b222a039454d8aa904b253d466c855d0aaa18b44b78ac7089606a68b181a892df2fac4b74aa999de459c671949f0713163c02a806f0aee0e22528c00d09e528ae61c8a2b132f32a41518996810302045f14a2b987215f41518ee52aa638f2104c90719460824261496f961a0e6a482c66b155d23465d4929d16090dae1b58377155122e64a88bd68cd3150c3348228906700341648951065e1cf4550407b80fa01ec81547178b1e165c7fa466f8dce482c468462b88b2) (ReplayFast.packedGroup 6 0x7c245843f26de313c31b8d0081cf00d4093871f060628ec029872301ce1de4151853d020635cc2284779824e1c7c15191e308a3007c22588f308a2370239fc8ef0cf6002c01a81c5227a007c615871f087e112c61143ab8cf60eac1d38179065d1bee5908cd4867700d451d80530e460cec131918f0f3e03943a28a330981027e04f873e867700d451d80530b220eac1d3830305f20bfc19d867b065e05e4006807126ce1d6c300885e86770e9c51d80530b2220fc01a81c507520eb442c85af1e0a21743008759124a3a94038824502b2060c3bc877d0faa1f843fa830f07621bec19d8b5891df113400f47238aee4e2a38fc01f147631b460f8cb71c4e014c2a6879d087e37341e4807d0e7e041c0848d3926ba37a2388c01f008e004c1d483ad05460a641458c368dd71b0c563430d87561c8c388801512121bac0df801f0092007c38c87230e221c7c1d3844b087e23bc373891306191bae00f8049008e089c117844b03fe007c38c87230e221c7c1d3844b087e1b9c477891321661baa611ccab03b6326a479c43f003d122e083810918764d7462a42358896007a0e2c01f083e002a00fc1c5003e08d424588f317ca307c15194092836002c25a8c251152304a0e2c235183e08d400f848b11e612948f8840f00161e9409e88fd100e304c09f8c24803f08d40e2801f17bd2ac626384e8946718049b3494d8aea4b3a11ac8f3006e28ec1d583a7277608d46508a33038a007c6338c731876105c17c8c5326c254a211ad3bb147623cc24583ab074e253455880e5001a4d7c11a4ab191e64eec245894d15620eb40994ab1947600dc3008adc929b25340728ab0929b2534558d3670c02386c67d8822929b28ec3888227075a54cca20840f0826342c6d38471068d08d602980370aea164420b82348917122c4a682a31aa525360e2801f280a30fa245ca3b1562164447983c50916328451981c50086507c00f879d0f4231cc61f8c3b18da218c36486191986308c9e5448b91e6122c6af894d0949122e4798ab10916356c20b8c1e9ab754b4479448b956223cc1d483ad091616cc2dc828d094a105c5f7448b91e600f45588d5b0916219a6adc8f3156215d41d483a70bbe1afc1b34ab191e6356c70d8cfb0af6010c15082610f42218c8de8e211ab60ea41d38a3327da34d404a82f3156128ce519801f0389354e14f8d5e8dd70ea41d386eb2a16354a831c62726c9415e26393c080ef4e9c0558077056140ae15082951ec13ae6815954e8747073475c407f8746198c03f4d018792340256ec4170b911e4656e9090815b1e4444580ac92f7353c4bd84b5220d00161e3800495234444548502b8542475a813cc350ba61ca48ec4f639ec62e5a80ec5d316e53ffe19180b712a13f962a786ec9f7b14c4a8a4fbb93fe457c17648cb803e232a4aed3e712b9023e25a808e9f6f0f2c9da41db8afa076a2a1c22d0a853e7e00f8ffe9e4b007c80e425784ae3c92241c00d09053e4e54092509f0b1c6c8154c45871a31127c1c22121e53d4e82b8bb297eb16145fa47bf85321efa795c01f20e91ec600f87b09daf0da49274ed18032569a766c8c1051d396e024912e9ca33b4472881cf09563caa728c4a9096e3b326fec4a91ca1086e394821a8b37136c26c859b0811362e170824b02d1233e2ae88ce8d871b0c4dc4d6d97321cbc5bb4d65860643223f1c053006e15ec35184170b221ffc2e493150ca213f43e58605048a532c6bd4521a7ea21fa218c2a32811073e72d81cf1f75076e03e91f103b616dc1518ce50a42025213ac48b103d073e7a987e3039e3b5c037844d1f25073e3f18035283e1e7440585771f7a073c7f28f92839f10fc7cf85b700fa339404a8431089614847db406f8b22014c01a941f0f3a1f2c13a879f0e8a1e943ac8577082e4edc03784c11afe1cb40e747e38fc63b5c1518fbc8fc73d4c7de8577006a014c2c882a1089a3e4c20b86a30ffe20244008f830fc5346602a938d26e533de8678ea9082a43d25fbd03d052e3cf2481c22d044a07fa47ec195016123667cb95912429231e38a8dfd1b610bd61b482f4890f00b400184871b16137245ac7ff101220043f1c7cb0eb61f8a385c1f70ddd0aae38587130e363e1200fd3e326aa0b24300801f0e321c4404e93e7001606548c986e9118e0aac22688f30086236445a8d0b19f6386c8369062916b15dc51d85910f421e7c43187450b5a105c60f8bef204e32449c342ab94760ea41d38d651ab634646af8cf717ee4e6401a85770b2218642dc829900a61e74a3c8d6d0f360aac48188fd254e22d2836ce210d92386a831c2951ad9416e2dc8d6c918f0ea41d3836d118d33ee9e68e1a96db33ec571485990b235ea3b9c0410ee52c665e98b3f03f92ac635f8ab106e20df458c455f96da157a82cc00d019a41e2827c1af233e0d522a1c22b045e255226ac4d504510d462a183509dcf3b9c15182a11db93b9e7f0829f1dcd40fe01d8de28437179c2e9821a82ef05dc460502b8e160c5448444ff8c2e13fa80ec1f7031b06343d84fd580925162782c5910aee00d402985af10ba0b2c3ac917e9d03160c3288135185d075e740901d20e63c142be81d70f42218c3ce880b087e112c831906d00fa453c67285210f093a0682c907103ae1e9440386a31d01075e838902b1e0a41647ea8e81207e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fb2587c2492b052b1619686549587000c20348eb91d62622560c44d08412a760d091b69533284cb008a72837300b424b81b8952b35240d14a9185822c02346c5c70d1929461a08934839315f40e4459da55e16747f24a41819a0b2c2df815c947701547a34a3585462c32501cfaf05463b3a4e2c2f703ad0e8e72c83a31c811e4e59389c51676280c3c98b0e946747140e78dfd1ca928be7288297054628ba121ca29048609044d84a2f9ec240e4255902e944b0e04511c12f044d002e0058ffe8557002c15544878016121a26ac00b09a926660058a3482ef002c0bb49838016362a0c6c00b031925e6005900c86a7002c1a948c1801623024b2c00b1639137600584dc92ab002c80b495380162cda4a8c00b14a124f60058a90926b002c49e46bb80161aea483c00b120d0d4600583509247002c70949138016288a35ac00b0d6923ce005914482d3002c0b448ef801648aa24cc00b09311636005858c9173002c45c4669801619a246fc00b1f6122fe00591809157002c78e48a7801647ca329c00b0ca5228e00591408463002c118489380163ab2434c00b20f9217e0058bfa83db002c0f6485d80163c4a42dc00b1ea52166005905e9083002c80441e580160792416c00b210d1f6e0058bf48c1f002c30747d580163e223e2c00b17651efe0058f108237002c08d47b58016380a2e2c00b0b891e6e00589988ef3002c69f477580162552267c00b099d1dc600589828ebf002c5c6473f8016254a391c00b12f11c7e00589648e33002c4a84711801624d2387c00b11bd03ce00580f28da7002c45540838016020a001c00b00051b3600586d28d1b002c346467d801622fa336c00b114d19260058892866f002c19b464780161ed231cc00b0ee118de005875e8c2f002c38745bb80161b322d5c00b0cf9169e005866c8b2f002c2dd45618016169a06bc00b01ad155e005882c8a83002c2ab451780161502223c00b088d13fe00585608477002c11d4229801608a20d1c00b0345131621a86f089174254745907b21fa13f2228ca5f08ae1efc4a2421f896a087a1facb4515262a7454a84c5153106d601192c50cae06d421e43cb801629040118c9e853715f414d425197a609421d6c9bf014a28ba1d5cac11586330456243a9889a41921d3c24524ed0e768cb92128677002c9d680e314690b866218eb281b3002c148828d167e004c01180d905c10c361668ce6857715dc868425d8016092c491411d801643045318d410c4e047488142358dca0e6a117c19526c5089e1138f771f02113421f844b1d923de40ed8f7c844f089c72441638b2e0174021857b078a320c652894d2a5a30bc3ff85cf05321d043e5879b10b60fd4a188f6d253a0b4c0b187db1c19089e7bf8417185e3e041138f430d4620043a287ff082e15ec1e28ca50b221f8c34085cf0c71089e8588f7e843f12cc0e741c5814a2982012c00b004906765128a93164a0dec51c417d88e24f920a0c141053e0a8c85241419e7e0a84787413b80163b32081c245292a4be2073d07b094a425a064c6112abd01de00582bb16c901b61769199003a3eec8ef401f80fa16dc96a400b80da002c9f6801f038a2cac2c283e51a2630649e18be517e6004c5ef857705ee098c3d2876100ee2f7c00f81c516562f941d483ad051608d40648bee80ef004c1d483ad0e220a2c03b406d803e002c2c281c507520eb41f28d13002601b4388828b18da01de14b8d1080db071400f800b0b0a344c9f68b2b0752089c11783a7046a07fc0368a29185632ac0e88393191501b600f8585038a344c03691b50f4a1d842bb803507520eb403b8d2f1876073466f8ce519ea4e746914077a36a1e74414801f00ee10fc00f8585038a344c63083e5002a1c641178c4f0a2e24c462a84ab108101de08382f7236a1e943ba8577003e07142c283e5002a00d451d80530e3208bc6b988f31b82145c0e68931028212ac6da406d806a007c0e28b2b07520eb46588d3518ce0bdc083825d0f3a1e943ba8761046a38240e68cdf02763da4685939d1b8d002e0058e2711de31cc036801f03b6112c70a406d803e10fc6e9400b8e46002c60c80351c3633ec03b806d04c101de1d483ad05460a646338cdb1a1501b639187a110c6007c2ef86c708963822005c01f07520eb4477800b17be01dc5f2854d0f42218c03640c999be0734609407780764f9c5f993910f42218c00f83a9075a01b62258c1f1826076c4518c03273a2fba005c8ef0e460c3400f803500160cec20a80e700da01dc17c80c9196e10fc22581028193007c9f3844b087e34e461d8d2f03b6348a03bca3b0b22098c3ce87a30f3e21a43a285ab019201dc0e2801f0e3208bc1f28555089610fc28b8103032a480c1d58db503b6377a081cc231855032600f83cb0c2e191c324879b095217342258e0e80ef071400f8cb71b5a37a4af8855526c901b620a800b006a28ec02985910e46071418195d70f3a1e943d1879f0f961d643b088690e8a35ec9b584ff0b56040c036817902f605f41d580771b5a4de46f440778bce0c0c1ce82a30156368403b819d019204c43e087c5043e4d6ca5443ab838a312c9bc8c5480ef0a8c03b410381ca28ca073c8ef067600d451d80530e4616a41d5873f024e0c0caeb8cbf0f3a1e843e5880b10c635ec9b580c50e3e039c1818a3b0b22) (ReplayFast.packedGroup 6 0xdc1fb85790d93459440487a70a9915e61fb8cad05f632e22aac3f71b1e06046c188431ae200842218c4689732ff40c083f7097212cc60a44b9897206042bc8e110086064e0c985548af3010c1fb82fb1841119e23380fd097300845f0446783020084233802107ee12e42bc84b301fa318a2bcc03707ee10b40c982fb0aab110c6e142fb8afe0bea25cc02101fa31ba233c0fd188d10b61fb857f004231bc63182fb9636573a0c9cdab0855060601083f7089e11046378c4718a216dc215880b0ffe21848b28c2d004231740108c6f07ee46f409e8c4080bb57a440b402187ee064c2bc802100ba00f4ae683df171a201442395cf030236dc2208de08303008402e803d07ee064c2bc83df0ffe1d045c6853b030211046de8baf098e2fba0c0c03d0af20f7c40288472b9e20243d387ff227e45e417d82f91aaa34c48b988e1066244e4683405d8042064c1fb8181085a10fc225805d024e12e202ec181085a112c21f8dc308ce01746de44b99b863274ae7884b109d119e21681810042064c1fb84671b6e574c41588452b9e112c6e14467887e10b60c08d710042454c21a95ee830300841fb81930a7a478c40d88472b9e06046c1853d0a722e845d8846f0a5a2ed45dc85d315a50606225853d23c6206c42395cf0e96574c6f0853d23c6207c3d3876300760a8c427937b195a06fc72d402183260fdc29e842d00420604af68d83087e12e46e141818042064c0c084668973478c40f87a70af20a8caed4467889635f20c0c53d054611046de91e3103e1e9ca09402187ee064c2bc853d17be0604364802108822d746b840218042060436483f7032615e401e95cd09721dfc2aa877b0882119c64e8c972bce104c5f3477b8ef6367442b85330a7a14e422084710a5a36dc4ef8a79014a31fa42bcb9b082630222aac53d0882131c2aa477f8a7214ec5e0852d1775119e1fb84b90042060436481950ef613ac23384cb03da052a3bdc53d0a722eac2968ba488cf13cc1078219043a03dc23385050e662e6c5108b2713c91b265ef842d07ee064c2bc8d83007a57346f08c150ef600f4af383db1b861ffc5fd874107e2368a0c0cbdf085a0fdc0c98579013a06046c1803d2b9a1b246f0477b882e382a364cd8308a62fec6d18c150826215c1f8418187ee064c364842d004214f429c8215041e086437c8be50ef62e245088ba50a5e29bc09881d50f121e1c3be87f3030201ac4ec82c5076e2dea3bdc02107ee064c2168be50d921c1437f853908e211bc3bd852f1786409c56d477b8d92300c3bf81310ef6304c563806b1371304e2e980a513c11dfe51485d314f51dee10a820f043208740c0877b0efe1e1c3b581d514ce0e9c4d54c038e0a1bfc50e902713f52f965f2863d0a7200342728bc50a5e47745704be58a7214ec2758bbb001a14bc4ee8a77014a2b625efc42d03260fdc5ef8643089614f48bc879d1016478c21f8dc297bf064c1fb8579085a14f4225843f16ba370a216c3f7032615e429e86c7096612a425b842d00ba35dc21f855596ba36da216c4b30d8e15e429e8d7d087e2d746de405d83260fdc363851b0af2008404e853d00ba10b42aa843f17bd155629e843f2be215549b28b5d1b3110b66b58bfb08a501763638579085a3624151803b0af20174667442d887e10b25efcc9d16bb0a8c63f442d8a7a00ec1518c7f1b92017466b419380420fdc29e85390a76064c6c78e0117be112c70884a9096e37ac65c95f1087e15546e78e1d26ca01f42168b5d1b5d2f7e70081931b1e00845ef8daf087e373c5f2844b1c212f9603e83f70a7a14e4281842d1972206c024874b07ca574c2aa95e097bf38740c98d8f17be10fc6e74bdf8a7a14e429d807d085a2d7640b880d26e63082281c07d0a7a14e4ae08be4832738041fb857f0042140c6d78b5d1bd6131c5fd8dcf171a2f7c2598cb923f63844a21855d09d6141c0c9875e97f7131c22e91ba96bb0fdc2bf84ad171a574c6e7874b0882201409f8e108a07387401e83f70afe008429c841116ba579c8ed84b31b9e37ac70885031729008620780211806107c20e8d8f1ad636245fd8bfc980738046fd8021081e35f420c8d9f181e2fee1f788130f4e2fd615191b4804300845fa45b1967e16c2010c021081e0fdc2bf95e7007a2fec6e78daf16ba12cc2208e1097f715fcaf3803d0b621ffc4028741108e0fbc6cc84412baa368a5fac021007a103c6d48e1d183616c48bd83f08b4f11b45d04021881e0fdc2bf95e7083a00841fb95ed088236f2010c3f70afe579c01e8021100a38046de88472b9e11046fb45058b4e224c90184c90a0a08a25f9cbfd082a36225f7cd9907e230125f2c5392b892f7e25c8b8c976714e460295eb18292e36ae5881523c92d96ae58dbc96bb10440108b3fa2f60fba425c7a710952cde25984b919590fde1fb8e28907300f42d8c57b07b50fde2d88c7507ee36542528c2707ee365420b8e228b6316c43ce880b08562cda1f8c53d0a76015420983f08b63388c1fb8d95184e105cab991b505320a8468b8d6701fa02342d881cf05ee57240eb88e11be10fde1fb844d18e90fde225843f1c2e076c6ea405d8b1e14f429d805d04c220e41fb4b3b8a7a478caef881e966f110c6ea4b2780d60e9c93781808d431a845ae4b258a7e1efa590c1af0716080258ec95b29ae)) (q (ReplayFast.packedGroup 6 0x83c10c821d172a11c459389de87f714e429e8ba50a762eec01093530c6a1c1438186f90b262f141fd84e3172a11bc9668bc287f714e429d8bbb00424d4c00c805d22be1ebc6de8ddb1a56572c89d81108033110409380210a7a14e42248491174a10ec5a784ad00320fec50884b30cd64eb40a584091b3606c460b81510e66046432443fb80321244006847f095a14e429e8ba51742110422480210dfe085410786f9166a0fec5d58655182e35bc272890f214e29bc285871087f71cd435786cd0dda1c8c8538011003a45c40d88982803312b4248853d0a722e9421c8967089201741fe847913b200642ea8a6f06f3029456840198a7a12442208477174e12b422483fb08762d3c29c8ba5086e259c0938021142212cc00c8b3502962eac1bc8b7b0776246a1bcc21906f218b2256c4910a7a10ec5a78449024e0bec1ea84b7095a108225bc02111fa38046cf83df1bf512ce29e8ba9004218d410786f9299512b601086350a7a083c37c84e309c22844a658ba88877112421d8ce689230084248843526a5124621a845d0882112409382fb0a72083c10c821d08da11c42378b9513be2f0c24884df02d62c9c50c44918a722e545d883d50cd62f142d496051d6d112629c853b237610d45dd443b888200843d79463089214e429d84ad09664cf4248843b172112ce010853d26a610d45c444ad80421ebca3184ad0c5247ec9a9846d096605d490482cd04b2049c31a853d0df22cd423c843713b212dc18f801916f62eac1bc958b0fea1f4418244b78a7a008431a8703041e19545d48c4528022dea259c7030a7a083c10c86f909c2138c5d48a112bde530c59a44ad8a7214ec256444988920bec70e841718411126010844128c61ebc29c853b089212b699e849108ba33a45dd44918a7a14e45d2444980420bec220805d28c60cc408b803d26a6142421a8439089212b40df911b0922016c5f884171a1912b601087af0642052a224c0210f5e18a48fd81751a92068c2248191029511260108449002235243d7862923f605d40d1840f04b214f42ea81eb268a284423f89d900d6349ca058c0e88933aec89a443b88ba33a21efc05d05f600f420885b085f7017417d83df087e10ec010840f1656112424acc9d167632e2224c44b08922ecc24a8e110a06373a24ac53916762fd46e187a5039a212429344498042161420783e5002a11246e18b3b1c21112601084ab092a189c8fb84ad098e112420a8c2116763012256cdbd1676380224acdb7167637aa224cdaf1676366221dcdc9167638721efcd891b1e01741ef8bfd0f462fd21efc74b087635c46be83df1b060bec5fe840f004210546b58bfb1aee0fdc47e8c928877017459d8d8e87ef12acae143df9b1e01742208b3b1ae10bee1ef846d00ba0bec1fb83df0876125401086350e0614f429c820f174a06c4297820503fe0d7c1278b7b1afa1124af94495992614f42368a6f0042072c0e6853d1b06350c3728bab08ee11e46c78c1315a110ee25983df87be0fdc17d8c9314ce2e2c09c8b2e87bf57741fb853d07be2e241ffc45d08a50f7e1fb8d6b07be01721fbc2fb004214f429c853b0b0a0fdc24a851b087e12b45ca8b8917262584aff81b10876175c0ff83ff1ba112b628d8dcb0042106420f84ad096711b48dd44ad8b0a1364ad0868a892b0bec22583f7037e01746568039087e38446e182a3085b572c8ac937a87ef017421f844b07ee10b423381cd1c22370cae5881f102e1e9c40681931b4610645c5813922f1119e29e8a6708da29ba216c3f7089610fc29e8cad19723274ae58817101a064c64b841914ce2e2c291857d16b90fde5f3844b182a0734533841f181d0bee1fb802100ba0bec1f78d8f05462b1a1fbc02100ba0bec1f7841d1af90fbe20c8b2a85f7008429e853905f635aca368b2b087e112c2368ba5237648ec70f946316d22d3c68f82cf16690bee17d83df9b120fbc40987a71b1e2fd45fe42fb804251b421f8181101e20645b2418187de064c60d405d8042060461682fb188e2cac637843f081e10646288c4d18d2017421541118c42044424a42fb97c200840c08c6918de18d43f18c328303060463442758a7212d4020857b2acd060617d8c6304ea31341ef8c47096a06021efc53d17c210fc9618c6f18a2203c40c842a84eb317417d8c630042107413a84ab096a315c6238627098e472c942427597c200cc62e841d05f6318c29c83df188e10fc6288c6f0856206c13a88470542149c2928c41037e1afca3243df882e2e2a17dc2fb0896311a17dcc69088231bc628842b10161ffc3518be08303104459f88a4804300840c082fb07be112c63143df80420bec1ef8c2d18de06041fb84b7108610fc62843df80420bec5f0802105f60604634804918de0fdc29c843f08963144631842b0d8e207c40d87a7108e4e642948c3d037e44d217dc44d0301064e29e853b25ed060601083f7030212e40c983df188e363c6c184b71afa324c216879d231a0bec6a1442d9016110c1f8c42b1ae10f7e0c984b9030200841fb84b3095a2cdcaf68e1118c637841ef879d0e82202c1f8842b1b462fec6e143dfa31a355417dc1950925064e25c84670302155401b842d0af20bec0c08555097200dc21681931c210bee1fb857f07be2014423853905f614943658f9f1ac115e60c085550972) (ReplayFast.packedGroup 6 0x31e438f86db0d2e0442090c59b080d04461919197020b34dc6478a9a81a7062c0c888ca81673a5c75784b51ca5017670c8b2e80430d4470c401983c625e2004c18100320174004844d1ad500260c0805d1b52367c0698019082e008464b80451e4a06546d1822f0012129c6ce4021830201746cf80210432368ca0586bf04ea36ba02ec02100ba086c34b80b3083a086447e8d83192604146bb83f704ca20aa082c219083a008431384c720ae2fec24e801d024248bc64c840a81670064010804708364a1202ec0d3003201746fd80b31bb6044425381048223376c0a48ca7082e00240bc933f19c102ce00c80210222329c02292b702324fe49b19117016605ac0c881dd019a16ac0c9c443090d044600c82fb112a234c3ff82f70f9634ac8cc83071af6338202ec0210a7a14ec34b841d043223f40888e0b196612d402e8de5098e415c5cf84ef0242119431c405d80ba1d2c40289f08223008420e88fd04321a5c06982150326052465684a70221064e06984170325085620e8ab081a70604010853901a6303c600841d043223f460a8be7096a237440288470a4a1afca0540d3830200640108c0101a62ff20a4c4af2b8e2252069c5850832344a059c119008a0034a74814903ba07a405980d302e6068a088c0210a7214ec44a87ff0f9620a424781110202321c52d83070429083e030801d008a07740f4882c801315d401b83dd10021d14402884710121e9c3ff8829003202743828539041e087437c853b236a0dc4247848d001204042a593bd0d8252fc66985ad037e464429382a11aa90dc600c84931a960a846f542fb896a041210dc21b1af906060c082fb0822104c60d42fb84362fca0c9c1931b6e37ac21588151905064e22180188303086c0c08bfd0326203c132c8190032110c1f88d8e830306043a087ff1905086e22680188433113c00c42159af631ea082c44f1bed017625795c2803314e400c810514f2017429e8ba508e2277c0528ada8033041402e853d00322e8423881cb8e4a2b4a00cc2190882006402e84950396085410c852d0882041402e82fb007a14f429d8a7714de119c5398a7f043611bc53d85d306e610b42578db6842b08642968441020a14f429d8481042a29dc537846714e629fc10d846f14f60f0c1b84215820a017417d82152bde11c43929408842b0864220801900ba12540e5c05d0a7a04c40e58a11001a0de20e5c2fb027201740e5821507ae086429684410a361c1437f847108de099405289e5204e2782132c01905f60f5402e82650f3a202cae58dc9082e301210ac215043214b4220851b00ba1c1437f853d17122e6c1e8846f03962e5c8138ac6842b0864296810505f6017437f853d042a083c37c840f08da11e42338ba1175627646b780a50e910f4600c82fb00ba327465c857b2bcd086610c82c9020a017429e846f14de0de61bc89d884330bec1ea83d107be041402e853d14de2e9c05289d9001a11e450883fd087208642e9829d175657bc1fd801905f60f540108c8d02621b846408ca726ee254a1fec2fb07aa114a1fdc01900ba072c0e88cac87bf0bec1ea853d15a20f4621a84528433006402e8cb9039a3842082c10508de11b40df82fb07aa14e429d8219088214bc29995dd17762f0c5e38bb106e612bc1b883c31c3a57e420884c71b5d0f0e02e82fb007a174c2168dc91b6e0f7caf2437180ba0bec01e8e0106e236f21b9c01900ba0bec01e8c9d19720dc62e9842c8433041423682fb07aa14e4229845d086a2e5422c8539020a10d42378bc308da2e54224845d08c2117c00c8dcb004218d438287030df208640d58371259a2f121b8c66b0d26192426f42198a72041423889df08da2e5400c820506be08640ff8711049e28645c0806b07a1086e00c82fb07aa008465c95f9092e380482b8daf08223872082c53d0a722e940d88019020a11040ff824f16f62f64508820506be086437c8bdd0a7a2e8429c8ba500322f6450881351669041629c853d174a0bec1ea849080330fec00c812705f60f5401086350dfe085410786f906e2189c8fd83fd087611c424884530a36086c1af922523920414231885f0e760dcc368889911361e343fd81d5076e29621b9c2150df229fc4f28d75170d086e00c82fb07aa114c28d802107f60dc431391fb0876124423783fd07861bc425695fd06e629fc5268a7b1462086c51444ad8f5e387c32a84e502950f0e1fd801905f60f54010849107fa0f0cafe87af1192052a1e1c3fb06e2006417d83d508a6141c21d84650042189c8fd84d30346118c42f851b092211bc1fe837314fe29ec25683c32a1512b602e82fb007a1c1437f8d47204e10b2248c52f08a510ee1fe801905f60f5429e8bab08a614f45d083fb0dfe085410786f90a5e29bc6b78b3487fb0fec00c82fb07aa14b4229437180320bec1ea845307f60064930805d05f600f438286ff0a7a146c296852f06e629cc2338a6f14fe29342378a7b07fa10b41b8902687fb0bec1eb802107f600649309463078a36dc6e78d25022218842e6882f0f2e16846e4437387f614b428d812700ba008431a86ff0a7a085410786f906e607543c688990da22eac23889e5014a2b8a1b9c3fb0a5e14b41fe8b73070e0dca1fec3fb0a5e14b41b7837287f70fec29c853d08da2e921fdc53907f6286429e8ba5024e))) (q (q (ReplayFast.packedGroup 6 0xf940a8828308163bc418f428385060c7e51486f51f2a0eaa141c0f31de1054606b864f0dca1b6c31482ed002a0f9463b800d0816008c1a8871e81af06d437286e10c52096406b8ced05da31dc1c680230cae34742c2832f001a102c22992272242135c4b240d781ae0c541b940d781ae0bac205824d050606d431493e10dca12840a8831f05de008c1a8d12108a50c7e1a0838d0c220b2c19085fd11b2052c77883f50dea3e543a140d78dc20b04164862927c2244c18980ff01ad0a0e0da86e50dc21b6c31482590cee457c70f8373024645cc3668d1d094648ec234828305920b042ff42838cee0dcc0da8e1f22be45cc37286290246128c91d84690db61b84391835122e2013412c8d1d11c2102c064832105523bc437a8ecf1eb60a0c7a541b5836a0c7c1e580ff01ee248ca2a41b5863e18a49f086e1036a0054a2a949908b61182231cf9702f911860da824d0296102c175804a88b722fc31c8611231110ee079840a863f18a4176831f079703fc07b811a863f18a41768015036906e626687d4836b0bac205862927c21b9436d845319a2154c0da8ced05da31dc1c68023224210f4230873e836b334432782eb08161b94229862927c206d48b6846d08ba545422d41b585d6102c37284530dc206d445f86e508160bac2298cd1036a0b8c1a0864f0c524f8436d8259063e11dc20e90df055a0f2c0a892e1157606e42658fcc87970c845c741b58dca1b8431482ef18b606d218fc61108fd0bae370862908760bac36d8585063e168c32b431f88c618a421d82eb0b0a1b8412682590b7e175c1e58657063e0c9412a44638c5210ec177801508cd10ee21d801508c6119e2c2847707c9118e1a085850db609642318373040e10fc2e544638c520e342c2825919dd10ee1c685850c52096421d8cef0c520bb41a0858504b20dcc21f8670887718a417685850dca1b8436d82590ada168c68e8aa08817102c1c6842d0c52093484282ed0dc222fc21ac32123120954491442d885a18441b9442d849a4214314831505d9106e09c8e6e881718a4126908505dd06d6011843d1be6154c0da424d849a0e3c31486e518b60bbc011840b22421b8436d893488170934314838f05de0bac0b6801d00461b9437086db07220c5449a895308161de43088a410b0a114a205c2b9231211bc0714305856a0a2a126c30528c610ec36c81f10e12102c38a841b049a161421682090c520bac18a82ef02da45cc2a9855117a610d411c847722be323c7c68a9b08b21d0a21dc24d060a10b4a3185530a66051c693820503e210d65e9815c885b18a418d82ea883718a418282ef0356518c12583438a660802182c24d0aa618a495886b1035e0d0c20d83048687093c15f831b11550c161828209049a0cbc17191ed0b0a15bc31482cd0c6a47dc2768449087610b41a18375086a4234a818e8b212a41ec7ed803f095e087c1ee434386862d12224c6b10a66349a21dd1ed16fe28245be8b83170a5444594442d84122b6456989fb1af22b82182c305085910d677787cf08710c1621a82a904120cbc1718629094649242118fbd0d62349c25f82cd0c6a10ec55b8a0916fa2e0c59489cf026a0c143e988252466456c5bd4305859a18d4182829f054211242799057081e118c6b18ee7292e3c82231c98f1ea1112622188f0887747b477787f9104a1fd441887d10d624924211848122b610ec924844308fe36fc2078127087254b425e8ad288772d0c4e39233166910e61ba8304886b1ac47de8d27059510b6104832f062a0c4c11c915e88571844114441b8496486c4728cf288173514a31820487db55646488eb9082e332c8508fb905fa1dca1a1ca051652304459e424d84124c0a10dc00d2b110826326864f04ca0e3c37286970816106c1f783fd065a086c17d83d30686039412683ed07e617e44638db110224adc3839363097e11e422c802f04122b1a17dc2c9019a15b210dc265071e106c1f786db0c9a193c10d85ef1491086e132840b0dca114c327864d08360ff413283d3049a49241968323071e0fbc205869707220d7c77889fb15a603dc10d872105f6176454d8aa51065106e13286db0e3d102e13286db0c9a193c20583fd0e3d102e13286db0e3e09941c8864d0c9e03f4066856d05950ff615488f90b7d0fce0098d2087df0adca7142658e6609942998d4484cb0ca41f783f304ca1e6c5e94265822203f434780170c9a193c39982cb148216fc13281f087e70fbc04e832906460cb434b868f0e66468c00b864f024e4eb446693531ac6077402281e907e627fc08986d301e602fc64791ed13f626e4682926f01d90fbe194832d0d1e1ccc00b864f0a66051c37682052236167446683f3057a0fbc0be8dfe87f7062c2f6407f9a8a31e2004c00900fd02b600480ac87ef002455643f1801220ea16ac00905a90f7e004914687af00243f543d180124ad21e1c0090f290de6004885086e71b8436d822886e32fac55b43519f7a51cc8b942fb9b0e1b946e542758496230427a42658db208a210fc0530b2222d210ec6b12965086e23c8b2a843307d43854215859611bc19d41819a9e25ec10f8faa829322341098d6882231ce416480cd0c9a193c2b686970d1e1c7c6ec86db0d5e0cb40888045119a4d4c9d68bf908ee11bc203859c82230b2432780cd0c9a15b439c868f0ace) (ReplayFast.packedGroup 6 0x50c0a28169055a0cb40ef81f5064e0c840c5819504360e5430986112476242426e8d03095a17c632a8ef115361a9c90345ed976a2e84a268b7c82cf003406681670bd9039e0738f088bc30264791437b8296248411385e10bde26b41bd89a48bdf0ddc1ba8a288bc3270c4d88381134d1766083915c8a1b0a84a9f40918a1a4b1203bc09100ed05ce0b98fcc8baf00dc56e455580261552224c38f0891121e3988486860b024418242eb80860baa2e6c5850d15150e11085428b6308b42d84499845a1262277c2c909dd172e029883e86a708841a9425984b2229a1e3c3c71a3116fe67f8b188a3306ec28c45bd8e3622e22ddc3af1ddd05a60c881688b6308844774499844212622d1c5a31f663e3c2538fa48b4742d425a8d408b37375caae4291856e0a443568228820701ac91f8217020515fe0fd8c768af3019c061933a8aeb336c665456d9f0a12ba2b4c08d29f10dae1b582a3053e3a422aac023011a23522a6c0c523a6495c3b286f7247914f62c28cd08a77493c9248b40876f0edc91b8eec8a733cdc14b90388a53062c0c881a281bf037c84d45278412053a292c02b156d14360a58209014d142e3138aea8a1328fc1cd427fa3561f8413f45078caa161a264c2490991140e0ad802a89eb139c4b544ef8be617c4a5044d9882e00dc2bd927a89af2af46bd401f8792007a201c6f50805134e05d804a89971cbc3968ab889931cacafd9128898b2a7c56b40f9802e481404681dd03d203e401680bd056a08ea25ece6509730a8473544b7844e0a847dc44b38bce03148939267056100c6314805b0cb1007e0188571003d0f46021888680a3447c44a404f809e01441e844b1832a3f52257c3bb226112b60c58191027503ee07d8a0c894711f452c449d8caa52bc0e74497898a11fa24ac1df03d6068a248c43f0841123e53a814b044d123648c8204890f1cbc3958bce813f28d458682971ec100e601c812d013d04862328120877b1a641de448385d243141764475a436120c4cc447387821cf2234c43f2115119e17e82ff039d11865a783111745116e793955c88771b3421044359eba0a647da4433a10a178446a43eb88660faa042c08527e5102e2be82a319c90bbe1278b2082db0d045e9808d17fe158c18282ef27c21efc00a816d01e622ca201c14b039d0fd632181ce841f1a3c1b9864d0c9e16fa07dc0fb041e27aa1f6d3f700310f360fd81f913090f2e36c86df045109fe0cf827904fd0eae61a838310da4882184c7931659083e09881391401044672991fd1d5103ee0988135147103d61b983490e3d02e605c80fb01ea08ea082cc8f158d01760828111058e11dc02e844d0d2e11645bc86110e3e113c33d82c917162cbc24587171f3e50941a29451016613f474c410580ba1134227846f088611dc3088587058e0b0c39c82c9019a15a43378323065a041434d95e308b2199c0468f9310820c22082c5870e720b240668691144e509433e8367126e2cbc4aa8e19017602d40f4833a82032adc02fc72f161d0176196844d089e11bc23b8101003a358c0828697089a113c23784770202017c030801d041e100c263832300ba1de47d0405d889e113423b87390c2224241fa805c841f041423b84ea820b0f34226846f08ee044434787390756113c221810100c2007400d82c9019a029c60b8659080a567c91d945507960064107829102090f2e23b8111182e3e82080c73907961024080869b0222305a080c7391b3610242ad8723080e131c27286970e720b241618323197a102c21a88c5171623141fa8909020242140df83ed15a510d63d88d63119a07a4071823a87eb23141fa440b9f3e02dc4628b8b07eb257c59c43cd88ee11bc62c43cb8e2619ac35d43ab8b2e189c2f8944e86d739041508e3486b72bec80d89d486a315f42a686c71bd90c7e16781d685d700d4aa3429b90b61f1419b88fb09921432141c37f26320d9a12bd023203212c47ac42398bee19b208dc3ef0b76008c182811a836b04bc1bb822682fb241c679406d858a03f40364151996a3222036c00d02a20b04036832f06264b1407f813a80db00340a882c1065e0c4c18a806d00b62a3c0da85510aa6016c835800d02fa518c48e8a290dea2a6c1b5822682fb0034358931906b64c040a58221036e012c11c847902fa33e48728404836b4c0c0a8c05b0c521a3c399832302a101b602d8629079a1ccc347806d02a30bb48cb80231145035e4788a2a80db0c8c1e6405b8c524f840da805b02a201b406780d704ae09341dd831507260dcc308843484af108407f80f708e6000c2de81a281af096437286e100da34740a8805b036a18a49f0928f087618a4176802318ee1084913845280db18a437081b500b6054406b86db0c9e33b41a082ed003a466494785d904b21084366847500da2d8c2e540d78c9e035a0a8c05b08f20baa06bc6290646195a02dc6db0dc206d406b864f02a2168c02d825705060824006814b01ca1afc14d86f51f5e3d6c767950f2b450a6e07e8256850703f4778425781ae193c37086db02a2168c02d81b508163bc40da840b01ae193c37086db02a2168c02d82090505016e314834100b6008c12b42838d7e0c9437a814b1f5e3d6ca87829a82a3035c32782090dca1b6c0da862927c21b843d7928f19da0bb48cc8c770bb20d0400a801d0d76)) (q (ReplayFast.packedGroup 6 0xcb437595a70d5e1ccc10e81330d5a1b8c0ff822502ba0a440118337001622ec11d832d0472284a11dc2a31ca108e6196806b0472273a071c2090e66184402e8533230a1bbc3578db90586002c1968bd104ae0824299832d0dde0b0c12c91851b721ccc0ef88cd275a038c2c3930d08de528411d40e3819a245c33783f901c6133a12cc2090a661bbc0f5824b230a36e4357805d0c221ccc161800b17a2095e12b92310dd6459a12bc05d165e2a6c8328b3910d228ba11cc32923da0c8c4ed89a3138e272c09a815903061df43fa89b906ea0ec2117c04d1519085610a8e771cf90856209841720b9084633e82e909de237a101c19104a907de026960a83d3014c574826e83c3171c1a741dd91e22f4c64741d785463be20b4c57d2ab5059e24a823682cb1014203855d2ba1053e08b930d009a053a0b0c04d04960802045c2090e6614cc905869a808f011c2b4808b06b9037e046895281a700340c8818b1e55024e55b809301a609dc1968b85049601341908b4b0cc6027406f8b2902c24c145af91e919b60b3c1b4924905862e045c195091dae1eeca5187e50c0622147b883030d0505862d88bff0685037e5c3804d06422d2c1968b8516fa2ca423d8161110621e406f4161970a2e1c5be863d0caa073c59482f703ae14bc63b40d3865a2e141908b4b0cc6024c59480d325622e1c9e2888310f22adc5be80df287215fc5f140df970e2e044d4869f0d55034e55b80d3065a2e141908b4b16522d7c05f8093001a0da41088b87059e02744e780df0d5246843eb925d0fcd037e5c084432491034e12583211696024c00680cd016a02ec83c8ab7125a1de40828b5f16520da416787de817b033411c409396fa02f41af804d04962ca40498b870c8605940ff8bd9035606bc5c089a90d422d7c06981cf01be0c945c2816111221f8417b91a081bf037c59440d3970e195419280d3169505960498ac502c9034e5c0893101a505965948b7d01262e1c321804d039e271405e8b2916fa024c5c38643009a0c845a5832d170a08445af8ab70a3600348cc834117ee0594165860108963d244c28d0f052e175c12b416585863e5c5c18b7b029b17941d540938a6602f41c78b29009a092c0ff8bd90356053449886e100b608245b085bf017a0e3c5af8ab716fa01341908b4b0126027c16784ab1dfe0a5c800414d849601340ff80bd071e2d7c5948b7d065a2e14320832101bf2d2ca7a831e81a7164c2228b7e817b2ca4026891d009a253c0d882050a36092c7f991d106da2e045af804d017a13941928e2a817b2e1c3548b850caa479c44887e123420b3470c4077809a3572000c0fd008a00040fa81dd03d2013406982bf06360f0403b80bd191e053411d94a108da1194226862a80ef07d40f481171f0a467c03b86b481a7034c07e800103ea0774026809d01be0b0c309861101f2323c0468cfd017a156c2a981171f0a096207cd1ed13722b8454580c51d8a1dac3fb93fb156d037e06980fd000207d40ee81e9009a011416580df1f2e005ca2c8999065e0fa470240d381fa00040fa81f703ba07a433d805d06520c8c16580d301be413c1b3844d0915037e0228443011a03e415a8f2d000611ac00b40d3a55e08245574017958211fa000c04d02ca000402e84ec8003059402684ed01fa059400b804d231602d434b8219008a07d40fb81e90ac647ec27585c5083a103c4cc83290d2e19ec895841f08da2a0c19d82a9113e0ad40004017889a07d400b816503ee011422180d31e72059c20e86971506103c10c867b225607a419482cb08ea0aa4854800186ce037c0008ad316da34b2000c1511d721644000894c82cf0134275816582ca01340b78d6282cb011411781dd01e6013402281e90b5607d400b81650a2a13cc8959125057e11b419d4165809a3dec194804503ba03cc89581f503d2000c07c804d0b56449427082151f2e379a0a2d1511d2d050e83f8fd71d0604862c885ca820b14fc46f40db849a1952069cf392171024e29c829905463bca026c04d0286024c00681450316034c0f682ad03c2334c193819504960b2c06d8a8f08ee0412049c143028a062c06981ed055a092c4608a810125041656386110c26116442f80030241036e22580d381b6086c06d818b0286051400680cd055a0fec0b3852901a6006c0d8824b02860514156853f001a041415e8f971b6219fc22941058286051413a91e908a6154ca3440db809a062c0ca832d0286092c23b846f01b61bbc6938449255e4bf416180cf165624c464284db080a116408240db88de11dc0268327032a0cb40a181450496003432a80db0a52080c156871d089a000c22c8b791266426206dc321035e4bac0d881dd009a0654196824b058625442f84093809a062c19081950286051412582750c6e158c0d7816506b101360b4800d019a077c125804d0006175404981450286062c0fa81f901b6106422940db819a20b42a88388809b00340668143028a05a406d82ad064e065419684ad009a1954248843f08fe161c3098611072a026480987130ad9013600680cd02d212b404985d5009a050c0a281f5032a0ab404c86bf02f2124421f84512ab22b1c261865105bd12b60a1814502d20ab40ef81f503f2062c1908195065a12b41c7821b060a4bac23b87350c2213744b28ef1153640c456344ad83f2) (q (ReplayFast.packedGroup 6 0xb14006814b165228245be81352352089c1c9802f08f211c45bb811d0a3606cc99e897502ee05942638fac823b0b140068a0916fa11e45bb809702962ca409a91a9044e00bc4ba80f701fe05dc7d6811d09d6131c372890082ef0b1423c8b77005e03fc07e897508e20b245c18ab7012e16a45c282c10e660d1c04f40b98172025c01791ef23d228da0a6c6ed044a089a04bc2e5012e0534162839b001a29645048389170d05361b18471058a025c1bf800d25820b240a68a7b14fe174c0bb414d858a003404b92c106fe053428d836308e20e6c17283e3001a0b242478a1c87c7003439881770ba62884097943486c7053428d82c5012e0b9400682c915be28a455b8731299e27ea0a6c2c5012e0e6c07e802f08a605341b18ab6829b00bc07e845308460b1404b839b029a0d8e07e82c101322a3a0a6c2c5001a025c960837f07621fe4412847115a24a8c1608a8a812f133c07f80fd05ca0b14017800d08f211c40a68097091a2b1c56989fb15c613bc09a81e7044d025e0a680f701fa00bc093809708a60d8c0f64097888205342388479099e00bc2559345012e06c40d68ac72242540c1f189368957049c162814d01ee238c1b1c15309550536238847901fa0b14017800d059205342298363172e2e242f28b771736174c7d1436381fa00bc1608099146d053626780ff01ee0b94162851b0a5e0534471853f03da089c0068363177204d45104363858a00342858643026a157c504414d8a3611c423c84cf01fe0b94017800d0592054c11584ad06c61374285864309de28740a68a108a170b141648a91176a2df42e990fa89df04d432181cf182e020c4ba44dd858a00341648b8717722f2c5108135005512b6115851b08f2133c0fc84ad06c70b247b18362895b03f40178c71095a436a267c0ff01ee03f417282c506be0d9c7f9853f024e054c255837507062e1a255c2c5001a12aa256c0ff01ee11c423c802f099e0a8c4a042e585920b9454d8f1f168511ce1bf81af06cd0f8e00682c9061216f411443dd850e254a1b1c2c5001a0b245078b7717362e5c5988472834b00dc1ee417785820692072c3631c4902a60bb8952805f00bc23c800d01620092017c479127202a4225844d087e11c42928011002600bc024802507c6137406b86950d1e0b1407284ad0d7e1b6c10783730e4653cc778857d0a2a453c43288670ec21e9ca088e3d236a3cba1f1c0250a4a01241f1802f08f20b14054844b089a10fc23880e50a7228ac25680310db62b1c3708ce70a1615844cf8cf714d613bc28a4539804a14941f1844d08e20b2416083230caa23cc37088f082eb457c67381751529149623c92850049145687390cd28fa3a9a277c5b711ea504226ec2c515dd116e875910703b63cca0d2c1a508b502a6225844d08f200340128b2b01623cc488280a9039a3eba054c00d08f202c4884844d1e620394a989035087e43a403e8b2b222a02a43b087a501ee03fc8ca817d1c6112b6246839a89570b2456f852513f5127615685f703450d661ac945889230eec08b945b068207ac182890705d10cce0248332891712a443e447b855a248a23acad50fea22141cc4473848e166a235cac7156e54bc3448ae087eb04d41fa44518c261cf2118c2b7046111162f386448827158c312862924e50fee35795f487f323344a943f3a9da0eae098813514790d966478cbd11e109b66478cdb11e107961508e9c839740ac113417f8bca05fa0cfce4b05ee39d20bfc72d0c1904a63bc81e50ddd003e59c817f16d6003c5d88bb506522df44ed824906c248dc3f887e125da0c8c5a8400f801e1ccc09482090a621abc373400f9772003c0948b3902fe2dac19489db16fa0fcc0268249269a2ebc272960c801f284c59c832916fa05fc69e8bb913b62ed456983ab001d04a65398bb5065205fc5b5836503962ce45be826d0ff21e340cf89db0492074c097812887e70c945a843ab8ba624ac2d3417f86460ca45be8129167205fc1d58ad306ea11b45da832916fa1cc44ed81790f661fe4412867b0bda2e84495898117da15c445843ab82522d445da832916fa1cc40bc8b390f661fdc43887f310f21fe43c687f50fb24b8c1d58a73025e0ddc5698a7313b60924446872524450eae1668b39260a2ee456982f90df905fe5da832916fa2b4c59c800f02530cb4509400f93b609241ba92370fee21c43f988790ff21db43fa877d17161cc44b8806b074e15e416e821701821c94051817f001604a45dc800f0dfa23ac61a85730c7616842f187988713052c0454385917e25721b6c05305750d660269134869f1c1c0268e5a8687131c0b2431f8002034c3d843098d3211ca14bc71f161509d62c8894c84b3087c43f42578c724dda11dc597281d08e61df8254844b5514358837e84331afc24e408b870a288a03fd00f1815002e104800b0652086402680e30a6611fc0af91af03d60fcc4bb400b811614cc07182090e661bbc9058b330722002c03f91af08fd002e1048733043a482c07186ef166604cc1c895a70d5a1b8c0ff822502ba0a44011832d0646002c35783370472459c519830884730824ad386af16661ccc10e920b01c61bbc09983910d5a1b8c0ff822502ba0a440118337065a002c3758239165e22ec11d8b8a84730cb411c89c700d6281211cc2090dde0e44599920b01c6) (ReplayFast.packedGroup 6 0x1cd4191861119ce08a435780e8833b00c419182c909e2067422681bb8912101c22c419d806206740d0c9971b25067620384050036156c161875082cb00c42268165191e0b0c30988c30ac211620b2c1ef03c62b0c22c414995c226e41b889fa81d313ccb0140e388ee03a48af8ce7143618cc6d2844301c503a619184f281c7339c7ba915e80630b0c16489d515f60b2401880e301d20524563835f07a21fcc43c87f123561fe43b687f5110a474c5978b9908de2e2494e9539053a2d9c13e838f17350526164803101c60ebc6b6816513aa299c0a48ac682cb2b1c16480e300620ebc074835f07a20e4c28d839b0c26142402d808113aa18442b3865d1ada11bc3f8839f033a05941d680a50376299427c8378833b03a407183af033a184c28d85090342114c595863500620b241af83d10fea22141c986110736159c32e8b991b8a11bc3fc8825038a0d4c48f8601222a0abc4928e3a838b0eb495181c513a50abe77182a31fe1068607480e3075e184c28d850900620e4c1cd805b010211bc04c8a4716c2294a0cec09d059200c40718165875e35b41ad40e981c60ebc0748b79033a0d8c22483750b8503a6159803101c60ebc3008041034203a418f8c91044e05440198577072d03a6164803101c60f443f987b90fe246ac0d080410566027413b82a70ae203a44df929d08de274a074c277059200c407183af07a21fc48d587f90eda010404e86010492059406280e907c60aba0b2c09d02ca038c018805f15f90596237816487a32b541d8824913ad0686159809d0062038c16489b315960684543436395260ebc5bc83df03390ace1b18a8f1526038c1d783d105662de41efc36108922aaa159c0e305920d8c54789b3049200c456593fb0fe246ac54380c50c0201042bb83fb109a1e7c3a285ad0982162c15943d186c62a3c07183af033a0104300857707f6213401d879f07a21d148a683de86c7038c1d7860106c60674020857707f600ec1e891f10fda0f7a1fdc0410aee038c1d780310c0238d476e83e3806a0e5a1efc60110450d8e01883df051a32141b192c518390d8e1ef828d037e026413b80e3075e00c45bc8b0b008215dc1b1803b07a2102c1518acd21150f7e0df8449035e038c1d78b790082026413b80310aee0d8c01d83d1094a102c1519077159a1844309908b0a6e581a1e8c04101c60ebc01886011d223f841cbd00b197605e48a54363808215dc07186011c6a3b7401a8caf0a9a3a921a9c24902ca2c3c076872f0ed629a43fb952a83431cbc8ff4031865a0c8c071803117362e2c5978b4d141e1cac0ac81350df5038e1638b7680630b240718a6705920d4c4ea80c505920b1c0718031172a0d8c56381a1014a46dc28f8b8a86c70b24071819c80630b0c39c88ad0d5e14b43278d27006202041c9435385862bea142c00b09e501b6036824c83ab4c141c7824d0ddd03ce150829f1e3103460d98b7c810f48ec7c98c8525bd01067478041013a4284286808721360d8c83f93cf0f4e11041c49088810f021c1138041013a05f2043d0a100820d8c83f84b508610106785844303aa003402082c5044e0d4c850804101e6113c4b7909a8083113c020831f044d010684d9011214242246ac8041096a221c3ff88031016218c9ca937d09f613e4665913f010e15ec2db943719860a1443985e50d8a034489b83df10ea21ac41291ab0fc2499415993390c3a00121c4c57b1012207c4338839081e03da1b1d0a1089a112c84d8f0b087e076c844410980fa042496893de83ab113483f417d9e16049c85084bd02fa10fc83f8431094a24dca81844121363604831893e82fb47c43d088630f4a1d843ce880b0afa00ec84481db00fa16dca08937b23c645dc2ef8785048206842f281d5265a44da079c50d063e14341138d8d06061264851862902fa4afc079417d9fbe0c0c851844d20fe0d8c0be83bf089e426c25a83d10ffe1f2c41483890552110c8448e8f00a609cc137854b060e21ec8cc908e87133d5404688c3051e0b2c38f8d2716150d8e314921b0aa61e6c32b4353889a41fc227909b096a502219dcf03054641ba18cced305463ee2172d4012a1a273c342958701d50b16000920485830154129422589b24daa0a7c049029d06ee06286f70bd62dd44468a6082ef233419d4169809a2f620b2c0c5018e2be208ec58102d103fe0aa81570e9903f6167836116464c7207bc00d23c611548bb40b98f22089a04bc7710f6a14d2017c9f71d2d00961cb950b044d003605c800d059200bc50e824715be2d0c1ba83b10fea1df404b8bb5026a1eac66a8bbd02b22d54012806d19cd02c61f98a98805f11c423c80b9012e0b14017800d016213cc012832f0c6a01b467380fc816311c423c80b9012e0b14017800d0e660094326868f041202c4036816501fe03dc22c40ff8e6208245638b89141e2cbc5c58a6714aa04742f2813524aa066c1518a4e81ef11e42388319012e0b1401780f701fe0b040d1817707260dcc0dd954a82ef540c1a9839d2a89059605882090d1e1ccc1158223023a116438786db044a540a08ec20902962b1c5078b2f12c22e2c5338a55026a032c1138b95131a1b9410783fb1f2503f66248459141e2e4c6088b9881730b140068a0916522adc04b802f16fa04d408e80fd08f214cc8f78b7708a647a405c809e823b))))) (q (q (q (ReplayFast.packedGroup 6 0x1a54043864d0c9e083c1b982fb0595021e260816b072e0dd41d887f310f21fc48d5816507360e540d784371a661b5434e869f0a360d7409183dd0132021a21bc5d3053207d4161846f04fa4a7412f41bd82d618d419181bb049a30440c5cce7041903661cb816b06ea071431a80d9041201b424e824d031606ec26087ab27fe083467381d6831701b498282af0496013458c839702d60dd43ef82cf0642075a06cc39702d60dd40e2863502ea0dec09c8423044e062c0c880d301960ec454781230fea230435787d11e5a10e438f82cd258a57f406c414d86ce0e5411340258c4a3642001c32d04aa10740128733000637646ee80b10299000e399841d08da11dc275843b0ffa006c00e8003037a14b4a10843709dd009605880248a0b00743fe429b824a00b208cc1190a0a0a6a292c24902e913e60a384f88a3f44cc5a1451585e63d9a17ac9fd14320bd4503449d84124b120c9c307199902264f689e92696064a006c00d011105260068148808f00340234285801a0a120eac00d03a90b1600682c482ef00340bb40db801a036a066c0cd09391446006915684070034101407f801a01fa007c00d001d08e60068238801700340054017801a005a1bdc00d06f5018e06680628a1b00342b444a3801a128a285c00d294113fe0069186886700342194497801a125a107c0cd041d0a6e066829a8487003412144fb801a1c9227cc0cd0b3913de066866e89e300348b0425d819a0972277c0cd1da10aae06682aa89d7003433f44dd801a1b0a099c00d02650f4e00683d289ab00343a1415d801a0572267c00d235d130600691ec895b003480744ab801a26d2247c00d1391026e066809a891b00348c44489819a194a23fc00d210911f6066860e88f300348ee4471801a122222ac0cd154110c6006897e885b03342884423801a11f21e7c00d079d102e0068ae6880f03342fb43fb819a17d21f1c0cd0bd10f7e006951887ab0034a7b43d1819a13fa103c0cd040d0eb6066854e82e303340b842cb801a0b2a1cfc00d08fd09560068254872f00344e3402d819a00b21b8c00d136d0d8e00689bc86b700344d64353801a26e2195c00d13390b9600689b0859300344dd42b3801a26ba157c00d139909f600689c084bf00344ec424d801a278a11ec00d1365085600689d4841b00344ee41f5801a27820ebc00d1395071600689da837700344d14193801a266a0bac00d135505ae00689ce82cb00344f2413f801a2742091c00d13bd038e4ba82f70179033600680cc811f51dc13140299d22023c741843f1d0e00a471a80e303b63a32071c08f08963a0a047c02906d60f540148e35008205943d287a7100e54b4a0489372a06023c74684411d220e24743408f805238d409f820d096a3a4c091822680530c7c006808f210a113474180410aee010c01483db0ffe1f2c0c9811f044e0c0c17b8e931ce600c40ba408f8052064c08f8e91001a0c7c113830305ee3a4c739824d158e01165cd85d302dd00a62268e8300863a442218e870b6e113c7468193023e0114020800d2a0606ec0148e9302d60c7c11381f11aae0bdc25a808f1ce64fbc3ff8629049a2c9464887cb16160efc1258251199a13c407182e302e905ae74884431d0e16dc2268e830086113c74681bb00523a4ca81816b03260104006818d210a089c82b82f7011e3a2473987ff09ee296c3e5880b1cc21e1418380070ad506ee22695031d06113c74681930082003430081bb031a4214113830305ee023c7498e730ffe1f2c0ba41bb80821134741844f1d1a3a440df831f044e12d40479409100a174c423852a83270114020844d03263a0c6648c2e83273a442278443089a3a347438e8312de16dc0218c2f282e089c014816b2a06129c7498123a0c63a2208fc477081e01042bb809d001a113c221844d1d1a3a1c7418c830ffe20043e588290e8a30bc18f822706060bdc7498e7302ea048c08f90851d1224ec126887b047a0efc2a5861b05ca16ba0bac041001a296c73083070b2209c4154831b059501160068175044e000402282c519223a2c34b844d032a3c94a748e831d2a50220bace8b089a3a0c34b86c91d2505be0188b9682d73a14226832a82cb15dc8da884d1c6904060eb88b6802b113c23b805d08de0b0c22680151a4e230c1638031013a0b2418f80891d7232446948417008212dc25a82fd282d02264dc8a8b15c226d40804015889a1cd416480cd0112161c33780150e6a0b0c04482c908de0b1c51f80b503de078c8ab855715850226308844d00621cd423782c30d7e0b2421686db0112112405a81f503de078c14580f90ac2455c26a40f98c02251405e897515120bdc12f40898db60b2439a82c309121c743918088817b085482a9051082a39d2044c05d00620b0c35f860108b2251427984e9031a0bac0b581970eea2a2482d8456802b11dc018805d08de027416484f3002a02242268165037502261618088802b0174161809d002a022616382c901f1005616382c900ba13cc23782c302ea022400a801d210a05bc05e4175859209540f7844904d9022602e84f308de0b0c16480cd02ea08b4a7b8089032505d62798175065d0676164831b064600c439a8149058613c40ce8449038a11bc0b241c580623bc40d08c850516006c35d419d86460b2418d8031029211bc0ce40e98cee) (ReplayFast.packedGroup 6 0x146c0528b4b03b21e243c588350ed6215492d928b17020f9c57b82c3092d061600580fd01ae0d7c001873314ce29640c284e5064a29cc53b8a4507621fd441a8855115a29e20c2c17513de01ac1d887f50efa02c40c241b5836a002c54d8329147a1ccc001800b147e146c07e80d706be0e5c59480a5234a1fe41d84201873e10fc37841b58652139c27080d706be06d405884c1167a281459491b124520f3a0dac4e709c2000c399821d064606d437386af08ee2d0c5028b292a821fd441a8b3916262d0442a8b3c836b146c29886b281af035c001815e81af000c3aa83291bea2abc358832d25ae02c4aa2822680070ca400180d7041e0b2a001c1b501ae0e7c10882010c9e082439986ed0d620fec606800309f106d634b83e30e3e035c39987130d6206d41288291099d0946009846d250906d6196864f075a084410081b504121f2460683f31cdd0846104832d0295035e100873304221bb4358846f0d2e005416381b50412035c6ff801300465514293894a81af0804108864f08ee1a5c00a95f101ad084634b864d0c9e0bec6ee871e8403193432786d904020bec38f42018c9a193c10083fd07a5080636c871e836b06d438f864d0c9e0bec00741b596721ac41948209036a080452b41b58652082407e81b50fc21fc41d88b7c836b1abc35886db065208245be8bb116d6551453992ed16a20c940a581b5142508061b083771495058e208816283ff17bc8d341e7932a05aa0f0c38510b106e602d8cdc8357000488b418b84922dda069c04d01a501fe0bc807e82d30e4439b91a281eb1a3c07a4161837208a2082c21110b902f61b7827e812b1c4c2de4077865a01dc04a840f001a0d7c0b04095812a018c125804d23a2113c1004095881e018c03b800d009a47444a7835f065a058203bc32d00c6103c006804d059607dc19090591b0e01dc8e4833f11da2c542fe839e80c7103c006824b009a02f435f800b00c604141cf8533123a133c3a981ff23d2301c24c84530b66158c94d88bb0252073c04a8a9682530c0c4e24105817a103c005800d031e092c026839f0a6611343a9821b08c6038412892c50251018e20780bd001600340c7824b009a2d140b0835f020a16ac226839f0a6624ec0af84d303e206ac1908635080e018c20083e71622147c444883722d50416207800b02c20d7c026891c817b092c02680bd020a1134ac94161968a2d0ca84868907662ca2082c321081e0034196873d009a134c00682cb031e0e7c23180e10bfa18e4440825d0dc607847e384010ac61f5205ec18f081e00341cf80bd0f6a038410d40bd889e02f4196804d129e112c23984c518e20a8c49740bd865a103c0068105089e02f2082c35f0126121c28d83b30fea1fcc4428879020a2d0c5e594b51791041628d8689049a2f34264852f178902f6196851b001a092c0268ff3129e06c40498367090e157c1d98bcd0d122f2a006c46f001a0134018844b017a07dcb068df908b102f6026800d065a14cc29780bd0c26184422580310caa07ec0f3863906420b0c28583371212257c54d8b39146e24041e684f10546250a05ec32d001a01341638533017a113c4a78473089624dc01840bd86420034163844f0a661954125804d129e4c847f98d8708e60ba40fb84e9098e112c70c80b916710036006804d040a005405e40858c2610aa006c04d049602f400a81ff035a06ac08282c7065a357419082c305d20a2c2748015009a445439a846f049607fc0d58dcb02d20cb430081bf16c2294c2298611066e062c266837302c222ec9188ea119c615c4042800c8317137c30b929b2415058654d8a2f167104160ea80bd858e02f41af847302c102f6082804d04960b1c1ca81af03fe0c84300816f20b21de42d581bf02f211bc22695590c261844161850b0a2224244ba80bd05ee1762082c04d040a01042bb8d5703e200a402682270c02092c0df817902de0c8420b8105089a3bac2ec904082cb473c1ce40fd8846149425140d99e2a036485d903f1fcd03666788f14810f03640b2839707320d7406c808702ca0e5c0dd846f04be0b1c161816b04fa4c7c3f891ab253a09dc080831f07ea0712043c0d906ba0b1c161816b098209f432a80d902ca0e5c0438323055e075c13c80fc810f1ce406c835d03761a3c19e8697010e0b0c1b240d9872e0b1c0b580d9093a05d206cc2c702d60e5c1ba835d09820ec43f887e10ff21fbc22482af01b2099428d85310246071497691a11142075c166818a84cb112415782c702d60e5c1ba835d09820ec43f887e1230a1abc132812286bb0e5c1ae8015058e05ac1ba83d708920abc2998169024610dc1268ad50fe21f84132d31304c910de104800b241613d21ebc35d086e0f5c0914437858e05ac1cb843702e912761eb8123086f032c0e243d78a5a1abc1638735147e1bb41c9805b058602021aec35d065a09321ccc64303890d761cb8165070618fc39382c702d60ecc3fa888506420e640eb4087877605e40b2839702d64c7c3fa87d90caa1a5c19181d7010e0b343148ef725c60832132c2c304f903661cb80d90e6e0b1c1dd81f5086e0d7413293052346093415781230e5a0da435482bf063609f40eb85e707ad0d760dd835d072d0a46148828a886f06ec1cb806d06bb05d40dec14b1449036606c805b037a021e31a832f0d1e)) (q (ReplayFast.packedGroup 6 0x206163816b0102019c23b803105860b1c0638af7015605e4049808d00fa03f43b2812c815713040f391270eca46ac410929d24ca09dc1f38a89089a130a046d1ab10424a74932827707ce020e1d48a88810311bc1638b7a80fb28240498a5880f717ac932956f0561019e300806708ee05ba033c35305862a2c033846f15a1019e03d8249000a01f420a9265104e1fec19a83b10e56019a03ec46f095601ec12482c301de1dac3fb923f0762019e03d840f058e08440338ae280f70b1c55b407580d6282a033c00b001a052201ecedb05ee3b0a01dce4305463b0201cc39b06fe00a2002c039089a00f401c860100f601d42378477121a443c0338ca3097a0b1c16186130c223fec75e819d0a8608a40298a51067600142d98b9d04ae4422002c07d079200ec040811d22264e4430c879d0f4e1e640028fb70b12438487f84d1080902061e48b2b01ea3ee42e6810921fd019e01e860100f601d4486910f08ee01f401d803900ce151c08e8b2b1f7207349bd89150eba0bdc17e880b20de01049ef805b04d643fa033c03d0c0201ec03a890d221e11dc0b7807d007600e44888ce503a207340208fb916560d3c8898ebd21fe019c254850120de184c30881e080eb01ec040803b007a00e4300808321da43bc23b900323e2208c87887a50b6616e4595876120520b0c7ce828f039a01d2041c43f0071020665182a3202a43ba03dc07b1e460b0c11f8099194501ee71f8035007a3cd479d80390c0216dc8108477194612f416186130c220674528833b00f62cac1a78f3d1e520be4245407b8c023cec2db803d08ee3cd4769835101023cf201ec44b007300e4227807b221e180423b816f00720174237807b007a00544a29109036e505c163831f13160bf4181804122260e6c64c83ec80f701ec01e8039002a0c7ca969409081e113c0418a6280f700e4150829900820c7c0468f5f058601ea046c0390542010414c803d002a0b0c03d82c728320bc44b783032066502c81e407b80720b64046831f007a005465e94f305160d0414b8ce3282e298c1639418807b00e400a90c7007a0a8414c8041203e0b0c7aa82c505b2336c74d8cbd1f1e0cc41a09055020e094c14b90c8807b00e4aac803d10ce1e9ca1d831f1f1d00f686395590c024fcc8bb901f202a42ba01cc60104be00e48638f17121a42ba01cc25f007200f403d82c30c22502405594130f4e44241c490e6815711dc300816f010202ac0ca88cd15021502055ca9b03e624044af84dd0642466203dc039007a180423b816f08de0b0c3098611033a08a48558561099a39a201ec60104be11dc0b7846f08a6097416382c30c2612f44a08a5f068e065c21840399946097401e825f19461804a0995590f4a09fc3b0807b01564a54a09879d28120f14300847702de099488484dd00ce00e40ca898a84ff1e8443187a727e60e2481442658c023af47ec8e6c84bf11bc23b82c30132328c12e82652ab218040b7940904be251488481b70882443a12fd4130f42218ca049175088240dc22b825f2065099630090c71fb2407a12fc4a7068640b212ec2c3047d094e24d82f905b508fe3008f3b1c7e40842dc85b70bc23bd2108ca2906ee2a6a107c0d706fd08261518e3e83e73a6c75f8e5724022b220dbc4a7068643fa0cec4bd17a2328a0ccd0a70579058632a8140825b029407640f9a4b6191418840e9825a094a065c0d71bba569a053c5a90e5a029c43b888b0e0254da053c76f0f060e9c10b92f8813701341259059033102060418003058e020400680cb065d020604d8a290006020204dc003258a029c04d82c3002a2a3c90d8cfd051a06dc31c84f2814f0b0c00192c506ca026e0018735019e4b1400a860102de18442cb86a5014e250404d82a31d663e9c73440a78006033c96287350b2e1a9436d805b058e0b0c35f860102de23f44a4818f032e0c8409d816101f1026e51480818c0205bc54d8ad301022b82041c6130c22165c16182c70c0205bc32a80a7182e502c32c805d065a0c8c38f86a50ade2f5422c894101d2020ca81829f06fe11cc13081bf0f4a1d8404d80751501026e1aa835709063eec28240838caa1a3ca058c170b2e029c35280e92336116438f839b01ea0d2c51b819d244a07cc220804b01061d7c04d84650f69067635384dd1d5d03a61b383952a05032e074819c810304e40df820f029608fc10483530cf606fc32084030caa0b0c121814b027208449fd85ef01961fd4113877d0dca0e4c02d942f010227e2108c21113e5082609c820f037e052c320823f15be132c343888911161e043fd94d3041250bc4f9423f881e19ec1638adf0b5213cc7d6420f8c8206fc1908327156e17bc23a8aa684130b94193832b047e0824164831b05660d6c16381590cc62b7c39694c284130cac0df814b06b60eec04580d706c50616207800b065a052c0c2820f00061ccc456825d00061ccc482866510823d945094185865a103c1078209036a06140018733115a285a12ec44b081e002c128c0030e6628fa107c20f00d6103c00581790162052c729420f80d6103c00583df01ae0d7c0c281b5041e55a46f7421d8c221c62108d2b3018e03142378af4841f08240da8185025e01ac06b835f2566084c6548ab6841306d40c28a0916fa04e42728b7f001603f406b835f00061ccc51f8ab7064a) (q (ReplayFast.packedGroup 6 0x179c934901d232102e623380b88117035c13240018776022c00081af049e24ea045c2bf063622bc193847f297e01c4194826501160a2c05589ef0376288444e8a188517289453e818514fe0e0c31f828b044e07342e982f7214a296c826428b80fe0e0c31f8107148a48849eb889681170994514808b13f509fe036930484cb143c15f838d08260c6c1ce92c51979022e0458ae284bf0eec648425d870601c212bc53303a9094e177844f117908161d781488363003492440938a5e06c41028513069e114a038ca9b01260e5c1298b29049201c491685e5166a11b412b425380e2024c1cb83bb064e0ca415f8a05168a2bb4122872d26a24a44435809d23564a24547407184ae024c2e98b4704ba0f8412983bb077e0c9c1948b4504ca027403885332291094e04985d3168e095c1cb8b2912b61fc43f0825300e20a9414e853303aa003429d8b1e84a7024c594873104ae094c1cb425d8126174c5a38257072e097c12e8003168a1cb4132825316510996049839707760c9c18d82bf140a2c4c576824502b249a41fb928b163e066c3b4949123f1097612b825f0126174c5a3839704ba0eec15f850f02be2bb458f8bdb1479097e04985d3168e02740388533001a114a12ec39701262ca412e860504ae094e1298b0e84bb024c2e98b4704ae0e5c12f825d07760afc287857484bf095c0498397097a0eec12ec46d1652513459a4257965e024c1cb8257064e0ca450280a71689095e54d8257165e024c1cb8b290e62256c16e933b0fea01c410b877d00ee4be45024257965e024c1cb806b140a0cb41938b4518be2ca2085d32b0eae412c2c8810a84a7031c2368b34848f19eca5794dc847f1ebc332895c84674dac02989a08457072c75c84b51a51088e3288eea835b1c6c15b94c682bb35947c7400d8886088c0f3800d045a06b40d8912102b900361118149001a1c6c38687150882117c2e085fb0dce13bc036822b0466233421e83e919d508ce6e59456845701344be400d801a01341258986801b08ac11181e7256208fc9d688cd244a05247cb82bd046610fc046832f001a107489284ed298220f2006c421001a127c978864a811b02340018733083a4e8c27b423f844605240f382bd0882240a115c22303ce08ac299814922360af2115c441028d088e127839102d2110446d86ad088611b4acb41e78a6607548f441c7a762558c122948725864dcc9e380c70cc244ccac380ec82e305c43bc41c183ce294204dc09b17fe0c74a2d4071a3660e5a027c87f10121d6c09781c7038201cc0278070818302840608b0e843b091c1dc87f50efa1f0c99d415b82b63044999919d0055086e09a8502840317942224005800a0802108c0052a69083e0028308840700145da400f800a003a00bc005002d07fe0028ade83eb00141db41f3800a121a0f3c0050779078600284fe83a3001410d41cd800a55da099c00502650576002815c836f001424641a1800a07fa0cec0050b75061600283d882cf0014a844149800a0b2a096c005073d04560028ba6821300145de4107800a29ea077c0051785032e0028b548157001450e4095800a07d2049c0051685021e0028b82810b00145b74083800a2c0a040c005179101ee0028bca80cf2b140a5405d818a091416a4031882e010200dc35f041d006618a8668802b1434647400d9f82457a002c477001a019c0188083000a116422681a0800b019c018800d010e020423782c3058e09dc00c80bf060a486c1ea85530d72005402e90ab089657c49428903230a0e6c002401984ee0b0c00c82210456150c31b853f000b019c0188087010211bc16182c7000a500c02e8015014a0dac5188a6f082a01ea00cc27700ce00c40068081010e11bc16186110c260b1c002801b010a0174855844b043a00643ed920a80330014161846f00ce0204043803100360874a0180190dae48fc5e64019800a0b0c2378087006209dc00c405da8060924076805f161e1d9437b872b23560ac44688185160d005604e801500ba017c86e8b0e803709dc4618bd106d6006603584150c72500c049400d810e019c23782c30c22184c1f38019083a00c4006827709e2006c31c9403012a02144618bd106d601ac049ca1100f627f200dc115099a0a4a006c019010211bc20e803107ce021c12480670586006c54784c306be01aca0183b10ff21db441280ed014a024c93289fd001a28c2049ca11001a29ba00dc46f07ce0204043824900ce0b0c00a805d00361d943b588210fee26249fd8bad24ca2c2200dc09d010211bc04382490586500c07640198102021c124806708de0b0c00c8c8f06be0ec43fc876d1de202748e980ed018e2bfa00cc46f08ee00c4049808100ce0b0c309801b00ba230c65e82c5089a02142b087230d9a154c47384d108e2113c00c87472a06214c1be88c51771006e23782c309e211dc018809300ce184430988f117a20d1c2a18a51010a1584391822309a219ac008801b051e154c0558b0b07ca25044af8f650546505c85e40ab8a52059a049c01500ce024c778841908de0b0c3098c290d621c8c008801b192a0a3a049c015010e019c23782c30c22184c16380930e2611dc39180310036250451b828b014a0a7c15184492a060d1c52882031c6228f2049c01500ce0b0c30884470ace0a347784087810e019a046c0030195) (ReplayFast.packedGroup 6 0x524031813d027e02ac9a5816188da284209fc4e3064201c45a98c38827b06ec0b584e709c60c841268071091e30e204fc1c516fa4d2c5d0402189f6008409e80a5037602740ca80710272027c1058226827b00840a48063081e05d405080a301fa13ec52c810711d227bc91b84e709c61fd43fc847914ee20d43b688250cc212142368a6f22fa0b045f64021804213ea015c41f08a5008601080a5007600ac537403b829211b4031402b87be00840528a5907621fd43be81070e62028c0508b1d289a26041d5802b236205541e340218292018c20f81790292018c20e803b02ea008409780708043556404e814b0292018c20782a90042151451d931480770524031809d17aa556420782a9005208240b083db0ffe1f2c0ba81d3115204f401d8595054604fa0e9c14b013a0a8c1d1416185463a72061c5fd01c2319204dc4c1015606ec51088d71421018e031801b057e030c04d80051cd216a477881d328b601dc0b041d39cd20b8420b806108960b8473481d3082e018421f802d00e2079c59582f71405079e22d910c83a700b417c80708343016ca30409b889a006c0618a710532026c4a3418b8b52080a04dc0c3057e006c031844d01360c7c002807102da51442d481608137113c18f8179013601c4a28823b1ca602cc6188e7a81cb0a845384063803623c400d80c30566006c06182a1089a29c200dc29301ca0afc061801b00c6082a0b0c0ab012a2fac043413fa62e396207acf7305463b1a074c1612815039606180f5051603d42268a8e81870afc06182c316ed030e5bb816f000a08544ad87f710e2030c304872d0c16178c3f987b9125604fc1548ff7171208047598f9721b24dac13b845d0f5a0a9c874881d27a1030e022812d1f2e09dc061853324ea085402281d502de062c5bb8b9516ce0394a9740c394ce085415180fd000a05bc396867b16ee258c2cc81f517160b7402f80c10fea1fe41098217018600d43be878d24be03a40e9413f825a3e5c07a8071057e00145bb8215049204fc02283b5173504fe002867b057e05bc396835f16ee0ecc3f887e100e213cc1af820b06420e3c0f39249169a2d9c9768b9481eb006c0bc82b50552001415f86390642063c0cb8195093201c46c680f500ee00542d481a081eb01d422682eb01ea00a4113823302230bdc7e540f594aa0da41ba853f16b101d61b5911504663b9a00dd383000b006c196800480c33ea485e402da0d20a8c78040219d960a8c7c8401b803601d40a481110525006e00d8021000a124c17084c30d321a441fc401b80ea0524010800500360a4c19182b5056e03d4088802d0e66002c51f877104aa255c11b866b0c8d00b6248831f02920adc07a82b500e20e6c1ca83490a2e12541438719206239a40308417005a0124a824111800a01d40108149056e03d4038813f28c20d24088413f800a01d40108149056e03d40388733001628fc36e945b02231c6447640fb9c9e105c7ce40758776008201cc3ff02590086002801b007201d407d844d063e00041458bd307de0c14346802081f70524226800500361a5c34c869106460a2c1188071063e386203ac00501ae006c1b580fb06520cb40388375070601d409f40fb800a00e41948a8f02920c8c34b86990d2201c40a0823105f24464151904c807323c4158803900360c7c03882a105fa262a01cc2b12a06006a002c0fb0292006c01c8293056e0abc038825300ee0c8400a83930682082c15a89570a5223b41b9823505121ac400284590a3a2edc2d181110477105c74c40058dc2165c00287d50dc2161423e420b82920ad44ab863882c31b8494285850b9a0aac46780110476555c2fe8408802b01c40148041082e0b1c00a822704160c0c17b825b028214f482682a31df500e612982af01f6006c03b832100e200e41cd8041082e0b1c113830302c2082e181844d08fe082c52d8eea802b540c00a88f0858f0c7c0ca88f084a70abc07d801b00ee094a161c37500e10acea8182b1889a23c2129c25300e10abe157801b049a01ac50f42af89e60b84226831f09e6113c0598bb6854b12441f4420984123af2146c2930291096e78382a32101094e2f7838114b903ee1dd801b057e094c00080fa84a70c9c1dd84f311e1094615f83bb077e094c07d823f927a2a3a07dccdb089a0a2a00dcb990036002c194814905522de4146839500e2011412d823f01f60c7c128863505f20a9426194611cfd0a9614b946106760a447e942518292094414b82b701ea444c1488ffc852f328c14883ea84a33b0426186950d1e0f7211fcb9900e2096c00d8329001605241548b79051a0c8c02282f7060608fc12882911d821a5c75942519ffa1a5c7fb423f872a0524837911328c202dc52d8ca30e3e07bc15c948081f739647dc82911ea1006e1288b9906520cb4191814900e2006c154828d07361b9407d814b052e338a07dcb9900360524154828d07361b942bb823f029603ec15282910546113c76142a580e205248b38297a8b60a4e7cb812c847f0e6c37285770e6601c411f82911cfe3b04a2d830309860c7c72c423f80e23ff418182f91ea23f4c96b823e8523052415485911a7509465cc83290292006c154828d04a20e6a146c0d7008200a40228fe10d021ea49b5428b99223ae420b8ccb00820a5481d402187820efc010807084cb)))) (q (q (ReplayFast.packedGroup 6 0x2ec05a81e31eaa0b6415a81710e7d026e047802900120e6c0478029006600240a482a908da1304007809b01d61da43be818702a605640ab877904de0ad472e4095854638fc717841d02c638e2047c41d00fa1134aac835f00120524154808f192207941628043054239647518e6305fa51ea047c07d089a002414f840f0542023a02fc58f006e103c98a8929129a031c2e9805f170d023eaac835f02920aa404790c71ff643840218295286240ec3e582c50f3a12dc17e8262811f55641af808f1fd205447f78043058a3d4417e859504c61e743d2879f0e821d643a281c6811f0524154829126d61f2c3ce87ad0eb23a94396803504c610a494682ff05fa091418f8f992766525a03ec29f06be00240a482a9081e0dac48f8ee709720a449b58ea50e5a1eb43e588070f3a107c20e8bd501e608cc94684d9034a0914790808f27ba525a019c4e702f200240a482a9081e01f404a84510142013412591b900e20e541b3814d0082386458b8029006608cc08d8cb481430254004814900fa07140bc82d701f2028204ac009029201f40e28179001601c405180a080fb138c0ca818f032e02540058009029214fc15a80ad06be03740db84e708a206bc0df8071064205e420f84d3019a0b9c09282cd068a08a432e80b100f902fe65184c304660faa058c1f307661fd43f987f70fb2221443c8871042202c434286fd179902c60588bb70c862f32058c63f0c822ee2056c1af127502560048071012a05e405180a100e206540a48f9701c2082c31c834d1c31028e1c080f88143002403881792352296401080a0812b05e400491b9001602541af820b004203e42318a59014302c404f8106812b139c00480cf258a01c48dc86b10016138c1908197032a05e40a482a9081e4c046798d8d00ea1134236817902920aa42078d8d00ea5564238840d235200a41138c7d044501fe1c680d680e706ec5ed80aa80130ca4004832709d9002600d84e109c601cc4f78a7314fa025400482bf14610026083872d11d205d403f85e7018a0c6c52281590cc602b435b915504d2002430394c3021a0ce42da861f0ba21f3204ac01b00e6041c2708a7d0e5a05d453984e313de01fc25f840f057e28c42368a6f0f8e2fb405f80a104ee0a7413c932f0f7a293443786f3012a221433194c514fd028600d807302ea138427189ef00fe041c53e82bf14621cb42368a6f017e028c05087c717da29cc25f91bf09661f041e3877d025605540c140bf82ea041c46b928b24d229fc3b28a4d23564a2404a407389c6138403982bf011b27f40468160812b00041c68a8e811b02ac50f872d0376029425688d717b64a2c9488a21140e1d94000838d235646fc13b956c80e7138c00d83bb037a01c2007c00f037501a635e84fc80370afc00d83bb151e093c49e804d119a2aa414781170ac60c6c176401b857e006c18f82508037000466d844d0016006ca128eb8803701c40008cdb063e113404e824f07820eec18d825f05d6072c0a89559020a014c43f8eb11276363432887ff048a066c13a85c90b3e05ec3e583f104e5002e005800d132201a4005801b02d600340a480c316f6031c04385e5037e01f4122895903622e0404e844d01da1d943b5876d104221d49238425084e14cc03981d5011a55641758b5f170a0e840d386a902ce05fc1e183790b3e03fc3f4401b812a002e00d800b03a213ca04ac533083e0c9c15f839101ae093c0ea88db190a2a3c18f80b509da07c4269817307a101ce006807280d30ebc0a48063001a01a4039c31f132101a61d7814900c600344c883af0292018c00680c303620274226807306be078c0fd808d00d20254398809f289603043fa822f064218e441a80bf161e048c106885503ad01ce22683af0292018c175809d001a030c06b8069012a1cc4060822f064201c41ba80290e620ecc3fa87d9075e0524031840f05525564020823308c23f5c9a58072818306ecac28a10812b052403181b10156080c1178321012a03bc08480cb04922154a70819c80d30034007806901020454063805f013a2642034c2c300cb019412b814900c611b40d940658292071400795410fee21c43f887e10ff22094398817900c60aa410e80c100d201940d981b102164d2ca26932f24662fb414e858f09da056c5b8924f1789056e1f387f10fc21fd43ec8179081e12fca4b93712656203c40c8ae5249e2d245c78ce6821755043f887e10fea1f6441a873102920aa44b48ba916d22e9482591a1249e167c2d282cd04f6056c5d18ce7169e056408586fa8367003c010934b036629ba0e2c0631f2e47a406141b3801e1cc40109257042e1bec098813c827f00344c8400f812a0524031816b03661384007813f041906ce0b5873102f255043fa81c509da01c43e8816b049a05e426081350c824f5c21c830d03ad04fe10d8070827b080c010803b013d03e6010814900c603e4101809f1f2e284c27384e3032a082c5db81c516fa2ebc0388227060656e207cc0fd0042052403180b11412139c271819506422e140388b4b0c8204e463581cf044e2d7c1cd86e5041610d455d81b28163052403180fd027a008420782a907621fd441a87d9027e02c427384e3064202045df8b57269603e2058c0210292018c0558255143e4d2c27083230d221a64508814b01623e5c0548226827f) (ReplayFast.packedGroup 6 0xcc004800525161d948d58073064e00fc5478277237e05bc055806b06d500fe019806300120e940458cdb063e072c227844d007e32441458d292ab23ae4027807080e70eec0194045889e0eec3774005800a06140318009018a0294120928b008a1da43b2876d106202f443a80732b1e01ec03e85190406120425d807080fb01ec1c380a5037e073454e80ee808b018c004816f008a4a42039c0c504ca0212034c371156a2c745674065864e019400480ab13f601a44f78073011a01fc5034069837605a42998071188a0bd2032c327065227ec50f80ab1442174c005824714250026102808315ee0024580806506522c1c58283270a1e1cb44fe863504fe28c4078831b15e50196545825d00ca081457b800904fa020c2e980011e1a0294518801b212d0196580820515ee002413e808306be0e2c1c68a31160e01c454580a50a4604e432181d90f1e4882004c009064e27f2004ca8b06522c14041827d0012029c57d400980120eec136405580e238648cc80b880571194096400f823a0982006c195001a015418f814b027e502c032400d82960c7c02a800b03fe049c9128133077607ac0ef802b13f60034107839515c61ca4007815302b2068c55381b7056a2bc445f84ae80cb052c02a800b081e01c40af820f083e10742c380652a5a36ea032c14b119a045c7c2807d064613b45c790d51e5a122202fc1ff06a627ec5638ae302062ada02ac4f3065201540a480e1025901560a58285275a2334279805527461a4434c831f11fa19ec038832906460524032849500fa36ec02f80810e2a17f47968d9b050605f4034802881030464339889280fb228c8cf40658cf600140ff812702a627ec5718729001d017e0f680391d550156279867b000a01c4024844d250a053c1a7814b261a0a14089832900aa145c0f688ff0d4e10fc0494055abe215442a9921b029206dc23181991d55010e019803b83fe130423540378642196a013c43d08a5005600a840f064e00cc013844b0dde01dc1bf403380c60522013c027087e0c9c03b801500e2161422585cd019e195c21686291b1a00cc514813906ee03441798f6e8067062c5db4015889a0c9c0138041044e00a4225843f00ee0c8400a8071236a0bdc181879d105200cc84f8927162e076c84540338b9a161432b93030c2a410c824887b2089009e207804d064e03f40a48063004311ac0ff401985ee39ea007c6fb156d002e00c800b0042002400787330006113c51f400f881e0024019801900420274226800b031a003c8d48070801f002c013803b001d009e07c89ee801f003c260805509da12fc0138081010e059c01b402780160524154806514b22dec0988f57018e525c0768f450ed21d9c617877d0f0e4e5a010c0190012107c03e9559004e00840218167170a019404040218032002c004807d004200cc05580f908da022202ac00b0279010e004841f2ab2009c03e80190066103c236800b0042010c05580f90111010e27684bf0016008400784c102920aa401b808714b22df45bd81311eae525c76e83eb054a3b0a01bc00b0042019458780c70229009e00c800b001201f4010803304aa103c33d84e10e6606d406b800306461a440a580a9052e460a00cc41f006e0064004808f00660524154840f004e015402190c7012a30ba02ac00902920aa40478019006e009c2078e9d0986502c76085951cb2124473f80708087010c1f580551ea201c4a308e4c80ab05241f582b700e212441a48fd30e320be432a8ffc808755640a482a905223efc33d82df056e017a013c041004e00a201bc0190012023c0a482a9081e1134aac8043008200a484080371fc1010e2078009029200642268033063e01547f48f51185e165417b8ffd07360e547e98043199901562268009063e0bac207814905520064aac803300aa431c75e8fb900a616542909113032609ba02ac1490552164402a8e9d07b625343ff867b25020cba02ac31f02920aa49b582910f5a1f2c33d88070f3a21fc1318a1507360e54197804385c607bc05d847a806f14849b54019806e0a8c0218019083e3b7a00cc009029200dc151857d0086015415b80190066103c20f8e3711ee0a4433d805f88a20e5419783490512141c22a4055883e0b7a021c2990afa006401b800902920aa4207844d063e0bac02a80431eb2407c7338ea504664dac2e987ad0f9621243ce844f04c6345409a812f0a55015618f844d0292342415b82d9038235340384019806e023c15180191dba11347eb4019811e00a401b8035054601042bb800900660524154840f26d60a443e5867b0f3a098c1978055089a006475c4055883e3c1a00cc149056e1134162916f044e11445858eeb003247345e94043829202841cd40378086160c004808f02920aa4151829900aa017c04d82251db20adc01b834928c21c6476d82f90caa3ba201bc00902920aa411282a3006e098c922841d1dc1026e03880958292328c15b834928c21c6419d82f90caa381a02fc041044a3b9a02ac0430012023c0a482a9081e01540208225196a0b14113859528163f8a02ac299008600dc2c1800902920aa4207887f0ffe0e6c3e580a100aa50c410f841d204901562078583008621fc3ff874105320a8c0048fc5083a3f0c02a805f2585010e2c1840f0546010c14c809507b61ffc3e5809a8143)) (q (ReplayFast.packedGroup 6 0x1419780d7233201c4aac82a905d6008c1308629199a1a54347879d251e136c11887cb0056103c3a7802e805701c401588d91a35009e1bf8142800b006c008830706460c84002802700c6002c022865500da08e40a58031151e113c1154031856a241a013c3210646006c15f82a9004e003418f803b081e55645ea82610f3a1f2c018402786420c8caac801b057e0aa417582610f3a1f2c013803b081e00c6a96802e804f006c1918321057e13cc2078027281601b437a952d00b5009e1908323002213cc20780712a5a365a002c011060e006c15f8323064200c4013809d00c6002c022842107ce130422782030caa01b40a3837b000a3d5c2368a6c804f009c25e836b00a23b9a022c071008a0c7c478404588ce365c01482270082135c1818fe2806301c4aac801b0552004401d840f0e9e050c17e805b001a0c7c5ea82610f3a1f2c017cfe70ab242ea015c74f16f2050a011c02f0e9e365a00dc0710022006c011802b0062045c0d5804523321ebc3bb900721ee0bfc032c4a5217d00c6011801b00e200440188629008a4a3c0a483bf06524b1432a813b037100de1138139026a41ec2b2908c8063119c965402b803601c4008950305fe3fd4314802b003601c4008950301ca0bf4538840f0046556417582610f3a1e844058863006246647378441089e250407b80fb1f0d00c6aac801b0022540c07282eb04c21e7c3a287a110c61e743e5807105fe3fd417e845914e2008c0048307062a0c8c0188219258a19542ee81c901920f2c2f38549241a02cca7293b680475564038800900220b34011803700ca0bfc02291990f5e0c7c5ea814104c21d3c3ce8f1b216e432474f8feb0f96378c6bd8d7f0bb6014c087805c80cb00dc011801b00220c7c07340378046006c038800900220b340228149077e0ca4193803705fa119c52d8f8319da33cc00081fd0a164404032874f15962a8c514823d13ea3b2c0e1805c806f01c4008890b19da00040734023803601c4008950305fe0bf40728ff50c52008c015c7af006e0c8c06d814a804750247c5401b802200ac00d869728164b140228a5b0372008c1474065853e0a8476a4013801a01c41138013001613ca009ca29025e004a02dcf451f1e0484725404586360522018c0311f1d006e00682eb2ab201c4233916f0052089c02085951fc6014c740800d00e2119c58b84a5124e00a4185874f00a24cfc10f801b001601141838a2506520004521402b801a01c4008840f1a3600bc02d8629032e0c840158cd880b70044038800d005e1a5c20784f280633d146bd8e4a805f119c8b780310051009e079825a802701944fa4011805e045c7c2831f00b61ebc32d92eb233215742b1834102663e5c1ac8011002601a40fc8db3004d01a61dd800d00e251940a58aaf23aa103421084590066135202dc02f001a556418f8bd507760c84191805b081e10841f3806b055212447cb814b244a036c2c38ef104c207fc3ce8069227e18bc8b984a1066207544f384c50b660a0481e8fc9024239c2035c02f001a016c210832106260d640a5840b0929016e19183210776010a023c79d227e01aa017c02f00b6011c32a406b94e2250489c8946808f00bc1dd81a1008e18a41af867b06461a5452d80b71dee007438f91df00661aec22c952d00d60274231807280d7116406c4047805e016ca05402f805e011c227818107760d7c101816d08c6027404f4047805e02741af83bb02da118c023807300d601fa039c16f006608f455f934b1565011e01783bb02da118c207812c805f00bc20783bb00e601ec0238ef102925184a2d8341060a2d6c8f482b724920c54189809708a501ee017840f00d601ca023c0470e9d00be01783bb006654b4039402f877600cc039807100f63fd4a0d802f082e3eb2017c02f281101ee0d4807b082e5024896890080f750248968d0e80e70eec03d807f081e01c4039815d00fa0184090407f881e0eec0388073001601f4090815c80f70eec019807a80fb3fac1818f4480f701c40ae82eb00e601f4181807b1fd501f6038815d00e63d14175807b80a60aec154813280e7392c1818e9e80d7002ca96404b8b9a000c13540478d9e12943db403f8222089a00bc01705fa3baa00bc515044d001600b8005001606fc01f8149008e10cc1f080a504821084227846d07ce06041018f571741011e2aa945e807f0eec00b800500161cdc37486ad0a1e077200bc003000a002c20781bf002e1b8402d86db007e0eec09982a90726011c0bc832100d6108421d8bd5017e0eec4ab83dd050e0ad43118be90a3a19e4294817300960a6a035c05b0dc2161402795b507ba0a24103404f844208b42c691d0808f0eec1c981330db6016c3708003001608e419783e90cea06b41b98597062e011c94d8420808f04cc1dd899303c2255c0d1403f802e1b6c02d86e10006001400581bf007e11c41dd8133065e0fa41c98675008e478201fc1bf002e1b6c02d86e50dc20d7c0018005001601c41dd80d306420e4c8e880472b6a108406f846d0a3a106c052809f0405005e00280a5007e005c0388381008215dc0bc81bf081e047c0e880d30552089c09b8233198e05442868fd7089e013c7ee4017807e005c18f8a2500e1005e055803f000a11b400580a50482005c1f38f57142100fe002800b11e10016052824100c6) (q (ReplayFast.packedGroup 6 0x264802400ba0823bf402e8079038602ba000c63500e2001400b80250022004c0008cdb0015004e0388327065208fc00c801311e1006600282fd004d0046029806f111e04d43a74003864e0ca400187db0caa052c29981468017072c17e82f70fbd000e03880051a6e112c001940b0c4a4702003c00f00e20044011800700160c7c00e400b80e20014005831f1b19002e0388015063e01c40028025024200cc0058d36802b00142078417006e23f400b400780460044aac800f00e2001418f82eb02920aa400a8021005e00c4016859102c60f1422180192a5a320c13a8ca50ffe201c2e786030f96202c3cb914304e20b4c32f800700b2015c73c830f085e519c3ee401980e2103c019801903fe1a5c4b6401580460c7c008800f00e2001400d9169002a54b40388005063e00cc0059450802b01c40029169081e0054019945128121a5c4548ab10b45006e01181490552004418f82eb2ab201c401580392a5a1a8c01987ff043e002c3e5800528a6006a01cc0710022008c18f8149055200ac0028d4d024200cc0058e9880570bac002840f082e00cc1b68d4c804700440388005004600ac014c029003a0bcc0068e7a805701c4002802b001a00e45eb403b85e6419a01cc02b001a01c401f8037800a540c20b82f320a500ae0388005002e3634012803b082e00ac09040238022003c0118037008600e400682e08073008c01c800d2a5a3a5a021c00f0022008c01b8039001a55640218e692a5a42ea021cbd5008601843518809043e1e9c7fb91f11dc9010ea9681211fcd00e6006840f0072116201bc1f90dca019a011c071000a008c018802d0086129401b404380e2010c00c402d800a067a011c02d00e20014a28823b004500b603880051152010c016800b008a0484a968d4c808b0014a969168805b1a5c5ea9559000a00cc13087a50eb225245ea807102f24ec421480390059010e4548071002a103c01c4015800a038a008c44d00e200140088015198a003c008801500762cac207803f80e20014478803d02422f5a01ec0051fb60bcc7e8403b80e2001469b402785e603d2012c005004a0bf41334025800a00fa00ac00f0b0a001400a8b2b00920094013930d0296024408981eb0a2e081c01d871f28ad00ee23682b902ed009e0138015802201c400a8018806f38b417b8e3280630014a15402f800a397c7224015802a0044011402d800a3d1c17b8fce804701c4002802314060bdc016402380e20014a28812128b90056008800f00e2103c59580150031008600281888033001400c8e52802b103c01984dd081e00cc1968077004100460078071000a003434b91250022363400a80230057002c019402380e2003400e85770d2e00148928179222a507c3d287610242223c01e80070896008c05782fd1b090076002802905fa0bcc7234011801e012c00185630c46502c1b9841f0d2e03a40649556801f01c4002800f077600ac70c400f8022003c18f811d00e2001409482eb22ce338c0e78a8512be0be412c8f40801f01c4008801d001a0524154800f000a471c0308e69005a3efc6a8400f80e2004400e800d17aa003c3d28807023a01c400291c72a0a21fc20b920f1fe9007600281291176073c542895f05f212947634011889a01c40028011003a00ae0069046803b00440138011244a0034038843f03ce0be400e4027829200340248005032201341cd839312e6013cada401d800a41848e1920703b641a2008c071000a04a445d81cf05f23b1c21f844b1ed6076c7b74005802211340024011804e00741dd8011004f18a400180048047089c7618a2d1e99000e180800325350046008801d800a00740a7890b00e1007603880050962119c1138927162e0c0c225909f03b611a2008c0050292004402481170666003424882ad11aa1c343328b330a120e5402681eb12460cba008c14905520474038801d00220c1c0119201004e0c0c88540279da63d3c18c81e91099008e0a482a9003a0044189802700460404a2d9427056a1ed40f34023a22a003c3ce87cb0045009e0a482a9003a01c41818a0306064454007879d0f96006e729936b1e95004688a807100363bc4007879d227e004488583031da63ee47cd8f5e80234454778800f0f3a1f2c00880239ff24dac75a40118f3a1f2c89f8071060600447ad8f9b26ea460a00ec005083e0074190832300850076002841f051a006e1a08b5a80230c0c7d7400580360aa400882bf000a0074031840f0016008c31487af14b64a3c013832f0d2a1a3c1188c8e804f05e40fb847f00ea12f2011c07111e20c7c485401d800a4664038801b057e004401180270f5e0074196865500da28a409c91a9044d0076002801100360afc8cc8023004e296c00e87af0c5201c4aac832f01ae333434a868f182e3bdc1188463081a346c2108b79006d009e0388055001a0c7c803814521ee1ddc17f8fed00c9008e002807100360afc008802b065a008c3d78027005e103c3a7814305fa016a017c629251e07dc010c2430041009e00280231f0633b4015801b002218e415a81652815008e015800500e2556400d82bf0022008c006831f25d6196c0268bd50662158c3188261260214a41a682bd008e03543a7802680570014038801b057e004419780d7005600343d7805f081e1d3c0a182ff217d00ae008801b057e) (ReplayFast.packedGroup 2 0xe200140078007057e0eec1df83c1005201c4002800300023634020800d00750006aac8071002a0004006831f11e2556431a8071007a00d413087a50ec21e743e5913f001200140088d7f1bc6176c6bd800b05e60b4416782d31e0e420400f913920ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34395 : (runProg 6 (evenMask 217) (s34395,get4 s34395 0) p34395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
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
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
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
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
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
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h44 h48 h84 h86 h88 h90 h92 h102 h104 h106 h112 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,Z7417,(R u1 Z3 1)⟩,⟨Z720,(R Z4969 u90 90),Z720,Z720⟩,⟨Z1809,(R Z5995 u68 68),Z1809,Z1809⟩,⟨Z2859,(R (R Z6683 u44 44) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z207 1),Z3858,(R Z7695 u118 118),(R u1 Z207 1)⟩,⟨(R Z1045 u17 17),(R (R Z5313 u86 86) u90 90),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2083,Z6111,Z2083,Z2083⟩,⟨(R Z3092 u44 44),(R Z6817 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z406,(R Z4270 u86 86),(R Z7841 u116 116),Z406⟩,⟨Z1307,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1307,Z1307⟩,⟨Z2318,Z6328,Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R Z6966 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4696 u48 48) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1517,(R (R Z5743 u48 48) u112 112),Z1517,Z1517⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6554,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3437,(R Z7126 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,(R Z7451 u118 118),(R u65 Z27 65)⟩,⟨(R u79 Z742 79),(R (R Z5053 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z6023 u68 68) u118 118),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2932 49),(R Z6706 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z250,Z3882,(R (R Z7730 u116 116) u118 118),Z250⟩,⟨(R u18 Z1094 18),(R Z5340 u86 86),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R Z2133 u106 106),Z6146,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3128 63),(R (R Z6851 u44 44) u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4374 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5529 u90 90),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2358,Z6416,Z2358,Z2358⟩,⟨(R u127 Z3260 127),(R Z7007 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4744 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2653,(R Z6584 u44 44),Z2653,Z2653⟩,⟨Z3491,(R Z7158 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,Z7578,(R u1 Z44 1)⟩,⟨(R u15 Z760 15),(R Z5114 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6059,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2981,(R (R Z6729 u68 68) u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4034 u48 48) u112 112),(R Z7763 u116 116),(R u15 Z302 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5375 u86 86) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2210 u44 44),(R Z6236 u83 83),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3182,(R (R Z6883 u68 68) u118 118),Z3182,Z3182⟩⟩,⟨⟨Z484,Z4458,Z484,Z484⟩,⟨Z1478,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6494,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R Z7055 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z678,(R (R Z4809 u48 48) u112 112),Z678,Z678⟩,⟨(R u92 (R u88 Z1650 88) 92),(R (R Z5859 u48 48) u112 112),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u113 Z2738 113),Z6614,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3539,(R Z7297 u83 83),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R Z7607 u44 44),(R u65 Z129 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z5149,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u104 Z2007 104),Z6086,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3024 63),(R (R Z6768 u68 68) u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4142,(R (R Z7794 u116 116) u118 118),(R u79 Z346 79)⟩,⟨(R Z1260 u17 17),(R (R (R Z5413 u48 48) u86 86) u112 112),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2276,(R (R Z6275 u44 44) u83 83),Z2276,Z2276⟩,⟨Z3216,(R Z6923 u83 83),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4574 u48 48) u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1501,Z5660,Z1501,Z1501⟩,⟨(R u113 Z2533 113),(R Z6527 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,(R Z7080 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z704,(R (R Z4898 u48 48) u112 112),Z704,Z704⟩,⟨(R u102 Z1751 102),(R Z5955 u68 68),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2779 u38 38),Z6659,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3589,(R (R Z7351 u83 83) u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,Z7436,(R u1 Z9 1)⟩,⟨(R u15 Z726 15),(R (R Z5008 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1814,(R Z6007 u68 68),Z1814,Z1814⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6690 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z3863,(R Z7709 u116 116),(R u65 Z221 65)⟩,⟨Z1064,(R Z5319 u86 86),Z1064,Z1064⟩,⟨Z2095,Z6120,Z2095,Z2095⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6833 u68 68),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4294 u86 86),(R (R (R Z7846 u44 44) u116 116) u118 118),(R u1 Z415 1)⟩,⟨Z1355,Z5508,Z1355,Z1355⟩,⟨Z2338,Z6336,Z2338,Z2338⟩,⟨(R u127 Z3248 127),(R Z6987 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4712 u48 48) u112 112),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1525,(R (R Z5764 u48 48) u112 112),Z1525,Z1525⟩,⟨Z2594,(R Z6559 u116 116),Z2594,Z2594⟩,⟨Z3454,Z7131,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,(R Z7465 u116 116),(R u65 Z31 65)⟩,⟨(R u79 Z746 79),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1887,(R Z6028 u68 68),Z1887,Z1887⟩,⟨(R u113 Z2947 113),(R Z6711 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3886,Z7737,(R Z269 u38 38)⟩,⟨Z1129,(R Z5352 u86 86),Z1129,Z1129⟩,⟨Z2142,(R Z6152 u44 44),Z2142,Z2142⟩,⟨(R u63 Z3140 63),(R (R Z6869 u44 44) u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z462,(R (R (R Z4406 u48 48) u90 90) u112 112),Z462,Z462⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R (R Z5538 u48 48) u90 90) u112 112),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6430 u44 44),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3266 63),(R Z7024 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z643,(R Z4761 u106 106),Z643,Z643⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5833 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2664,(R Z6591 u116 116),Z2664,Z2664⟩,⟨Z3498,Z7162,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3747,Z7584,(R u65 Z70 65)⟩,⟨(R u15 Z766 15),Z5128,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1959 102),Z6064,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2989,(R Z6737 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z314 15),Z4046,(R Z7767 u116 116),(R u15 Z314 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5379 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2218,(R Z6250 u83 83),Z2218,Z2218⟩,⟨Z3195,Z6890,Z3195,Z3195⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4500 u48 48) u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1482,(R (R Z5594 u48 48) u112 112),Z1482,Z1482⟩,⟨(R u49 Z2514 49),Z6504,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,(R Z7062 u83 83),Z3323,Z3323⟩⟩,⟨⟨Z686,Z4832,Z686,Z686⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5869 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6619 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,(R Z7306 u83 83),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z152,Z3823,(R (R Z7625 u44 44) u118 118),Z152⟩,⟨Z935,Z5155,Z935,Z935⟩,⟨Z2015,(R Z6091 u116 116),Z2015,Z2015⟩,⟨(R u127 Z3049 127),(R Z6784 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4175 u48 48) u112 112),(R (R Z7810 u44 44) u118 118),(R Z374 u24 24)⟩,⟨(R Z1282 u90 90),(R Z5420 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6282 u83 83) u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3225 u118 118),(R Z6931 u83 83),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4635 u48 48) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1505,(R (R Z5683 u48 48) u112 112),Z1505,Z1505⟩,⟨(R u113 Z2537 113),Z6532,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,Z7098,Z3394,Z3394⟩⟩,⟨⟨Z708,Z4910,Z708,Z708⟩,⟨Z1770,(R Z5960 u68 68),Z1770,Z1770⟩,⟨(R u63 Z2821 63),(R Z6666 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3595,(R (R Z7360 u83 83) u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z7441 u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z731 15),(R (R Z5032 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1821,(R (R Z6012 u44 44) u68 68),Z1821,Z1821⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6695 u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,Z7722,(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),(R (R Z5329 u86 86) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2107,Z6130,Z2107,Z2107⟩,⟨(R u92 Z3107 92),(R (R Z6837 u68 68) u118 118),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4306 u86 86),(R Z7850 u116 116),(R u1 Z426 1)⟩,⟨(R Z1366 u28 28),(R Z5515 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2342,(R Z6342 u118 118),Z2342,Z2342⟩,⟨(R u127 Z3252 127),Z6992,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4720 u48 48) u112 112),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1542,Z5774,Z1542,Z1542⟩,⟨(R u49 Z2598 49),(R Z6564 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R Z7135 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R Z7479 u44 44),(R u1 Z36 1)⟩,⟨(R u79 Z750 79),(R (R Z5098 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),(R Z6038 u83 83),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2956 113),(R Z6716 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3978,(R Z7754 u44 44),(R Z273 u38 38)⟩,⟨(R Z1153 u24 24),(R Z5362 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,(R Z6158 u116 116),Z2146,Z2146⟩,⟨(R u127 Z3154 127),(R (R (R Z6875 u44 44) u68 68) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z472,(R Z4419 u90 90),Z472,Z472⟩,⟨Z1447,(R Z5550 u90 90),Z1447,Z1447⟩,⟨Z2384,Z6435,Z2384,Z2384⟩,⟨(R u63 Z3273 63),(R (R Z7029 u44 44) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4788 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R (R Z5843 u48 48) u106 106) u112 112),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R Z2673 u20 20),(R Z6596 u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3517,(R Z7166 u44 44),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,Z7588,(R u1 Z90 1)⟩,⟨(R u79 Z789 79),Z5136,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1968 102),Z6071,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3012 u106 106),(R Z6742 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4108 u48 48) u112 112),Z7783,(R u15 Z320 15)⟩,⟨Z1238,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1238,Z1238⟩,⟨Z2229,(R Z6256 u83 83),Z2229,Z2229⟩,⟨Z3200,Z6897,Z3200,Z3200⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4514,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1492,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R Z6516 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R (R Z7066 u83 83) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z691,Z4858,Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5882,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2766,(R Z6624 u118 118),Z2766,Z2766⟩,⟨Z3566,(R (R Z7327 u44 44) u83 83),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3829,(R Z7631 u116 116),(R Z165 u20 20)⟩,⟨(R (R Z939 u17 17) u20 20),(R Z5173 u106 106),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6096 u118 118),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z3057 127),(R Z6792 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4258 u86 86) u90 90),(R Z7816 u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨Z1287,(R Z5430 u90 90),Z1287,Z1287⟩,⟨(R Z2293 u112 112),(R Z6290 u83 83),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3229 u118 118),(R Z6941 u44 44),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1509,(R (R Z5703 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2542 49),Z6539,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,(R Z7104 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z712,(R (R Z4938 u86 86) u90 90),Z712,Z712⟩,⟨Z1787,(R Z5971 u68 68),Z1787,Z1787⟩,⟨(R u127 Z2840 127),Z6671,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3614,(R (R Z7375 u83 83) u118 118),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,Z7447,(R u65 Z23 65)⟩,⟨(R u15 Z737 15),(R (R Z5047 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z1845 104),(R (R Z6018 u68 68) u116 116),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2921 49),Z6700,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3878,(R Z7726 u44 44),(R u65 Z239 65)⟩,⟨(R u18 Z1083 18),(R (R Z5334 u86 86) u90 90),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2125,Z6136,Z2125,Z2125⟩,⟨(R u92 Z3116 92),(R Z6844 u68 68),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4315 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1393 u83 83),(R Z5521 u90 90),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2347,Z6406,Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R Z6999 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z613 u68 68),Z4732,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1550 u86 86),(R (R Z5784 u48 48) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2632 113),Z6571,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R Z7143 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R Z7484 u118 118),(R u1 Z40 1)⟩,⟨(R u79 Z754 79),(R Z5105 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1906 102),Z6044,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2969,(R Z6722 u68 68),Z2969,Z2969⟩⟩,⟨⟨(R u102 Z288 102),Z3998,(R Z7759 u44 44),(R u102 Z288 102)⟩,⟨(R u88 Z1165 88),(R Z5370 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2156,(R Z6163 u118 118),Z2156,Z2156⟩,⟨(R u127 Z3165 127),(R (R Z6879 u68 68) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z478,(R Z4444 u106 106),Z478,Z478⟩,⟨Z1466,(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),Z1466,Z1466⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6442 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),Z7033,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R (R Z5849 u48 48) u106 106) u112 112),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2707 49),Z6608,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3528,(R (R Z7170 u116 116) u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,Z7596,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5144 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),Z6080,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6746 u68 68) u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4127 u86 86),(R (R Z7789 u44 44) u118 118),(R u79 Z340 79)⟩,⟨Z1247,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1247,Z1247⟩,⟨Z2237,(R Z6264 u83 83),Z2237,Z2237⟩,⟨Z3209,(R Z6917 u83 83),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4539 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,Z5653,Z1496,Z1496⟩,⟨(R u113 Z2529 113),(R Z6521 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,Z7072,Z3357,Z3357⟩⟩,⟨⟨Z696,(R (R Z4879 u48 48) u112 112),Z696,Z696⟩,⟨(R Z1734 u38 38),(R Z5935 u44 44),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2775,(R Z6654 u44 44),Z2775,Z2775⟩,⟨Z3575,(R Z7344 u83 83),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3847,Z7691,(R u1 Z199 1)⟩,⟨Z1025,(R (R Z5183 u48 48) u112 112),Z1025,Z1025⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6106 u83 83),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z3068,(R Z6810 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u88 Z393 88),(R Z4263 u86 86),(R Z7836 u44 44),(R u88 Z393 88)⟩,⟨(R u18 Z1297 18),Z5465,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2303,Z6310,Z2303,Z2303⟩,⟨(R u63 Z3235 63),Z6945,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z565,Z4676,Z565,Z565⟩,⟨Z1513,Z5716,Z1513,Z1513⟩,⟨(R u49 Z2546 49),Z6548,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,Z7120,Z3432,Z3432⟩⟩,⟨⟨Z716,(R Z4947 u86 86),Z716,Z716⟩,⟨Z1797,(R Z5988 u68 68),Z1797,Z1797⟩,⟨(R u127 Z2849 127),(R Z6676 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3618,(R (R Z7391 u44 44) u83 83),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,Z7422,(R u1 Z4 1)⟩,⟨Z721,(R (R Z4972 u90 90) u106 106),Z721,Z721⟩,⟨Z1811,(R Z5998 u68 68),Z1811,Z1811⟩,⟨Z2860,(R (R Z6684 u44 44) u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z211 1),Z3859,Z7696,(R u1 Z211 1)⟩,⟨(R Z1046 u17 17),(R Z5314 u86 86),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2084,Z6112,Z2084,Z2084⟩,⟨(R Z3093 u28 28),(R Z6829 u68 68),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4271 u86 86),(R (R Z7843 u44 44) u116 116),(R u1 Z408 1)⟩,⟨(R u18 Z1308 18),(R (R Z5503 u48 48) u112 112),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2326,(R Z6330 u44 44),Z2326,Z2326⟩,⟨(R u63 Z3242 63),(R Z6968 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4698,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1518,(R (R Z5747 u48 48) u112 112),Z1518,Z1518⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6555,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3439,Z7127,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3683,Z7452,(R u65 Z28 65)⟩,⟨(R u79 Z743 79),(R (R Z5074 u86 86) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R (R Z6024 u68 68) u118 118),Z1871,Z1871⟩,⟨(R u113 Z2940 113),(R Z6707 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z259,Z3883,(R Z7731 u116 116),Z259⟩,⟨(R u18 Z1095 18),(R Z5342 u86 86),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R Z2134 u106 106),Z6148,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3136 63),(R (R Z6854 u68 68) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4378 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5531 u90 90),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2367,Z6418,Z2367,Z2367⟩,⟨(R u127 Z3261 127),(R Z7013 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4747 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5824 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2655,Z6587,Z2655,Z2655⟩,⟨Z3493,Z7159,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3742,Z7580,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u15 Z761 15),Z5117,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6060,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2984,(R Z6730 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4036 u48 48) u112 112),(R Z7764 u118 118),(R u15 Z305 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5376 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2212 u44 44),(R Z6242 u83 83),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3188,(R Z6885 u83 83),Z3188,Z3188⟩⟩,⟨⟨Z486,Z4466,Z486,Z486⟩,⟨Z1479,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6495,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,(R Z7057 u83 83),Z3319,Z3319⟩⟩,⟨⟨Z679,(R Z4815 u90 90),Z679,Z679⟩,⟨(R u88 Z1652 88),(R (R Z5863 u48 48) u112 112),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2739 113),Z6615,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3540,(R Z7298 u83 83),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3813,Z7611,(R (R Z139 u68 68) u83 83)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z5150 u106 106),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R u104 Z2009 104),Z6087,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3025 63),(R (R (R Z6777 u68 68) u83 83) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z349,Z4146,(R Z7795 u116 116),Z349⟩,⟨Z1273,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1273,Z1273⟩,⟨Z2277,(R (R Z6276 u44 44) u83 83),Z2277,Z2277⟩,⟨Z3219,(R Z6924 u83 83),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4575 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1502,Z5661,Z1502,Z1502⟩,⟨(R u113 Z2534 113),(R Z6528 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z7081,Z3380,Z3380⟩⟩,⟨⟨Z705,(R (R Z4899 u48 48) u112 112),Z705,Z705⟩,⟨(R u102 Z1757 102),(R Z5956 u68 68),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2808 63),Z6660,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3591,(R Z7352 u83 83),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,Z7438,(R u1 Z11 1)⟩,⟨(R u15 Z727 15),Z5011,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1815,(R Z6008 u68 68),Z1815,Z1815⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6691 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3864,Z7711,(R u65 Z225 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5323 u48 48) u86 86) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2096,Z6126,Z2096,Z2096⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z6834 u44 44) u68 68),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4298 u48 48) u86 86) u112 112),(R (R Z7847 u44 44) u116 116),(R u1 Z420 1)⟩,⟨Z1356,(R Z5509 u90 90),Z1356,Z1356⟩,⟨Z2339,(R Z6338 u116 116),Z2339,Z2339⟩,⟨(R u127 Z3249 127),(R Z6989 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4714 u48 48) u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1529,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1529,Z1529⟩,⟨(R u49 Z2595 49),(R Z6560 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3455,(R Z7132 u44 44),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,(R Z7466 u118 118),(R u65 Z32 65)⟩,⟨(R u79 Z747 79),(R Z5086 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),Z6030,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2952 113),(R Z6712 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3903,(R Z7739 u118 118),(R Z270 u38 38)⟩,⟨Z1141,(R Z5353 u86 86),Z1141,Z1141⟩,⟨Z2143,Z6154,Z2143,Z2143⟩,⟨(R u127 Z3151 127),(R Z6870 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z463,(R (R (R Z4408 u48 48) u90 90) u112 112),Z463,Z463⟩,⟨(R u92 Z1439 92),(R Z5539 u90 90),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6431 u44 44),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3268 63),Z7026,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4764 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5834 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2669 u20 20),(R Z6592 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3500,(R Z7163 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3749,(R Z7585 u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨(R u79 Z785 79),(R Z5131 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6066,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2990,(R Z6738 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z315 15),(R Z4058 u86 86),(R Z7768 u118 118),(R u15 Z315 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5380 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2219,(R Z6252 u83 83),Z2219,Z2219⟩,⟨Z3196,Z6891,Z3196,Z3196⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4502,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1483,(R (R Z5604 u48 48) u112 112),Z1483,Z1483⟩,⟨(R u49 Z2515 49),Z6511,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R (R Z7063 u44 44) u83 83),Z3324,Z3324⟩⟩,⟨⟨Z688,(R (R Z4834 u48 48) u112 112),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5870 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2750 u118 118),(R Z6620 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3557,(R Z7321 u83 83),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z159,Z3826,(R Z7626 u44 44),Z159⟩,⟨Z936,Z5156,Z936,Z936⟩,⟨Z2029,(R Z6092 u116 116),Z2029,Z2029⟩,⟨(R u127 Z3050 127),(R (R Z6788 u44 44) u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4176 u48 48) u112 112),(R Z7811 u44 44),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1283 u90 90),(R (R Z5424 u90 90) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z6284 u83 83) u116 116),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3226,Z6935,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4636 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1506,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1506,Z1506⟩,⟨(R u113 Z2538 113),Z6535,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z7099,Z3395,Z3395⟩⟩,⟨⟨Z709,Z4911,Z709,Z709⟩,⟨Z1782,(R (R Z5966 u68 68) u83 83),Z1782,Z1782⟩,⟨(R u63 Z2826 63),(R Z6667 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3596,(R Z7361 u83 83),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7442 u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z732 15),(R (R (R Z5038 u48 48) u106 106) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1822,(R Z6014 u68 68),Z1822,Z1822⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6696 u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7723 u44 44),(R u65 Z233 65)⟩,⟨Z1075,(R (R Z5330 u86 86) u90 90),Z1075,Z1075⟩,⟨Z2108,Z6131,Z2108,Z2108⟩,⟨Z3109,(R Z6838 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z434 65),(R Z4308 u86 86),(R (R Z7852 u116 116) u118 118),(R u65 Z434 65)⟩,⟨(R u92 Z1370 92),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2343,(R Z6344 u118 118),Z2343,Z2343⟩,⟨(R u127 Z3253 127),Z6995,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z604,Z4722,Z604,Z604⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5775 u48 48) u112 112),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2607 49),Z6566,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3462,Z7136,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R (R Z7480 u44 44) u116 116),(R u1 Z37 1)⟩,⟨(R u79 Z751 79),(R Z5102 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R Z6039 u83 83),Z1897,Z1897⟩,⟨(R u113 Z2958 113),(R Z6718 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z275,(R Z3986 u86 86),Z7755,Z275⟩,⟨(R Z1154 u24 24),(R Z5363 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2153,(R Z6159 u116 116),Z2153,Z2153⟩,⟨(R u127 Z3162 127),(R (R (R Z6876 u44 44) u68 68) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z473,(R Z4420 u90 90),Z473,Z473⟩,⟨Z1452,(R (R Z5559 u90 90) u106 106),Z1452,Z1452⟩,⟨(R u102 Z2394 102),Z6436,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3291 127),(R Z7030 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4789 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5846 u106 106),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2700,Z6600,Z2700,Z2700⟩,⟨Z3519,(R Z7167 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R Z7592 u44 44),(R u1 Z91 1)⟩,⟨(R u79 Z790 79),Z5137,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6072,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z3013 u90 90),(R (R Z6743 u44 44) u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z328 79),Z4110,Z7786,(R u79 Z328 79)⟩,⟨Z1239,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1239,Z1239⟩,⟨Z2230,(R Z6258 u83 83),Z2230,Z2230⟩,⟨Z3201,(R Z6898 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z512,Z4522,Z512,Z512⟩,⟨Z1493,(R (R Z5639 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z6518,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R Z7067 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z692,Z4860,Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5890 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,Z6626,Z2768,Z2768⟩,⟨Z3569,(R (R Z7330 u83 83) u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3830,(R Z7632 u118 118),(R Z167 u20 20)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R (R Z5174 u48 48) u106 106) u112 112),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u104 Z2063 104),Z6098,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3061 127),(R Z6807 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4259 u86 86) u90 90),(R Z7833 u44 44),(R u88 Z382 88)⟩,⟨(R u18 Z1293 18),(R (R Z5439 u48 48) u112 112),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6292 u83 83),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u63 Z3232 63),Z6942,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R (R Z5704 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6540,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z7105 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z713,(R Z4941 u86 86),Z713,Z713⟩,⟨Z1788,(R Z5978 u68 68),Z1788,Z1788⟩,⟨(R u127 Z2841 127),Z6672,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3615,(R Z7387 u83 83),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,(R Z7448 u44 44),(R u65 Z24 65)⟩,⟨(R u15 Z738 15),Z5050,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1846,(R (R Z6019 u68 68) u116 116),Z1846,Z1846⟩,⟨(R u49 Z2926 49),(R (R Z6702 u116 116) u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z244,Z3879,(R Z7727 u116 116),Z244⟩,⟨Z1085,(R (R (R (R Z5336 u48 48) u86 86) u90 90) u112 112),Z1085,Z1085⟩,⟨Z2128,Z6138,Z2128,Z2128⟩,⟨(R Z3118 u116 116),(R (R Z6845 u68 68) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4354 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5522 u90 90),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2348,Z6408,Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z7000,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,Z4733,Z618,Z618⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5785 u48 48) u112 112),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2634 113),Z6572,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,Z7144,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3735,(R (R Z7486 u116 116) u118 118),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z757 79),(R (R Z5108 u90 90) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,Z6050,Z1911,Z1911⟩,⟨Z2972,(R Z6723 u68 68),Z2972,Z2972⟩⟩,⟨⟨(R u102 Z291 102),Z4006,(R (R Z7760 u44 44) u116 116),(R u102 Z291 102)⟩,⟨Z1171,(R Z5371 u86 86),Z1171,Z1171⟩,⟨(R Z2159 u44 44),(R Z6164 u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3166 127),(R Z6880 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z480,Z4450,Z480,Z480⟩,⟨Z1469,(R (R Z5569 u90 90) u106 106),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6444 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3297 127),(R (R Z7034 u116 116) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4797 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R (R Z5853 u48 48) u112 112),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u49 Z2712 49),(R Z6610 u44 44),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3531,(R Z7171 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R Z7600 u44 44),(R u1 Z103 1)⟩,⟨(R u18 Z882 18),Z5145,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R Z2002 u40 40),(R Z6082 u44 44),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6747 u68 68),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4128 u86 86),(R Z7790 u44 44),(R u79 Z341 79)⟩,⟨Z1248,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1248,Z1248⟩,⟨Z2238,(R Z6270 u83 83),Z2238,Z2238⟩,⟨Z3210,(R Z6919 u83 83),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4540 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,(R Z5656 u106 106),Z1497,Z1497⟩,⟨(R u113 Z2530 113),(R Z6522 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R Z7077 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z697,(R (R (R Z4885 u48 48) u106 106) u112 112),Z697,Z697⟩,⟨(R Z1735 u38 38),Z5938,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2776 u38 38),(R Z6655 u44 44),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3577,(R (R Z7348 u44 44) u83 83),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3848,(R Z7692 u44 44),(R u1 Z200 1)⟩,⟨Z1032,(R (R Z5187 u48 48) u112 112),Z1032,Z1032⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6107 u83 83),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z3071,(R (R Z6813 u44 44) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u104 Z394 104),(R Z4266 u86 86),(R Z7837 u116 116),(R u104 Z394 104)⟩,⟨Z1298,(R (R Z5469 u48 48) u112 112),Z1298,Z1298⟩,⟨Z2304,Z6312,Z2304,Z2304⟩,⟨(R u63 Z3237 63),Z6960,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z567,(R (R Z4678 u48 48) u112 112),Z567,Z567⟩,⟨Z1514,(R (R Z5728 u48 48) u112 112),Z1514,Z1514⟩,⟨(R u49 Z2547 49),(R Z6550 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,(R Z7123 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z717,(R (R (R Z4948 u48 48) u86 86) u112 112),Z717,Z717⟩,⟨Z1799,(R Z5990 u68 68),Z1799,Z1799⟩,⟨(R u127 Z2850 127),(R (R Z6679 u44 44) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3619,(R (R (R Z7395 u83 83) u116 116) u118 118),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,Z7434,(R u1 Z5 1)⟩,⟨Z722,(R (R (R Z4975 u48 48) u90 90) u112 112),Z722,Z722⟩,⟨Z1812,(R Z5999 u68 68),Z1812,Z1812⟩,⟨Z2870,(R Z6686 u44 44),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z212 1),Z3860,Z7701,(R u1 Z212 1)⟩,⟨(R Z1048 u17 17),(R Z5315 u86 86),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2087,Z6118,Z2087,Z2087⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6830 u68 68),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4286 u86 86) u106 106),(R (R Z7844 u44 44) u118 118),(R u1 Z411 1)⟩,⟨(R Z1311 u28 28),(R (R Z5504 u48 48) u112 112),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2327,Z6334,Z2327,Z2327⟩,⟨(R u63 Z3244 63),Z6970,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4706,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1519,(R (R Z5748 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u113 Z2575 113),Z6556,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3445,Z7128,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,(R Z7458 u116 116),(R u65 Z29 65)⟩,⟨(R u79 Z744 79),(R Z5078 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,(R Z6026 u68 68),Z1885,Z1885⟩,⟨(R u113 Z2943 113),(R Z6708 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z261,Z3884,(R Z7732 u118 118),Z261⟩,⟨Z1096,(R Z5346 u86 86),Z1096,Z1096⟩,⟨Z2135,(R Z6150 u44 44),Z2135,Z2135⟩,⟨(R u63 Z3137 63),(R Z6855 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z455,(R (R Z4396 u90 90) u106 106),Z455,Z455⟩,⟨(R u92 Z1430 92),(R Z5532 u90 90),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6419,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3263 127),(R Z7022 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4754 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5828 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2658,Z6588,Z2658,Z2658⟩,⟨Z3495,(R Z7160 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3745,Z7582,(R u65 Z66 65)⟩,⟨(R u15 Z763 15),(R (R Z5123 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1955 102),Z6062,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2986,(R (R Z6732 u68 68) u83 83),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z308 15),Z4038,Z7765,(R u15 Z308 15)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5377 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2214 u44 44),(R Z6244 u83 83),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3191,Z6886,Z3191,Z3191⟩⟩,⟨⟨Z496,Z4470,Z496,Z496⟩,⟨Z1480,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1480,Z1480⟩,⟨(R u49 Z2509 49),Z6496,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z7058 u83 83),Z3320,Z3320⟩⟩,⟨⟨Z683,(R (R Z4819 u90 90) u106 106),Z683,Z683⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5864 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),Z6616,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3542,(R (R Z7304 u83 83) u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z146,Z3816,(R Z7623 u44 44),Z146⟩,⟨(R u18 (R Z889 u17 17) 18),Z5152,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u104 Z2010 104),Z6088,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3037 63),(R Z6782 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,Z4158,Z7807,Z353⟩,⟨Z1274,(R Z5417 u86 86),Z1274,Z1274⟩,⟨Z2278,(R Z6278 u83 83),Z2278,Z2278⟩,⟨Z3222,(R (R Z6927 u44 44) u83 83),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4576 u48 48) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1503,Z5662,Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z6530,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,Z7096,Z3392,Z3392⟩⟩,⟨⟨Z706,(R (R Z4900 u48 48) u112 112),Z706,Z706⟩,⟨(R Z1762 u106 106),(R Z5958 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2814 63),(R Z6663 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,(R Z7356 u83 83),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z7439 u44 44),(R u1 Z12 1)⟩,⟨(R u15 Z728 15),(R Z5014 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R (R Z6010 u44 44) u68 68),Z1817,Z1817⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6692 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R Z7718 u44 44),(R u65 Z226 65)⟩,⟨(R Z1071 u86 86),(R (R Z5327 u86 86) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2104,Z6127,Z2104,Z2104⟩,⟨Z3100,(R Z6835 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4300 u48 48) u86 86) u112 112),(R (R Z7848 u44 44) u118 118),(R u1 Z423 1)⟩,⟨Z1361,(R Z5510 u90 90),Z1361,Z1361⟩,⟨Z2340,(R Z6339 u116 116),Z2340,Z2340⟩,⟨(R u127 Z3250 127),(R Z6990 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z595,(R (R Z4716 u48 48) u112 112),Z595,Z595⟩,⟨Z1530,(R Z5772 u106 106),Z1530,Z1530⟩,⟨(R u49 Z2596 49),(R Z6562 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,Z7133,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,(R Z7476 u116 116),(R u65 Z34 65)⟩,⟨(R u79 Z748 79),(R Z5087 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),Z6031,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2953 113),(R Z6713 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3911 u86 86),Z7740,(R Z271 u38 38)⟩,⟨Z1142,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1142,Z1142⟩,⟨Z2144,Z6155,Z2144,Z2144⟩,⟨(R u127 Z3152 127),(R Z6873 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z466,(R Z4410 u90 90),Z466,Z466⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5544 u90 90) u106 106),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u102 Z2382 102),(R Z6432 u44 44),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3269 63),(R Z7027 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4785 u86 86) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5837,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2670 u20 20),(R Z6594 u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3505,(R (R Z7164 u44 44) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7586 u118 118),Z88⟩,⟨(R u79 Z786 79),(R (R Z5134 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6067,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2992,(R Z6739 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z317 15),(R Z4060 u86 86),(R Z7771 u44 44),(R u15 Z317 15)⟩,⟨Z1235,(R Z5381 u86 86),Z1235,Z1235⟩,⟨Z2223,(R Z6254 u83 83),Z2223,Z2223⟩,⟨Z3197,Z6895,Z3197,Z3197⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4506,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1490,(R (R Z5613 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2516 49),Z6512,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3325,(R Z7064 u83 83),Z3325,Z3325⟩⟩,⟨⟨Z689,(R (R Z4845 u48 48) u112 112),Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5871 u48 48) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2755,(R Z6622 u118 118),Z2755,Z2755⟩,⟨Z3561,(R Z7322 u83 83),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3827,Z7629,(R Z162 u20 20)⟩,⟨Z937,(R Z5165 u106 106),Z937,Z937⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6094 u118 118),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z3051 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4178,(R Z7812 u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1285 u90 90),(R (R (R Z5427 u48 48) u90 90) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z6286 u83 83) u118 118),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R Z3227 u118 118),Z6936,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4652 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1507,(R (R Z5698 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2540 113),Z6536,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R Z7102 u44 44),Z3397,Z3397⟩⟩,⟨⟨Z710,Z4913,Z710,Z710⟩,⟨Z1783,(R (R Z5968 u68 68) u83 83),Z1783,Z1783⟩,⟨(R u127 Z2834 127),(R Z6668 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3602,(R (R Z7365 u44 44) u83 83),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7443,(R u65 Z21 65)⟩,⟨(R u15 Z734 15),(R Z5041 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1828,(R Z6015 u68 68),Z1828,Z1828⟩,⟨Z2912,Z6698,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R (R Z7724 u44 44) u116 116),(R u65 Z237 65)⟩,⟨(R u18 Z1081 18),(R (R Z5332 u86 86) u90 90),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2109,Z6132,Z2109,Z2109⟩,⟨(R u92 Z3110 92),(R Z6842 u68 68),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4310 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1371 92),(R Z5518 u90 90),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2344,Z6346,Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R Z6996 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u92 Z607 92),Z4726,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5779 u48 48) u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2609 49),Z6567,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3463,(R Z7140 u44 44),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3719,(R (R Z7481 u44 44) u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z752 79),(R Z5103 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1899 102),(R Z6040 u83 83),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2965,(R Z6720 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u102 Z282 102),(R Z3987 u86 86),(R Z7756 u116 116),(R u102 Z282 102)⟩,⟨(R u88 Z1158 88),(R (R Z5366 u86 86) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2154,(R Z6160 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3163 127),(R (R Z6877 u44 44) u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z475,Z4422,Z475,Z475⟩,⟨Z1464,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1464,Z1464⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6438 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3292 127),(R Z7031 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4791 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1629 u28 28),(R (R (R Z5847 u48 48) u106 106) u112 112),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2705 49),Z6606,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3521,(R Z7168 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R Z7594 u116 116),(R u1 Z92 1)⟩,⟨(R Z810 u112 112),Z5138,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1977,Z6078,Z1977,Z1977⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6744 u68 68),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4118,(R Z7787 u44 44),(R u79 Z331 79)⟩,⟨Z1241,(R (R Z5401 u86 86) u106 106),Z1241,Z1241⟩,⟨Z2235,(R Z6260 u83 83),Z2235,Z2235⟩,⟨Z3202,(R Z6899 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z513 15),Z4534,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1494,(R (R Z5647 u48 48) u112 112),Z1494,Z1494⟩,⟨(R u113 Z2527 113),Z6519,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,Z7069,Z3351,Z3351⟩⟩,⟨⟨Z694,(R (R Z4864 u48 48) u112 112),Z694,Z694⟩,⟨Z1712,Z5915,Z1712,Z1712⟩,⟨Z2771,Z6627,Z2771,Z2771⟩,⟨Z3572,(R Z7331 u83 83),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z194,Z3831,Z7688,Z194⟩,⟨(R (R Z941 u17 17) u20 20),(R Z5175 u106 106),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u104 Z2066 104),Z6099,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3062 127),(R Z6808 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4260 u86 86) u90 90),(R (R Z7834 u44 44) u116 116),(R u104 Z383 104)⟩,⟨Z1294,Z5456,Z1294,Z1294⟩,⟨Z2295,Z6298,Z2295,Z2295⟩,⟨(R u63 Z3233 63),(R Z6943 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4668 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1511,Z5709,Z1511,Z1511⟩,⟨(R u49 Z2544 49),Z6546,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,Z7106,Z3418,Z3418⟩⟩,⟨⟨Z714,(R Z4942 u86 86),Z714,Z714⟩,⟨Z1789,(R Z5980 u68 68),Z1789,Z1789⟩,⟨(R u127 Z2846 127),(R Z6674 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3616,(R (R (R Z7389 u44 44) u83 83) u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,Z7449,(R u65 Z25 65)⟩,⟨(R u15 Z739 15),(R (R Z5051 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1849 104),(R (R Z6020 u68 68) u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2927 49),(R (R Z6703 u116 116) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z247,Z3880,(R Z7728 u118 118),Z247⟩,⟨Z1086,(R (R Z5337 u86 86) u90 90),Z1086,Z1086⟩,⟨(R Z2130 u106 106),Z6139,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3124,(R (R Z6846 u68 68) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4356 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 Z1426 92),(R (R Z5525 u90 90) u106 106),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2354,Z6410,Z2354,Z2354⟩,⟨(R u127 Z3258 127),(R Z7004 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4735 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1553,Z5788,Z1553,Z1553⟩,⟨(R (R Z2645 u83 83) u116 116),Z6579,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3488,(R Z7149 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R Z7487 u116 116),(R u1 Z42 1)⟩,⟨Z758,(R (R (R Z5111 u48 48) u90 90) u112 112),Z758,Z758⟩,⟨Z1923,Z6051,Z1923,Z1923⟩,⟨Z2977,(R (R Z6726 u44 44) u68 68),Z2977,Z2977⟩⟩,⟨⟨(R Z294 u86 86),Z4010,(R (R Z7761 u44 44) u118 118),(R Z294 u86 86)⟩,⟨(R Z1181 u83 83),(R Z5372 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R Z2160 u44 44),Z6166,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3175,(R (R (R Z6881 u68 68) u116 116) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z481,(R (R Z4454 u48 48) u112 112),Z481,Z481⟩,⟨Z1470,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6446,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3316 u112 112),(R Z7035 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z669,(R Z4798 u86 86),Z669,Z669⟩,⟨(R u92 Z1645 92),(R (R Z5857 u48 48) u112 112),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u49 Z2717 49),(R Z6611 u44 44),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3536,(R Z7172 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R Z7602 u116 116),(R u1 Z104 1)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),Z5146,(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R u104 Z2004 104),(R Z6083 u44 44),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3018,(R (R Z6764 u68 68) u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),(R Z4134 u90 90),(R Z7791 u116 116),(R u79 Z343 79)⟩,⟨(R Z1257 u17 17),(R Z5410 u86 86),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2240,(R Z6272 u83 83),Z2240,Z2240⟩,⟨Z3213,(R Z6921 u83 83),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z524 15),Z4542,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1499,Z5658,Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6524 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,Z7078,Z3372,Z3372⟩⟩,⟨⟨Z702,(R (R Z4890 u48 48) u112 112),Z702,Z702⟩,⟨Z1736,(R Z5942 u116 116),Z1736,Z1736⟩,⟨(R Z2777 u38 38),(R Z6656 u44 44),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3578,(R Z7349 u83 83),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3849,Z7693,(R u1 Z201 1)⟩,⟨Z1037,(R (R Z5188 u48 48) u112 112),Z1037,Z1037⟩,⟨(R u104 Z2075 104),(R Z6108 u83 83),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3073,(R (R Z6815 u68 68) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4267 u86 86),Z7839,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u18 Z1305 18),Z5471,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2312,Z6318,Z2312,Z2312⟩,⟨(R u63 Z3238 63),Z6961,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z576,(R (R Z4680 u48 48) u112 112),Z576,Z576⟩,⟨Z1515,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1515,Z1515⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6551 u44 44),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3434,Z7124,Z3434,Z3434⟩⟩,⟨⟨Z718,(R (R Z4962 u48 48) u112 112),Z718,Z718⟩,⟨Z1800,(R Z5991 u68 68),Z1800,Z1800⟩,⟨(R u127 Z2852 127),(R (R Z6680 u44 44) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3620,(R (R Z7397 u83 83) u118 118),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,Z7435,(R u1 Z8 1)⟩,⟨Z723,(R (R Z4998 u48 48) u112 112),Z723,Z723⟩,⟨Z1813,(R Z6000 u68 68),Z1813,Z1813⟩,⟨(R Z2880 u40 40),(R Z6688 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R Z7702 u116 116),(R u1 Z213 1)⟩,⟨Z1063,(R Z5317 u86 86),Z1063,Z1063⟩,⟨Z2089,Z6119,Z2089,Z2089⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6831 u68 68),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4290 u86 86),(R Z7845 u44 44),(R u1 Z414 1)⟩,⟨Z1341,(R (R Z5505 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2328,Z6335,Z2328,Z2328⟩,⟨(R u63 Z3247 63),Z6982,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4710 u48 48) u112 112),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1520,(R (R Z5749 u48 48) u112 112),Z1520,Z1520⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6558 u116 116),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3452,Z7129,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,(R Z7459 u118 118),(R u65 Z30 65)⟩,⟨(R u79 Z745 79),(R (R Z5081 u86 86) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1886,(R Z6027 u68 68),Z1886,Z1886⟩,⟨(R u113 Z2946 113),(R Z6710 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z268,Z3885,(R Z7736 u44 44),Z268⟩,⟨(R Z1100 u24 24),(R (R (R Z5348 u48 48) u86 86) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2141,(R Z6151 u44 44),Z2141,Z2141⟩,⟨(R u63 Z3139 63),(R (R Z6858 u44 44) u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z459,(R Z4402 u90 90),Z459,Z459⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5535 u90 90) u106 106),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6420,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3265 63),Z7023,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4757,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5832 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2661,(R Z6590 u116 116),Z2661,Z2661⟩,⟨Z3496,(R Z7161 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R Z7583 u44 44),(R u65 Z68 65)⟩,⟨(R u15 Z764 15),Z5127,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1957 102),Z6063,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2987,(R Z6735 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z309 15),Z4042,(R (R Z7766 u116 116) u118 118),(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2217,(R Z6249 u83 83),Z2217,Z2217⟩,⟨Z3194,Z6888,Z3194,Z3194⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4498 u48 48) u112 112),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1481,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1481,Z1481⟩,⟨(R u49 Z2510 49),Z6503,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R Z7059 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z684,(R (R (R Z4822 u48 48) u90 90) u112 112),Z684,Z684⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5865 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6618 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3543,(R (R Z7305 u83 83) u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z148,Z3817,(R (R Z7624 u44 44) u116 116),Z148⟩,⟨Z934,(R (R Z5153 u48 48) u112 112),Z934,Z934⟩,⟨(R u104 Z2013 104),(R Z6090 u116 116),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3045 127),(R Z6783 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z364,(R (R Z4174 u48 48) u112 112),(R (R Z7809 u44 44) u116 116),Z364⟩,⟨Z1280,(R Z5419 u90 90),Z1280,Z1280⟩,⟨Z2288,(R Z6280 u83 83),Z2288,Z2288⟩,⟨(R Z3224 u118 118),(R (R Z6930 u83 83) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4634 u48 48) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1504,(R (R Z5668 u48 48) u112 112),Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z6531,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3393,Z7097,Z3393,Z3393⟩⟩,⟨⟨Z707,(R Z4905 u86 86),Z707,Z707⟩,⟨Z1765,(R Z5959 u68 68),Z1765,Z1765⟩,⟨(R u63 Z2815 63),(R Z6664 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3594,(R (R Z7357 u44 44) u83 83),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3645,Z7440,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z730 15),(R (R Z5017 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1818,(R (R Z6011 u44 44) u68 68),Z1818,Z1818⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6694 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R Z7720 u116 116),(R u65 Z227 65)⟩,⟨(R Z1072 u86 86),(R (R Z5328 u86 86) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2105,Z6128,Z2105,Z2105⟩,⟨(R u92 Z3101 92),(R (R Z6836 u68 68) u116 116),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4302 u86 86),(R (R Z7849 u116 116) u118 118),(R u1 Z424 1)⟩,⟨(R Z1364 u28 28),(R (R Z5514 u90 90) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2341,(R Z6340 u116 116),Z2341,Z2341⟩,⟨(R u127 Z3251 127),Z6991,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u92 Z601 92),(R (R Z4718 u48 48) u112 112),(R u92 Z601 92),(R u92 Z601 92)⟩,⟨Z1536,(R Z5773 u106 106),Z1536,Z1536⟩,⟨(R u49 Z2597 49),(R Z6563 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R Z7134 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3704,(R Z7477 u118 118),Z35⟩,⟨(R u79 Z749 79),Z5092,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1894 u38 38),Z6032,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2955 113),(R (R Z6715 u68 68) u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z3959 u48 48) u112 112),(R Z7745 u116 116),(R Z272 u38 38)⟩,⟨(R Z1150 u24 24),(R Z5361 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2145,Z6156,Z2145,Z2145⟩,⟨(R u127 Z3153 127),(R (R Z6874 u44 44) u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z471,(R Z4418 u90 90),Z471,Z471⟩,⟨(R u92 (R Z1443 u90 90) 92),(R (R (R Z5547 u48 48) u90 90) u112 112),(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,⟨(R u102 Z2383 102),Z6434,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3271 63),(R (R Z7028 u44 44) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4786 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1606,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1606,Z1606⟩,⟨(R Z2671 u20 20),(R Z6595 u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3506,(R (R Z7165 u44 44) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,Z7587,(R u1 Z89 1)⟩,⟨(R u79 Z787 79),Z5135,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6070,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3002,(R Z6740 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z318 15),(R Z4066 u90 90),(R Z7782 u44 44),(R u15 Z318 15)⟩,⟨Z1236,(R (R Z5390 u86 86) u106 106),Z1236,Z1236⟩,⟨Z2224,(R Z6255 u83 83),Z2224,Z2224⟩,⟨Z3199,(R Z6896 u44 44),Z3199,Z3199⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4510,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1491,(R (R Z5628 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6514 u44 44),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3326,(R (R Z7065 u83 83) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z690,(R (R Z4855 u48 48) u112 112),Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5872,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2757,(R Z6623 u118 118),Z2757,Z2757⟩,⟨Z3564,(R Z7323 u83 83),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3828,(R (R Z7630 u116 116) u118 118),(R Z164 u20 20)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z5168 u48 48) u112 112),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6095 u118 118),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z3056 127),(R (R Z6791 u68 68) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4186,(R (R Z7815 u116 116) u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1286 u90 90),(R Z5428 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2292 u106 106),(R (R Z6288 u83 83) u118 118),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3228 u118 118),Z6937,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1508,(R (R Z5702 u48 48) u112 112),Z1508,Z1508⟩,⟨Z2541,Z6538,Z2541,Z2541⟩,⟨Z3399,Z7103,Z3399,Z3399⟩⟩,⟨⟨Z711,(R (R Z4917 u48 48) u112 112),Z711,Z711⟩,⟨Z1786,(R Z5970 u68 68),Z1786,Z1786⟩,⟨(R u127 Z2837 127),Z6670,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3613,(R (R Z7368 u83 83) u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,Z7444,(R u65 Z22 65)⟩,⟨(R u15 Z735 15),(R (R Z5043 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1834,(R Z6016 u68 68),Z1834,Z1834⟩,⟨(R u49 Z2920 49),Z6699,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3876,(R (R Z7725 u44 44) u118 118),(R u65 Z238 65)⟩,⟨(R u18 Z1082 18),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2122,Z6135,Z2122,Z2122⟩,⟨(R u92 Z3113 92),(R (R Z6843 u44 44) u68 68),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4312 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1377 92),(R Z5520 u90 90),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2345,Z6347,Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R Z6998 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u92 Z610 92),Z4730,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1549 u90 90),(R (R Z5783 u48 48) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2610 49),Z6568,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,(R Z7142 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R Z7483 u116 116),(R u1 Z39 1)⟩,⟨(R u79 Z753 79),(R Z5104 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1905 102),Z6042,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2968,(R Z6721 u68 68),Z2968,Z2968⟩⟩,⟨⟨Z284,(R Z3994 u90 90),Z7758,Z284⟩,⟨(R u88 Z1159 88),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2155,(R Z6162 u118 118),Z2155,Z2155⟩,⟨(R u127 Z3164 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z476,Z4426,Z476,Z476⟩,⟨Z1465,(R Z5563 u90 90),Z1465,Z1465⟩,⟨Z2401,(R Z6440 u116 116),Z2401,Z2401⟩,⟨(R u127 Z3294 127),(R Z7032 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4792 u86 86) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z5848 u48 48) u106 106) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2706 49),Z6607,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,Z7169,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R Z7595 u118 118),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1989,Z6079,Z1989,Z1989⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6745 u68 68) u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4126 u86 86),(R (R Z7788 u44 44) u116 116),(R u79 Z335 79)⟩,⟨Z1242,(R (R Z5402 u86 86) u106 106),Z1242,Z1242⟩,⟨Z2236,(R Z6263 u83 83),Z2236,Z2236⟩,⟨Z3203,Z6900,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4538 u48 48) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1495,(R (R Z5648 u48 48) u112 112),Z1495,Z1495⟩,⟨(R u113 Z2528 113),Z6520,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,Z7071,Z3352,Z3352⟩⟩,⟨⟨Z695,Z4866,Z695,Z695⟩,⟨Z1726,(R Z5934 u44 44),Z1726,Z1726⟩,⟨(R Z2774 u38 38),Z6628,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3574,(R Z7343 u83 83),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3832,Z7689,(R u1 Z195 1)⟩,⟨Z1023,(R (R Z5179 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6100,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u127 Z3063 127),(R Z6809 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4262 u86 86),(R (R Z7835 u44 44) u118 118),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u18 Z1296 18),(R (R Z5460 u48 48) u112 112),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2300,Z6306,Z2300,Z2300⟩,⟨(R u63 Z3234 63),(R Z6944 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z562,(R Z4672 u106 106),Z562,Z562⟩,⟨Z1512,(R (R Z5713 u48 48) u112 112),Z1512,Z1512⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6547,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3420,Z7118,Z3420,Z3420⟩⟩,⟨⟨Z715,(R (R Z4945 u86 86) u106 106),Z715,Z715⟩,⟨Z1791,(R Z5986 u68 68),Z1791,Z1791⟩,⟨(R u127 Z2847 127),(R Z6675 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3617,(R (R (R Z7390 u44 44) u83 83) u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R Z7450 u116 116),(R u65 Z26 65)⟩,⟨(R u15 Z741 15),(R (R Z5052 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1855 104),(R (R Z6022 u68 68) u118 118),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2930 49),(R (R Z6704 u116 116) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z249,Z3881,Z7729,Z249⟩,⟨(R u18 Z1093 18),(R (R Z5339 u86 86) u90 90),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R Z2131 u106 106),Z6140,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3127 63),(R Z6847 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4370 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1427 92),(R (R (R Z5528 u48 48) u90 90) u112 112),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2355,Z6415,Z2355,Z2355⟩,⟨(R u127 Z3259 127),(R Z7006 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4737 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5817 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,(R Z6583 u44 44),Z2652,Z2652⟩,⟨Z3489,Z7151,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3739,(R Z7488 u118 118),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z759 15),(R Z5112 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6058,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2978,(R (R Z6728 u68 68) u116 116),Z2978,Z2978⟩⟩,⟨⟨Z300,Z4030,(R Z7762 u44 44),Z300⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5374 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2189,Z6168,Z2189,Z2189⟩,⟨Z3177,(R (R Z6882 u68 68) u116 116),Z3177,Z3177⟩⟩,⟨⟨Z483,(R (R Z4456 u48 48) u112 112),Z483,Z483⟩,⟨Z1471,(R Z5574 u90 90),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6448,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R Z7036 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z671,Z4803,Z671,Z671⟩,⟨(R u92 (R u88 Z1649 88) 92),(R (R Z5858 u48 48) u112 112),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u49 Z2719 49),(R Z6612 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3538,(R Z7296 u83 83),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,Z7604,(R u65 Z127 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),Z5147,(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨(R u104 Z2006 104),(R Z6084 u44 44),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3019 63),(R (R Z6766 u68 68) u83 83),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4138,Z7793,(R u79 Z344 79)⟩,⟨(R Z1259 u17 17),(R (R (R Z5412 u48 48) u86 86) u112 112),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2241,(R (R Z6274 u44 44) u83 83),Z2241,Z2241⟩,⟨Z3215,(R Z6922 u83 83),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z525 15),Z4550,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1500,(R (R Z5659 u48 48) u112 112),Z1500,Z1500⟩,⟨(R u113 Z2532 113),(R Z6526 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R Z7079 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z703,(R (R Z4894 u48 48) u112 112),Z703,Z703⟩,⟨(R Z1737 u38 38),(R Z5954 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2778 u38 38),Z6658,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3579,(R (R Z7350 u83 83) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3854,(R Z7694 u116 116),(R u1 Z206 1)⟩,⟨Z1038,(R (R Z5189 u48 48) u112 112),Z1038,Z1038⟩,⟨(R (R u104 Z2081 104) u112 112),Z6110,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3082,(R (R Z6816 u68 68) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4268 u86 86),(R (R Z7840 u116 116) u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u18 Z1306 18),(R (R Z5484 u48 48) u112 112),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2314,Z6320,Z2314,Z2314⟩,⟨(R u63 Z3239 63),Z6965,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z586 u28 28),(R (R Z4694 u48 48) u112 112),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1516,(R (R Z5739 u48 48) u112 112),Z1516,Z1516⟩,⟨(R u49 Z2549 49),(R Z6552 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3436,(R Z7125 u116 116),Z3436,Z3436⟩⟩,⟨⟨Z719,(R Z4967 u90 90),Z719,Z719⟩,⟨Z1808,(R Z5992 u68 68),Z1808,Z1808⟩,⟨Z2855,(R (R Z6682 u44 44) u118 118),Z2855,Z2855⟩,⟨Z3632,Z7412,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34395 ok34395)
