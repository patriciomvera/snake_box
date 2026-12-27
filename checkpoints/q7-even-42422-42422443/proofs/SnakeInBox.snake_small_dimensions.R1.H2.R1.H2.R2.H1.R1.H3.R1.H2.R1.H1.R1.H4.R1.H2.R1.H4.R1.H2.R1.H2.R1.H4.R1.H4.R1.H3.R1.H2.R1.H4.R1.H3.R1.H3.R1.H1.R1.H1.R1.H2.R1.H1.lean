import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s33224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 9003056024455457079316) (lf 57349)) (node (lf 6510092321) (lf 1080987066810892384) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125265038) (lf 8265006138411358617658) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712114419) (lf 134148203995196) (lf 16712114419) (lf 16712114419))) (node (node (lf 83572548509828) (lf 3539327) (lf 882796790993616934) (lf 83572548509828)) (node (lf 11289920815357227327522) (lf 95667712540696) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 67626072694859) (lf 1004400582565707784) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255266907) (lf 14966980700) (lf 8255266907) (lf 8255266907))) (node (node (lf 10403094675) (lf 1008895937198424092) (lf 891813887463702584) (lf 10403094675)) (node (lf 1116998273120780440) (lf 8265060165114212745244) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990851) (lf 81371108990996) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 747672308961034248) (lf 17249050873) (lf 17249050873))) (node (node (lf 10268876937) (lf 981891933365026870) (lf 1098986069003436100) (lf 10268876937)) (node (lf 56630687899719) (lf 14630469704) (lf 56630687899719) (lf 56630687899719)) (node (lf 13429788193594314408036) (lf 1098969576328912934) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162419) (lf 114359141695508) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1204359) (lf 3514795) (lf 101161244229668) (lf 1204359)) (node (lf 1368227) (lf 85771570872336) (lf 1368227) (lf 1368227)) (node (lf 1080987069898670224) (lf 9298167925027583557696) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147495) (lf 107758515617860) (lf 8121147495) (lf 8121147495))) (node (node (lf 1679499) (lf 107212047974416) (lf 134148203708458) (lf 1679499)) (node (lf 134702591025301) (lf 1116991673835913240) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605901) (lf 1004418174752014344) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727732019261) (lf 115461539594322) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1243008891927830532) (lf 12886237248) (lf 1098979471933669432) (lf 1243008891927830532)) (node (lf 68723839311931) (lf 113261375242286) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 107764957872164) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 936849886690082824) (lf 3326211) (lf 3326211))) (node (node (lf 12550627475) (lf 1008908582051905594) (lf 945870284513755210) (lf 12550627475)) (node (lf 57729259987013) (lf 138552290541646) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943823) (lf 105015306321970) (lf 16040943823) (lf 16040943823)) (node (lf 3178813) (lf 7453313349478921994260) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13221568645) (lf 3342701) (lf 1044942872669356068) (lf 13221568645)) (node (lf 819750800901554310) (lf 123154966773776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14161584277) (lf 1135043453861691464) (lf 14161584277) (lf 14161584277)) (node (lf 9150697582724241866934) (lf 1004418178912763974) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301723147) (lf 878301993096364056) (lf 1098976173398392882) (lf 5301723147)) (node (lf 101717107957927) (lf 95667980976156) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 747678908379611156) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 127550597431391) (lf 1056887) (lf 1056887))) (node (node (lf 1677910023) (lf 16107724912) (lf 115462680231996) (lf 1677910023)) (node (lf 1581121) (lf 16107602032) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 12818546724) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 882780301003620360) (lf 3326229) (lf 3326229))) (node (node (lf 87971467575444) (lf 119859854393416) (lf 1098993771758911570) (lf 87971467575444)) (node (lf 120410416455883) (lf 98967724032046) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194321) (lf 882810542673657912) (lf 16175194321) (lf 16175194321)) (node (lf 3342661) (lf 7453367392674450538516) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 127557308317732) (lf 13355901063)) (node (lf 11745419407) (lf 963849490866438160) (lf 11745419407) (lf 11745419407)) (node (lf 9076798001593970114710) (lf 12818571300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 111063492952138) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1224996691971784712) (lf 10940022812) (lf 882806686598266936) (lf 1224996691971784712)) (node (lf 1405189058732695606) (lf 864790094971142172) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 942183) (lf 891794096455729172) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 666607517815701512) (lf 2023647) (lf 2023647))) (node (node (lf 18143619751945) (lf 107215270084672) (lf 7748524331441874059332) (lf 18143619751945)) (node (lf 1630403) (lf 123157785346106) (lf 1630403) (lf 1630403)) (node (lf 136355549880550) (lf 882810541465698342) (lf 136355549880550) (lf 136355549880550)) (node (lf 3178789) (lf 1098992667415445512) (lf 3178789) (lf 3178789))) (node (node (lf 1826971) (lf 1008919579315667022) (lf 1099005860212736104) (lf 1826971)) (node (lf 13758980293) (lf 112162266251336) (lf 13758980293) (lf 13758980293)) (node (lf 16443662547) (lf 1098983324787834936) (lf 16443662547) (lf 16443662547)) (node (lf 3391821) (lf 8560199058696801173524) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548869) (lf 3539291) (lf 101158828195876) (lf 548869)) (node (lf 10805780625) (lf 1135030264486920288) (lf 10805780625) (lf 10805780625)) (node (lf 114912858316945) (lf 8265060181606887161914) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104933028069) (lf 1004411581708681284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2885902347) (lf 107214061027363) (lf 936856485773213734) (lf 2885902347)) (node (lf 100617462112403) (lf 105563317338136) (lf 100617462112403) (lf 100617462112403)) (node (lf 104576584825608357357895706) (lf 122604673794056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 13959528511) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 1134996726765027356) (lf 909828285973217336) (lf 14161207443)) (node (lf 33539064422427) (lf 8265123215508996046876) (lf 33539064422427) (lf 33539064422427)) (node (lf 7315726437) (lf 1099000914557960212) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 114358336438280) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416393353) (lf 1080971125167358006) (lf 114362497597510) (lf 12416393353)) (node (lf 98530627489893313900199942) (lf 16912449608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314358860) (lf 122608700391466) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3309875) (lf 6789149498030877360148) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1597579) (lf 3228003) (lf 107756703416356) (lf 1597579)) (node (lf 1315106069256880132) (lf 8043483056850111528976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033618214931) (lf 1008918473160097864) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798679) (lf 1044957722250641476) (lf 7986798679) (lf 7986798679))) (node (node (lf 1679505) (lf 981891930814890000) (lf 1044942872669356074) (lf 1679505)) (node (lf 1098979476296319124) (lf 8265006119719660945432) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555702301) (lf 1044940126038065160) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329235005) (lf 1099000918718709842) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537312403) (lf 1597512) (lf 107758314094652) (lf 10537312403)) (node (lf 1423205656265465914) (lf 131953073193006) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7986815079) (lf 108858027065380) (lf 7986815079) (lf 7986815079)) (node (lf 3260681) (lf 882780298319200264) (lf 3260681) (lf 3260681))) (node (node (lf 14698373275) (lf 1116999922454822970) (lf 1098992671844630602) (lf 14698373275)) (node (lf 1477237857281687620) (lf 136353804124246) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16040714415) (lf 891817741525762098) (lf 16040714415) (lf 16040714415)) (node (lf 3375425) (lf 8560117993903508357140) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3457393) (lf 114362497417252) (lf 1105927)) (node (lf 8486322024707295297670) (lf 783705504831881232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443285653) (lf 9298167931624653324364) (lf 16443285653) (lf 16443285653)) (node (lf 70926621122665) (lf 1044943972181205062) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892722831) (lf 107212584845336) (lf 8560172053591711318066) (lf 13892722831)) (node (lf 135802102669479) (lf 105563585773596) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 860285395295158292) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 1099005867393450088) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 16913031292) (lf 134154378182716) (lf 5838921751)) (node (lf 11806492703664705601592) (lf 105565330604086) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66527500755017) (lf 127550328922148) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490073) (lf 891787499184635912) (lf 3490073) (lf 3490073))) (node (node (lf 221199) (lf 138551552344136) (lf 127557308350568) (lf 221199)) (node (lf 8043708269824413548682) (lf 1116988373153153070) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1153054011731804368) (lf 1004411580903374904) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3260743) (lf 882786898073387028) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40133315338247) (lf 3506553) (lf 1044950569250865188) (lf 40133315338247)) (node (lf 1974447) (lf 1134986279256653840) (lf 1974447) (lf 1974447)) (node (lf 16711950551) (lf 122608834625599) (lf 16711950551) (lf 16711950551)) (node (lf 136905641238713) (lf 1044957722653294666) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14026940553) (lf 878301993364799516) (lf 1044936275599523896) (lf 14026940553)) (node (lf 136901614297269) (lf 1008905283047260188) (lf 136901614297269) (lf 136901614297269)) (node (lf 106994141370981130044981282) (lf 1004413777510744084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1827007) (lf 74769609555976) (lf 1827007) (lf 1827007))) (node (node (lf 10330428896601853558792) (lf 117660831875158) (lf 909834883042984004) (lf 10330428896601853558792)) (node (lf 55530505183301) (lf 12885491776) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315742795) (lf 1004413778718703654) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 9002956938666584981512) (lf 3309861) (lf 3309861))) (node (node (lf 1564815) (lf 1135020368882270286) (lf 1564815) (lf 1564815)) (node (lf 61028197556295) (lf 981896881033134156) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 122608834625596) (lf 16846315731) (lf 16846315731)) (node (lf 3457359) (lf 114359142154260) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548875) (lf 3293533) (lf 115454224187428) (lf 548875)) (node (lf 15100813457) (lf 1135039060579942512) (lf 15100813457) (lf 15100813457)) (node (lf 132506252353741) (lf 1008911876090298432) (lf 132506252353741) (lf 132506252353741)) (node (lf 136905641205941) (lf 114362363183167) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269899) (lf 734172510832263184) (lf 945847188461338662) (lf 1269899)) (node (lf 6863008549520194945170) (lf 119856968712216) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1126021967331868874) (lf 891817738707189768) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846250203) (lf 134154378797172) (lf 16846250203) (lf 16846250203))) (node (node (lf 7748434236364146507923) (lf 1474595) (lf 1044949475108126776) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 9298167905236374257692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 12818137124) (lf 7852630117) (lf 7852630117)) (node (lf 17248821441) (lf 1098953083654062088) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107144219) (lf 107214866546746) (lf 945864779573641286) (lf 6107144219)) (node (lf 127008023109831) (lf 123158993305676) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 115461539381290) (lf 7584210991) (lf 7584210991)) (node (lf 3506487) (lf 114359141744660) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 6174507044) (lf 1409359877)) (node (lf 56628540203047) (lf 12080775184) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470512453668770955282) (lf 963883575726948424) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130791) (lf 1098986074036666436) (lf 16712130791) (lf 16712130791))) (node (node (lf 1679517) (lf 1080971122617221136) (lf 114362765885482) (lf 1679517)) (node (lf 31339772796967) (lf 9298086838244058185752) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839366271999406604316) (lf 122604674187272) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 114852675792889672121417788) (lf 12818677852) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537345173) (lf 14362632278) (lf 108857825738812) (lf 10537345173)) (node (lf 532543) (lf 12483723322) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 122609103093796) (lf 16040927463) (lf 16040927463)) (node (lf 3440913) (lf 74772965195784) (lf 3440913) (lf 3440913))) (node (node (lf 33537319477269) (lf 1116998271643877440) (lf 1044946171204436042) (lf 33537319477269)) (node (lf 1663051) (lf 136354072559706) (lf 1663051) (lf 1663051)) (node (lf 70926084186217) (lf 1044940128856637490) (lf 70926084186217) (lf 70926084186217)) (node (lf 3506497) (lf 909808493555843092) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3424627) (lf 114362765885476) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 9297978747454954586128) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 47834326425623) (lf 9298140915524447191126) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943288) (lf 1098987173548294214) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892706439) (lf 963859940656201752) (lf 9002920932959310135346) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 117658213859356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 1004403881905946644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 666607514057605128) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 918841538044854318) (lf 1098993765584617532) (lf 12282159251)) (node (lf 12953526433) (lf 119858981978166) (lf 12953526433) (lf 12953526433)) (node (lf 13282196226605860044900) (lf 14966161444) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440925) (lf 909801897694150664) (lf 3440925) (lf 3440925))) (node (node (lf 1319067) (lf 981896882039767116) (lf 115455969427538) (lf 1319067)) (node (lf 1679437) (lf 1135007173736103990) (lf 1679437) (lf 1679437)) (node (lf 7852679219) (lf 945860937456959544) (lf 7852679219) (lf 7852679219)) (node (lf 3424585) (lf 7748524305053594992660) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9739988966106397196292) (lf 3375485) (lf 7248511012) (lf 9739988966106397196292)) (node (lf 1974417) (lf 85772107743256) (lf 1974417) (lf 1974417)) (node (lf 1843353) (lf 1004384089891045384) (lf 1843353) (lf 1843353)) (node (lf 16712016057) (lf 1098989372571549770) (lf 16712016057) (lf 16712016057))) (node (node (lf 1204243) (lf 107212853280796) (lf 7453367412465659838520) (lf 1204243)) (node (lf 106115288703129) (lf 9150422815860589019164) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876163) (lf 945860935041040404) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 891787497707962376) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715094462613) (lf 131953476264048) (lf 1044949475913433156) (lf 101715094462613)) (node (lf 97926681079912863791333380) (lf 119859653066816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943819) (lf 105014501277734) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 1044909887589253128) (lf 3309863) (lf 3309863))) (node (node (lf 2214830097) (lf 1080981571400237142) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339913230) (lf 1008926175378800730) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867123) (lf 122609640030268) (lf 68727597867123) (lf 68727597867123)) (node (lf 3195219) (lf 945837291782946836) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 101159096746020) (lf 1204357)) (node (lf 303139) (lf 6715299469142098378768) (lf 303139) (lf 303139)) (node (lf 1080987069898670284) (lf 8265060184905422045248) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16443547829) (lf 945863686705791044) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537279627) (lf 107214464483344) (lf 882806686598234154) (lf 10537279627)) (node (lf 8929061901273685835922) (lf 138548666662936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 114362028195848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 115455097012306) (lf 2072701) (lf 2072701))) (node (node (lf 10182728842672787832836) (lf 12215148598) (lf 1044936275599786040) (lf 10182728842672787832836)) (node (lf 137451705688242) (lf 102266258800686) (lf 137451705688242) (lf 137451705688242)) (node (lf 7852564517) (lf 105015708942372) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 9002812823478508863496) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 927848738104918074) (lf 108858899660870) (lf 10537361555)) (node (lf 963883583311200390) (lf 119860592590926) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194347) (lf 7248535594) (lf 16175194347) (lf 16175194347)) (node (lf 3309881) (lf 9002812830075578630164) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 891820483057057828) (lf 4630683653)) (node (lf 100617059360903) (lf 9664266256) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 1135026961187029064) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 114362497622086) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973575) (lf 10939990040) (lf 7248511018) (lf 1140973575)) (node (lf 65424633258023) (lf 9298140881439586730008) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 105013292859412) (lf 794719) (lf 794719)) (node (lf 140754468946164) (lf 134153237332060) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12147990677) (lf 14631329882) (lf 111056849027132) (lf 12147990677)) (node (lf 1581247) (lf 13825900622) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 115461539381284) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 7453367386077380771848) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736280084) (lf 113254932742179) (lf 9003056054142271029322) (lf 85837127663781805736280084)) (node (lf 99740291233317385855918146) (lf 138553498501216) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657395039200723048) (lf 1098983324385181746) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3195205) (lf 1044916484390223892) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 3277173) (lf 111057922768932) (lf 13355786375)) (node (lf 61026049810471) (lf 8265006115321614434320) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248573974) (lf 9298239996915272777818) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710125199416) (lf 122609506795594) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1224996691971784712) (lf 1080953530968047640) (lf 97863783383090) (lf 1224996691971784712)) (node (lf 66524816023607) (lf 136349911810076) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564843680) (lf 882810540257738772) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2056431) (lf 7305577260705321746440) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 127550597431356) (lf 14429905047)) (node (lf 581699) (lf 138550679928886) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 860285396503117862) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440927) (lf 945870280084570120) (lf 3440927) (lf 3440927))) (node (node (lf 1826977) (lf 1117004870861127756) (lf 1098993765584830546) (lf 1826977)) (node (lf 59929625468997) (lf 105565196451904) (lf 59929625468997) (lf 59929625468997)) (node (lf 7718199347) (lf 1044940129259290680) (lf 7718199347) (lf 7718199347)) (node (lf 3244363) (lf 9002902902068126203924) (lf 3244363) (lf 3244363)))) (node (node (node (lf 684626317392527492) (lf 3383707) (lf 801731997163995174) (lf 684626317392527492)) (node (lf 63225878470707) (lf 8043483061248158040088) (lf 63225878470707) (lf 63225878470707)) (node (lf 1794139) (lf 747672311309844488) (lf 1794139) (lf 1794139)) (node (lf 8389615723) (lf 115462681124946) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570207763) (lf 927848736091652124) (lf 8560172056890246201400) (lf 5570207763)) (node (lf 864792845495992472) (lf 981870486714122268) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1892547) (lf 81370236551188) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 74772964999176) (lf 8658034753) (lf 8658034753))) (node (node (lf 88520954912905) (lf 107214598111286) (lf 1044942872669552708) (lf 88520954912905)) (node (lf 13758931077) (lf 138551351017536) (lf 13758931077) (lf 13758931077)) (node (lf 68726792478797) (lf 105014501408806) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359023) (lf 81367887282196) (lf 3359023) (lf 3359023))) (node (node (lf 4362346521) (lf 1008926176385433690) (lf 4362346521) (lf 4362346521)) (node (lf 114912858267791) (lf 7527136373262611120182) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675405039932162148) (lf 127558314950716) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3342675) (lf 1044916484390486036) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 1098959680724369428) (lf 90117)) (node (lf 10805813401) (lf 1080987068958376032) (lf 10805813401) (lf 10805813401)) (node (lf 8781650092016033906830) (lf 9150449853951027707962) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 134155384815676) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1138699) (lf 89619861889040) (lf 909818389160493094) (lf 1138699)) (node (lf 11289920813158002606098) (lf 12080840728) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 50033349713947) (lf 860288693024784392) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255135803) (lf 127557309030504) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 1008913529384468508) (lf 8560181064089500958776) (lf 12013707411)) (node (lf 1116998273120764056) (lf 9298077833243826683932) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1597603) (lf 122605479493652) (lf 1597603) (lf 1597603)) (node (lf 17249050865) (lf 8560036922513145774088) (lf 17249050865) (lf 17249050865))) (node (node (lf 12416393365) (lf 1008906383028650038) (lf 909835982554611782) (lf 12416393365)) (node (lf 47833655336967) (lf 15033172040) (lf 47833655336967) (lf 47833655336967)) (node (lf 13429734148749317144652) (lf 1099000915765919782) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3195187) (lf 81370034765844) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597575) (lf 3539297) (lf 1044936275599491108) (lf 1597575)) (node (lf 1466531) (lf 6862891436130552741904) (lf 1466531) (lf 1466531)) (node (lf 1080987069898653840) (lf 9298276011418640646208) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147479) (lf 122608700588100) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187973) (lf 918841536031588368) (lf 891820483057057834) (lf 1187973)) (node (lf 101167217918100) (lf 1135006072345427992) (lf 101167217918100) (lf 101167217918100)) (node (lf 51133398229021) (lf 105012488011784) (lf 51133398229021) (lf 51133398229021)) (node (lf 70926889558125) (lf 115455969452114) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 86321931657363) (lf 13087801408) (lf 891820483057057852) (lf 86321931657363)) (node (lf 68723570860061) (lf 117659421818926) (lf 68723570860061) (lf 68723570860061)) (node (lf 134155989721284) (lf 107758515421220) (lf 134155989721284) (lf 134155989721284)) (node (lf 3482023) (lf 828737104401334280) (lf 3482023) (lf 3482023))) (node (node (lf 14698111123) (lf 1008913531397734458) (lf 114362766032970) (lf 14698111123)) (node (lf 40136939708425) (lf 119861129461846) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 122607492366386) (lf 16040943791) (lf 16040943791)) (node (lf 3244349) (lf 936849887495389204) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1220741) (lf 3285391) (lf 107759387836452) (lf 1220741)) (node (lf 1035927981531652258) (lf 131951059927056) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 2007237) (lf 8265123241897275113548) (lf 2007237) (lf 2007237)) (node (lf 2039929) (lf 108858027245638) (lf 2039929) (lf 2039929))) (node (node (lf 3154239495) (lf 878304192119652376) (lf 7305793456577180106802) (lf 3154239495)) (node (lf 101717107957911) (lf 12080873500) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 1004393986301149204) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 127558314983528) (lf 1056879) (lf 1056879))) (node (node (lf 3691192343) (lf 16644333688) (lf 13959397436) (lf 3691192343)) (node (lf 35738222010401) (lf 16644472952) (lf 35738222010401) (lf 35738222010401)) (node (lf 9076870068535266164902) (lf 6376095780) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375385) (lf 7453376393276635529224) (lf 3375385) (lf 3375385))) (node (node (lf 270359) (lf 123158389325896) (lf 127557308317788) (lf 270359)) (node (lf 129206509478091) (lf 918833291707645998) (lf 129206509478091) (lf 129206509478091)) (node (lf 17248952553) (lf 882806688410271800) (lf 17248952553) (lf 17248952553)) (node (lf 3162439) (lf 936856484565254164) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13959528484) (lf 13356032135)) (node (lf 1071961176664227982) (lf 981863889644355600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843415) (lf 122606687084582) (lf 1843415) (lf 1843415)) (node (lf 16712130745) (lf 111057050501194) (lf 16712130745) (lf 16712130745))) (node (node (lf 149535729000456) (lf 13087506460) (lf 891813885987225656) (lf 149535729000456)) (node (lf 1405189058732695576) (lf 98966516072476) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 843843) (lf 1004411578487455764) (lf 843843) (lf 843843)) (node (lf 2023615) (lf 8559955857719852957704) (lf 2023615) (lf 2023615))) (node (node (lf 31337759285257) (lf 13087703112) (lf 891820484533469252) (lf 31337759285257)) (node (lf 1663171) (lf 131953878499386) (lf 1663171) (lf 1663171)) (node (lf 136355549880548) (lf 882796792805621798) (lf 136355549880548) (lf 136355549880548)) (node (lf 3195173) (lf 945830694713180168) (lf 3195173) (lf 3195173))) (node (node (lf 1237135) (lf 1080977171206242382) (lf 1237135) (lf 1237135)) (node (lf 14027432133) (lf 123157382692936) (lf 14027432133) (lf 14027432133)) (node (lf 16443662515) (lf 1099000916973879352) (lf 16443662515) (lf 16443662515)) (node (lf 3359055) (lf 909808495837659156) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 90119) (lf 3178845) (lf 4026875940) (lf 90119)) (node (lf 12953329817) (lf 1117024659922944112) (lf 12953329817) (lf 12953329817)) (node (lf 132506252353743) (lf 9298167921729048674362) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980582645) (lf 909834889686761540) (lf 16980582645) (lf 16980582645))) (node (node (lf 5033385995) (lf 112161125400643) (lf 936857585284857894) (lf 5033385995)) (node (lf 102816485367955) (lf 10201137176) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410684874907) (lf 882810539452432392) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 13960208492) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 1135014318951071772) (lf 909828287046959160) (lf 12013756563)) (node (lf 32439015923739) (lf 8855419025868775440412) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852597349) (lf 105014500835364) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 74772965048328) (lf 17249018081) (lf 17249018081))) (node (node (lf 6789122479188201341064) (lf 1116999922186387510) (lf 1044949476047650886) (lf 6789122479188201341064)) (node (lf 98531217785703672605851654) (lf 113263388508236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 108864469516330) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 747678908178284564) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597587) (lf 3260771) (lf 108856349261860) (lf 1597587)) (node (lf 1315106069256880132) (lf 8264843985735028801552) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12470512453668972421186) (lf 1080976068271767624) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986798647) (lf 107764958199876) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286277) (lf 1008895936393117712) (lf 114362497417258) (lf 1286277)) (node (lf 134152566751380) (lf 9298023787849274884120) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725987057693) (lf 1044909887320743944) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 127556167467100) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12147925139) (lf 13691543628) (lf 1044942872669356092) (lf 12147925139)) (node (lf 1423205656064114716) (lf 136351119769646) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047274567) (lf 122608834625572) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 891787497708158984) (lf 3293449) (lf 3293449))) (node (node (lf 8043618171440365453450) (lf 1135009371618508858) (lf 945866978596896842) (lf 8043618171440365453450)) (node (lf 1477220814650114056) (lf 138552827412566) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8855513644349823500462) (lf 1004411580500721714) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408193) (lf 828743702544842772) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 945864778902454308) (lf 1006706695)) (node (lf 32438747488267) (lf 819754097892048912) (lf 32438747488267) (lf 32438747488267)) (node (lf 134154513055892) (lf 8265105228598277226574) (lf 134154513055892) (lf 134154513055892)) (node (lf 70926621122617) (lf 108864469827654) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 11745222795) (lf 918823944382414872) (lf 9002893911361545863218) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 10469572636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585337444088922204) (lf 801722103908155412) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457138689183988937637950) (lf 134153237332076) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893331) (lf 878301994572759086) (lf 115454895603772) (lf 10268893331)) (node (lf 96718788228421268288241696) (lf 12214403126) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500738633) (lf 127558314950692) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522841) (lf 891787500258377736) (lf 3522841) (lf 3522841))) (node (node (lf 188431) (lf 927853686511222860) (lf 1099005866386817128) (lf 188431)) (node (lf 8634004080183119200394) (lf 837769598329110582) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990771) (lf 1004413779926663224) (lf 1990771) (lf 1990771)) (node (lf 3293511) (lf 9002893894868871446548) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133852209159) (lf 3539321) (lf 115455969345572) (lf 40133852209159)) (node (lf 16174669969) (lf 8265123208911926280208) (lf 16174669969) (lf 16174669969)) (node (lf 15101255833) (lf 127556167467103) (lf 15101255833) (lf 15101255833)) (node (lf 16712114361) (lf 111063493083210) (lf 16712114361) (lf 16712114361))) (node (node (lf 1319057) (lf 837759151358033948) (lf 101162318004280) (lf 1319057)) (node (lf 106115288719513) (lf 1135006072613863452) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892581) (lf 114362028294164) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 828737101985251336) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330428900450345598984) (lf 119858848358490) (lf 8560199085085080240196) (lf 10330428900450345598984)) (node (lf 42336097181701) (lf 112163071557696) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315742763) (lf 945860936248999974) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 1044909887320719368) (lf 3326245) (lf 3326245))) (node (node (lf 8191210140627507527822) (lf 981902379597906006) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 43435743043599) (lf 1008918478797406284) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315699) (lf 13960208444) (lf 16846315699) (lf 16846315699)) (node (lf 3490127) (lf 1044949472692207636) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342685) (lf 6174359588) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 1135043458626453624) (lf 15101075617) (lf 15101075617)) (node (lf 123709085556881) (lf 1116998268757803072) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712114357) (lf 114362364190788) (lf 16712114357) (lf 16712114357))) (node (node (lf 1663115) (lf 878287698908119056) (lf 1098969576328888358) (lf 1663115)) (node (lf 8929061901273753084066) (lf 123155503644696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 999919527894007962) (lf 1004411577682149384) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846250171) (lf 134154378182751) (lf 16846250171) (lf 16846250171))) (node (node (lf 1220629) (lf 1474723) (lf 114361558204472) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 9298239962830412316700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 14965620772) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 7231925392399170682888) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 918836589504331834) (lf 8560235114981610897478) (lf 3959644179)) (node (lf 118211393151111) (lf 131955086458956) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960527) (lf 12818546730) (lf 7449960527) (lf 7449960527)) (node (lf 3522871) (lf 1044916484390076436) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 127550328635428) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 100065222246416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698602707) (lf 1008919572671742024) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 1098986069003329604) (lf 16712130775) (lf 16712130775))) (node (node (lf 918820095555354756) (lf 1116999919636250640) (lf 13959397418) (lf 918820095555354756)) (node (lf 31339772796951) (lf 9298122867041077215256) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492374438441861148) (lf 1098983321566609416) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792886373586534460) (lf 7248535644) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268876933) (lf 14362001475) (lf 1044943972181000252) (lf 10268876933)) (node (lf 516155) (lf 12886376512) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 13960208420) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 1044909887320457224) (lf 3457297) (lf 3457297))) (node (node (lf 51131384569877) (lf 1116999922857476160) (lf 111057922916426) (lf 51131384569877)) (node (lf 50033081294923) (lf 138553095848026) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323242088) (lf 105015306715186) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3522881) (lf 114359141892116) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 3178869) (lf 945866977925742628) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 7084387473004291375120) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248672326) (lf 9298167937122211463254) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710259515448) (lf 1098987168514957382) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892968591) (lf 963877532842246168) (lf 1044949474705473586) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 119857237147676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337444088922144) (lf 81368088805396) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105567) (lf 6789068426640514777096) (lf 2105567) (lf 2105567))) (node (node (lf 14429642899) (lf 927848737299611694) (lf 127550328897596) (lf 14429642899)) (node (lf 1153027620231119008) (lf 123157516910646) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282160193960349040712) (lf 134153237332004) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473693) (lf 8560199052099731406856) (lf 3473693) (lf 3473693))) (node (node (lf 1319063) (lf 1008918477656555596) (lf 1098993765584699474) (lf 1319063)) (node (lf 51132458688581) (lf 102266661568570) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986896979) (lf 945857083193573432) (lf 7986896979) (lf 7986896979)) (node (lf 3539273) (lf 891794096254402580) (lf 3539273) (lf 3539273)))) (node (node (node (lf 9740205138888510980100) (lf 3391869) (lf 134148203970596) (lf 9740205138888510980100)) (node (lf 16174817425) (lf 810733705034432536) (lf 16174817425) (lf 16174817425)) (node (lf 2039961) (lf 105012487553032) (lf 2039961) (lf 2039961)) (node (lf 9445854497302812360888) (lf 1098989367538212938) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1543675923) (lf 918823944650850332) (lf 936856486981173304) (lf 1543675923)) (node (lf 136902151184565) (lf 8265006121918684200988) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876131) (lf 945837291984273428) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 909801896485879816) (lf 8658067521) (lf 8658067521))) (node (node (lf 10268893333) (lf 131954483036272) (lf 114362363510852) (lf 10268893333)) (node (lf 11953940559313576148996) (lf 123158187999296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250187) (lf 91265841201190) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 9003056017858387312648) (lf 3162411) (lf 3162411))) (node (node (lf 4362346525) (lf 1117010368419266646) (lf 4362346525) (lf 4362346525)) (node (lf 114912858300615) (lf 1135026964945403994) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867109) (lf 6174531644) (lf 68727597867109) (lf 68727597867109)) (node (lf 3227987) (lf 8560235087493820203028) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 882806686598234148) (lf 1335429)) (node (lf 319523) (lf 7084234350616960499728) (lf 319523) (lf 319523)) (node (lf 1008921229322190992) (lf 9298077853035035983936) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9298276040563618513076) (lf 945863680263340100) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1187979) (lf 878301992559493136) (lf 114361557778474) (lf 1187979)) (node (lf 101716973740181) (lf 819754098428919832) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555817037) (lf 122609506254856) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732084845) (lf 1044950575089516626) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1243008891927830546) (lf 13087719478) (lf 101162318266424) (lf 1243008891927830546)) (node (lf 1126004372998078618) (lf 105564793733166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778560549) (lf 122607894986788) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 828737102253850632) (lf 3285391) (lf 3285391))) (node (node (lf 10537361547) (lf 963877535123947578) (lf 1098987168514932806) (lf 10537361547)) (node (lf 1035941177349128326) (lf 123159127523406) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194343) (lf 134153237332010) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 828743699323617300) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 909834881834975268) (lf 4630814725)) (node (lf 127005875364007) (lf 112159850332176) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728709) (lf 1117015860944044104) (lf 1728709) (lf 1728709)) (node (lf 16577781975) (lf 122609506762822) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154255887) (lf 13087473688) (lf 7231952437086679138354) (lf 3154255887)) (node (lf 65424633258007) (lf 9150593950447406153752) (lf 65424633258007) (lf 65424633258007)) (node (lf 778331) (lf 81370236092436) (lf 778331) (lf 778331)) (node (lf 17181942010) (lf 134148203995228) (lf 17181942010) (lf 17181942010))) (node (node (lf 12147925125) (lf 15033720928) (lf 1044946171204288572) (lf 12147925125)) (node (lf 1564859) (lf 14362771542) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 115455096930340) (lf 16040911015) (lf 16040911015)) (node (lf 3195157) (lf 936856483759947784) (lf 3195157) (lf 3195157))) (node (node (lf 10478164998020239958042) (lf 113254932742211) (lf 115462680313938) (lf 10478164998020239958042)) (node (lf 99740291179273090748661770) (lf 136355548954736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200706664) (lf 1098976173398679602) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3227973) (lf 81371108704276) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 1098989367538040868) (lf 11208351879)) (node (lf 61026049810447) (lf 9298023783451228373008) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430134471) (lf 9298240000213807661152) (lf 14430134471) (lf 14430134471)) (node (lf 136905775554793) (lf 945866977925742655) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224996691971784712) (lf 1080971123154092056) (lf 1098976173398655026) (lf 1224996691971784712)) (node (lf 66524279136281) (lf 138548935098396) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 882786897200971796) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 7453151213295266594824) (lf 2056415) (lf 2056415))) (node (node (lf 7896026202252887867526) (lf 1116999921649516590) (lf 134148204101692) (lf 7896026202252887867526)) (node (lf 614467) (lf 105565599039546) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 1004400584578973734) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473695) (lf 114358336847880) (lf 3473695) (lf 3473695))) (node (node (lf 1269911) (lf 1135019269370642508) (lf 127550597431388) (lf 1269911)) (node (lf 12249124504285601153092) (lf 918839889180065856) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 111830139851395719213236274) (lf 1044936275599810616) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3260747) (lf 936859783100186644) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79174032212100) (lf 3441023) (lf 9002812839971183280166) (lf 79174032212100)) (node (lf 63225610002451) (lf 8264843990133075312664) (lf 63225610002451) (lf 63225610002451)) (node (lf 51133398278219) (lf 1004393985495842824) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 115462680338514) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570224147) (lf 963877533110681628) (lf 882806689282687032) (lf 5570224147)) (node (lf 1116998273120780468) (lf 1008892084880998428) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892515) (lf 1044940126843371540) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 1044909887320260616) (lf 8657969249) (lf 8657969249))) (node (node (lf 101715631349909) (lf 918841538581725238) (lf 107759388033092) (lf 101715631349909)) (node (lf 1026932878448541828) (lf 13690830920) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68727060930637) (lf 91266713640998) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457327) (lf 882786895388770324) (lf 3457327) (lf 3457327))) (node (node (lf 6509830169) (lf 1080983770423492698) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092566125297862) (lf 9298023804341949300790) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1675407238955417700) (lf 7248535612) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3359063) (lf 81371108966420) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 91263491948580) (lf 155653)) (node (lf 12953329821) (lf 1117015863829921888) (lf 12953329821) (lf 12953329821)) (node (lf 123709085573325) (lf 981886979388538938) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980549875) (lf 891820491177246788) (lf 16980549875) (lf 16980549875))) (node (node (lf 2885804043) (lf 89620667195420) (lf 114360349851686) (lf 2885804043)) (node (lf 11289920815357025861650) (lf 100065759117336) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626072629275) (lf 1004403881100640264) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599027) (lf 127557308317791) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161191059) (lf 1080971123422527516) (lf 891813888537444408) (lf 14161191059)) (node (lf 1531963) (lf 9298086840443081441308) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 1098983322371915796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 882780298319052808) (lf 17249050849) (lf 17249050849))) (node (node (lf 101715631349897) (lf 1008913531129298998) (lf 8560199086184591867974) (lf 101715631349897)) (node (lf 56630687883271) (lf 16107044936) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788193594314408012) (lf 107764957872170) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3227955) (lf 81371108507668) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1204363) (lf 3162467) (lf 101162317971492) (lf 1204363)) (node (lf 160531180961796) (lf 7084252365015470014480) (lf 160531180961796) (lf 160531180961796)) (node (lf 1728595) (lf 963882476215304264) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1044942878508122180) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286289) (lf 927848735286345744) (lf 114362363183146) (lf 1286289)) (node (lf 134152768102578) (lf 6863008534118911098904) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725718605853) (lf 74773166784520) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 122609640243282) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268876947) (lf 589859) (lf 909834881834975292) (lf 10268876947)) (node (lf 68723839311901) (lf 119858445107246) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 122608700391460) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 8560117987306438590472) (lf 3178761) (lf 3178761))) (node (node (lf 12550627467) (lf 1080966176089964602) (lf 1044949476316086346) (lf 12550627467)) (node (lf 57729259986953) (lf 123159664394326) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 882810542271004722) (lf 16040911055) (lf 16040911055)) (node (lf 3277117) (lf 7748461254658811691028) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1613957) (lf 3375473) (lf 1098986069003108388) (lf 1613957)) (node (lf 1035923583015338118) (lf 136349106503696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613973) (lf 9298140910026889052236) (lf 1613973) (lf 1613973)) (node (lf 66528440393833) (lf 122608834805830) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5301985295) (lf 864780748853870616) (lf 936856486578520114) (lf 5301985295)) (node (lf 135802102669491) (lf 100066027552796) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 105013292908564) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 1099005865245966440) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 16644595832) (lf 127557308317756) (lf 5838675991)) (node (lf 70922862567481) (lf 16912908412) (lf 70922862567481) (lf 70922862567481)) (node (lf 1908841) (lf 14966030372) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 936857583271591944) (lf 3424537) (lf 3424537))) (node (node (lf 270351) (lf 131954482479176) (lf 13959528540) (lf 270351)) (node (lf 113813212455051) (lf 9297978763947629002798) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175145169) (lf 1004410481391730744) (lf 16175145169) (lf 16175145169)) (node (lf 3211591) (lf 882786896999645204) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 134154378182692) (lf 7305658333200028598407)) (node (lf 1581231) (lf 1008885487811231760) (lf 1581231) (lf 1581231)) (node (lf 2040023) (lf 105015709261880) (lf 2040023) (lf 2040023)) (node (lf 141303956283625) (lf 122609103241290) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1187983) (lf 878297595318222876) (lf 114361557811256) (lf 1187983)) (node (lf 106115288719541) (lf 918833290499686428) (lf 106115288719541) (lf 106115288719541)) (node (lf 843811) (lf 909832138022010900) (lf 843811) (lf 843811)) (node (lf 1958111) (lf 666607518889443336) (lf 1958111) (lf 1958111))) (node (node (lf 10330320810210796666888) (lf 112162266964044) (lf 891820485607211076) (lf 10330320810210796666888)) (node (lf 1728707) (lf 136351925076026) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1004410480183771174) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 8560235080896750436360) (lf 3227941) (lf 3227941))) (node (node (lf 1564823) (lf 1080977173353726030) (lf 1564823) (lf 1564823)) (node (lf 114362968260804) (lf 131953475846216) (lf 114362968260804) (lf 114362968260804)) (node (lf 16577880275) (lf 107764957872188) (lf 16577880275) (lf 16577880275)) (node (lf 3408207) (lf 9002920916466635718676) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 155655) (lf 3244381) (lf 111055640805412) (lf 155655)) (node (lf 15100813465) (lf 1117024662070427760) (lf 15100813465) (lf 15100813465)) (node (lf 123709085573265) (lf 9298276008120105762874) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104933028021) (lf 909834883244310596) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5033517067) (lf 113262784528419) (lf 114360350113830) (lf 5033517067)) (node (lf 133603213615283) (lf 112160387203096) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003407855771) (lf 882780300131205128) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 13959528543) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 11678277678) (lf 945870283305795640) (lf 14161240211)) (node (lf 67623924949035) (lf 9298140883638609985564) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258181) (lf 91265840758820) (lf 7047258181) (lf 7047258181)) (node (lf 17249018049) (lf 1044909887320309768) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 114362497728582) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 117661435084876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211051) (lf 122608834625578) (lf 7584211051) (lf 7584211051)) (node (lf 3359031) (lf 9002758786880050085908) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 111055640952868) (lf 7158066364012550996100)) (node (lf 1315106069256880132) (lf 9297861653864642740240) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12470404365078690807826) (lf 1117004865827602504) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986667575) (lf 107759388057668) (lf 7986667575) (lf 7986667575))) (node (node (lf 13758603397) (lf 1008913528579162128) (lf 108857825738794) (lf 13758603397)) (node (lf 134152768102548) (lf 927825091357114392) (lf 134152768102548) (lf 134152768102548)) (node (lf 68725718491165) (lf 105012488142856) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658419804) (lf 127550328922204) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86321931657349) (lf 13825761358) (lf 107759387836476) (lf 86321931657349)) (node (lf 1423205656265465884) (lf 138550143057966) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047274535) (lf 111063492804644) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 909801896486076424) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 1008911880586788928) (lf 8560235117180634153034) (lf 1286173)) (node (lf 1477237857281687560) (lf 123159932829786) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1974385) (lf 945860937054306354) (lf 1974385) (lf 1974385)) (node (lf 3440961) (lf 882786895388966932) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 3506545) (lf 108857825738788) (lf 2617319431)) (node (lf 58827831894059) (lf 98965710766096) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761367) (lf 9298140911126400680014) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 108858899685446) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706443) (lf 918841536568459288) (lf 8560181060790966075442) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 112160655638556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348640) (lf 1004400583371014164) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105595) (lf 134148204101727) (lf 2105595) (lf 2105595))) (node (node (lf 10268893319) (lf 878304193596047406) (lf 1044950569250865212) (lf 10268893319)) (node (lf 11806492703664705601568) (lf 112162400469046) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642313) (lf 12818677796) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375389) (lf 936859782294880264) (lf 3375389) (lf 3375389))) (node (node (lf 516119) (lf 963882481382768716) (lf 134154378182764) (lf 516119)) (node (lf 8634058123378647646346) (lf 864791196093382710) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255348851) (lf 114362028589112) (lf 8255348851) (lf 8255348851)) (node (lf 3342663) (lf 7453376399873705295892) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 1098993765584617508) (lf 13745036271621)) (node (lf 1581201) (lf 9298140877041540218896) (lf 1581201) (lf 1581201)) (node (lf 16711868569) (lf 860268901815189512) (lf 16711868569) (lf 16711868569)) (node (lf 17249018089) (lf 111057922941002) (lf 17249018089) (lf 17249018089))) (node (node (lf 1712273) (lf 878304192388087836) (lf 1098979471933276216) (lf 1712273)) (node (lf 136902151184567) (lf 7084369465202851627036) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925349) (lf 114359142178836) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 74770817515528) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345582600) (lf 123157383241824) (lf 945870284111102020) (lf 10330428900450345582600)) (node (lf 11953940561512800755778) (lf 113262583201856) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 8255266891) (lf 945847187588923430) (lf 8255266891) (lf 8255266891)) (node (lf 3162407) (lf 74774039199752) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 1008923975214694486) (lf 1318945) (lf 1318945)) (node (lf 12322920488879339946054) (lf 1135019268364009548) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16309182643) (lf 14966980668) (lf 16309182643) (lf 16309182643)) (node (lf 3539279) (lf 114359142285332) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 97860561813540) (lf 1106053)) (node (lf 8265006124671490523280) (lf 5756068777307456864272) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 132505178579089) (lf 1135012667535720512) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980549861) (lf 114362363404356) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624270987) (lf 10939924496) (lf 1098969576329019430) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 131951596797976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1126021967331868826) (lf 909832137216704520) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846119099) (lf 134155385569396) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944596496403) (lf 1474627) (lf 1098992670636671032) (lf 15944596496403)) (node (lf 138001260109979) (lf 9298275991627431346204) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693605) (lf 105015306240036) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 7305712368694143107080) (lf 3187075) (lf 3187075))) (node (node (lf 6107127819) (lf 918841538850160698) (lf 945864780647383110) (lf 6107127819)) (node (lf 127007486173319) (lf 136353133035596) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449927727) (lf 14966030378) (lf 7449927727) (lf 7449927727)) (node (lf 3211577) (lf 1098959680723828756) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 7248248868) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 102264245534736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16309215443) (lf 1008926169741606984) (lf 16309215443) (lf 16309215443)) (node (lf 16712130743) (lf 1099000917779185732) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171471) (lf 1135014318145765392) (lf 127557308317738) (lf 1171471)) (node (lf 65424767508531) (lf 8265123213309972791320) (lf 65424767508531) (lf 65424767508531)) (node (lf 12839492372788972978204) (lf 1098953083654496264) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 140754468946164) (lf 14966161500) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12147957909) (lf 14362894422) (lf 114362765885500) (lf 12147957909)) (node (lf 516151) (lf 1474632) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 13959421988) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 74774038937608) (lf 3490065) (lf 3490065))) (node (node (lf 10478020867438799962132) (lf 1135012670153392192) (lf 1098989367538188362) (lf 10478020867438799962132)) (node (lf 58829979623499) (lf 131956428636256) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792662171752) (lf 122607492759602) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3547567) (lf 945837291111677972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3195253) (lf 111056849027108) (lf 10134560903)) (node (lf 1433647) (lf 837748700360425488) (lf 1433647) (lf 1433647)) (node (lf 12617996332616565440534) (lf 8855446081551400173658) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872496543863466164280) (lf 1099000917913403462) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7600842263877932630150) (lf 981891931351760920) (lf 1098992670234017842) (lf 7600842263877932630150)) (node (lf 1515577) (lf 123155772080156) (lf 1515577) (lf 1515577)) (node (lf 17248821457) (lf 105013293056020) (lf 17248821457) (lf 17248821457)) (node (lf 2105535) (lf 666607515668217864) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 963877534318641198) (lf 7248511036) (lf 12282159239)) (node (lf 1597507) (lf 131953610063926) (lf 1597507) (lf 1597507)) (node (lf 13282196222757368004680) (lf 134148203995172) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490077) (lf 909801898767892488) (lf 3490077) (lf 3490077))) (node (node (lf 1319055) (lf 1008918479804039244) (lf 1044950569519480914) (lf 1319055)) (node (lf 59928551710789) (lf 918836590645182522) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986896947) (lf 1004418177973239864) (lf 7986896947) (lf 7986896947)) (node (lf 3162443) (lf 8560181044298291658772) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205143286557491204) (lf 3416479) (lf 127550597431332) (lf 9740205143286557491204)) (node (lf 131954281660560) (lf 6715317487938654404632) (lf 131954281660560) (lf 131954281660560)) (node (lf 16711950489) (lf 74773166325768) (lf 16711950489) (lf 16711950489)) (node (lf 2056315) (lf 1099000918181838922) (lf 2056315) (lf 2056315))) (node (node (lf 1812111379) (lf 918841536836894748) (lf 7748515317645549535288) (lf 1812111379)) (node (lf 136901614280857) (lf 9150449837458353291292) (lf 136901614280857) (lf 136901614280857)) (node (lf 1925351) (lf 1004418175557320724) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 114358336389128) (lf 8658034801) (lf 8658034801))) (node (node (lf 10268893321) (lf 864791194952532022) (lf 1098992671441977412) (lf 10268893321)) (node (lf 11953940561512599404548) (lf 131954281152576) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 137454927306954) (lf 122606687322150) (lf 137454927306954) (lf 137454927306954)) (node (lf 3244331) (lf 1098953083654602760) (lf 3244331) (lf 3244331))) (node (node (lf 6509830173) (lf 1135024766928781398) (lf 6509830173) (lf 6509830173)) (node (lf 131405666967755) (lf 1135030263480287328) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936103172250681444) (lf 12818546748) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3277139) (lf 945837292856688660) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 891813885987192868) (lf 1597573)) (node (lf 352291) (lf 684626313029550096) (lf 352291) (lf 352291)) (node (lf 1080978823360118928) (lf 9298122889031309770816) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023543) (lf 1004418178778546244) (lf 2023543) (lf 2023543))) (node (node (lf 1286283) (lf 837759150552727568) (lf 13959135274) (lf 1286283)) (node (lf 134702591025331) (lf 864790094702706712) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057755) (lf 945860934235734024) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084797) (lf 1044950569250971730) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1243006692703223812) (lf 12483584058) (lf 1098979471933538360) (lf 1243006692703223812)) (node (lf 137451705688218) (lf 11677532206) (lf 137451705688218) (lf 137451705688218)) (node (lf 16443580645) (lf 12818284580) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 7231952413996934955016) (lf 3293443) (lf 3293443))) (node (node (lf 12550643867) (lf 981886984287633466) (lf 1044943972449714246) (lf 12550643867)) (node (lf 1035945575395639430) (lf 131955220676686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194319) (lf 860288695843356722) (lf 16175194319) (lf 16175194319)) (node (lf 3391803) (lf 7231952420594004721684) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122437) (lf 3260781) (lf 114362363183140) (lf 1122437)) (node (lf 127005338427527) (lf 117657408552976) (lf 127005338427527) (lf 127005338427527)) (node (lf 2007251) (lf 1135030259721961544) (lf 2007251) (lf 2007251)) (node (lf 16577781943) (lf 945864786217418822) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301739535) (lf 878297595049787416) (lf 1044932977064640562) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 9298167903037351002136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 122605478903828) (lf 778327) (lf 778327)) (node (lf 16980590836) (lf 134155384815708) (lf 16980590836) (lf 16980590836))) (node (node (lf 6641530511650192507012) (lf 15033983072) (lf 111057922768956) (lf 6641530511650192507012)) (node (lf 1564855) (lf 14631207002) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 122609640030244) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 882780299929878536) (lf 3277077) (lf 3277077))) (node (node (lf 10537361557) (lf 113262784528456) (lf 1044950576230367314) (lf 10537361557)) (node (lf 99740291233316286277107722) (lf 138554572243056) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507192074449) (lf 1099000916571226162) (lf 132507192074449) (lf 132507192074449)) (node (lf 3260741) (lf 1098959680723976212) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 3342709) (lf 115462680231972) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 918813493921644560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16577650887) (lf 9298276029010826690656) (lf 16577650887) (lf 16577650887)) (node (lf 16712130805) (lf 945866985240674378) (lf 16712130805) (lf 16712130805))) (node (node (lf 149534722342920) (lf 1116999920173121560) (lf 9003056040948131495986) (lf 149534722342920)) (node (lf 66524816023577) (lf 819754098697355292) (lf 66524816023577) (lf 66524816023577)) (node (lf 876645) (lf 1004410478975811604) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 936830095480487944) (lf 2056383) (lf 2056383))) (node (node (lf 1253401) (lf 1135014320159031342) (lf 7453376426261984362564) (lf 1253401)) (node (lf 680003) (lf 12482838586) (lf 680003) (lf 680003)) (node (lf 131957033582820) (lf 1004403883113906214) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490079) (lf 1044949471886901256) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 963883583041880142) (lf 1099005860212703324) (lf 1269903)) (node (lf 114912724082885) (lf 1116998272784728128) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577896691) (lf 101162318291000) (lf 16577896691) (lf 16577896691)) (node (lf 3293515) (lf 7748542319452104507412) (lf 3293515) (lf 3293515)))) (node (node (node (lf 83572078723204) (lf 3473791) (lf 828753594928267302) (lf 83572078723204)) (node (lf 63225878437907) (lf 9150287705672744402968) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398278171) (lf 105012487602184) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615675) (lf 122609641062482) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 981874339434151964) (lf 9002893914660080746552) (lf 5570453523)) (node (lf 9150449853405433594008) (lf 1134992876326420508) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1990891) (lf 1044916484390510612) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 74774038741000) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805780629) (lf 927848737836482614) (lf 1098986069003305028) (lf 10805780629)) (node (lf 1630279) (lf 13825065032) (lf 1630279) (lf 1630279)) (node (lf 68726792429645) (lf 122606687453222) (lf 68726792429645) (lf 68726792429645)) (node (lf 3506479) (lf 891794094777729044) (lf 3506479) (lf 3506479))) (node (node (lf 4362346513) (lf 1117012567442522202) (lf 4362346513) (lf 4362346513)) (node (lf 8191291231262545068174) (lf 8265060179407863906358) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675407239156768868) (lf 14966161468) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3424599) (lf 1098959680724238356) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 114360349671460) (lf 286725)) (node (lf 15100813469) (lf 1117015865977405536) (lf 15100813469) (lf 15100813469)) (node (lf 132505178595533) (lf 1008908577555415098) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104664576181) (lf 891820484734795844) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5033287691) (lf 1335363) (lf 91266713354278) (lf 5033287691)) (node (lf 102816619602099) (lf 102264782405656) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825608357357961242) (lf 105012487749640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 127558315802728) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 1116999920441557020) (lf 936859785516105784) (lf 12013723795)) (node (lf 33539064487979) (lf 9298122869240100470812) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 1098959680724262932) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 891787497708011528) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805780617) (lf 1080963977066709046) (lf 945870284245319750) (lf 10805780617)) (node (lf 98531217821735768226848834) (lf 16643981384) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788191944845590604) (lf 107758515421226) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3277107) (lf 1098959680723779604) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335435) (lf 3195235) (lf 1098979471933243428) (lf 1335435)) (node (lf 160535408844834) (lf 702640711539064848) (lf 160535408844834) (lf 160535408844834)) (node (lf 63228026216531) (lf 981896874993221704) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896951) (lf 1044942872669577284) (lf 7986896951) (lf 7986896951))) (node (node (lf 13758603409) (lf 963877532305375248) (lf 107758314094634) (lf 13758603409)) (node (lf 1098979476296319124) (lf 7084369463003828371480) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057741) (lf 122604674056200) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366077) (lf 1098993770618060882) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99516339626131) (lf 1335368) (lf 114362363183164) (lf 99516339626131)) (node (lf 1423172670715281436) (lf 123156980039726) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7449944167) (lf 108864469516324) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 828737105475076104) (lf 3211529) (lf 3211529))) (node (node (lf 14698111115) (lf 1080971125435793466) (lf 114362766164042) (lf 14698111115)) (node (lf 57729259970569) (lf 131955757547606) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 1004410480989077554) (lf 16040911023) (lf 16040911023)) (node (lf 3350935) (lf 828743701471100948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 909835981346619428) (lf 13221666949)) (node (lf 1035927981061849222) (lf 138548129792016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 2007189) (lf 9150593979034708475980) (lf 2007189) (lf 2007189)) (node (lf 66528440393785) (lf 1044943978019749958) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11745239183) (lf 878307490654584856) (lf 882803389674061874) (lf 11745239183)) (node (lf 101717107859607) (lf 102265050841116) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 122605478952980) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 1099005860212703327) (lf 1007727) (lf 1007727))) (node (node (lf 5838659591) (lf 16912769148) (lf 13959528508) (lf 5838659591)) (node (lf 11806208975238779568160) (lf 102266795671606) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642343) (lf 127556167467044) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473689) (lf 7748524298456525225992) (lf 3473689) (lf 3473689))) (node (node (lf 221207) (lf 136352529055816) (lf 134154378182748) (lf 221207)) (node (lf 8634058124478226456770) (lf 1008901980485648430) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17248952529) (lf 891817741928415288) (lf 17248952529) (lf 17248952529)) (node (lf 3227975) (lf 8560172037099036901396) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 3473785) (lf 115454895603748) (lf 1122313)) (node (lf 1433745) (lf 1116971880478736400) (lf 1433745) (lf 1433745)) (node (lf 1761433) (lf 107764958093380) (lf 1761433) (lf 1761433)) (node (lf 16712114409) (lf 1044946177043005514) (lf 16712114409) (lf 16712114409))) (node (node (lf 1187977) (lf 98966986522652) (lf 101161244262456) (lf 1187977)) (node (lf 101717107974297) (lf 981883685282988060) (lf 101717107974297) (lf 101717107974297)) (node (lf 942187) (lf 909808494965243924) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 9002677715489687502856) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345598996) (lf 113262785364046) (lf 936859786321412164) (lf 10330428900450345598996)) (node (lf 1613893) (lf 138550948364346) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 1004411579695415334) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 945830695786921992) (lf 3260709) (lf 3260709))) (node (node (lf 1826967) (lf 1117005970372755534) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 138550545711176) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 122608700391484) (lf 16577880243) (lf 16577880243)) (node (lf 3440975) (lf 945870280889876500) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155659) (lf 3277149) (lf 13958987812) (lf 155659)) (node (lf 12953329809) (lf 1135039058432458864) (lf 12953329809) (lf 12953329809)) (node (lf 132505178595473) (lf 918839882200711232) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712114405) (lf 1004413780731969604) (lf 16712114405) (lf 16712114405))) (node (node (lf 1171595) (lf 878285499884830736) (lf 114360350244902) (lf 1171595)) (node (lf 102816619585683) (lf 113259898847256) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407790235) (lf 1004410478170505224) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 14966980716) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 13087653934) (lf 114361558073400) (lf 14161436819)) (node (lf 67623924883483) (lf 8855446047466539712540) (lf 67623924883483) (lf 67623924883483)) (node (lf 7047258149) (lf 122606686879780) (lf 7047258149) (lf 7047258149)) (node (lf 17248952545) (lf 74774038790152) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959660571) (lf 864793393975787578) (lf 1098992671576195142) (lf 3959660571)) (node (lf 98531217821735768159698950) (lf 119860458373196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 13960208426) (lf 7584211023) (lf 7584211023)) (node (lf 3424567) (lf 828743699055067156) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3342691) (lf 13959135268) (lf 1089541)) (node (lf 1368103) (lf 95667175669776) (lf 1368103) (lf 1368103)) (node (lf 12470512451469747699730) (lf 1135019264605519944) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130803) (lf 122608700719172) (lf 16712130803) (lf 16712130803))) (node (node (lf 1679493) (lf 1080953530431176720) (lf 1044943972181000234) (lf 1679493)) (node (lf 1499191) (lf 1134990677303164952) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861196) (lf 74774039224328) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 114852675792889672658288700) (lf 127558314950748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99516339658901) (lf 13826023502) (lf 114362497417276) (lf 99516339658901)) (node (lf 1564735) (lf 12215287862) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 111057050353700) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 114358336585736) (lf 3375377) (lf 3375377))) (node (node (lf 33537051025429) (lf 1080969474624847936) (lf 9002956974950468698186) (lf 33537051025429)) (node (lf 1477237857281671176) (lf 131956025983066) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 62129856946281) (lf 105015306584114) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473729) (lf 891794094777925652) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 3539313) (lf 1044943972181000228) (lf 4764803079)) (node (lf 10994736881380318601250) (lf 918833289694380048) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 65426781003847) (lf 9298167932724164952142) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515496) (lf 122608834936902) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11745222791) (lf 927848735823216664) (lf 9002902918560800620594) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 113260167282716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695200) (lf 860288693830090772) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 134155384815724) (lf 2105591) (lf 2105591))) (node (node (lf 12282175639) (lf 107214061240366) (lf 115455969345596) (lf 12282175639)) (node (lf 11806492703664705568800) (lf 117659958689846) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108807751488355205487820872) (lf 7248535588) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391773) (lf 7748542312855034740744) (lf 3391773) (lf 3391773))) (node (node (lf 86441664369572614215221262) (lf 963882483530252364) (lf 1044950569250947154) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 1116992775226589238) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 122609506648120) (lf 7852679251) (lf 7852679251)) (node (lf 3375433) (lf 936857584076898324) (lf 3375433) (lf 3375433)))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 127550328897572) (lf 40133852274697)) (node (lf 1974465) (lf 9298167898639304491024) (lf 1974465) (lf 1974465)) (node (lf 2040033) (lf 666607518017028104) (lf 2040033) (lf 2040033)) (node (lf 17249018041) (lf 122609103372362) (lf 17249018041) (lf 17249018041))) (node (node (lf 14026940553) (lf 864780749122306076) (lf 7305793459875714990136) (lf 14026940553)) (node (lf 136901614297241) (lf 8264979100320919928860) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990885) (lf 122609506353172) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 882780298319003656) (lf 8658067569) (lf 8658067569))) (node (node (lf 84122774184073) (lf 123158390014048) (lf 114362363379780) (lf 84122774184073)) (node (lf 11953832472922519257092) (lf 117660629778496) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7181262891) (lf 1004418176765280294) (lf 7181262891) (lf 7181262891)) (node (lf 3211559) (lf 1098953083654471688) (lf 3211559) (lf 3211559))) (node (node (lf 2214830105) (lf 1008923977362178134) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339945998) (lf 1008919578309034062) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2007157) (lf 115461539381308) (lf 2007157) (lf 2007157)) (node (lf 3162451) (lf 1098992668220751892) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1098976173398310948) (lf 1138821)) (node (lf 1335331) (lf 83572547584016) (lf 1335331) (lf 1335331)) (node (lf 132506252353681) (lf 8043699256020504772672) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980549813) (lf 122609506746436) (lf 16980549813) (lf 16980549813))) (node (node (lf 13624369291) (lf 13087408144) (lf 1098976173398310954) (lf 13624369291)) (node (lf 8929061900174174208146) (lf 136349643374616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1126021967331803290) (lf 1004413776705437704) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9298289549712696230074) (lf 115461539463250) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15944596496389) (lf 1597620) (lf 945857082992246840) (lf 15944596496389)) (node (lf 104466155454618) (lf 12081020974) (lf 104466155454618) (lf 104466155454618)) (node (lf 7852564549) (lf 122607492284452) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 8560090965708674318344) (lf 3219847) (lf 3219847))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 1044943972181180486) (lf 6107389979)) (node (lf 1035945575865442498) (lf 138552156323916) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449731119) (lf 127556167467050) (lf 7449731119) (lf 7449731119)) (node (lf 3277113) (lf 8560090972305744085012) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 134148203708452) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 105562780467216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569875) (lf 1117012562409111624) (lf 14698569875) (lf 14698569875)) (node (lf 16577880279) (lf 1004413780866187334) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973579) (lf 878287699444989976) (lf 115454895603754) (lf 1140973579)) (node (lf 30239992635415) (lf 9150566928849641881624) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 1099000913752653832) (lf 1826911) (lf 1826911)) (node (lf 140754468946164) (lf 134148203970623) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10537312389) (lf 14631067738) (lf 945866977925742652) (lf 10537312389)) (node (lf 516143) (lf 13691682892) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 14966980644) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 7305793433487435923464) (lf 3522833) (lf 3522833))) (node (node (lf 10478164982626875818004) (lf 112163272884296) (lf 1044946171472969802) (lf 10478164982626875818004)) (node (lf 50032947060747) (lf 136354475212896) (lf 50032947060747) (lf 50032947060747)) (node (lf 1657395039200723052) (lf 1098976173398417458) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178821) (lf 81370034962452) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 3228021) (lf 1044946171204288548) (lf 11208302727)) (node (lf 25841409253391) (lf 9297996761853464100880) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248672278) (lf 9298167939321234718810) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 114362766843978) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1187857) (lf 1008913529116033048) (lf 9002956961756329164850) (lf 1187857)) (node (lf 35737953558553) (lf 131951865233436) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101206689) (lf 122605479100436) (lf 15101206689) (lf 15101206689)) (node (lf 2056439) (lf 7231790284410349322248) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 1008913530592428078) (lf 134148203970620) (lf 14429642887)) (node (lf 565315) (lf 136351656640566) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 134155384815652) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 9002920909869565952008) (lf 3359007) (lf 3359007))) (node (node (lf 1564833) (lf 1117004868713644108) (lf 9003056058540317540434) (lf 1564833)) (node (lf 59929625469003) (lf 1135009372759359546) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255332403) (lf 105015709237304) (lf 8255332403) (lf 8255332403)) (node (lf 3195211) (lf 891794097328144404) (lf 3195211) (lf 3195211)))) (node (node (node (lf 684626317392527492) (lf 3359103) (lf 134148204101668) (lf 684626317392527492)) (node (lf 1466419) (lf 7084252369413516525592) (lf 1466419) (lf 1466419)) (node (lf 136354475983000) (lf 122604673597448) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389615731) (lf 115462680231999) (lf 8389615731) (lf 8389615731))) (node (node (lf 3422724115) (lf 927831143905607708) (lf 882806688208945208) (lf 3422724115)) (node (lf 136902151184537) (lf 918820090991411228) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990887) (lf 105013293318164) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 945830694041714696) (lf 8658034785) (lf 8658034785))) (node (node (lf 12416393367) (lf 878307492667850806) (lf 945863680062013508) (lf 12416393367)) (node (lf 15369609413) (lf 136352327729216) (lf 15369609413) (lf 15369609413)) (node (lf 62129722712141) (lf 1044926379995160614) (lf 62129722712141) (lf 62129722712141)) (node (lf 3309867) (lf 828743699055018004) (lf 3309867) (lf 3309867))) (node (node (lf 2214797329) (lf 1008926174237950042) (lf 2214797329) (lf 2214797329)) (node (lf 131405666967751) (lf 7527109351664846848054) (lf 131405666967751) (lf 131405666967751)) (node (lf 1675407239156768882) (lf 127556167467068) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3293523) (lf 9002956945263654748180) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 114361557778468) (lf 1138823)) (node (lf 417827) (lf 8264825971336519286800) (lf 417827) (lf 417827)) (node (lf 8855446076609906966672) (lf 9298140903429819285568) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147507) (lf 107764958068804) (lf 8121147507) (lf 8121147507))) (node (node (lf 13758603403) (lf 864780748316999696) (lf 7248248874) (lf 13758603403)) (node (lf 134702322573461) (lf 1008905282778824728) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555816989) (lf 945830694914506760) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019293) (lf 1044957723190165586) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1243008891726479364) (lf 13087752250) (lf 1044936275868319800) (lf 1243008891726479364)) (node (lf 35738222026781) (lf 112161863598126) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241477) (lf 14965768228) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 7305739390291907379208) (lf 3318163) (lf 3318163))) (node (node (lf 14698127515) (lf 981891933633462330) (lf 1098987168515063878) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 136353267253326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 1004403883919212594) (lf 16175194287) (lf 16175194287)) (node (lf 3506491) (lf 7305739396888977145876) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3309933) (lf 107758314094628) (lf 10000343173)) (node (lf 127005875298439) (lf 119856431841296) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728661) (lf 1135039055815114824) (lf 1728661) (lf 1728661)) (node (lf 16577650871) (lf 945864779774967878) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154239499) (lf 107214464548888) (lf 97863783120946) (lf 3154239499)) (node (lf 93696104730989123407757334) (lf 9298239960631389061144) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 860278798225293332) (lf 778319) (lf 778319)) (node (lf 17181942004) (lf 127556167499880) (lf 17181942004) (lf 17181942004))) (node (node (lf 1237015) (lf 16107462768) (lf 1098989367538040892) (lf 1237015)) (node (lf 1564847) (lf 15033860192) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 6174531620) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 8560172030501967134728) (lf 3293461) (lf 3293461))) (node (node (lf 10805813397) (lf 117660831105096) (lf 115462680445010) (lf 10805813397)) (node (lf 99740291233317385788735498) (lf 138555109113976) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194345) (lf 105015708975160) (lf 16175194345) (lf 16175194345)) (node (lf 3293509) (lf 7305793440084505690132) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 13959397412) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 927820693310603280) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430036119) (lf 9298276037806919712880) (lf 14430036119) (lf 14430036119)) (node (lf 16712130793) (lf 945866978798223434) (lf 16712130793) (lf 16712130793))) (node (node (lf 149535729000462) (lf 1135014318682636312) (lf 1098976173398786098) (lf 149535729000462)) (node (lf 1405158271937331224) (lf 837768497206870044) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 942181) (lf 891817739512496148) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 7748299118475156291592) (lf 2023663) (lf 2023663))) (node (node (lf 13745439023113) (lf 105565197197376) (lf 936857587298123844) (lf 13745439023113)) (node (lf 1614019) (lf 112162668904506) (lf 1614019) (lf 1614019)) (node (lf 136355080093924) (lf 105014501015590) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522847) (lf 114358336978952) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 981897981551394894) (lf 134148204101724) (lf 1564827)) (node (lf 14027432139) (lf 1135012671294242880) (lf 14027432139) (lf 14027432139)) (node (lf 16846332147) (lf 122607895412792) (lf 16846332147) (lf 16846332147)) (node (lf 3342667) (lf 909808494763917332) (lf 3342667) (lf 3342667)))) (node (node (node (lf 83572548509830) (lf 3506559) (lf 7231952430489609371686) (lf 83572548509830)) (node (lf 11289668611578869858322) (lf 9297861658262689251352) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133398212635) (lf 860285394489851912) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255332411) (lf 13959422044) (lf 8255332411) (lf 8255332411))) (node (node (lf 10134659219) (lf 981891931620196380) (lf 936857586492817464) (lf 10134659219)) (node (lf 1116994424628740248) (lf 8043699236229295472668) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1925315) (lf 105013293449236) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 1098953083654012936) (lf 8657838145) (lf 8657838145))) (node (node (lf 101715094446217) (lf 963877534855512118) (lf 1044942872938086468) (lf 101715094446217)) (node (lf 47834058006599) (lf 14362001480) (lf 47834058006599) (lf 47834058006599)) (node (lf 110016824881924623630630988) (lf 1098983323579875366) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3522863) (lf 909808493555646484) (lf 3522863) (lf 3522863))) (node (node (lf 6509830161) (lf 1135026965952036954) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125297806) (lf 9298239977124063477814) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028083) (lf 134153237332028) (lf 139104933028083) (lf 139104933028083)) (node (lf 3473751) (lf 1044916484659019796) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p33224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x131c20042cd867a0b32168c33d05a10b4e19e82d286330cec18c431786760c5a123c221048d090e110824284930884124429184460a4214ac223052910e61b2843884830884120439d86c20e72230c4c508c10b2e19e82ca859f0cf4167429984460a62149c22305250a5e1118296873f0d841cf439b86c20e6a1cbc361072d0e661b0839887970d8c1e543cd86c60f3224cc4c30931125626184948927130c24944978986125a8f5c36323d5136626084d8819f0d8406752f185de4bc2965c5032595496e111925aa45b0cf49165209808a4822983c51d0c354c160b3930390361d164328744a60300e41b952a7a54e0dca97fc0f9259d4bf627b861aa5f71e44400c82110011e3e432878ea5f31efc42d52f781ee4b3a97ac73f10b5033e0318541073d032e06780cb00590dce1ab8372a5e713e40118244a5e30cf431a814f059d4bbe25c86ff099d4bb65b48a8b05ae2d2a975c6890d714ba60f9831f25cf063c0dc52e584024b32971c20903154b86345831889a712e426952df8a6e157a96ec59b0b32141296dc33d029e0b2a96cc81b10c7219443152d7a5ae2a2416c8a84a5af0b7416d8b48a5ab22ec16e8922a5a700fc03b52d18d9e1b5c35a52cf86ae00e408e92a706e54b1e9638a96a59b12e437f84cf24ce0d32965c4f90046091a18dc33b06354b260e881db03154b1e5bb82d716ad4b160ec81e703154b0e95d820303b60702960c01d004601da95fc057048d4af629f853b0dd50a0e10f8282a577080c0c552b98d160c6a95bc56b043a48f2930c70324c10d4e38383528e57205439552b585a2053c0aa807ca567088429b8242a5630ce4105835297bb02ec12f431d86760c725e7c33b0d160c722d3c50d0aa913462688a928b47169c2d1850495430e9c2868372953b2a745508bcd05ba2f3a550c2d705b62f7254ecaa115360b6454e52af8dde1aba956c21d011a094a1bac51306e91efe40a87bea55703e401b9225243a047239fc8150e7d4aa62e185bf0dd54a9e3e087418f4e1d02952c4f509ee1a5a951c4ed09de1a5a8f9c54123e54a8619c871104260d4a94ec4bd0fc61fa443c884b0e5e1ffc06f81c308b113461328a8104da285c1378a9509721bec0ff929b09a24a740ce81a914e2127c548529d897209b450b81ff04de2a5437d833904ca2a0494d84d1253a0c7294fc7070d754a76345869515321274548529b83fe02ec391425d8b220cdc05d825ca5331bcc1a5529789721bec26846bf8162029404e86bf00b600b294ac511006608a2949c21d0ba20c1c1408775049d48fe288923ea52348343b0528fa4ee1c04375528d86c2131c262839ea5170234128478190da1e02822d0450a3214548c05045a08614448225289821e10e215ec33505791c9e39387b8a4cb0cc49325287806a0dc2942c2c123e54a0e04983c8a503067c0cd83c8a4ff13140a9802d033207aa93ec7a90ef321e43bc527b897213440db927990321d3e43a874ea4ef1a1c3428504848b0884122527581260f2a8f9c22123e53d3679d8f5f07aa3d32939c33906a549c60e480dea4df1a2435d526d83221222935c5910b710ffe26380d307fd49a604983cca4cf1ec440fc821103d4996100834ea4c70cec34992618b321baa92fc4c306761a543754047808e0dea92ec60b0d71496e2f6810f052948f6274923d0b0d496607b811e8457143c11552578a5e01441c652558452494e03992518ec61c9e4378726a49f03a403d524d82ba01d2925c7b706e5492634586eaa48f1c0c35a524590761d92921c7fb10f21d0a920c7150f6d0db61ab836ca47f1a9c2c3523d907221b4412523b8d4a17ea113c219044d48e62b48582a46f0d5c1ba52358ad6160a919c15d023948c63dd883b90be20ea917c6a70bf51c6e38d88590bf548b631f8159059d1f563ea886d0f6d48ae28b803906e948a62f58695052d489e07c811ea44b1464116522383ea073c267875710f2205a910c35d0b9e03e4218521f823e48763b3873d90861cf2332c65b0cca1baa90dc04506f548660a2862302d6485e32b92158e922084434466d8f1a21e443040818d12125203fc081002a01fa2c4c65f0cda1baa2c2c58909ba1612907c56907ae161a080c693063103fe08080ff03d51db6907876c87ff16a41ff51e5898e16a420146bf837a06fc04e81eb01fe479235ec6bd0d9a1afa8f2c221016600b40de81bf23c947b6111829f23d9484e0a782e70315481626383fe8f9720543e54773a40a1dca908c6cb0b7221dc43c88448f8721b43ea47158e2a1f0a907c86d106140362b58569201948364368772a4171aac2c347778ad61dda003c007000615ac12847f58e361fd2419c52b07151c5e38b8832a413147c90047878e361e1a3e2c7170f89481e3ec885f0fe51dde41c85868e3f1c7c3bb520590da20e2901c6ef0b711dbe437876ea4030d7c1f1837a8fbb17142ae471f8e3e1f723c2c86d0ed91dd63c2885f0ee947fe07191fd903a1cce425873282a7054c0ab802ca3f705540a8802ca3f305340a5802ca3ef1a240cf8494a3eb02ec07051f380c6091a1a6c331069947c637d84bb017607fc2688723903a1c8c39980dea3df0f647ad51ed8206178c14a51eb8336067c1e651e98da61b441b083630805479e285864d0be908a610c8228a3cb017c0f5436f86ae0dba8f1c2010695) (ReplayFast.packedGroup 6 0x68c0f553efa63603829f6c6cd0da2125c0ee9204a7d70ccc3cd8721062204fc13b82cea7d31b7435d53e78d260c729f2c03f256a00b203bd2b500ed4f8e98684cea7c31d143d6834ea69b1a249a653df84261c4426c53dd84224f6e38284d8a7b302d439053d78ffa206a9cfd39f07dd4f564028818a7a7081c9cb53d1869a4f3e0dd87550f614f3605e80dea79716b413a5383a7060dca9e4c57b27454f1e3829356a78b0ec41ff53c38332066c01653c1828605aa3e9c7370fa51d6e399875a8fcb20143f253bf833a2f3a9dec199025207029ddc809069d4ee636786d70d754ede38293b58d161aea9d9c47100fd4ec6379832126d118de31b86eaa75f0ecc9d6c59707dd179e2f386eaa75715549d4c7170ec54e9e8f58402a74b016403c53a38176164494553a1831e0c7c0dd5359864a4d629cfd31b01bd4e76399939aa4f30c8c93c539b8176037a9ccc6f1099d4d961929364a72f1c3c26c53958de64e4e1a686b110b21eaa096c12d024600b29c8c7fd08b14e3e03780e0a6574cac2db538d83fe01bc9c5c4d3260605aa9b3c6fd26cd4e263829348a70f07249b4538584524e0e3b587c0a65f01bc997538183c6062a9bfc683076612229bec34b265205aa9bdd1fb05a14de606283f0a6cb07cc9b244998d2a12629bbc0a3013600b29bac62d26e7052422c5279831e12ac0fa9278a6e3053c167536f817a0fc41d285b8a6db02ec9b4536b808602ca9b4c34d2682037a9b3d345109e16da9b2c4ab25994d8e0a782d0a6c3015c1225271a4e206ea9afc53704894d760c4807ea6b705140b553598de60d329abc20709b14d560cf8496a6a715041ce5351832212949a7c67b09114d361e08496a69749142c353498422104c26c533d83ea4cf29a3c34d10131ec43a5c81f09a51b0e0d48695092d16ee3a588088b6b16ec36185b4a68b07cc9a1c6fd06994d0639a87b0a67f1bfc1a6533da61249e693c81baa65b4cb4070533b8e66038299cc51d0abd4cde42485b8a66b06ec93c84cea6671a2424b53318b1e0dfc1f8484f8f66213a997c0e3265b1ccc40e84d2a6574c8426953298e921ec2993c37f07594c9695a807aa647133c990c81f10994c7e935931da50e038298dc7e30e5d4c66136807ea62f03bc03f53158b2e097a989c537257d1d4e07187330ea54c463fa87bca61f19ec243530d90b2206296ad1fd01c14b1e3908816a56b014c02a81eaa5571c743ae51ffa3fe4c2294cc1cf105d4a2e06f85b7250f1cdc427527b8b3a1002936c59d0b91498633d886ca4bb1bc492cc4ab099d492e08785ed052d1afe02186bea477145c92552238972488a8f8c49b23e1489619e92b4a3eb07d493d51e3806649525eec51124752a8628c922e910300d4550487f8d0e498243ed2d5128921ee19b8bdc90f34b5c963487786624a6243ac21925550dd61ab837490e70d5c943486f8ade4a2a436c4bb24d920ce1ac883290cb00dc912485f8a3208a2115c2190455212e01c925890431c0492e427f843e09fa112c21904490d3e198834e849f08741274253843a094a128c21d04a10efe1ad83be902b07f48fa438786b20e1a1c6c35907190afe19a82be846b086c11a4233843608ca11bc21b046d097e19b825e87770d6c1dd4285843e0a12140c21f0501201e19891e286970cc41a5434986620d221a3c331068d0dc61ab83708f6b00e41b7442f86ba10ba1c4c35907110e2e1ac838a871f0d641c7442b86ba10aa216c35d0859122625d848887df12fc1f747598f6a1d623d9c7b50f651e4e3da87928eff1ed43bf474b8f6a1d2a39bc7b50e6d073e41081ce8eab20843aa47eb90421faa3d3c821100d1cd641087348e9320843a440138f4e004a3b5c7a70ed51cb63d3872c8f171e9c3c5471d902a1c72408c81510211fde40a87f69093212c42447e990961fa23bdc84b0ef5176e43285da8ffb21943fe47d190ca1f4242cc87510e5201643a88048fc321d43f0479d90ea1e72415c87910551c8643c8720900721e440147fb90f21fea3f1c8790fc51e6e43c879a8f1b21e43c6484390862162407c843101d1e9642187a48f2f210c3cb480d90be20323ecc85f0fb11e8e42f87a28f2b21bc3ca482590da2092389c86d0e251fbe43687ee8d9721f4365485191021b2a417c87f0d9520b643d86ca905721dc36545db90a2176a274c82b09d120a641484e8904f209c2744825904a13a23afc82f09d11d7641684e8839f1d740e7475b8eb6073a3acc75f039d1d5e3ac81ce8e431d5c0e740138e42004a38ec71d00251c6638c80128e271c4c009422d84321444116431186660c42189c3330625121e25d848688a712f42294457897a115a22ac4bd08a9116625e845887db12fc1f643f1897e0fc21dec35b07790ee61ad83b888630d7421844cf8972133a265c4b90995133625c84cca5df080497752e186764b82040c4c301010d4e19c8352a57f088495f52b986764ae2985c2f125614a162a09284a61307fc94b52658dfe4992956c56f25594a061b19280a5070d8c94152898bda4a22934c36324d148ae1ab922aa453088c914527586c649d292bc35924ad011e1af8046a4370d7c90d5201808a4802080c33b0201098e19f82628807131c201437b86be0dea248c4c309210f3e1b183ce87930d8c1e443c786c60f1a1fec4c707f90fee26383fa8803)) (q (ReplayFast.packedGroup 6 0x13c03a4c7f996619346414c618c9a2d0a2eac4fd0c35087ea4e833f0672087c7028e251a4214aca298c8b009e0e9401982290ed21d8c395871700e64f2c2a9427da752154210fc27d293a31fc2e88e67043e349c630949d1c96530c2b58d8a843f399c10f8d4d270a531a13dc71728e5087e73383a10a56174410f8357067a0cfc6d4945318e6013c01a82410486007c27a8d110ad609ec3ae8d2d0f9617541e54c7f98fe36cc6d84c7f98fe36ce19d833d067e36cc1204da980760e84a49427d86760cf419f827d298231fc6d48db380420a6427b82429b530cf419f824098ff527419e833f1b4a36a468a8db3048200ec02b8c7f273e08a2124c293052213dc0108248a9030cec19e8e31290236925fbc3a1074e2fdaa60c33b067a38946a38ec51b6200ec2f1829305320a7c14e801901e2009467d8dd904521da439f811f023a06b40b180b3195203a4741427d84fa3894733cd471d7e514c654949d1c8e0e8c027803b067a0cfca608e670486149413d8d96a983527472383a3009e00eca4e8e47067a0cfc12194c128c21f32a60c4f50a4a49d42eac3e7071509f62ea827d2982532ea298c8aa9835304a63d45319595306a6094c6a9931c5c2a954c780765274a2994c719221c541d087b706e20f6465154c3a9820d5ca61821f104e1f14a63d49d067a0cfc120824328a6012400f84f5192232541e583a107ce20caa61d49d067a0cfc292852b0492015c64854c187aa00eca4e82290ed21efc1b883a117ef514c648427d8baa514c639427b8ad60d5c10f833b067a0f5404683710f6e2094389827d04f62fda2ead49d0baa38146938c61874e00eca4945d5a98234846a6803518c214ac1d2804f06b2087c1978d110ad6530c41a875d0aa615542ec85d70baa1bd42d7882f100253141b887b70f821c54396838d284201d2a62c3d91a81530e01a83a50f7e0dca9cfc035074a1da43df887307aa4e7aa60c3a506b20cbc019938518ce38aca608d84a70b00cc1ac938511014e7e29583a5009e1d843b487630e2a1cac38b883300ea01cc2a981f7017a16bc9cf54c18a56013c10f856b04521d843b487630e2a2094395871710660e342ec85d70baa01d42a985550b1e508437a8801105d52ae65f94ab067e0cf42758242a97f20943b08226a97b4ea42a954bb8ad62092a5cd49b197d52de00a837aa96b1cfc08f43bb8ade0eeaa59c033006232e26cec64305fa3672a0bc4f507951d2ea0b874b0f2152ae65f94ab06f552c63fa87c8a757143c9d5822aa95f12fc06281cea95b50f403a547d81ee51f2a55c33d067e005412054a98b5a1072a53c5191d8952963fb8768a9471c743b454a18dba077ca4fc43b0929527619e833f0a82018c124549b867a0cfc9594d61806e058ca3e4d598d3217ea685c515045249149074cbf9ab232fc68584451ac135e603c8d71803e02ca685cd711a160f646bc4d0b9a16526601d851b292f4e1491b549581de01e2a49d38304510e1e2958386a923116c6bfc0590739357e046856f077935666b88d0b043252446bf88651a16356401b8d5f0ed1524668580370886358428d94909abf1cfc6af549184521da439f8d591abf357c08f4d6b83060c026afc1b31abd356607c80f71ad63564a47c33b067a523608785ed0531522e020837aa913147c90d5487907616023bac003000a094c3ba8284a90b21142dc5483823a4bd42fc54818bc60a4aa3fc31f17ad4bee97d942295bf2b8456f832115d551f608e921d045551ee1d2852b009e0e32a3cc03728cd51de36a86e328eb110c3395473874214ac2d3541b8076506aa38c535073951be2ec80fd085d51b642185f8a8d717e4a34c8430ecd519e08e873d0ece08a2a32c5f928c72174a30c76b04514f2e06b93caa8bf4bec22c545da3fa5092a2dca8305ae2ccaa2cc47305f1515e16c8b32a8ab19ac17d5453867a0cfca28c0570481513e2c885b6a4f7103c93d544d866619f4415544b97b20c845e954498f1a1ea2a23c6fd26d307f49b4544580764e141b645e78bd6179aa21c03704495106290921a882f1c3c108841709b150fe311864ea75b03149d6543da4a208a2a1dc04d006a01d4393836ea87307eca1bc1670e8a206c269543583521a5424a530d8de24c32a19c20d27b550c69a0834ea85f063ca16c67d062150ae31e82d2a8531bfca12542783fe4f32a12c1ff09a5508e3168149057d50860a2862308ad507e3b5875ea83b09dc2f782aaa837146c1b947938f26208aa0cd1fb005a0a24167533583ea064424f9334a7170b6c9c5541785b6050c31282bea82b15345da54138a9a2efaa08c15908c129fe24e8a7ea81f07ec0b5540d8c46194a9c5c14327150426086810903d52c3625384a909362c329c5c6f703f64e2aa05c33b033a07aaa04c19d06394f0603793c0a7eb16a40698400a79305249fa431386261e763ce87aaa67f080499f527183e2158e37793c88ac315842758562a4bb07c439a875524e104ce0f8872324b90496092813300591d6e3ad80dea65b07fc996475383e21d4c0da52c78972051496384d2a80f013411a540580de05aaa01c1f524b91ac633d86b0a8031fa440e53ff859618e414b53fd82060a42986c4cf261a1aba9fdc43908954fe61b2836309254fde0ce81c0a7eb18b415e53f3804204f29f6c3c127d94e469c887e6a7e3) (ReplayFast.packedGroup 6 0x5741568a9c9c330f442f7833b067a381415682909c2700ec19d833d1bae08a43b4873f0f7e047c91b81ad07a2381467582989af300f46bc4e05803200940594dc7a46e48c42c14cf180760cf419c8cf11bae371a678c33b067a33c42e5829901e200ec19e83391b8f0c040ae946699e300eca47833d06720c040ae88751bde3a845509469045933ae27784f70abd319ea478cf10076335411487671086319c68285cf154233fa633c33b067a178c14c8025003200ec1148c6719d60f440594ceb83ae077c0e04c678ed21efc91b4c658fba33ac6328d910fba16ec6e38dd7011600ec06b82290ed21cac702873f18ce04726ebc0f129a5319e073815d067a0ce46548c671965371e2f7948f0895319e333887898cb36443ee85bb01ae00eca478ceb1bae31946338dc701da39e26e3c2290ec21fbc07c832f0b9e320e25e842e98cf382c0768e9098cb00ec0458dd918ca3744641832f009a533c6f083a30a3a371c6e686670a6a319a6ebcceb0076523c7098dd101f208a46df87690e7e047c0d98dd69c2700eca478e0b1c2631ac74d832f1d89384e19e8339031219c41804ceb81da33aa705c33b067a178c14e82929b231f746c88cd8865f08a42e780f906ba022c10d832f0ec21da43b387ef0e7e210c2178431244e04742fc85fb0c46051433d84a5032207bc3768657243221a402687a7039e1c4c04384889c0b01340b180709b23379401b948f1c3208a43b4873f244e32fe0d98e1e993b173c91747dd8b760cf48f694c10b961f741138767108637947188aa11c5531fe2b585808fbb00eca31833d298213bc2e584f723da31fc2fc8ec50fba3a4263fc33d06764ff414d94c109de13dc321855f1bb20cf419c813525ad319e2e2855a8b7709dc045821b06760cf42968cbf06ae00ec2dd91ed29824ff42e5829b04561d843b487670ec61e1441287bf10861c5c64e8c7f009a0e9c11a8c670465327664e837298ff32cc63f85f8993b32741d08e0b1b2219347028dc69b23022c2968d910aa1382e7288e0580b24f2a6c8d2370bf215dc7654c9d9d223734636c64d0bf116ee65f85bb00760d5c64e8c6d1b1f220466fc7c1199f1dac1154c9d86760cf401e8c9d1a0a178c14c8021249e33aa64ed48f19e2173c01e803b04561da43b387bf10860dcc2fc83a10c9a33ac66f8ccf01d20164436c18900f116ee65f803b06ae022c296948f04360cec19e822b0ec21da43b3873f0f7e210c6c7922b11020dcc1d085bb193a39e471e803d01d2016403c815d031204746e880f10c9a0a642e585f88b771fbc07c85cf244e0474412842f086217e42fd81ef028a0ed433d84a310da19342dd816a9b1f00ec11587690f7e1cfc7028357291e0cec19e8d911b3603e42f1811f246e220414c81ad07a231f400c8025016603a46c74e05807608ac3b487bf0e7e3814a6880f106ae047c91b8881035a0f447054e058ed21efc39f8357011614b419d833d01f2047c91b8881035a0f4470282991c17006401280b301da039c64c4e058b96178c1ab808b04361d84412856b1d9532fea478e1906ba022c296821b06760cf465f93fd052633642e58037045636143b088251b5315ac7154cbf844e1da43b3873f108636a46458e2b291e386419d833d197e38c414f85e319b20a6401b802101f200f4073923300f136a6715808b0a5a019c3b187170ece210c7098da90aa216b4076847e9b5307940eb833d067232fc718829f053a062c96b8dc0997f523c70c85cf15423792633c7630e2e1da4395807300ea155405d81f702860b6c31280df057a1e3c3984bf78ed6089a2a7c227043f49142c1408b843e022c37386d529720f8c2e494de88ff0cfc19c8274811736a465f8bf72996389465f949d1c0a14ac633854f0a1e087c1e8832f074a013c11487610ed21c543e1872b071a0e2c6c5807303ee051405e8e1307be38ac7058e1f0eb615a423f808b07792fde6d4854f1c4a143c114854f1c4a143c10f83d1197e52743b487bf17ee0dc26d4ccbf28a6153c019803b043e36a46454e25997e514ca5c8ebf297232a4a6e8e831c4a53543dd883b1b2e087c1e8833f0672160c2d694aa9d0752e410f83e31d0553762a794b90a2a3afaa6ac54f0066087c1e894dd06e1365e2b58d96a9870c1c3ba4da987c632622a7d4c30a9e087ca6a8da8a9c314ac2a954c980ae4e122a7c54f043e36a669083e31a65153ea5c854f1a8d32461b885a7a9921ee22a7c33f197e0cf412182410a4a0124286821f07a25274a298c9106e21ee438b833918e6169c68c94df0b5a153c3218da905f5537e19f8339295702a413a45a78f721c5c3e0872d067a0ce4a5580750b4e0b745a454dda97232fca4e83a70746391a928d251288552ce01b94b318d9536e07c811ca9b31a9468554d78d56342aa4dc3071b09087e65f949b043d535601d803518e5534e07c94d186760cf4a4782990bc63a9aa67c03506e61c9c03954ab806a1f043dc872d0e2e01d416d85a699230e841d38c90843f52ac10f94cf0a1e143469054cf9c4a146c6a354cd8f1e1d5a10fccbf2956087aa63c3a70b4d530ea298cbea9830cec19e945b82060a629e5c0e9270b00fc0c08078a5ef0514a068db3a42a059a6d4cdb325ee34540ae81351b514bde19e833910f20c0468c4e678c2619ca725d45b165d36a697b8cb89b17))) (q (q (ReplayFast.packedGroup 6 0xfa6228844f07d60fa494c52f5898a130c6ff52d7898a130c2638397073213d400f83cea49f182c1814abda5ea17ea55ac6db0da61aea53cca79157a2ad42558ab8957b127c2528abca49304e40e052458db61b4c919c6170d7148be6ff844a9d9707d475cce1f099d3a4626184c725053a0e37f8e7984024eea728c6fd0b1e07f471ece19069d389637d93091c3f4c842dc4e19a66e1eba705c105087137fe1b292889beb01641cc46b38de21aca6f7c4ad03e21bbc192938727a1378631181450df20b741a787ad0e8a1ff4431816b1bb311641d286569baf1a540d4831c9ba31bcc33d93929b8f15a42898dc69b5f10449e94a7f80c64d4a53cca7914fe29ea6d6c7032491169e286841b08420f442d685a706d936862fc86430abd36763f787388f131fdc3c44d938dbe17226c8d4b10855349e34484909a3b487c1144d198a560e94027838a9a2b0b041234d058a5a501a67bc52b074a155266cc7f919ab1d0408e4cc98c7e5042662c4ed09d60fcc1cd8bd7803e0f2a3d1c22906561e8c3b24ae1834a0c5a3c3c0fd050a2f5c11447758eea137c1138761241a1e04570477585021dd43c38767044932fe988923695c30a0413f84e7001e094a3eec5bb065e32fc3ee8ae10a3600ec6628cd5045203dc3b087690fde1cfc3df811f246e10f46f78cf71be9331601d851b04521da43df92370e7e1d845708cd90f0203dc08f81b3087a3a5c2ec8285060e364a570c51b007633246d082290ed21cfc6828d148fbb146c01d81d703be0aac6628da11b7208a43b487670e7e210c57081c10fb92b8668c8da119922b84682c1b31b5d2b866d08cc903ae077c19c81211a0a07045704d0582ba0cf419c83211a09346619d8b309a0b0b5c6ce85fc998b146c01d8cc51a0a37fc07b82290ed21cfc08f81b31d71331619d8d1919aa29d46624d198ba2146c01d808b067a0ce407b8d1904521d843b487670f021cfc4218283023a17e4158815d0c860bf46df4d1981ee174428d803b04521d843b487670f021cfc421828510960c8c2fd4d15823e03e421e8dac9a23146c6e84cf789462bb266cccf707b233fa65fc5bb065e36940458cd9197e0ac46e094431b4a336407b80370ed21cfc08e815d067a0ce417c83010c260aaa65fc0f7006e38ac28a8de51b0a08a418387610f0209fa65cc5190ba208a41418bd78f021d825e6c0e700f12f2e0f993d095db03f42ec843095bb52bc417486b801e0a123a9c7b310d516ee19d8d1d065e345469087530b76344453ac307166116ee68a85bb197229d46884aa7908620f253acd190542354c28b8d1d14ea0c1c2e882850f02214c2fd86a91a8116ee2dd8d14954b07e41a74a9d8df2194c43587b3069d1e2e37c834e8b7703dc3c584df0b751e2e68e80f71a220c1c01c82850f161f046a694c506e92a6e1ec83748fbb0cec19e833917962f3418f8adc8ea71f743a94a4b88f610c23a9cd1517ae32e43a984471aa6292c2e8815d01160ac419e833901fa0a0c3c487810fee214c21885fb0bf2190c16e8a9d02722bb42528d408ea732e43a98a7581fa292e21f8d389433060403f47539972022c1588d3301da10fc65f8d39006a176414187890fee10c419d833d0672286454d8bcb179a292c09881970ea62b7250cc33b067a0ce409a8139154a2a9c50c8a75032e1d4e18f8752997f022c158843f1a72176414187890f021fdc42984310f7e48dc65f84471aa532fe2fd84a11a8131ce05d8c6583fa4ec25ebcd1501ee00e45eb8c65023a1cf43de9237298a3532632c15d02c601fc6394bd781da34ca197c32f18ca34845eb8cbf1aa60a7c65c8dd7197216ee68e8d4d298a16ea678c0ed016516ee01c92370f821d042dd4cbf865e3534197948f1a7231946908cbf298232e419d833d053203c40108cf1193a3472678c5cf06ae214c42d88430fde10bc2268d2719e23532693c08b0436159427a84e9073a14bc6934cbf9a9a344427784f7291e34e42e783570116086c2b58cbf000a347435385fb1b22214c42b87bf104a20ec91b852f0b020f441ea8d270b5a34cc69680ed07e6107265fc4fd1a2215ac27784f7291e34e42e78d1d0d4e17ec6c888570fee20ec218923f08f20f4465f4cf18b9e33c25ebd48f06760cf414893fd052603c42f18bd699e31efc67883d1245536461ab808b043620fc42d875d0b0217d429685ad0c86156c6a34cf18fee1efc218922b08f232fe1ea92691a592f5e6a98d391a4232e468e8cbf17ae353265fc6dd0daa1ada5ebc03906760ce43538c9d17ae2f7c42d831f2969319e0b18c6698d71e141194c67874e4b3a632c32f1a421f762898d4c8b77047c0d98d40865f09dc197851b0a325204718829f1bca336401b8dd728861da439f8cbf023d0cbe2dd87dd1b223194a478c6719e23a6c6ec80f918d600ec114832f0ed21cfc3df811d023e48ac0ae8163035a0f446bc8ca89bb3523c74d80f900760cec19e8ec50bc6382c14c8dd90032008411487690e7e04740ae816300f232a2678ccf10c8638646eb8e1307a200ec19d833d04521da439f811d023e05740d68e051af20a642f18cb302c619c46f04e19a91e022c10d833f067221943b3884304ea17e42e285cf1cf1384e01d94969ba300ec1144cf18076523c19e833919e2384c2f782290ed21cfc3df922b1c3206b491381211ba2) (ReplayFast.packedGroup 6 0x15a4a7e8d6888ab0d7415f85450eba24cc2248454926700bc63d80331b1d115626284c729810afe633802f18f600cc28784c5098e08a43b087690ece1e043f7873f0f7e210c6b09467023e356c6ae815f019e318c15f8d671ade24cc22a8cb9087a52c2499c4c51266220421d8e0888ab4bec22a4d678bb20a0c21794230c5a517a631c4c7098a033c0178c7b25ea0b046b792cb06ba220470484432962318c2fd8431094a3912633c0f901ee319c6b785ed057d356e6b38361005e31ec019850f04521d9c42184c1098a3584a338d5d02ba11dc321866b2962318c2fc4c69806608aa272c2c105f500be9c98e3b01de4e4c71d8d6700ae139427a84c10986131c210841b0b5a0f4403d8e4f002e00bc02083cf1c12371c71b4c67898a130c07880f9087235ba631c4c50986173c2e88d6f25120afa272ce9f1a56139415f850f04324bd46b7835d1d3e03042a28d8d18ce3824a7c8e370ade318c3ae84492962173ca5f4c678a1e00ec11487690f7e00ec2878e9f0982131c91b83d11c7603a420d4c6389ca0afc97a8d6f1d3e318c22185cf2961318e287803704521d8410c92f51ade0d74060882517df15a472744e59d3e359c02b81e70dc209dc27282cf048d139674f84e490db00f43c8c0e700f5139601e8d6709c7015c073886c89b70b0414a80211a290afe26284c725890306295852d0a4a151463380c1298a53fc6b384db18f60afc222875c89b7062402094b4857f00c4295852d0182531421d8d6f0a5a14ac29294ff1bd20afca5884db1aea12de0d986a915790afe060844329890306a8180390a5614b463382d518c614a426d84e109c6139429284c5096e131c63494b10cd652041b987b70f821fbc3a08791019e4a349c9804918f60afc6ad92f5053a35bc07c8431085e4b3c08f87130322051422c816117de03047344791aa0600e426d8c670a5614b463494b10cd652041b987b70f020b5429484e10a4a359ca4992bf18f60afc6d585e3053a0a540108246857f00e41b987b70fde1e0407b92cf0506057c15f8791087a20046b78459085d524e15782c11b5603dc14154818a5614b463383a729c631ea634d5030072524ca404c63898a131c63480cf18c5524e26d9492aa0714ac29684db0a8a1d74a408447007652c4a49d49309b613842a49464a9f700dc08e54d5907615fa962cdab019e356a633c52d0a563574a7d92f529aa31ec96280311ade03e46334d6f898a131c6b780cf1c814b1696294e98a8a501a962c52d0a56357436986e10a8a52c4339864d16864b143ae813529d14b1636986e10a8a19cca6a84c1098a044c9628476a9ab5354a814bef8982131c5f7849f1ae9540e296852b2726359ca80c057007a01f2a6ad4fb25ea14ac9c98e412a025354a8180f909b6057408e873d0ece08a4a405503806e5202a80c18129d153ee296852b0a4a079c37082cf29f65354a808d672a0600c495f8c92aa0714b429595011ace079c37082cf0a4a4afca7d94d50a5614b46ae95011b5603dc63d8c6782c614ac29684db09c2319c08e94c50e7e110c42d8c6d2961540629294fea9f7079c37082cf0a5a14ac26d8525290253a40ae818118f600cc11487690e5653fc6b39501074e53eca62550180ea012412354ff898a131c1cb4c7b898a131c64980cf18f553a622394e8a9f73b2471d54e98a8a1b4c26084c50dc2537633984769abb13142638dc9019e3572a5dc04d29591c963c28724a903131426394e8a80f111c3ae4cef8e5a1f3266fc2c105251d766819407089e1d74a6e8cdd1d9233ba3aeccbd043253ec66f8d092976113ca6a850f06b61d743df8cef1d92337401d83d506e1337e227948119bd53f626184c701260f3aa7dc56b198d5206a6e948099bf32f42278cdf290153e626184c707c24a0a66fccdf280f33a4a038cee99bf00ec28783d519be0dc2a7bc0ed083d52ee26284c30b9e174467a8dff199947fe2b488249d7b07fc8ff4e03843a1424a5d4c599d9e3af43558e029627316458945f58d4a17d2a7ac5cf0bf153ce1ee8ceea9bb53741d08ce2a9e3507c1154c5998b2127c62d54ef820604f2a76c781050108ce296804d046553ae1688294a9d314b429594e79a1e033c69554e584021bfc1a7926725dd538e26084c529bf062423b54dd898a131c1d3839900b231c2a6ac4c5098e14b42958cc3019e338a66bc6a919ad534e26094d1898a11daa65c0bd2659531626284c70a5a14aca60cd65019e3822a5cc6a91bcd52d602b807ca96313142638d83019e3952705c4c50986382aa57c103052d52760c184769aeb1314263852d0a5635d40678e44a92f11ec576548188863372a29c5e302060a7c14b54078986131c1ef9282a7fb193c9e8c86310594c16028852f07152af62e78abd244d3b261f184c1098e3b0e076841a9d5f4b6432b4e8782ba352a734c7fd0ead38a60a281fb0de24c142674d4b8c8611da227c44f1a9537e61ea85690fe61fd43ec87bd077a000c1ba444f9d0e38a4757844f1cd23b0c28983d50ad200ec1ba87bb1076482c6fc4e9f80b24a32743c43b1d3e110c764844f1cd23b0c36d86d309863abc35a83d708f61a9462283e31d0d4ec62b483d708f60ee29c9c4c5098e37d29c3c71b0f794d4e5f58ae5093e2fa299bc4fd0871335666a87c0889f131c261928307be3a1a1f5c5e3052d)) (q (ReplayFast.packedGroup 6 0x4f7aac7c4a7093a2fa2ac6c49f0322488aac5d4e30ca936ce40087b08e97188c0a28db30cad10d621a84608e4b07ecabb881b10c61bdc0a1874b0e4a4e2aa73c4a923e925de14694e6918f231c16d8976ab131fac3d84dd986fe376426954018a6215726ecd40126f116ae27b84fd0b5521de0a2862303f21be4192887726fa1eb43fe88631bb1561e16782cd02aa091209ec043027956160ce9583850e0c6aabdc22104460b32438d44d0cfa0c8c43886aea4a700cc9298c689b1f16946c74485890a0fbaa9ac1f72af553c6312953527814c0e9818164a6ff0524a8446598cb2556a827c54d209d1c9639294f0a09f0b64a7846c1a09e0e8c82046598c461fec43086568cab19643608654a30b188c32b515d9e8646141d3915c8fcb4dfc3f293aea72303140a4939090130b74404539186fe18b49c84433886611daac0d11121ff43fc1d090f2aaff03e4499557d88761182219c433199155ee0379562aaf336cc32955778dee134aabac02500420352ab9d0b5074e4292ab8c15905a54f8e208821327b51ace0f786ed09564f8c359556f8292115a392c725286d55b60a18145169d0bb61768672aad707ec0fb8a40aad31bdc5dd4cef809e51ec6778072aacf01641fe5565850e0aaa9c8d39107e15576aae9060aac70514aad9243a48605aa403c4ab064a201aab0c14305b64854a78555f8226112a2d9c6f50b6542ae85583a1214955769b7903caab70514aab5559850e4ae2a11c1432845555e1bf95558c461162aa9c1fb0e95554637d84d2aa9f050c0b3554d8df6132aaa5c1cb07e140e61d383a52071552677a903d074e4182a1ed43d00e1551e01d9236aa5b54b47af40ff81fe056aaa2c62505b6195aaa1c6190a45485690a816aaa831aac353911caa7f10cc23b553d8a5e0e3aa9dc3d506e954e6222843b1ff203e48e743f587be0fd2a9bc03318d20e940279252aa6b4854329553382b20b42635cc6b0ec154c67af91c9074a4632a97c6f7265946767b8917f07464672a43d4870ec9001e41c8841241a1dac0038228aa5b45cc1d1918caa5743cc79083a321fd54a60f98fd7864a21da402c8050f55070e7eb83a51ffd05b6338856082d305b40e18168aa4f2dd416c8b54aa4b1be49bec1f926f9416637b8eaea07740ec82c904307a641c2a91c0630489485e33583028edb189490b93c0846714b4119876d0aa55486a90834aaa273bd4a89903caa431d4c32b551f80c2117c1ce472580621c92a8ec6252a37050c94c55198dee545e0fd84d2aa23406ca888eea8f9748c41ba47718ee21f2c92b5515860a093aa89c3a320911f3e1bf932708b21fec3e7551187464072a87c43b199154360188eee901307e4404550b84023abaa84c37f08b1541e1008808aa0b03fc09e5165874a0e9c8b24807a5de499c40348098dfe2024403550388de1082084c109087153fe09a82ac9d5f3abc26954f18c4a195a81dd4f1207e0f5c81d54f187aa0f6482a54e981f21c4a393c03500e61c9c43952d9a5b2134aa73c19d06354f469e886568b6716cc32b94e390c6211a3c6c78d29611c9602682330e4a01ca1fac3f524e9531602c839aa983174407b8284a24b15a489254bf83662b6aa5ac0f71a3952c643086529a2b13bc27582c11a2a008414c54938332044235fc2210d7d48ee1ab923a8a9f14542a747878bb21e1a963c1fb258d4cbe0fb932e98db142c63652fba5f645c22fac5110be94e7e289939ea8fb00dca3e53c183ee4f029b6c1fd26d94b1608592c491a707d44694d8d83fe3632a17c037045131ee2868c7a9b5b0cec6d653af818a4eba9bfc19726fd4d660fe939aa59b07fc96652898c7e4a22985c323285d49ee0f9935891030d5c440486f843a21ba432c21910c9201e37f8806892f101424b51f7819249ea845c707261526d626191f6935714ac296908a921326d4a4989ab063e2422a49c321064a23aa4dac98f136a0c8c47754818a3a199c96f54678a6214cc375545f8a3e522aa11c625057950460cf84948ab713e4278855aa7e3153449f53ed80c20e629d0c05d03d54b2e9d092cb25f60e948b852cba5963cea9d0d3a125963cda9d0d2fb22bd4dbe1d09048a5f70e9c1d1918aa5973d741d08f44a58b07840ef92bf8bce0a5a948c1f902cd4a3611083610a8249da944c43d2821234e24f84ce91a3234446985049d3f07cc0fe81f9142939a673483d907aa44e2734d12907ae44926e3c58f017a1ec43d787350fd621249b780e09b1f1684282449787824fb426c81d103aa125c36c92049b1b02ec39193089afb02f42c783f09aeb130c9f84d6f840a49ca6b4c1f32741359e37b940c9ab700dc55e4d1d8ba20a0a65cc4c1098630d457c84ab187131ee1d09300949703e45254c6781da1082631c29d0529178626284c30bc210e25f7c5e30c3524ce01b8d1c88ab11542218d250a1e53a401b82290ed21cfc01b843d1c3a03e46f3811f0366388a2d3cd450366347a271c03d09c5115601783a10a1a030426084c70a8a111c3ae803906e61f043b582291a6e03b42d342bf84322194948886e819f1f2c3b4402f805e131426394e6805f151415f875d005e10fc6b7402f805e31ec019850f043203041ae84552962173c06794f10aca53f45f78e36819f131426380cf08aa52c42e7835d005e31ec019850f043203046be94f10aca) (q (ReplayFast.packedGroup 6 0x48ea6cecd9d244d5ac62e784bb097a10aab52c4bb09725a92b57d69f2d5b1fe4b55c76b10c95aa63b08228ad4f024c01656a58d4a12bab51c08f01264812b50c4bf097615a41dc4387897e12f41c35311a6225a7e25d84bd01f210b2b4ec7c310155a6e082802c83274834044825303261c4ab4cc5d905050ef62b483bca4ab00cc05980d724a95a5e3b08c68ad2b1f34b49c76b18d14f5eaa893d708b15a4635385110b0158f6062963ca9db0ac411287750ec2139ca76568d867a18d4375454180c61502854c5590aae1412851c70f0b3a13640ea8400a073428c85483a51e091b06b4690390d815a3e518806f150515062a0839aad1b3bec77783a11de1519627a84ed0abd3f8e2f382929f931464a324b059ff63f241e98fe28bd30dfc58245e58bd2179437545df87b25262123c537048d17762ef85dd0dd557460fe86f92ba20d3ab45d3e724d14c560629314ad1315344d986c90cad5a1e318862f0a095a161a781cb0f5a5a0e3a29404a78307f416b93e127815a0638682f31add16de2c785b6a86307f4a18567f85ea1582b3ec2ef26c550c6a1880e0aaab0514aaa540583ee5012994d3292bc959ee37d9424acf31c0435a56778dea509440d881d10c6212432796758d9216e2932c2dd24c959ce1cb95ab2ce314f4375566f8a9a2d02b36c22104c5562e2a6958b1365017602e8398acd716444d9566983fa0d32b33c54d24d559960fe86fd1b8e0d328ebd1b923ba11ec8eb49b38dea26cab1ec597275a58f412f5663a862037ab30c14f03154a76311929c87ff10141ff5639ac723faa08cc0370452487408c529d817a4a72b2fc54d0cad4a761bf929d266159762c79614acb704c40e056598bc60a62b2bc07b00a601642005655873a0174902565380b201eab28c2f11add593e3058672ac9b182c35e55e78dea579ab25c20b06a5592630b86bcac8f0c0c91656458c1a1af29ddc6ff2775590e37c8e78a5d3044c97456418ab2155c93b563f829e0c0ab1ec7eb0ef9115622a844eac77146c090c0f928f1046e09080050235528ea5182249d971bec7654ac786422b1ab1ccfc307423f3a62acb5d15960c7c5b44c0195922de41918b5a95df2bbc6004b0f98aa316c2528b0eac6f2ee42528ad49ab714646ad4c9d8a223272b04c51b2c11308637b8c20ab9f07dcae7542385b6508a9bcc59726f125de3478976a6ab1a249aa55338c7e54caa91c5412a450fd62b883f487d312fc1f456358c2e0ab2af7d5ef2aa158ce918836cac63084426c530383f64c0ab17c019004201f2b16c5310a3e1572b15cacd16be0c7c5b5560780ae581ab14c80d0f75589e01c803b1f01461e8de9187074a3d6297bc6f525ed14ee29d8242a6471bec99185b6ac4b2da45c382d91695588e5b48b8705ba2a2a427c84f2bc9588614392e0ac3f4b945c1561d96d253945c1561b853a0b4ab0cca8d16d60b5c5a65617972a2dac16c8b4cac2b213c9a1561396e62d4c16c8bb6ac2308040fa8ac89bc307e46f055e38a9a1bd432c484f909e578a1ddc08d0775583e1078352a5c747e497153839a22146c01d9382ac17582c180560d855a582e16082aaac13144c2869074a2ff143c28a851b22fd581e29d8244ac0b418c1ea9050ac0717442fd5601908657fe2e785faabfb0c7caf65527aa4e2eeaafdcb7315aa0c7c5b04eb98df63ae2afcd0f31e420e9c8885573aae63c22afbcf2f228a0e9c89355f5806e3b5a967c513259d57ce28a8228abe300dc68555a98a26411253dca7b2b5157be37d8e1e9c331bf470c9344abdb063c5e555eb811a528aabed57d08ed30160c8818f180957a60fc82dd2bc956a6ad695a8abaf1be4aeb834eabcf55442a68e1e936715342dc48c7918e26caaf2c6fd069d56c628d9444918f56c416e88c6abc71bf42db554daa9a4c8699085b4abc304e4156532b8df64caa3a8c7fd0ea1577e10093478dfe4d1aaeec60d0ce5302e427934294f756b40fc81f314f52bbe6058321064a2bba605cc0b063e2c42606c67b032212942434b1583f207cc53e49b393662372578cb1506420c945784b15962a0c7c60655db8dee4b646b355d99446296aaebc7530ca957560288234a81b057c3905215828a4854a0652598dda49623e7c06f0a9a188c0a287ce94a712f43119298944b044c0b34a23944628941918a5298431be461055d3807a02ca511c321064a288aae8c7532819573e0fc81ef1449573620293deab97080426955c990b21ab2ae3d2d5099d3abe37b86231d5d47fe8ff8760ab8b45d48c783a31ec1570e09782acab2f0a1cacb831aab83189416c9520aa7b0144a9e55bf807a01e2a85c6f92a1556f60e884d8ab770e4c03255b980de4e34996c1cb265956de00d8027016535c600a8d70ab6b15ac2a755b387425382ad8c8c705b22302610c6ed184126ce4d982d7131530065798c01064630821cfc539073d56be06483fcaa431be4a9055ad840207d40fd8a76a73f4e7c63455ab8a720e5a8dbd1b707a645fa21ac6df08c210d41b28d8e92c325845a182dd117d56a655481ef15e5539e37d94e6ab4f1b6436886ba98bb1bcc62e55a5895a129462155a38ae20f2aad0c54d1ed6567e8cb83a322f15676048808f03d5566e02e839aaa97188c1bf954b08b15666990954cab2f076c16755958dda564e25384ce90ef0b7443b55918822) (ReplayFast.packedGroup 6 0x5dc61928bca88330d841b1841908465dbe0648402aedb1bcca18576b8d5a5da633e867b133d5d9e19883372e46255abb2c37f26f15d8e37e85b8aec3163c2c8975f93c25c4c4ab4951817a02ec4a8575d826a0bc4151575b8642248abacc2f125415126a2482bcae9f0b54ba746af8cf61bcc357479d8f3a4c2ababc26b00f5525e0f086ea997f00ec28d83d3197e525a166c635059958063c295d4907b580441e5755833a0c5aba9c33506620b7aba8c0130fbe0efaba7d273118d507e10c85150ad2507c114547f84de248a56fcadf28fd48a69148490ab1b1bc4ac6574d8066087e28a821f04515d2eb91894eae9324d41bf892eae8f15a41ea8582a7230a1c16682cb0dae4e42ba2c51b04515d0e2c8858f12a32544b8989caae835c4c4ad55d58a5e5752b9fccc913e55cf64c68cc913e95cee45e938b12955ce619a833712951a463488402ae6f07fc06f570d86c20d8cb86573583fe1c8e39184ceae671024ad7573186c20d8c2ce840b07f55c7e481971f12155cbe46a849911855cb61b18365132212644e0572b86c20d940a18145130a5ca666489eeae4f0744939518b916222842a688a500460d7c00e83610842462c965837f00f2119c4535725942227a450988df13ea1f3c4e44353840a0d4a8d1c3d523455c8e1328922ae3f5c7c504572191d2332447d571f893e27fab8ec2f32541349e1b183651a4d49e693c94029207240c25284ab13f1240e481849d11fd5c6e09c844aae331044b8bc35f06c60f92b8ac47b1ec95c4e2d4836106c6034c201571183b6074c0e0570f86c20d8c2ce8402ae1b16741fd570b833e4fe28b1c3a522c5479606991e4ae13080c09781c0ae0f0a1c645570587d6492c0858080ae07066409381c0ae0315ec991479383f649643c99422adef5bdc5c856ff8406502ab7ec3d129312b7e1928adea8ff51fc56f56fbadea0b42b7cc80715955bde5668807172d5bd629e863f1afd593e17592daac13126c59e540f8e02593a662c3dd19894dce0a182db281d490e5bb8b6506422efa8bfc2a10605441e30885228bab13b42ea50438c5a05149219372a0830f548834609a2fe58248218509208117fe2ff86090a093246286852d19215bce51b82d914655bbe5b982d916a521ae183886b04a51c7e1dd871f10dd0e7e2ce839e881f03242ce840f24095b561d8862d26e6115c1be84810806162c415557783fe55da953d2a7023555c631f9570ad7f082cb304d919b2251eab4dc01f002e01eab4cc3f30a8159f62e28560998b33141f9837b002a005ca0b839aaceb110c86d565f87ce3462b03c6352cf953de311965ea99b050ca669422a74707c49d154ed863e4d123b9c5870ee64ab2a67c18f064606eaa4dc70d2da9520e5fb885ca88b035c13a4637898a18da9f7c5e70531068e2e780f92905038e0d18437092500fe01f969a81bb03740e280e2a7c31bd43d687af10c62124b3a8656a7ab0cd40a18758a723076c18d4bcb8de606442528bca9d6b126c1d984889d0f07f46bec0bd27de35f2244c4cf27aa1222189c31f268a063c1894e658d164a7a718c04d0a1a0e9ca674e2ba6424c2270fc5910df6387cb3d48cd89ea13f414b958691972334465802c82d305a40fc93e092d3258c5a189672ab625a26f2c0fd2d31370628782269b531b7cb0382d081ff03fc0f54da58a36143c87c4d8589d60e72690c4f50799322e31a82ce8eeb147cb5f433f88164f4a142cde51b0a0a141838da4850b3694690808b1b520a146e082b1044e13743ba42859b523a1c690833f06720a1441c8e6500661f7464580e7054238ac13a8e310ad616b4b484e65844a3482142cd210f02399426e84e7045200141424da99a42022c3b087811d6a36a46e04eb5856253b4002827e9b531d846d48e658f02483474382530fba003c1508e6505093a1e19d8b311d0e36961978da49d0f526c6f24e818a5a154a732c5d11c6139163339338943f07e40fe8a1e9c47053c19e86eb26c60b4c1738315258936562cb93909a8b15ac2c34ca79d0e17e23ddc7bb1a8921ce26284c72d9d1eee3dd8e231d923a023ddc51b1c8a329cb7794450b5a399443987bb10763ad491a8d949ccb130c26383d1250639941ea8eb4a88b1304263944507a253dc74054459c8a51146534e458a3600ecb79844f018208a43b487630f7e1c5c72283710aa60f442d68e810982131c074841e9c8b0e849c98e44ade713042638e8101d25bc2a22c51b2dde5112b78c5c508415bbe26284c7074e0e8c22796cf1c895bb628c94632bfd5bae2e78430a7530f8402280b299ef143c63493a919ed31ae6358228add308140e056e7aa46034c2a056e5895607d498656e3acf6499caf256e1833e5b7e10381c0adbb02ec3ad46018c1e180428256cf8a6a0e5a0d3c1a72d9d5a9e01e96a6adb71a4420056d985ca4a82b6bc69506355b5617b92b0ada714d46bf56d185aa49cab67c1a300595b362ce9400ad970b6c3b656c98e9e1eac93d56c787f60ff436f869183c6118224cc1a9093119b6aa2866d28451a3634686910a095b162ce9204ad87146435495fead83032420056bf8a6a157a6ccce6d0ade3662b5ecc691a851fde3fb885a8adf12fc25d808d0ade0efab4ed6a12d3a5a92b5dc43b193d5ae62ce9656ad6f016403e56b58082594ab59c7c31072483a91dc3870e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x118c4e4855b13ea153490c865925f610344f442a78052007406b80b28373284c46f80a9116a5c640dc840508c65c920dcc0a92e32284445a86ad27be248c16e95e50f5a5a0c4e44115802604540dc88d7140e275415388ad090e255c35989e1018a165c1f446b386c20d8cb994487854e22b437681ef06c20d8c1b297132e4627841928487097e1ec43d4875504d6280cbb083e903921acc4fc84990922268c9fc86d7289a076c230862313dd1ace25281ba854f5cac15383e92ec2280c35989e10b2e255cb91832505ba549403789c28d67101cb86448785ba54a21f4c6ed03de5cacbb3836106c60d941f489f927f212440c681db0dae19d42308a5313dd0fa637681ef2e565d9c1b08365097619ec0c881cf2a3a20bc4c286232e510a9e05e80bb2ebd06e608a8463035a00ac0118029003a06e44ec88cb136e273c05988772ee506e623180a92e325c5c2028945112e25044978935253a24a208ac01303720454491832503e612b423182a707d206ec0c6819106964fe4b9689eb10ee27f21f4d6c912450d2e1b183652e5d0a9e08a892306961d3c3d582a68697045449184ad1ad10a9e43e95288373045449183250de607cc25688d7140e0b741a587b10f561d5442c81b9299e268a0dcc35f06c60d9424c89f91cd21ac208ac1ad01730f44014801d04da02ca009c8bd12921acc1f480130172248c08a8938822f0c8c973411589561bc40fa84cf10321d3c1af836106c60d9424c844b27f21244089818d03a2076c36b86cd03721184191899b24e60b5471440b989561bc40fa84cf10321d3c1af836306ca201c16e89fd093226a4974844a802712ac37881f5099e208c3d9801324f6248a009c3412e46230c0898117022a12ac33d86f103ea133c40b88030322121c930881b0ffa12e41aa895512b60a9cb9c898b016a072c04380bb017a02e4444894b12a6004c3c996d50ff251ba153c4ab0de207d426788170f360b941538277050e4c2c48f498b89561bc4b9c922302be54ba4adc26d112d25561a0972312b60cdc4aa80bb04da22ca4aac1f5099e208c25c836106ca488c9ea81452e7e262a461c6f1095606448fa48bd92921acc25586f103ea133c40c874f07d2230c45e88d491870d7c1b183650932230c2258323031e044c0dc48bd8de211e40d69335064a5c8c45e892292a31d1440d95189207557c0b346b387d2238c1af83652e351ab61b08365028a050cb9e43e9929217bc378895107d25c8c35686b3116e267c16e865310d2207cae546b386c60d9419288070956240c16e86750cf6124446a46ad86c60d9448383250956240c33a867b092227f21f4c3e912a21bc42f784c906c60d9435684912e3e1acc49195ad25de206c40c882310c621643d98955120e27f419286ae92ab255445b899f05ba194a4aac3251fae1abc16e88d491ff0d841b2894b19922552359c8e306ca0d8c24885ef0d6622f437881af04da4b0447f8897121e02ec19b922291ff00a41af801d02be3cf405996fd1df122f637888d5116e22f446981f504da20749ce888e8d5b1bc42f784c90cea23fc9fc971f12061ab446a88b7117a234c0fa8325103a248c399826d2736223a356c5ef0cea240c47183251246251437885ef03f6133c40c88590d5a334c4e88337121d334e311862515bb0d841b289351992246a4e8c1fb099e206c4318817097220ac32785af04de25024cfc36106ca188c312972091ff1b6433a86d70de212e41b0836306ca06340ed81dd08c2100c4cf84ab116e241c47288fb11f207ec19b81450c4623fa4cfc3610dae0d940ed84610cea17bc481899f12464bbc192881b116e241c47d886305ba359a4cfc26d128a22ec44b88e3121e07ec94d925893330c5c18c81d10d9a49ca47fc59715b91ace1af836306ca240c33a867b0cee12444fe88ff11aa1acc08a91292272452c6fc843092a30fa42f789d112a126560ce96e892a35c2c08986f10056008c014801d014a02c44a888d51196223c33d81ff261a133c40c881d10b21ccc356857b132a236cb74892326b209a445e49518de207ec26788230f662074399881910b2044c05880a52e162544b748999124627f44ec88b30cf64d64356895b0af609a450649518de207ec267881910b25c2c0ce89512ed52666b7492651245254637881fb099e20743998817016202941af84b906c606340ce89511cd226562bd819d2e1626644fd899f04de5d6a4a8c99511460ccc4a88cd29333063437884cf102e200c9a786a1033a0774264835f1d6a0f548b784232e1e09bcbad899899a7503406d43e987d204e466949d1ae1602c44e85579ab922062669d70b0162334c4e8c49d094e2742669c35f06c63f147ef8f8329320f5458243e9888e0fa2481d6e5261a07ec45b43e98de213241b0836306ca55e47d88faf19a63ed47db84ab120622dc9fc849103f606340ed81dd0dae19d436c8461080623ec1f488f8aaf31bc42f784c906be0d8cabc971f1f8a3f7cbba88b711fe07ec33d84cf10322164b6886acaeeb0d8c7ef835f1f8a1bc42f781f5099e206442c96d10d5a19ec49c56d187aa52647c155798de20d841b1836509324fe424881d103b61b5c36684612da20c8c19088b7120e23ec491814503f6188c93982d52af15b4637889a9118623b44cd8623028a07ec19295792da2248abb9c26d1245) (ReplayFast.packedGroup 6 0x27c42ad854d0e8e4f6c1aa8023003a52521aac01308e2118c4df855b0e8e4f6c69389eb06be0d8c2149389081a273c4ee83b306aa3d4c1d1916a88530d8c453842900de3d4a3a3c02306be00741b0821109ae1ffa3a1c2d51acd10662f786bc81ff03fc009891706be0d9430b8135089503fe45d801301fe349c49c40ff90c2245c3a3801310ee1d0c3a287ad01fe219cbb986f9154903fe20c80ff0df20b741a740ff8832185c0a284bd089a349c015802300520d7c1b2972312460ce4383893d0982084c950844b0d720b9434597390356247c07f819727b121de4308013122e185c0a2874706be0d9443e841910ee248c49e92a108960b5451248778c2e0d7c1b282dd10ed21f600989170c2e05141af836510ce5dcc43bd55f2521218600989170c2e05141af836503f621844a8890310cf0b5416e960f1245218648b8747002607ec37b8145097a219c089951910c2064424f91f490cf185c1af83650895218640d878f102e224c43088670e4202f405d88f92e262392433c18d032e23b495c955904ee508c474486186620cdcb9188e48e8f004c43388bf10c205140098867089a21dc4b793c712c61d1ca028899082e10344b995e312cd1d1e4b187430e8e1d243fd884910d225a4b9889730dea5a2243bc14506be0d9437b81fb2bb650dc2f7955e90cf0d7c1b286172e35218616a835312c1201e38193b48907120c32947ff80f24b2a359c4470d79120e2f7844a883307bc0fb889287d325e42a6898886d301f496540138026245a1a5c50109e213fc27c836106ca188c31288d11992230205cc1fb2b29004e009847101710a9e2c895e6817302e44a441b98b2e376208ac1f51d5d02e649e801308ce04d4011801d0de20454101970b128a24e433d849d125206e403d88972426509448d881d109202e416c9642837324a449a862304060a9c0dc8817099506e649489350c4612e4011801d0fc61fec0dc891b029e0b9c1a5892f2e92552c9bc858f121e5d5c4a0434b86c20d8cb89840f0d6656bc6d4841883731fec1b08363066a06e2153c4b906c20d8c909891b09960cd440d88170ffa06e6415937f0b165dbc497411591c624f437881f50956133c40e8849022a0c9449480b9128904564a2893d09561bc40fa84cf103a212449492e501735c8c491890f04de599c4a04013802624f405c8115054e06e42ad80a5120e23c4482854d120a0d7c1b180a911ea15ec8db91da837302e408a82a700460d7c00e836106c6156c03c846310ce0d2c45b88f11126241447d81b92596153403788f91ed63cfc7a9840507a623d21a5c8670046007403c846301720454153855b10c20d7c1b083652e1604e41a587ff07d2112c40383690bde120c43b81f903ee248c45888a1114a22a4ae695a10942228a43bc35f06c2232446d88cf11aa4b2c2a695a1080a4ff4250974290cf118c08a80b9054e21841af836511ba241c459813903ee120c22548618dde1bb45064483ae160fa41b083632dbe0774241858b0806279446788a513ba26f44f385910a9a01bc4a9921905ba5c8a241d70b0696201c3ff83e90bde120c430836927fa219c458854d1141219e05d88672e265c8c46789dd1bc226f2433c9590a9a253a430c8b313ce02ecba04483ae160d2cb6f818d100e1ffc241836911ba271c4f988b3028a01bc39088458e5e036a1b4c023003a01e42ad850109e213fc27c83630c46234445389f1137e10a41b4480786620ccc19b9723124626544a647ff897a12ec4f5434b8cea19f433d97692b0a0d2c4e088a913f627f44c086ad8a9a5b2a241d70b07d217bc103882b0f52211443081c1031a07740ce9299090647a435689231ade0b5432989448d5b0d341908991135226cc4d34483919e05144ee43e98046007403c855b097e0fa446489c7138a26fc45089c1028a1bb4311858f017a07dc33d8487105e4a6440087eb2842120c1f7448786620cdcba543e986be0d841b283e908520dfc24386ad100e01bc45887ff1165201e1af836106ca237446d87ff8a9a568423d91928d5b0d841b28f4908f63d1a243c8a913f623543e789fc8853140427884ff06be13e41b0836511a227cc45389f113d601bc2a697152b410fa628084f109fe13e41b1835506fe23444f988a713e20da6037854d1ea50d561af836106c64572153c36106c65cc4153841711262284452970b1b5e118c45488a306aa229a153d7310a0200ac01184f1005213fc27c801d06c20d8c15388b71192233c231970b1b5e234446a88cb06ab0dfc1d984a123050a9e06b973100460d541af801d06c20d8c1b2807908c60a9c47c89dd111a26f4b8c970b027201bc4e589df09423d447b18f491dc23cf41db83b50852109c1c0838300720da495542a786be0d8c15388f12e1636bc4e089b7076612848b4938320a90a9e1af836106c601bc153837f03723d1479b8f4308223d241e989d8854f118c1b188fb2e1636bc4f589cf076612847a841b980de02f40fb81452aae4cec3ff41158172008c1af801d06c20d8c1b288df1426242cb85813913fe112c2f78463139227d408a8a112e62105c6d789e9116a01e44ed837f00de0ecc7a141158c461bd42a6864f10d2219c40088492ab627a4b89926b12b902e6009835f06c206b408a8a0911be284c0f781b913b602e449182dd0df20a9c45a84171422)) (q (ReplayFast.packedGroup 6 0x24340638899063e0c842c7894711c20ecc1f787ed0e6e509a1d9c3b126aa24dc1d988a3816224aa44cc269127d0ae615c890c911b223449642b991322472063c0c712750ade18682b705724a62450c6130549222605e94308b3f080499140c7921a22242cf80c72cda1b449a4459f921a09942cf489b83fa57922cfc889121a167c1118221113655c4238846f121a22242cf888d127e24b444a89271172250c3e78930913711c449f88951242249c45c89190dfa4f0244cc223062e0c640ee86d92cd9167e110859f0e1e104413181d509b12226486892b04d20994133888d2b6e222444d8899115e278c4d789a5141e02f4632489b911a10749e34899911a251c44c858f125922662bd86ef125a225449080bd03fa4a2a44bc46f02620c0a449c1fd2cb9223e1909668911b034c2d4966c8d5f1294357488984465d5243ec4a925c921de09a82a8893306a424c486785ca35ba3fdc6d70d9e5c9c18d43f186fe1f8c3fd83f10d92542220ac4152851059e31281430e8a1e3c431816728462186329882782265072140c23509c20a023ffc45b14fd1d1e049936a8e4b30f457d84a518691ab653f8693adea4d8a348c92b127e15ec4a346798c62150a32ecbe329ca2f622adc04100f5140e009868f0d2642a2280c8e712da127c4b544f983ea07cc0f88a588933088cb6b44838dfa38f2015c02b1e520e94895402b87460e847994013802611bc49e848300565c8c491891700260bcca4d8499117513c60fc93292521121e239807c890b0e948774483aee600ae0158e8286c33c7c1d08f2484e70e8c1d3910284d7074c939402b805622ec23980128057120c48b802b090a121cbb9402b84d616b4242802b05aa004c27884f90c6a09cc49181f9127a157448f84ff0a022522135c48505aa09cc135893c84e70d04281426b83f60d8413982af090a248c37f894115ba24a48fb892f037209ac487427384e6121c4914273890a09cc4a045038026248c107c70d041e49ca280c321268d13fe38095dc890f0b5c48d4485890a0b542438923093309bc44b8929121e25040fb806f01760384399881d2cf64a8449e4487890a4bcc16a801306820b5c13a8add112e24a4487891b089a01bc20781e32e1e24bcba4937926362052242d7132e460b5c4978add112e24a41bf806f1d0e09a44a0448388de004a21ac7950ec510a61d390ae86cb1c346b7402b80560b5c1b2891a882b47f440a43e9864a4b921b2c01305aa245cb83828706c7076c18b402b85aa004cb9189230e1a49cc10783630056225c05d890e86c7004c386927303a64bcc207402b85aa5c8c491802b00261c346b7836506c6126495088e32e720fa40a1893d06ca0d8c24c89492b1a24e21f4c3e91309103e31a82d087d3004c4c689812b1a11940a2897e8057004c491870d2e461404015868b24e607440e9831b25e61adc32e860d29d50da633c8677104d0d7e22b81c7261d0d5637b84ca86971a2c92342338c4a0b6432940ff9cd244f489683d322a900a637a86ac804707e4af2401d9e7a3d241d08f6a8027251407f801308ce24d2009c355127a03fc0098d270d320d841b1836508523324014801d1176546440b87e300460da406b840f082a0d2c11995191036218c3c786f706be0d841b282db0c4a5514a1186530a960e941d385d10bf6458442987ef28dd0da6a8c881b10c60d841b28cc90dee0d7c1b4814305b650e4089862509050da64bc806f1135008e00980ff06aa24f41b0836508523324014801d1176546440e87332716008c44d83692e265cec40a947e86d3226c37b94cb12f9008e693938b1302546440b87e306c6103c20a802284672604011c97d12f64ebc13388fe803b13c427c855f06aa0d84214836306ca5b1c00980292e2e16b4664893d0dee03fc693802306be00741b4807910c24b2c40d8817119227044bc89bd136e218c3f182db0c4a554caa2938b275e194c285823286d3008c1af801d06c2035c1b4834b9192121ca8c402986c20d942148cc906aa24f407f80131a4e0d8c2ad84352d8e121406b86f71a4e00ac0118029003a0d2ca8c84cb11aa127c24d88b7014e232a1a5c6f70972349c1af836106c60d9440d88170e8a121c965806707d22354460834b11b6233c19a854d0b1e46f48d2848110550fa6693836306ca4dcc4c083e9237a469423d91c2890f205c3f1881b10c61bdc4648979137a050c16d9545271650e4018872519de4de2242c6f70972008c1af801d06c201e4430918b2596205c0ff88c9138a27042438979137a1f8c0a186250b1e02f43908485105510d61b08365085233241aa893d0dee004c3ff89230e0e13fc21084350a06218440d88630e8e17bc35c836106c60d9436b86d90d212186a8c9577111d140e383974e886b140c278836106c6074c0ea843508051ffe1b08365085233241aa893d0682231c1b0836519921bdc1af95cb1036218c3a385ef0896044c3ff88c111b6413c46447ff84020d841b28cc90dee50dc09f814308c20fa430e950a8e8f194c32a862507d113fe1b08365085233241aa893d0dee09b449188c71cf110a623b835581fe004c6938501004613c427f835f09f200741b1847108c627ac4df88d106aa105cb9888a700f25c644ee806f139e0ecc7a88f3907b23d521aac4ff09f203fc009847109e2140423188d1137e) (q (ReplayFast.packedGroup 6 0x36611182210286051448c95711261009e06c80270e0649bc49b40c5818a24820dac40b278d03161378026818709bc18040278932036400480270e0e49bc489965110ce0ecc49f8919018e164419b8895128624dc45c80bb0dea189406181970d0607dca8d40c3897624da004c0c3112a002406c80ed27b9030e06b80c30012036413792a105aa084c06395b727b61af420285ef0cd624b449f89271286165cac540c381ae030c06c80090e0a13ecadb84110d761af436c8e450b9102fe10684d8804f031c12a827480371c1493740099276031438c84b9004e09b400d80bf0012097411180d925c2031c19b89a5115e0c2418380bb12e20ecc8458a0b299a2362062c02704da031c0628d8d1129031601380d9253e1af434486170a01009e01389208037002411180d925c21db400d88e0817f009c06280bf04de22844ba40c5804e260c4d680c512d902fe01380bf130e26bc4b880c585ca0fba05fc027017e2482061c0c704aa511205fc00904ba088c06c92e104da246411182212ae21cdc44a86fb018e0cdc05d891d126222e418492c6804f238406c800904464b8400dc31f1239002605f891904460364970891d04ba036434c80c70446085c110824d046241e48028279003616442ca893f04e2421cadb851507a2161c91e88410012518200dc223044208c483c825d061a0c2c063824d12761c6425c83370186006c12f877d004e073c37b841702860acc13788c520fa0ae44af40278efa1dec0e782bb0d95006e11080c704ba031480280d90d32009c84385150036161c41c88410f861dac1dd8d110452420c84080332752039c780401b804e088400d81c48187088c110823120f209e412e830d0616031c125824d127612e419b802700361bfc99f82570f621ea405d80c30eaa20ac3159087036a07161e881c4836b0884802851512761c6412e80d90d32085c91e8885036a222a12bd33f24fa097a118c25d018e093449d87190972036434c83370446085c12c825704620adc80a869112421bfc99f87a90f3e096c0c7830f07a2221441590bf0c4e145491e479fa67e1ea43cd80c704620c4433f86ff0446405406c8699042e42fc28a88e1110e57f4254923c8d23031c38c80d9066e1c1c470818f0d22050c45c908b12250ade063825704b212e419b830b056e1bfc20b876d84de248238cc20103fe07d4477826d1121105e37f86f70df626bc50583b312e102fe12e822301b24b84063876d017e26b44d089010f3e22ac1388a010b221bf4a7687b10f661c644e98223044255c44f684bd03e6036497089a1031e031c19b95fd094627dc3448821140a188c428830d20f2095c20b479f817e1db44d689010e32035cadb471984460884ab889ed097a07cc06c92e11342063c06380a9115602ec20b87b12cd20d1c37c82d5059a281220bc0d9018e0cdc11182210f3d02fe3b6822301b24b8405f818d082e096c054933f0f621cd438c88eb1122065ca1388fd269a23da38cc18d04460364970818f032222744ce9427269a265a12dc22301b24b8412d8993031e23ca20bc98f031e23ba12dc25b031e238212dc22301b24b84475887d131d02fe3b6825d018e009c110801b111a02ec12b80bf04b6227a05fc221018e0974446825701761db4013801b017e224412dc271082e07166789084817f031c12e888d267e1ec43aa87a90dfe095c05f80c30176071425c81b510fa088412e80c704ae088c83c825b2ae20364970833704aa13ec4c989cd061a20ac30e86232b0e275c1748964836b0884802822320f2036434c821707a2421c054856b0a2a06d4441858701ee00dc41d8718911b1db444648a181b2031c12a8223044213ec9dc86bd05a6561c0a78617249d223649096110972036406383370446088499f87b10f3f073c09f93b905a51db611182212ae2036497080c7066e1cdc136826f123a238449d893f126222e444a818f0df602ec96343ef81b2088c1f746918972073c3cf83110cea1aea12ec69104de1a4406c80c711c224ec49f826d0df6225412e877d103e234c49b8689253d1a4649084990d220c7c470469192761a4420b88e110fa24aa348d00b01b21a642d68271213e56dc28a83d10b0a2fdc420449984460364970891c87df185c15240d987de1a4406c8271082d0366348849907de031c12a827501620fbc4848921128e2474470876d01b22232348c3ef1242228424c83ef018e09544518275014a2424348914691471264138894711461bcc44a936d018d228624c80c71142229c4a3891d04e231cc44a48a787de031c12a88a581da09d2451c94706422472450c3ef12412266101965a911b12ac49d4417818e0954a5540d983e61c3c0d6927b0f621cd420b95b70822136410680c7112a22e405d80d900de249a3b6c6f32bd912664a38223062e06741f7876d09311e1e2ec94c30f0d1db6490832511c112661f78223062e067424c8921126e2f2c47043ef84da09bc1f7893b018e225449f89470eda24743f688e11b1a129c45147ed864612ac0c7933c8edb031c11197552536500c470473784460884b2743ef928e4a8416a826f08de244cb6c891907de250c49f86ef112a22e449393f10ed90fbe111975c8767088c17988a085730bd44d840c7921a031c1338894818f031c48682651241031e06381ff268e243444680bd0572) (ReplayFast.packedGroup 6 0x110c21e85a719ba38246478e1d02ba00dc07c8d8b0e521cf4a7d471b91da1c6c227490584e2156a46bc52511da113c33486e506ce113ca3285610b8a235a481c9050a4a23b42278907087a21cc4848e1d1c1211ec4814909adfa1b92483c90511da113c439871b120e383c71b83a3192d241e476844f10e61b9448383df1c75241e476844f0e36149448286692cfa385c1d18c9a920b110c2924903898a130c2638b9906fe2e8a476c525088623b2480c47b1cb123b6480850f0a4a1304262843d0cd611dc0ae88ed02423872476c50f11d924062a294070a4923fe24e8ad291fb098c13a48f38982130c3928cb9093e127457e48e38ce235aa38dc1890b4f1304262867108ed14962d388e30a4a21cc72a452591c61c6c2d3852511e621cc2228ce291eb0ef400796ea91e721cc704452591c6169c29286a510e6393a292c6e507a2149428c95470f7a210c1b388e30b4e23cc47a88df089523d626284c725ea5b3c6d548f38a32580a471c5250e36169c37283d11192238c479851911be3374225954725ea23d42e88ccc91eb14649c348f38b4e1c6c68488df8982131446f48e398b2169c38d84c1098a1a9468188df8ce25272464c8c9088a340a464c35904321454222843b1a12330c67a86a50a5e173c37283d1198e15ac91e48bf86fe313a292c71b05aa355c6878d51197a1444479821b117e237c698852506b6209442985f50c86130426288c908ed237e6ab8d510d4a23cc28886e507a2237c96b8d2a91bf22fc10d88de8e371b941e8871b1aae343c6a8851104361a9445f88eb11c634c496b8d2b11bf0d6446f48e39aae23ac10d8d510a4a238a475c5cf0ba223ac69e4525898a131c292852f072e34aa471c35b117e355c288882510a62f7245fc56b1a251c6e38d85150a323b3a38dc5a70e3622fc37283d1293210ec71a48bf8226112c9048e948e37169c26084c50e3619c423b815d10e91c6e01b81130e3600dc2d386e507a222fc35288e317ba17f427386430ac216b42bf94611081238e01b9462917f10ec75245a78dca0f4422788bf0b4e238c08980370e360f8c47d88f51bda12dc35488f111f123ee37283e31d2923e626284c31b6a37fc75248f5806e08a43b3884309821314a3e85d1194d1c6e37283d108964bd470982291c6a38bc6d387670d4a174438d48e3889e22fc2d388e30eba23b42228de691c71d7447184450dca0f4447a8e131c6923de3b58d1091eb1b941e88e131c5e23c611387670eca210c41d85fb09ce48fa2d3c44f11de169c3ae88bf0182355c47888f31a4a0d5c37283d11a264adc6a848f38b96173c7058d3c91e31aa468f45a79a4a1b941e881130896238497a87c11a2e1d042d3884a91df1b941f18d3691db1b941e88e1291d74bd468b48e9945a28a424e8a2a91cf153456c48e5a8b20bea471c6a918b123862868039246d237e297923c91bb48ac01c8cd491b70e9ca1d48d987424e0a46bd4fd07c9235601b93aa91a7060c338830291871a943548dfc8dcb2ad446181d903c2491492486e49193232465e48d182725ba2467cc17093a306a465cb97093a2e3a464c1831a351b9637284c10986231c6248c43094a2c02463c8c51606127457f48c5893e12ac62248c38dca130426188bb915a2fb245cc1b31be11b9626184c70dca0f1c46188b91cde3b2445d48c387ae131c26186e5078e22e41e98ec91c5d23064558bf4917f142c2878d56917b4bd46d346e58dca1b6c748857491770f641eb8e0e91733a3c1eb8e58916f0b4416982e7052d0fc60fb83f0916b129ca7247fb8de24e32316c62d2add09ae17287fb2b2e0b3c366826a8c2300f403b46038c22180c18548b38a2e0f64352938706e922c66eb8298915f14743348bee915b563c5f584a117e122ae57484a517e122a6379936c914f58fc16948a3894e4b92450c6ef0af6513a2dcc6fb0b71227e2548d8c8eef357c3e18776913b01849d041a983521a54ac14895879a15cc35d4891845e4af429b8454911f013c955488d81a200b2445c49d1701221e0cf889882a702ac04e8152910b1c0c35d48838a32520c63640018002003408e487d81f210c2433c4fb0a6e14d4032802c8d631bbc2bd86b0908b19ec24e882b102e4e623cfc6df0da219ca3bec21929450fc605e814500de0fc4422477b894e5c023b8c1f700de4c744d9476d8ee257522ffc5370ab914e629c96708027004c2ff403f802600fa300c0130c011cde00996a68d1b004c34641a78026069a38cc01327851afe00996408d5f004cb43469180264dea341c01325c518ae0098d8e8b47004ca0c412d802604b2092c0130249165e00985a28b2b004c9f2450580264dda280c01325b9126600986be882f004c94743ef802649fa1d9c01324ed0c3e00991fa861b004c8fc41538026054a016c01300590c2e009850486131a942c242bb8956389215cc1df292d0ade379888e85670c9435742798b225d8a12ec34115bd096e37a94f684030804b71425785d25c1a126c6ff2b95092e17596be8463143ca1742178402287a0e2c0932751032e20590a2818f004c12a80c70195065e0ff95c681b30b74a9240078a2a001a062c5130afd009e0649204801300240528009018e0cdc1118499112a02ec06281fd004e12ec0cb891326b21d6c39987af01b222e409782a305aa0bd41a786f91285)))) (q (q (ReplayFast.packedGroup 6 0x355c21e88d6823b014408e875d089e00bc37283d1088a169c6e283a7110200d4a1d87c10b9635722d3c051023a1d742608379098a11dc09a8445088e169a2e5c72d1b15169e028844f1686193471a8d57090f0e9c9c1437980a200bc36986e1088e19ca08ec1d903ce019c01781130316014426081e10dc2130c08e940f038229e208ec1d903ce019c017818b29a501461bc8051088a00bc08e84870b9632c2243c48700a2111408e85a70dca1ca436d85e929e633a236dc05106f253e464b45e9805e1b940b18dcb07ba373a2e5cd0302c6377a08ec05108861b4c36d86b50dca0f8c2e5811d0d4a3a3a2e5c0510dca11140ec81e7005e0de40c584c307c20f8c24389011571121e0ec81e700a211140178379031610ec22188730db61b4c26284c71c8233d46ea8ca102c6121c35a8ab115660dfc557448780a210ec2218ea90d4a3a921bcc05108760de469e83790b4e172c39485e886f3014421d8445088621cc1bc8e5519c6390401b85a72dd90de61bc84870b4e1dbc2e5448780a210ec22186e507a23aa475285190d4a23c46f843798dca01441bc8377090e110c464448780ae121c96f476f8e52014422186d30db61ad43b794f91ce91dbe07c84c1098e173c6ad8bdd035a214c47987ef2dd610bc24f88be8e53014422186d30db61ad42228873098a130c263847b189a30e4628837f1caa338c2e78a4b0fee2f722f4c05129f234c22e5c5a700a2111468188731c9e110c36986db0d6a1b9405888f30bd206cc6fe45a780a2110c2d3411d80a21b941f184431d2901460288447023a38d4a5c80510b96060408e843f1c3a111c71a8d250b9e130426284770c8614642fc885710761b941e88d891a8a38ba2e5c11d191e01442238e35087e38742e58d250e4f00ccb7645cb823a014422394b91c690a0e45584ab093a2b9a08ec051023a24241418c770a2e242442586e507a21304263804f07461c9c06b96f11a6d0a0e4848051088e355a08ec7b50dc9014601788c308964bd4028872911b600e408e8de31b3e17444598dde823b236c01c81e7005e1b8497a82cf26261b941e8876f1b7a360c158811d246e146c6ab411d81ee131426187b70f821e043a08283023a172c0ae962f08711dbe97a86e507a21314261851724561ef4421876f01e210e427b85cb09de36823b7c6e507a21dbc91587c10e8200e408f81b31b451dbe91587b70f0203dc3b748db83ce00bc37092f5059e4c4c37283d119a234246668cc30a2e0ac446d95471979236e2e884c509861edc3de8781108634742fc80f10c8633ac21c472980a2079c01788c308964bd442586e507a207640c588db0e52342466685170ba248dc3de884319ae17ea3c1c2db1b151ca697a802f0f0632146f18d9f0746145c3944783a5ea1b941e884c1098a130c3c180f101ee10e46408dbd0b960e8c0b1851724564a9c3de81ad1086356453c47838dca0f443c188df0f021dbc65b8ecf0746058c96748df8dca0f4439c87b7023a48ac0b18cb68f071b941e88c811b7a058c46e476f8ba252d428b922b11ba1ef416d946c80a3079c01786e11186112c97a82cf1b8a337471a8da701ee17444768051191e058c08e873f10b62f74717405181ee00bc6e2884b262635942978051056234743c1876f0469230e46188df11db337401b8d2491bf00e401d8cbc91b7236c01c803518e1236e66e8031191d230e4618d251186337421e8e1d01f2199c26084c508ee0574a7d873d0ece510a461c6670982131423b843d02ba230c3e087410ed65d1446b48b9a9f6046c07c88b891af34f4a6d8cbc91871b941e8923706ea146c6a8484b90e638244258447087a199c6718e41007203e44488cd510e6338c01c86e507a20dd47274891898213140ae8476909721cc704802f1b921b941e88e550a2e212c2258ce325ea48ac6d587b70f7a03dc2e8878110862374a5a82db0bf1212e28b88730dca0f4421f8e41109648dc3de88432bfe1aa46f4484b90e600d464987b5830202a403f4787807233543da471b84e201fa374c26f10f117a626284c70bd22c1a2d3c8c318b11496183878686df4cdc1e7402f86de138c1b7822f0b4e113c01785250dca1b6c36984c30dd210ec38d83a507c20f8c35a8e951cfa3964747847b0d4a30e238dc6e507c6326a374c36f045e169c227802f0a4a1ba438d850d109632dc44881130e52112c97a8c8091230dbc29285a7089e08bc01786e90e36212c65b86e507a214341b687bd10861d7421f8c7719425b0c644484b8dca0f442d3844f0a1a0db43dc871701820dbc29284c1098a212c3ae818308ee190ca63484b82261b6c36981d903c21ad40e088f28e531b941e8836d0f7a210c3e087410ba2212c2fd81ad0d3223ca38dc5a7089e0dbc117802f0dd2323c0278d25089e00cc06084c1098a08ac9d587690c861cac92684768dd30e941d08c8e8b4f0dbc29286e5098a130c263867102da237c96f8ceb28ca147c2258439004a1c6a292c22f0dd21b6c36988911c8a11521b7c4c1098a14941b7866b29bd0dbe2d38c771a1e149437283d1098213142238443087a19ac23b8cbd1a4a34f40ae803901f20dbc46d844e86df34941ab8d0f18ee013410d86e507a2130c26388731a560e8c1b787b70e2651942b080830e370f3c2e283e48b4f1494476844f10e6240c46b871b088e) (ReplayFast.packedGroup 6 0x44b479a83a722b1263e1cb839909d652da4c6cb5916f20b645df498b888a0ab20acc1590c7e0a1c16949898a6619024c3c5dd0bc20aaa4c2c5eb0549260e57184a917c526066078e83185125fe16d8a3292fb24fc9b8497b944201bc5654979948a01bc5c345e58bba17924bac575061507960eb81e5031525ce5b0867d177125c637b86ed18b525be28b851b2b5241da4b6c51d0bba186a4b5c093080525a60b1963a92cf2c4c255849d1615259619d84c10d1f130c3474963825600b24afc6d712bd258687d8f27074644124afc575127d2576a46844a863706840f5810706350bb638682ec92b721fc120495996d22e24b7c8b8292af1c04369495392a6285a4aac2e726e1254e16b8a3292a30b5c5ac468f8d1e0c2a31bc6370c760c2a4a7c4ab15c925360fd8a1a8bcb1794225494b80261e7a4a4c4f5126d251e8e6864d239125164a28fc71dc60e8c7ea4945928a0e9c1d08ed8928b3b5c1d28fbe92833f4c7e283a31dc124fe31e8639061524f62318422927715cc2604939a606545a49bc4fd0c8124d680d902307424072498c6630cde1302497d53308ed24b68939145074244ba1c9c39308ed24ae85590b4925346748b28f4107423d2a214d039125210a4783492987420e8c78649239e5e248c8a2490f8e12180c357c6af0ce500ae015890f2245248e1d2912e89ff183436b84fe92431a2c306491f8c6a19ca306c60d2cf124762328a7e9237077448cc1d50381245e36b86cd0ce5244eb058302921f44cc1d38f2a921b44bc79783a3224d242e01884b688bf117c1cc4909a0660e9c77649078e3207aa482c0eb01ca07aa481c0532acd24061d986b491f71a3424848f983661aac57548f5855e5802479c6ab0d524732477c6690abe0c0c18085332c3523b63e187ef077a003c21648eb8b9e51aa46fc5e10529236e9b196070a66157a46bc5bf280101f6073807c917f15cc1e7407d80fe062403e448d891a0ae243bc6ab0b0920f613782fa80fb20f403e80570082147c461855f0a664894675807f004221dc14a813508860ab23b9c56b0ee521de22186bd10ee2d1241ec8bf04de147c461855f00fa015c0208533244a20f4221844511920ab43da48c9a21e43943559112918f418c82f86ab205d230e239807e917f22e403f483da8be4c5c07785c5117e1082184c5110d4a20f418448bf882211d42b045038676140c2604829a4961b0c6ff44e98a2215a41ad847b0b9e20a427487d90fea23d245ec2710ac101f6020807d120a22e62398560913b12ac24e8af8834b06940bcc1a1005905be28f96cd28be010444e83dd0812100c068807a825b010c0b781790dca04b405981bd0b4d04460a88110916707549c048ab867a053c0f5489dad82595a135c28704d504b600486e5008604b405946c58dda1b1434e86509123146caa345978b2e031e063826290ff017c02d81ea8b43077494091eb0b421002439c04f074a058c018807490af145c98042ed8c6a0bb2425c67d06465b923ddc515044d1ed65979457168500be017889c80ef00bc03b4611805e184229cc02f0a711dbe0178fe28ebb00bcb7f4589805e1622396c02f27dd1ca60178e228dd700bc95f46e5805e56722f2c02f0bc9177601785dc8dc300bcb3946db805e4c92369c02f2d19199601794668bd300bc95445e7805e36b22f0c02f0bcd172e017940a8b2b00bc2ca45a7805e4ad22aac02f10fd131e01792bc893300bc24c4417805e105a262c02f0cc9130e0179262898300bc37541eb805e07aa084c02f0bca042222ac02f037a5412227c02f113a0e6a1bccb0d118d0a0e29a949084f70b7474141e780ae4d7a0f0c4f709de15720ecc7630e2e538208ec5cf1c05030601994ba80a300549f9402f8f7600bc1bc8891023900be08e815d09820144370802f0da6030433994d081830474028875d0aaa058c0ae844f0182130426284c70886076416d81e12726079c692850f285e1d8c38b84771c2e15442d680e92a05079e028844f0dca0f4428688e11c261ee413d8d2a83c3014422786e507a2323c63b850d1c2507660ec81e1038200bc37081e700a2115411782d1023a057426084c5098611dc309860b05062f422aac11d02ba130426286e507a201443ae844f005e15546e288e10f721c5c23b8643005e15546e28051089e0304a638c8528e6169a2aac11d02ba014401786d30982131437085e8823b01442aa940700a21554227811d0a1e50bca3c876901e21cfc2f088b88aab0144227811d0a1e1b941e885550b96044ca3e844b1c2622f22e5c0510eba0144227811d0b961554370802f0da619cc28786e507a213042618e131c6a19345a18135027229f455b849f1575172e2aa8051089e0474287802f0dca0f446e28de30076551c3e0876b10bd15562e5802f0aaa1b922e5c051088a1d74227811d0a1e08c4a3e94790ece03e442188fb0c9a172c2fe45e9888653722e5c6a511f115561f18dce823b04744778d24823b0474028844f0dca0f442868555007231dc2f493931a560e841b692f90b9517a602894068aab0144227850d023a1b941e892370f7a210c63b93931a560e842e584470aa9172e0178d1b00a2113c36984c10dc2130c3398d570c9a23ac61b8c3b093a479a2d3d3931b9115560178d1b00a2113c28686e507a248dc3dc87170f821d0406085550c9a)) (q (ReplayFast.packedGroup 6 0x4fea1bac08f12d5031606283749abf28dca838a4099eb0344add4a11946e28841928a46890b43e42428f1c925f09bc508892f10f128466af826904de09c46b2899d1ab259246b4840719ea282c6ab83f3005624a43558a109ad334945208bb715262e6c5b988898df201bc4444d65abf226726afc5c50b5a444c84d856b1e42407c507974c9abb01bc5494371a4620dc2692ce8316ee28dc69295769ab32cfc6008e8316652d7e5b58b9728122d7a6abcbb91d062de26a5c8792722300268dc54312c9282e6a58d1b07b2282a6a8c129037a00bc0164d4ba1f6446c1e9910a992343a478d90e120fa00d46484d3d97562de45df95d1148d34de156925a935b406487490e1135a41f250ac1ff03ea2852062d231018934c687995b1203d23fe25588fe9a5709a4a91413d9c0a04f2693c6050c2a0c2a692d1fd1a3f5cdca1380bb16413476055809d0d21346e87b83d721e1345e37280b295db2bb45444d1397022b2c5b497711711343e138853d073a101c6b84d09a1c20f648754d03854a516c1564127824e1262509c0630d210dce2898a1306e533d65c88b6b14762c7c546806f0829331e2b5974c95eb5954b674309a21a4454184910e955f2abc879450180120cec4b286d70a02178418c4af195e22bd221ac021198d0b8e17184350451224e51c8b6916fa224c5c2453d8a8214f2677c617180133a69c190e099c75174a134cdd8dae18bc2804cd7ade6291266ac1350f6914f6a99839727da14f41684cd38bde59da668c5a901a6098a666ca17148a0b7451b4641898214e43204cc7803e06ac43f496387c617f607684228bef282414c44df8bfa137c2fb413b8276258a661c151081d23369af8021119929ae2528a6a997b16449954cb98a6a1572611ca09052d300e6eb926895eb2bd46018323184532de073807e996330bc607832515ed329eab88476994345e4a4c906e993750545db4c9797122da41908b5c98e731cc1ce4c93a8962f9a647d02f2706449a644cb6b1d062e42604cc0906423122642c5c924da568a5afc32116bd32068b383d722e5268645d89a091ab23547f64c778a3247821cfc39f0b912bd65788af498e74a9429c4c718e161362632d4090531318e36f895e98b713ac97e4c5996862cbc16d8a828b570a5c2d586ea9413041c50449e78366279a628c6e30daa19ca627ce4b189b2ccc7418b3e988b2f8c7418bd898871b0c92549c38216041c4e18292986f2d0cb378b34986b2dec5c9854d1729306e2b883cc93cf1aac25a493b8e0e279a2b8c5711275305ea4f83cc926315c42b9893098032a0c5998bf785ba2d0a4abc95705f12aee55d8b7497df1b1c9ca4bcb87e6505ca624b6783aa100a4a8c95116f12d3e19d89fe962718d42d14b0b96be2dac1908b96960f18f49b04ac7952a2b1c5ba484b97122d745c1884b15952c0e27a84ed0ab92bfe1908b6095db2a1c1908a9891cf239c56b4ae596c22b541918bb88c5718ac2004adf8db2100256ed0e321d20e848704ac785ba2eea55dc54d16ed2ae6a919288898f4a9426349678992259a281c7090a0522de0a788b6912f04e444b4ab78a2a3512462c4a911891ac625086b084671be41194ab58bc622c24b8c6f512e105be0b7807c939f178c63148af853a22ba2f5c5eb139d131e11784c68a7f14fc2604ab386b65d420c9c21d0325167e2c7859e956312a476545a3aaf6168a46ac52d11a92abe8209112954f375c6ff4501801214023f2cb7116362d6c3f28b6c954b2dbc1bf8b6c8f132bb43c48de494fb30843788c22859f0b3cabd830e94a72a9c2c04a2985ba2b22512cb73176e0b745494691aaf61a4250fc5cf1105284e9188580942343dc88083a31e45283e88990f307b2443a46cd02121ee440446c9118941b2e44a838b6a94170f548844a09821607aa503cacb17120c945b44a018e1219ca4ffca0113fd2816b0b89c492a3254454c4a0383e65704a908623169d28066008325063e2d9a4ffcadb158e2b224fec28b062d27d65c88bb915aa2dcc19280fe92bb2574155497593ea3cc2280c50112e919a600486bf0cd2491a4fdc6bf248d27e65b78b6d1692365458d49f795c62f641928be684bb097460049f5a2a640c467b913093e71bc4abc84ce93e33d6c8b783a7238518de31b84c093df06cc49949ed8d4e3d824f5c47713d310fc66449e78d1213024f2c6351ccd0d2637c834893c7144cb19858293c343eca4c902493bf548cb7d479fa90e08a2301c5990b36180c3cf49dd845e090c263c08b098d276e1ad941e8cc31c242df86610a05276636686d90b9122761d28ef48e4b1c9444e8afd093e30e24ebcb89170612ac56549d5889a352a4e9c1a70925274624d84a915a5272625389c8939f0c540858298939b2a4c5b982d716a52556143895493971be4afe49c9895a2b524e3c0412d6d18ee31d854281b3051406c49c5adee2daa4e1c33b03d5044614481109383002400986b6937f29c454c8a892ee22a424dec7030b921b6435d49b7806650f24d9cad9158a0b6456449b18d9e364a4d7c3e124e926b601d8c9093530c3c1868300934f46348b983a1239126961f0948893470cf4185893f0bc2561a4d0cbeb29ca2f6a4cfcb692bbe2e0a4cecb691d062e0a4cdcbb92bbe2de24cbcb4d17162c7c6ca8b8c93272e44aef8b6a88bf00bc22f81ea9323) (q (ReplayFast.packedGroup 6 0x2cc4561831f16650b36098839a826704cc23982cc82670b34099813100120b341cd813283732dac5c88b9726ca2b32099c1330d6618f2099c1b9059a18f40b9817d04de09c41348889115204cc235841108164dac6b883990dca2d3c0154133859a06e4137863d04d21f2c44485c104e2363c29e840702664dac047840291131f2c31e82cd04de06e44d8936319a91f2e134863d04e20b340dc817302fa09bc2d6888906761b949b583d11922281cafc8411121d18f631e82cd0f9609bc9dc93632c921ed23e5c1b90c7a1c0c13482cd03ca4b2413782710b5a2f3c35d93b913b21a2467a8a0b192258ac20884070f9522264ff8c911a12439a31ec2cd08e209c40dc82cd04de4b24444892f04d222a42e088b30a7a101c0998403005627fc6eb968a8267101c13883f3026654cc9b1863d1a1d04ce4fa898d1366335c50280ff02660c9405d8b1a8a7b09c445485ad08360f4449f853d0d8224a4ada8428927f26344d98cd72c26347c8fe9402925f06e416689d913620c749b189ff2bee5892444c1b9059a4b24137827104d222244548361121e11ac106840b27da062a487c1b904e209bc4548361121e101c1f98a0b1389243e0dc82710b5a106c69283d115aa2ee45b98325192122a65b48a07171228e44548b1c911357e42d689d9141e0c744ff89ac8f973494afd41b98b8a06e2396c6f725b21ba637b864e8da70834b30444f805e07ac22780cd005913fe1868064898704bc1cd4485927e4d8a1f2d37516dd0f3e5b48a0713ae587a0dcc2cd08e206e21a2cae1062e077443343438f9616120dcc3cf04de170c2df82cd04e20f940dc813126d61d1c21f84470122124c35e84c2837309c416685bf0b8609bc13483cf07ca119c00488b3073635c4a388401189a2cd45998b3f162e2cec59c890d06860d140dc43e582ba002409a92c903ca0ab4151839b2c92147421e8e451c0a236c29a872d156a5a2c68989f5140a544c58691bb22de58ec4a043cf890a02c41e88ceb04de0b3423383cf088e1af41f287b525b652bc6eb84c396662d14561977116790f9635e8271203e444c87295a92a8223c469e43cf859a119c24280a101620f4413785c30b7e4b2445981e5079e1af41f287b5166a4b6c9b186d70a660c744ff86eb121a00841ce43e58b5a407c88995b521350f3e6759465260e10f472283e5010214d420083ce890b002405782cd01420c34058826f2c9204d445982ad0546147472288db0a6a219c145848513425892242c2cd026a119cb24826f09850e6e055809d061a4aea056d4d50ec9027e056809f06190c261cb839909ea2f5a166c2cd08de0c2413784ff0b820b34208840b090a0e6c00488791802352c29e95432c9200ac4ff8d1d0272257c33cd6e1250513fe242839b06120b3438785c924da4b2cad5853d08d21ba2242c2cd090a102c1cd83090e1e00242e0826f166a4bb4b1184ff220e18d468e853d0da6344c33c868c890b0c24166870f0b92166c2cc839b001209bc59a9623220e243a1cdc2cd08de0c241668271125e1214afc8361081622245059275250613d42b983970736116ca088d7091130c2416684852bf209bc205892f04e22222242c2cd04d224bc1388485081609bc5bd8a0b07622da451c8b8716fa2c749d686f903fa56241a74485925e0c24166870f16f62abc0498c8486c312141398360818b1a94062488994762e545b58a8d11122e2a497c309059a104413795f91b5e0f442d689ad140e232620889bc917f01bc7904309861211bc16643098b8a0c22317c617248d0c26184826f0c5e2cdc6008a0e8c5f0b34137830927a61c3c1388d7108c618bcb2484d9141e074c43c96231a960b444ff8533073a2432317cb9516d62a345bd8de117190c261378309059a104438784d903ae0f9404980090b7e18bc35d86bd0c2a006c1d988bf0a6a032a317cc0112da444c872954116890c2616684110e1e13640e981d11b5e0f441378271061221e4b118ccd05a20b2c14386d70a6648cc72289ff055a10fc24a89bf00de3ca4a4c8eec86130b34137841108c60f442d689e12c92130c223843f0611130e13882ad0bde232469e441780420354504439f88ca0e62166c92f13ca0b3420b87090c6a19cc317840f02a20faca9981d302aa49cc1cf85c124be09a4261894b04e234746c9926914f627d41bc84cd103a1ccc58b8b3326b228c21cfc39f25962cd24f2c9e50c5e09bc7254d93814202bc348494b9296179a4f2c62f04de31324a5c0090b32166c4a5462f882e24bc38489e50c5d360e03781ff25aa545a317c417125e360c13880090c061c242e486730c5e245c15685231a063374a048d8f87be1d1a6c5d54122421aa488d4d89948e28dc1908a3499bb18c466e4c91a1d2438478d83a71921360e309892e9ad71c2400485030dd5254e4a98a3699eb0f7c2b8926882af055c67a498580de2a2232fd127226a0f548a34417925e15642ab8709001217142df865f0a0609bc4c2833d0da6103c20b868d2a3e347468989a193fe24324c2c26f0b8a26147258dcd125e16fc004865f0a0609bc4c285590aae105c2e28e4b0e12130434690e513fe02c404e8c1b155e2682643cc8719661a9c6564985925e16fc004865f0a06199c4c282a5065e16226b4ca3917062e240ff9398930b26146814d658ad6087a4b5c4650bca) (ReplayFast.packedGroup 6 0x1cbc39987fd0e422074316818d099a2fcc212847d168a020459e456d9aa22e0a240c03329590efe2b6848110fa481c1df407b8032008403d40d580a6035257bcafd15f22bda6dfc46f08e20c026dec1450ff50f961f28b489b6b2dd4a728bb49b6737845d34dad8b22562a57cc4ad09422be26d0c6c920b1361628f837a9a7b36141bd4d219ec2472c1d2918e931f118c4c74cd9843214ac2744c9ba0de0e9482648298896116c41442d398460b4a647c21d09d12fd62968234960f2f9c5f2857b17c126de4db899c85970b2c58393708a7314e41ce4ae7ac0a40f2162d5db16ed025e2018097058a0ae24dbcc9b157525be4738aca8d07470c7ad91892a6e417a31bc96f2089123e66c922088c30884031802c86df199c2b042c5891e0f32104c63708c104562f18d3c820302940738115026a044c0548101029e0cf41388905031a11c45fa4115820211cc104966108ce484c23882d504e230dc08a8b428203039c080414b8daa4fa2080c26d01da028c04d80a90012052c13884730ac2040434181350f6a283cafc8be0820311cc238846715ce09b407280ed01360024051830d0152052c0ae82d503061f74482899d04e2158400492cb0202069c1cc839d1a420ff2080c04904e21584aa488e505aa182406b89b706de0a7430b89c513fe04041628f4c95cf03b40a5827108e61584afb8c8e929f253c6d08ae6929f2fb44a78bea9b573c149568f389553526483048b789fa22da4fccd270a45257653f826319a256aa245c9f913390dbe2258aa709162572086c10d06dd045659f8ac3022a2cea1b7c09709160dba0a5c0e7029525665548b82829b119c6fa414b841225646d5814d029600242824dab888a062a6cfd1191e460e948804ccd8eba07040ef819918460b9c14c4959814a25625facb3f166e2d04a738ac295d7143c285850920ed2b9e57584a917e925660c1895893932b9c4e493528a4b15ac292495992b209c40b680ed087611cc221815d186e3332501c54d27c1256607682712cfe0b9c178843b08e611c423382d50886057435e8959199a280c4b68abb064a239a4fccd511d0627e26a8cb27174a2d4c6ca8b9a9407280cb08950716de2ddc55d8eae999b472c8de906110ea3faa501cb83176e2b545b98bb50a9a280a64dce83193531de5c2857b17112fc611495f318ed2aa65c0849f159527264e484a317e1253610b894c94b3085c55481f714b125260cd91eb1292306a625cbb5172215ec5dc4c1f9476290c2bd8a46942b2854ab58a929553085c4a68aa897e71bc42694b1183ee2502584c7c50e752c0609c936a919f0f641ea8fde9177233c25388ba929b07fc4a648df999a237a574c08f01a929de6a8844a92973a7c53b48ad915a252a570c4b9097a12fc62549c995ce2ba245dc8cf0936307a456c8bb115a126c5f948c59392367c56d4379918a0de45808b1109422c220bcc31715c205e26d4c17b008605c40978d168a7f090c29d92a50a7d369e0c482ac97170cf45c58da38f6a36fa6d0c4a7095a2ba26cfc4a91771126609484989b27058c7ae4095812a18aa65fcb31168a0c845994b138456143ca5e400d8e56003403a49c1a3123d6c82f8cf7238513a61eb84e888ab077c22a48958d4e225248ccd71197d231646289188c770ba458945a58b4a18ea446c4c9111924ee2e2816c91e30ce449d416785b6059a477c51d11dd211625d884488ab074422a48958a2223c2380c09311290a3638089c085170a341454137826e04a40164d51838206640cf84389a972d4c16d8a929a7b0a54149810b179d2f6e38292ea893308bc045849897ab2fb45ed832117a918de367863699d312a475e4a5799d24062516ca0905212856ab58a149233569448c4a23abb2288c52b831f145934961d2918895cf2b9c9a94d1fa4ba1ec2573c49b09522b9a1fed20507fa16941ce4d1d923602ca689c0570ab52bfe8f991e515fd343e8989153074244a2684d129293240c266ac0cd0801333619d8290997f0024702873680e300cc0384c9187423c52642cfc31fd60e9c76e4c5788c64fea624c1bf1aa10bde17b8560923331242518c568b4310042d0891889ff13fc01646c78d8e4c8a62fcbbf176e12ac56c495d92ba1b0c5534bd9806a00e47684bd797722de45df827b15312f4e04e8b8d815600b2093c22f0116049a18acbd317b20c7c57142c59bae2b841e642c385860b1418a82b903d50c6614e831897170ce419d825c969f09945994b21a7be0c0a4d9c9b322992c368a28f2f205e33dc8974affaa46090429d805b08052ad67e193831f010d1618b81db068925c654c8a91093a2a4a446c9710de21bec62f40cd819a2232557d28908ed27a6a9189e92c192a9e91782aa927f24fc51048a7914e0bea31dc3910c7529ee2c8858f164128160fb92f693eb14b4635431583d60c5461149e5861e0b4a4f0d3e100450c6618c831713871b34ade44c78de64f02122c4c7048926ce89d90bd225632fc81949ad9e6244a41d39152934336ccaaa496da8262ef24afcbb915fe2dca4a5c8ad17e9165e0cf849285170a2c2cb4941866e5b7249fca47064628d2497c189196d1b8e155844b154e257231bc6d70dbe1b8c31b490f93860a52454d3f523e63342444ccd123e647923e5c131257518f614389550dae0c622b9c57324e90dc61b885828a7b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57408d873901f22cdc0808a310b0607fc5a28457110e2cf42bec42708ce2cea22bc6f10fde133440d87d1122a244421784310cf627cc2bc857b0afa2d04412826f0c520e0459983a90662149c4224453884a115c22981cb074654ba2c1c49b0a0b221c59e417daaca0c020b9c10102fa05cc68b448181ae141402491e288eb06cc08d44378ac24b7c099422180625bb2003c00721a9048e23a8560800f437c84b856b202e001c865851504421d9441d90c121b60f649054007a02e437c28a82210ec61c5c3b2883b0ec24834003907b043236ec6db920921ba14b409190cf198a43441ad8569104a10dc7cc8037212e21bc956867f090209642d685830aa21e7c1eb86ed0c3e21c4416957f0bb5120609190cf198a4344110876101da0f8c84b90df0f8610741f383bb07ae436a21bc123219e331486883e301da405c86f851504421d9441d87610f86110486d90d707ae4ec491c83e72951048e480800720f608843b087852baa482486e87690e56405c0918f1919ee265c0ec88730dea18943c694228247001c83d82210ec21e14aea83592412437429683e301da405c86f85150eca20ec3e182191b7636dcb3a812321a215a41eb920f2472209434f86ef0b5a16bc313882d083a176c1f393b082470f8ca4584ed01da00240228db9038a048c8f585a7040632da110c22121ba405c9048d11219508866e09016824703a4049873724d256fc48c8437061a048a003c22104aa425c24090dd04d2099486f8b05219605b4860856b202e14541528729000e161c59b80b10835120680b887f1e32143c110909704aa36ec6db8c690ec2437c90687150ad621bc12890d100160224042893b0902494c0fb90d50eb60514a3d9699219d24ee1d383a52196433c66290d490ff015c4364221844224ec43f8f189277405c49d90dd18d21d8438a80331b7636dc86f90970ad6548c8678359009e54dc4cb8d1928f6064c0fb80bd028a1d6a0ecc50f18d20e940ec4221a02e24ec86e822102ba548c86789971e324d84a2884eb09ea06244be49f98a1e0764a1749978a1e0e94027848092774d7c02f85370486265c49d90d4932f322cb3e90d4920311147cc487fa62e4352433c0e714311ca61ec90da82df5ad40b74719a43a046a22ac05100a6005422a81bf0b4d107e1f0921a88372b0c1928b32848f21fc123414b88361c641e886690ca203340da80a5013a283c98b93b90296282c20f83e707e61ca41ec91191e4640849cf91008e5343e478e90ef20365a5468c441b8cd21c641e896490ca206d4052841b0846444a38cc7190e5202c405286692c920d4c32881b5181e30a452e8201083630aa394c0ab0162029433496490ca203340da87290836108a394d5f9274a43fa38cc0b1014a19a406696490ca206d420d86858846444220fc41f0aaa0f2a334d64906a61af43058c008ca3110c35e42c59d0607fc16241238246524a2d0c5a124e90336b2680cd0ac117760589488819b02c406640d58df21942066c0d5019a1674381926f00121af435d851d07661c0429a891b08050336381926f00121af428e95a70d760ecc29a80d501561c0420181290199035613480b100121c0c35d86bf0d7a147496f80d504de1774a20813322fe5c4447745dd8d7a110c10180090e061aec35e851d07661afc96f80d50266060c0bb809d038202ac0ee819910cd0356b24807d03ce09bc3818271083619a417d83032b4e0cf4101814f013a03540f593b90e51106ead3841a8b9309c496f848580fe04ca20dc5c90e0649bc1378271001206d435e814b27721aec28e85550d7e0ecc96f8535026601fcb4d80b1040604c424283cd03821ed40ee80971416106c80f949921e5172600485c909d613b44fc45c98e061aec342800907661b5c38185c924de02c4055809d0e02179c0da8ec30bba4a3457f8403059e07740ea94af0381177613881332ca6150a0dac46f036a1af2169c06f147506d69e38df91b5e110c2f78c2d04e200240da86b309ae1c140d6926f2b4e02ac13792832e2207040a586bb277217740ee81990e321a1c2e2860918ae118cb248901132e08fc1694997ac2e265c6124c578d32233c07f903b006e08a43b487670e7e1e9419688cf2c922d0c08d815d05ba0c0c5054c2d84d237e23cfc5150f3d30966078a5d184a574461649018e0a349c48084ef18ad37f64ae91e49bf34f1c6fc8009080a1acc26b87050d7a49bcad380ab03821aec38081dd0e321a1c20183951a4d2c1628f85fe919f2c144678fc507ae3f026fcd3c71bf202c420e4df981da4f1a6f8c03d01d21b6a6f6d629246d243e01a923685870b0c48744db89de13ac26d4de98072145c55e411d86ba047223ac10108ea108a169c5cb05a5280e501889a8ff71bc499687fa9bcf20740e5933a9bcb102c9364de3828a50126efc1f90c460b7454e4771817616443b84dd9881a5b026eac6ef0af616da4f0c2dd13c1373e0fb806f0df20b74b4294309b9b07dc037931e9b97372c37d95689b972ed437a8bb69b9315ac1294dc597722d8456a879d8f3a49ea605cc0b04f1354630b92ea97e745cc8b383d722dd2bf61ec91a288fb01fc59f8a3103fe2cbc0338afd162e02ec070847d0e662cec40e957708da2d0a57ec07f04ca313423987b490fb09a458b4721a3fa037223ec14909720cd40ff80e10e62) (ReplayFast.packedGroup 6 0x1152289c5132e8d0cee0698dfc86370cec18d4211842231c2096c2850259156e077855a8bb701049d245bb85aa19a20d0c1a113f9160e52c84c9129915f646692b28517088c1454567808631221b8c51306e103161ec80c48a9714d457a451b8d1620821e3c067098502561e68095078d141624b8b8089b71bd43778c40891307bc0f881f3143511fe830889d2091115e015899e8837106c5a2445381c24a1c2dc4451806600dc76e4427884e1bdc37c8c10884f30ec37f8c12882b1054830850d20791056287851b22e10e36a2e973680ab01547e59003071a0f647fe438d9f0e0154a4c8fca80ab3fbc904805480e7522402ac05500e63b9c7f780e907c64ecc21141d988f60f5c3bb40c1999e1f7a039d00101823fbc90090031fde0f8c7c38c690ec248347ca856b1f7a01cc02284eb071a0764b0682ab0486345412a951483b313bc0ec84db19e2001cbaa8a74871b3fbc1f19003055a1af45a2857b166d076604180251b920c141838297000d03068008055170a01541d280c11fde3f6453f80ed07c624f202ac0551dce16b47f785c520023e1c03981d91a563f6202ac27100fe105402c8fd9071a01540298fef031209bc1f18d710d7a570c3ae8cbf1f7910561388415084e156c7e54427a9323e1a20ac427082a3f2a213c3d1291613b480182711ffa01fc1e883d71fca07144439268882b09c41b3838d1fb20f6e01e9652871b3e1c7e5838d2002143c2d683a1076b56cc41a87bf28350e360e38fee82df039c0b741c78b8a064e2b080e7118503067c380739f1a013429680330a1e3fbc1158c6b0ec21e143e18235038e121c7e58cc51fca400c1ad856900e610ec7fe8ff707ae4ec423d8d9511d901ce296804d006608ac3b08785046a1da4395850f18d6341c03980c102862c440c98f94838f14b4026803304561d843c282350ed21cac38a80671fb2071c1d28cf703b20e34a9b878314090eae2968b1280bb29fc668805d12b90ea64b38b0e870745ec7b683a323310e068568f0b0746429a1afc4ab14d50cf65148ad8865f00ac59a4285850a111c36e833b0daa0ce423f80ed014a1ad44ff8dea850b0d7c2d684470dba1b5435b8445050a0cbc2dd833d1a221d9441d8183196e0e047628df705865a4475f433d86760cf419c8c51054a32fc6d1438195d6022c29687650ec620ec38b8553074e32b463e8c8718fd0d7e045822f067a0ce4433844511c604ca161cd971d7d091e6c590ed21ce1a9487541e58dde1bf419441cd96862f4416c8bde838f3b9c4cb8fd8834b067419d803d0db506560ca8bb909422e420cac49b1195051e0348b34827f470c7ad905f090e45ba06dc5e1058502de0d28bce80d301a42388b3e80d302dc0d6815d00d2046c39e8767166e160c0f2843b0886419c43291d2816f02dc2398b42816f01a428280f9035a057408d87390fde02dc2be842e816f2cdc0808a310b0601a42828915122202dc0a381c703961bdc07c81ad02ba046c39f885b0e7207fc266881d0e66205c401881b10c604fc1b58713076e036c9a783a71bd250fa09fc451027e188c37b84cd1036218c3e883a90756152c03381cd2bfe1d0c3e540b78c461bdc03480f9084a06b40ae811b0e7a1ef439d87950e722cdc0808a3103fe160c266881b10c61ff44118131097224544888459070606544da8b3d016e159c328844a832b2cdc0808a3103fe160c266881b0ffa188c22c86f7035a0574034811b0e721fbc4318195244250fc1d08456832b2d1459b8101146207fc2c184cd10361ff4311845907020e0c37b806901f206b40ae811b0e7a1ef439d87950e7220643f08863104612e448a8911084e02dc22b85f3104a0ed42bc83da816f0dac63d87130cae02dc0ca97530eb10736266881b0ffa205c401835f084e19ec3e881c7039a1144244884507520ed4293882483cb06b40ae806902361cf43b38b3708e22cfc2c1813104060794123843d0ace45da123c1ad02ba046c39e876722fa219481f41e588ce2cec2398b430c46040451881ff099a206c43187fd1a220794229844a83cb1bdc59d85ef287e359c1d082d526ea2cbcb3086ad209901a659b8101146211c459f81ff0b06133440d88630ffa04c4239846700d22d0c59d85ef08861bdca1f8d671f8a0e841d382d51fa64dd477086ad165d01a60988101146211c42398467167e2d0c59d86f72aee188c40d87fd10c601a40f282d50312195c2a2894506fa4dd459782eb189907960348101146211c459f8473168655dc40d87fd08ce2cec311813103ca019c123841506fa1ab49ba8b2e882b2cfc5189639084609bc599841510f9091e0808a311686019cabb881b0fa207fc59d82030a8a1584a3296d31d5e4c9c1378b3916661ed420a8b1701a647948f588aa83cb04c410187cb2cc20794964813f08b20df44a28561048e04ca034cb37020228c42388b3f08e62d0cabb881b10c61ff437b858308ce2cec0988f831ffa01a47d3864d29123fe2034c62305aa062432b8ee10a920e94634806926ea3f4c3b08a7f0f0a08d47c5456782622cdc2c1856708863f122b3c5ef084a2cdc0808a3103fe160c26688190fc2206c4318817097205740d689151222046c07c87390e761fbc3ca84570c1626d45a18b3d0dee15f4217943f1ace188c2a4854b2ea6209434083b51056159c1ed4457835a)) (q (ReplayFast.packedGroup 6 0x221c03f428185620a022f5c9890bd61302502ce4b1916300249bd26909ea49a449b894c84fb193413e822a93fb07f4b3149f580120fe402c845c936b00bc1cc49b3880a4d5a4d7c58f26cd267e28a934b0451261e1cc839700420faca154543a772150c2f9497d84562fc2188c18f062117de7f983a51fa1156e5bb8e83176d0dee02080ef262e0dec2ad96b508e21b54276805308923b0c20191eb038901de0ed817500ed022e04585f682e7022c0b9496d811637c229cc08b0a71036e04580da92d7022c6d44967811628b24a4c08b129114fe045853e92bb022c68b45678116159a4adc08b12d525360458cf4889f022c227494b811631ca320c08b0c8124f60458c22886b022c21a493b8116306a498c08b1411249e04589308ae3022c2b849158116261a2f2c08b0bc92446045895a920b022c482410981160422017c08b005d01de04580768c23022c308476f81161dba2c4c08b0b111bae04586ea8dcb022c37246e181161b8236dc08b0db5241e0458d748ccb022c33245e9811617a22cac08b0b29169e04585a68aab022c2aa43ef81160fba262c08b0989130604584c083d7022c0f5472981161c0c34486648b57016443643c797062e245c283c70e5228e40ff89110b56241c94b49118e5228e41e38b89170625bca01890784ca4a6c58e472984da0f1e5c18b69078e0404b118e82878f2e145c48b69170628e49b2896f170e09ec54589270e52587475e82d5078e2cd2394cb890b57129c20bc0b116f5084e04585ab004a105a0b6c46f04264f6c2029389036a4f8c34c871124e61af42238e652772006cad382650c2e110c21e8907011605b41e8860919ea30dc65089b30e5206cc56147298e523ffa483c08b07d655d406d4901a4e619ac35e48ed83ee4e3a471cb73146e2a246de8b6e919b2aac52d8bfb183a01bc82148cbac3a2e245bd84a7170522aeb0c8c88913b2aec5b4468f8dae1a3a441c1ef2a9d21f604585bf1ad51f7681a938322591e8eaf3854d1b4115ce28789f488bf081c04e93bd171911760458203120d0836106921287eb006414782ce8573022c1fa83f306123b0c2b9845f08ba135415c430987e60c2236ec0410d011b560458101030e1b6a35cc08b0202061c0ba86db033a345a26ec7a10f4a48343b38227044a137400182528ba30c1c28a86ab0ad60cac3d087a5241a1d9c12980030451161e01b87a28a432bf48d383d323890d6e1ad8fad0a423ee49048fb28a433ecc7db8f790a423b540198fbb0a2a0d6c7d683e304561d843b287151076486ca2084ed00aa1a949078fb1198a26bcb2f8fae8a433ecc290835b07c63eb2290cf7906b63eb4a45852100aa10ec7da85cf125e220c7cd435b86b63de220fcd1929090d6e1ad9498879b147c65c435b9f760f647db43398c265782161c1f726525012142c38520e907a6045804507c6345a0efc009015e05e20ebc2310ece210c32686a509bd05fe32680548117022c3ee8443088a0ab40bf87dd088a110c04586dd0daa075c0ef833903821ae45c5417f811607a4a3b87dc811722741e6817f011624bc659408b83d23b1463487610066022c02687dd04360a1402a8d9b083e10ec7388ea706b60234a74417f879a232c45581e910fa05fc65480331d7e0b0c11487651076232c0f48eab0d4a161c20f838482ff07a4045821b196e05fc0ae8cfb0d0221d44328e471d361d841ac852f0586523c41285d11b6121f649783cd1196022c296821b083e23347588ca31cc231a41ad85690ec221f441285cf1d2d233620f82852966233465694d91929233620f828510fa23347508cff1cd6173c63494a51495107e3ee86dd03be024c20f83e109da305a466c6a5050a21f4a6c8e5d044233921e6c7dd1a9a07a46a3808b0a5a354c10d8d410876528469c84e91a5a024c1e648cb83d2143ca5348ab808a1f7244ec4430fb921f621d87dc8dcf146400641e98fba4824699887d0fba07a43739209134a481403e948907a2022c117833919323a2c72b856911fa16b4ba6487d8fba02a4a4444898912573c4a543cd883e0f841e648738bc601ec14c417f82fe32da3eec2850fb921c619a862527a121be1388101152921160b0815f25310f26076809307e602cc76196e1079120d61f992748fc3012c04287128f2b0d3c196478d8d4a450a3c1c1b322dd1d6e8a991dd0d4e476a3acc96d17111d0e233848a8e7b0b5417982e908ca1cee134848a891f03e4247473983e61e2a1a2c1a106891cde3548ffa8d6b48343c086b48e533e5c7f08f930d6f0c1c3b946b58ba221aa34fc51114a617ea340c0590f2119fe2288f8100623bd21e6c4ed079919a6174840e808f011c15645f387661aea292c8431541110628a8524876f0014114400d806e2194a3c800d0ed10e162f98515043211041ea83d70ad20d6c1e89179008a111421d84432a723fe48e791dd006e21942f085cf0ec20edc41287ef0e2610bc024844d070a34f48cb462981d2115609684548be711041eb906e889317042114441888245ac1ec91b0888346941e885f31fc2112422091b9236246b435290570c52040409687271ea518a622091ad236211248dc86291ea603a422ad2d31af204e422a4629806644ec11694692d8517ce82b83d1288246e421d91b1235a1a942f084a31ab51786b569220816f002405b4455850a) (q (ReplayFast.packedGroup 6 0x12e62588005070e34a401f82310ec21fbcb4f84b3887a38fa258c0051c923a141c38caa871f001401f84b1088638547038d2300b20e3c9e587df19b61dac1188e26896300fc2218c8c87b75a6c1ed448fa62222021edc0e9001203f401e83da8773024c1dc444f835a046a1c7ce1501d2002407e803d0ade0e3c1edc30d2ba611c44fa8ec2870f03a41ed40fd80b256fa039c03f097612f444087b70f0a1fbc21680fd01e2332c4e782af058201ca091c0610042010c0de81bf089d001601f843d091e0e1c0678005007e12ec25c8e1b07420e8c74e8c9f290203a47518d6d14361f243e3880f0fb2048c72f83df123206b474c83d90961123e00280cf0712386c1eacd3b1d463a641ec95b0871f0f441ef8e2d2d4238321c4c43d007d0e1e01f817b000b033c002803f02e20014b4f87f90fe21d043e28a1b1ac612fc25e83891c4e0e1c295815d00020e3a1c4d481007d0e1e50d8d63097e389c68c9501191901ce6828cc0800b00143db87150fde5a7c1c34005897612f4039969f085a00141c443d3888e31ba1c4c10d1a022a6c67c40738fe21f14039838787aa286c01f8387071252042238cc0871333f47428d7701d253221c3c389021a31ba039c7f10f8a286c1c4803f00e60e1c655948118f10e1e01c80730fe21f1450d838710fe35da1c3ca1b10fe35ec54d803f143652046b942838b8e13020bdc43d1cf505c62238cda825319942af410d888e00fa07ec5d901fa320a067c443007d01ce1d0838718f500fe514803f241201cc25e843b025204340b88e9d1d463a6469d80cf18d2397c504876082e301ccb5887f90ed605ec0b896bd1d5905ee6a78c691d8105c603985cf007e28a425d84bd2d5e033c6a48d2f1b223314694410d825200fc514843b021a482403984bb097a340467e8cf319f2173c0678d9119ce33146704129807e28a421d810d00e612ec25c812918de34046798cf901d25ac435280cf0fe60a0c6734129807e28a421d83e3241201cc09480e907a605ec0b88e9c87a700fc21d8073097612e469d8d4f1a865ac435280cf0fe634bc141c80d038a06b42594171945203a401f843b07c601cc0bd8ea302e23a620bdc0370976204424781ad02ba35e20b8c03f087601cc0eb96af125e374a094c03f00e612ecb5d85e118e90436222803e80f302cc0b8817b0dc900fe01f8a6b00e601e401a810d02520a0c529852f1cda0f4c314452f945201cc25d84b91b1e06b46fd86a9096614bc68842838faa01e401f8035025201cc75992950ec24e0c3e187ef07465ac43e682828fab01e401f803514520f441ef86291d661f54731462980e6145c91b87bd101e12ec25c8a53095e1aa46fd410d80f200fc01a8a2900e6043431488570f861fbc14196b10f9a0f441ef8a591b311f3651480730f9a294c75183091b311f365148eb31d321f541848e628c5301e401f803500e61d844328128850701cc7218a531c9904a60398d4314a6353a086c07319f2294c680407994d628a403984bb097238b471086a5019e383403c8761101612cc0d68d8f145a336a03cca2900e638b471080cf1c1a1a9453584bb097204a425981ad1b1e336c03c810d10b904a60398e2d007e204c3b58a7480f301cc3f796b11c361c545148e2d1c42033c70683df007e01e41848e0680f312fc25e804f071e13845ee403f94d600245148073097612e403c8e2d1c42323435280cf1c1a0f7c48c81ad007e12cc66d8813021b1dac51640cf87ae5a7201fc4bb097206b40de81bf0966169c40587c30fde15bcb58803f1c3501e65358009145201e47598ca5019e33e46a1803b0faa398c0498d8f037a06fc0948594819f3acc514807300721f54731809307be2f2c721887f1ae6286c3e6876b10ca350a03cc073019e00e45298caf00e600e45298a6b00f23b0443f8d7b0226145c0868e4d14361f343b5942f1a9d0436141844a80f300f4039803914a6002451486291c9a016403c815d02ea06240c386e51bba00b43eb80f11d4623740868aaa819f29ac06780731a9e32ec63a8a5b270a532440580591a1a1c5450d8d28819f28a4039803b14a6340465793cb10fe01646bd8e4d1a22033c50d4aab87a639b253ad2951a45294e28b8a5294d703b45144a5b87b25a9242bc3a30712490442b4a5980e6145c91b87bd101e28a43ea96a51d32398c0868e4294a70f646f696a4949732941ec8cae8adf024c2b74a2d90ca348a3eac1230faa54ea514c0731d1a39fc5148e1507b25a9440787bd112234d2514c073088a33b425d8d350bc210ec73d4a1b897e12f4a9e4a098e2a3314a3d8e3e90233674b58410d88b60fcc1cc8ae1021a135c017456f9b0e15bc70647d7ad62173c3f7885318d90c2622d83088c530e8491d4387a4820e1a297c76b10250f561d0838680e701cc76643b987be2f2a039cd5500e638cc2ef8eba871312fc25e804f07460e22091c3d52d4101ce03980330a2a5aa474992091d8e12fc38a87c31a32394c6628e732d420f5c75d4073996a048c7198e9307c618a40398e01006e145425d84b904521da44088ebb0d5606cc259412382460f6475d41239d260ee4739809307be2f2c72980e92b623a4c1d0807f1d8e171409143b9807a3a4c07484bf097612f42b483d507721f5c3e2965310da394c0248057071e14bc6c04989838a0f7ca4584ed24d2) (ReplayFast.packedGroup 6 0x24261812f0b8e35bc23885c500a209c4033803d04d21ae41bd88872c6a05e409b8b81170628e458e8427093602ec0cb41799616264a09bc067026e490c0adc95f1b1204f63909576826f266c68781950257129c5d6405b8f660e22028c05b00a211bc7614051881604ac13782d500a23132095c26f0b8a0144384812b08de11cc22186730c6a313a095c05b027a04cc239931680a31714309812b00b6014413880090c0611bc761837516020ab2095c12b05ea0ba417985c5026e246c30982ab08de02740d696450e12119465b82d500b6014432182710cc63b0c2248403122a249c49d8c030dc622c490080f10a0e232c455815b06b625d46af899b1266129c6ae8eec82b736244af8aed00de3a0c3fd8b78826f184c232805b04e235c4702815b044607a4371412b88ca0bcc17a82e900b609c40218139025635c40ad822312b9017e121857d1345016e0bc80af01421c242e086350b8a10441ef83e300a2016c335805f0d21016e0bc964d0c6a09bc2e085c501620f8c02887090012148c33982e9125e016c68d825d065d016e0bc863504de17042e280b108220f7c1f1813700b505e6134826f0b8a10441ef840707c61c240bc852319ba19cc16a8465091505e61f1827102f2230c335813282f317042e283e308220f7c028866b0e12017a09bc709098209c400482ef047e085409b84ed0c02148a09bc0090a021a3421a405b84e2101c134805b014202bc05884110e120024016813704de090417782c7058208540ef89072c9a091209bc41107be0f8c02887090b82017a02dc05b15d1017e02f8269026d017e0bc805f04d2090202fc4730c26008446f805700be182c21e838d047a0e5c4cc8a0506c22cd21cbc0570a7e165c137853d08ad0e36134824282f3183c309860b001218d423984472a0205e400a801f004208fc167896507d505e613786350012182422b80a1015e0e341fa802c827b17142e38269026e182c13780510b8209c400494410c12184c307813d0c6a11bc23984471d8654041ba845702f20e341fa8bd308350e36649825d128a1b040d68bd3006e08a4078921e82f3016c11f85eb080504f609b86132882514412080211ae211bc23988df2eaa115c7258361192504de33989170c6a2772091c52b1e9103f637c89fc81b71bdc1c6405180c201440df81bd005e002404e813680a30184384827100a2036c2b88455088a010c0048d7102e602cc09e843f01221194b22849314fe252c099829b02f1036e00486310a72048c6b8406180a211bc2328a7f04e211cc1be80db00c235c4137964d01fa0ce42078c4e81fb09c416a8c4d05d2232c07e8e8316a62ee454984c7148103f62c188e31199036e028846f1d860fe42328a7f04e20f6c3848539073a13ac90081330cd60b54138846f089211cc384800904de03f411180db05f30aac62640db8cd6119406d82e90dc503f65e9809d015603f4087844a81fb0aac4f282f880c7018c02c84bc80a311cc203839f003e002423680fd0ace014207ec46508da03f4331866b07c6101c1ef839f00c200842a087092b560e5c225882912b650ac24689b506a22392236c0fd080e104439e40fd880e15041f18271026603f42368df48c53170426045718ae20f7c41a45398dae18cc29c461b80a6100a056c51510ca1a9405645eb89821a3449d4079808601e409e45e987b2417a2f0c0332be9027e00493d3013e11da2e4d143229245042d1902e813f1f2c04f921a8b4700dc2d1435f91d20d7c536849f14dd168e43287690e7e1d843f796ed24421294913452f8a422fca28bc66719d61474297861b088624bc2e48e4508ce061ca4088db0b3609c422382a30b8617ac28b456fa54a17a2297c443125e147433385c9030e3914299859b0e52179c066827100f65a6c0d58517807a1b6a286c517246d12fe25f826f168112fe0da8b450b5a15ec25f85b508de30da25fc26d146211c4541884d0e6a099458b80bb11da2cd225ec1571d85088e26b8214821b110c0994073aaba0464b1c4019a77e514c48d860b0bc6088c25e8297052624f400c802100e60814181810c897b178c14e814b025e080c9dc971112364fdc96186e5011600f42d1805705a1001600288708977001442244b9800a2c42259c005128112c60029210891f00149fe4487800a4faa1eac00510590f4e0028756839f00140e7438f800a1b2a1c4c00510a10e1e002882e82f7001441541718c4a07f454e412180ae484c121410d829602ac039c14f08b900fe33989170c6a3192002c073000a00fc067c5351c8900160028d29000a390c002803f096600140398e391c9a482470383d9007e22443db87ef2d3e12ea039c389019e01cc086803f024205c46ed8e9d12d2111c67e41718242033c243810c82430e24067810d007e352469d848f088e32ea067c03f019e048421e8e1a8243033c713810d1a46143c0398dc3024200fc06781708243058c0904073821a00fc03980cf1c4e348c2238cdb0712386cb4f96930ff101ce01f844700e63ab467e817b087a3a720bdc10d006a5a7c3fa87bd15363b02039c03f088e04341c4817b091e01ca0bdc10d074e0f52086c38f096214340868c7502f61da43df8a4b112105ee01f942f07a50436258803f070e34d40868ced04621d843f7969f02f50e1e002803f070e12e425dc44719c1)))) (q (q (ReplayFast.packedGroup 6 0x3ea025c43b0046021c90d8507088a0df407d848b07ce012c7798f7f121640b207dc67f1f0212dc8174087a436141c221906d20ce41743528cc50916414c1f383d720225acc1dd404b87ae03ea011c443087611141fa921b0046122c1f38cc50432141c1be86bd03220cb402582ab010e0f5402a8f6f236a477400380f918d215a42ec84510ec1064622186bd087611141fa921b0046122c1f38cc50a0e0ab415e83d300b60644216c6a517da0f5c1c281d71fb90f4e35e91cf1fe2474c7b1914b222e1a9c0b18c6108e62a8a15ec6bd198a486c283837d057a0f5402a8f6f23ba447407c8d60857b0ab4043ccc52436141c04385cf0d4a17ec5f6885d07ae0e143b58c691db63cb401b84b68097110c21d844507ea486c011848b07ce3314283832d0096021c2d1835b2d86060c42e8edb0ed64a52043ccc52436141c02a80f9010e27bc89f4087806e03e410c80450ad211ec9d887db0fea10b42268d3d00922acc04680ad2141012e1ae82d504ee08641be83d500aa3dbc8da8eb723ba455c07c80370ad251e4499822902c2057c0d787610f0a11442e9804b07a61e3c15e8d05250a424a025c04b010e1df2228c7ef06ba2094217852d089a29fc84943d586ba08642e7842b06b63cc489c91531be603e4634856904421d843b388250d461a6c3f788430a4e14a421783d50ffa51e4aaa94f488572a8442e876b252a2194770432d85aa1af402d91cf1fe2474c7b191ab229600dc63485690d4e1d9c3cf88430b5a137c321875880b7016c0c8c055235e4544056c03729ad016e352805b1e9e57c476f405b8d4a00cc02d8d0b2359016e63487670eca1e9441d80330d4a08a43b388430bf6137c273861f0b9a016c7da913707ae02b42a68c2e80b7192401986a52d22342c2d7854d1cb63f740bd86e703661ea40b08794804706447f391c11cee3d648dd91bd0d4a31a40eb87690ece1d9439f88430f4a20ec5ee82c709ce187c2e686490b9206ccb48832d023616bc02d80228323486c283837d032210ac02a843181f224cc0d9914888570df490d85070322114435296ec832311447ad91c71fd208a411085cf01f224cc3b087670d4e51e40f787ef1086488421794f5032255543a881ba81f71a942e7856908f64ec43ed87c310861fd440788390bea10c421584af096a15fc31180fb03ea4f5a1c3c801070d122e4c78ec2890b417c6629054847b3f240ae823c88db176c2338457a91613ac6bf445387f6263a21ac6d124090fee3878de487f3486c2758d7f08ce271a1fac51f0a6a36142af801508ca51c21edccc520c60ede22191cd238a10ec22291bf0b463fb21d0c88d09a50d164ab8302865f0a5c50242c996ce1082145c28b134a482428f96cd0592152c2328774858f144426f85f90d4a173c8dd428b865e01f416392090516450c8a3902f1e5e1a9401996ed08764502145c6bd00fa147c90d89a5008a48242ee80a90516170c134826f140e28444ff86c30a02155c1a2828707420b5418084710e850e86a7f89bf10f222fa145c51f160a15742b0828b05e6262a145c9ff04ea0a2c1a2439fa06a168c8a7439786b61a9c39b438d8f1a451a197c51f11ad0b26b6683fa858f269490491a9239a471c83282c7026a0b247b080331a160be6355914885930114904807d12062f32163d209239a419402a8037229226948e394d723510aa61548b43166a2cec5418b392a6a28c2162c911033e14fa15cca99152a15ec546427d83fe114a122c3e306f508f64ea842e823b1dfc1c440e9823a3ddc7d180ed01d23e747d38fab07b222443e0876b048a3ea411e8c691da508f67d4803d2ca63e7c1d0823c848b3e8c333967c823b03a47ce8f7700763e9c7d583d900aa14343e0876b045903a67d192091f520f8ca20805508763e942f78fab023a3b4c0748f77043209147cf852b1f4e13a44c48fa0848b0f8c07483da823b3e9402a811d1f3e3ddcb4b8f77043233147d085691f4a173c1ae85090f8620942968f890a820f9c9d88fa6823b14ac122811d1f1d09163b08c691eed08f69c18f76824f099c0e2409fa38a1a9c8e3405f95320b745bc404785aa170c2e280471ade21e402f9533024e32dc04f8132824f09c428f848480bf0b5402f85371c8a049c156405f808e09bc60040478b7e170c00482d50aae15640238503047a09a4122805f0b7e002428185c30ede330c43e424585aa09bc13495871c9508f616a8338808f09c403f85590b860b5436b86350cb609bc1348e4b13ba04cc058804683d300244fd41df8a5a09f20cbc6bf0b1105a637c8168801b142c00641838a32173cb61847b10a621743f7876b076e10c20bcc0bf164105de54382d7168d04deacc85b8825f007c5094109825e05dc0c1818908e2171c2e080510012119c76180ab0212221c101891b03821174201813700ca0b244a4410984de11c4761812f02ee060c16a820307f20424900944109de333417c410988e23b0c055812f02ee00241fc845d072a17042338203110e171c084875d057209bc0c182d500a2112c2f781790d7618541d9417984e2065c7418179146d065e5c8895f01fd05e674182c516dd04de10186e50806221c49d412f80120b342388ec308ce04bc2e385c100a209c401e817507b609a436a86b9110e07749628403059624da097c271001204bc1ed84c2825f) (ReplayFast.packedGroup 6 0x45248a29135228e26ac274406b888601ac1bd800080d700044c5844500d606b401180e724361af421d850709da021c04693b311590236a0885970db21682043d05f1fd255fc8dd406b808a016c059969b0001016e0738000809703940478d1c8043241470240018046111490d843b09da0004010859728221b642d0843b28221b5c222802301da5c4444396e108460144abe4021888a000402d921b09da49a401184430876194402594890042450c8dd905f238e173c2154021814a5c4448d84f309de01ac0108423083a11bc22f820723ca01942e58275254234541558c370eb62d12010d711123609bc13485c10b8e042402884031d86117c103802100ca172c16289132c1a0cbc6cf405ba43613b493480230886111421d80010ca2012c27984ef2912029448d971100b6021c13782690b82171c084805108063b0c231845f040e008403285cb058a244cb06832f127a0aa2043d711123613cc211841d08de117c10391e500ca172c13a92a11a2a0aac61b838517d22fb435291d680d75c4448d80a500d6108c20e845f08064794032853b2c1a2c1a035d711123609bc13485c10b8e042402884032c463b0c22f820700ca172c16289132c1a091c5f3405b835a141c02d806b05f230bc1eb91a880d71a9461783d70cfe44d47ed84b72341016e491918708fe348435581911ab601aa000c4430d7a486c27984ed087611142219489008a008c000809324d2049c1e581c5286a032408080ed04da0e7420081db034e1b7c36880652c6214ecabe960d0c8609744a789748003486c27984eb087611142219489008a008c000849313a612440ed81dd00ca35c436680d701da099cb1882432c1a253c3414001808a012c90d850708761114221948900460004043805b1ec601ac7b780fb1df1016e043812300b601547f88fd31f063f7c2e7835d0a5631a410c91fe80b7021c018805b018246448e990b723560d64027808d001a494c07980f502c212cc15f4123870a1d6c61740c181f20d740188087011a0f548cd408d8432013c92a80830e3a1da4115405b8062419c839906f20aa404c806904d06ba03e42e7852b011a087444740018096486c283843b088a110ca4480450046000406085f700b641a41d2904a80b7486c283843b088a110ca44832d055a0f4c47c805b085a4542060cf631eca3b7c77b8f6903ae016a000c00100d6030477c8efb1dfe3bcc7748ef10a56323a060c03701f63dbc7ab8f731e2202341eb847b01820ef207dc0370b9e03ec7b58f510246276a07dc5cf17ba5aac42e406b80aa3b447708edb1dc6336476c400186ba0644678808301f603e4035818300022b3414283d7074a411a0c8c92308fe348401980fb0b9e12dc215418386ba33c404180fb01f201ac0d9800120560e94819406b9936000610c803104521d843b487130e7e01ac00040fb80aa0d6c1cb85cf01f610ac64d40fb81f60e947c981d91fc103ee7e681831ef9012e90d8507087611142219489008a008c0c881db03c606bc35e839d047a54c407680b3010603ec025839f057a0e4c0d981c2873f46548ea83a51ecd0e7690d84ed0046024c1e581c5182e03b456f423d8926021c8cc907123a23fec8ed8f6d236642e41ac804f043200dc07c95eb18d106be0c884452e21064690d8507087611142219489004606440d682bd232a47547b383a50d7a03ec15e91d123b21aa45c4419188761114221948900460644076953104da1af450380fb81f6456a0c8d21b09e610ec2228443291201140118d71016607144ae808313a61af4025837909ae54c4043c08715ee12942518c2e810f309c57c8c388097466483891d11ff63db41ac804f01f200dc3be40238886008c21d844507ea486c283804b010e0fe40d791df00aa456c0d98190835f03ec0d78393047a3e140d9907087273b940d98f6c847b173c019897d2dda1d841cb87ef01f208f4a3c42bd832203ec0d7c1af1f0a3b941cb8726835f55fc838890b1df9064683b957f00a9021e90d84eb2a3e13bc27683f50876118c4c7846f08a60e740688087198a0fdc26a840d09ae35c42e581b50b2e1a5c320805d114a5b6425f8b3681f745541cf835a810f263c90d84eb08c60e74068801f004613b40228445010e02ccb1886d107b6009a043c2072dc213649348434809710ec01191bf0876008c025846314fe42441fa91d508ae3d9c835844323b211147fa88650ec21e1468282af131e486c275839d01a211bca8f84ef198a0fdc26a840d09ae19046b886bd0b2e172c951404b8876008c025808701da008c030c43b237d012e21d8023088a3fd483583f523aa486c2798507008a09c42368f6718d21da4025873f0b3a0184b51926d0e1203ea030c023087641ac1fa91d504e211b47b3804b088611147fa8c690ed21cfc8e8921b09e6141c0228cc500c203ec00f89d30d7a02741bc40fb816606b4499811b01e205741c9802c810f108c8df404b8046122c1db40238dba110c21d84450046021c025906500aa41cc662848b20b60f9c1eb847b27621f6c40789e7206d012e21d8023010e0d7490d850707ea11142e7804b20be41bc7c18d3f1df2121424580f9006215a41f390310d4e32748098abd0d3e214c42d821d011a06bc2d885af0fc21c4c412873f077e000429484ba809710ec01180872436141c222804b198a)) (q (ReplayFast.packedGroup 6 0x6f404e85950ace02c409c8447088a0e6c09882d50d7a07ac17b847711a6014496588ca85ef0294058842301a20294058839b02620bdc23b41eb912e03460df93bd001206f4052809d0b2a159c5e980b10272111c222839b0262010c13786bd078a11bc9ef82ff083a0c3c06881ea878b11dc21186430ce2270458692cb11e62e2217ed64705f90e6e21f809d001204c423281390ace332417f42f7837e19bc26c86710c86016c22a844700120b5404e86bd0ace27049658b0d11e630f45348c15040230fa0bac1310406040400482f724e60e6c367817510fe4d8c0d282ad12360a8c2f1808a82eb002409882f7073605d410192730d9e0f1443f82d0878b040409882f700120e6c238847c85ef080c13782f705d60bc4a4d813108e206b408080b10846265448d8967186e47248a290b520c2434c2e891c2877f4ffc9b143bd8dfe29f21ddc64d20c901de0e98076876f145491a439f8d9a1a3a1cbc6d5262d04be00a812e872700ec2f0434d81de594a165c5bd2c59025e0ee80968587067c4a442b7829e0b2a0b9c04302e5072e080896a837726dc888406982022ccc5188b3500d22d1459b81fd0de6106c561834d095a347a091c2711185029e5c2808714722b2c26d93a31639026604c81231656029c1cf412384ca0262053c099076e2e1c05d80a7152e0b0c5df8099056e2edc2d686ef072e3732053c2b708e22eda04cc099014e048c0dd8b9482472ddc15b8bb7013206d456c81f307262eec37e80a7069a15845c393890ca20eecafb943300fd029e15b8bb7013206d456c870516ee0c7c5a18b650d1648ca04cc393024602649218b43056e2edc058819d040e0704052809d160102665bb82b7176e0e4c0918471152e07e45dd86fd069a1ebc42487ab10b22efc5c38943014e2e542bd86b12c2a16d45d8858b0b1e072cb708b9f148a02642b38dd8814f2ddc15b8bb708e22a5c0fc839317761bf41a68561170e0eec8a281cb014e29121bfcbef2c2906ee5bb839317760adc5db81b515b24d143d8873508e22a5c5c3837f03764f721bfca4512f203720ddcb7707262eec15b8bb7036a2b649a287b10fd61d542388b15081a118c5cf8ba90b1e4cc41bf89af03920fb41eb81ba87772ddc1c98bbb0dfa0adc5db8413080a29146e38b9e87272ddc1dd8b9f04e2291415b8bb7170e09a459593590e5e1f8cbb28392877709c452282b7176e1c3c20583fb04d2151459593590e621f4405f80cb152e0df45c3897907590e7e1368a44856f0adc26482c318be2efc56c839f07d22dda1cfc39f16560adc26482c318be09b45228d8d076f09bc5dd439f85860adc132826902450dee13681011802588443c42b7856e2efc1bd8bbb073e09b41328a45165607fc2c8877b01622e521cfcb4306f6029413a8b7717760adc5df80b1172a129c2bd88a30b3e490c5cf819d1bae0b14b45888886f709c452281ff056e2efc0588b95065e2074399826f16ee0dec4a18269116a228c5959243102a2d0c03384c3058a21e215bc4c9056e16ec0a5855b06f609b438382651776291493780b116560edc5d842b7820229141cf8b2b01760adc40e87332e6d0adeb3d824d056e2eea1dbd1f117290e7e0808a450992250c1328b770ab6093416a881d0e662d0c261806701b90e76443814a86f7132416a826f0ab50cbe3789592858759245a142b784de2dda091cbbf16ee2b645dd82c3170e0cbc0808a9702460c940f98c0b056d0cbe5dd8b77064a291493d96651bde1ec45cf8b950f4e125c2028bb126a24f1413a42c395b22ddc5df8bb718be0fa2091cad916ee2efc5dd832503f2048c61a84ad0af62fbc9b3412396ee2efc09180a914890ade1338b2a82472eec5c3832502ba01bc091927b2cca37bc3d88b9f186a1cd43d38497102a2ec4595935107620ffa0e5c54d02460e5c55d832f036a1d6437e806f27822d5c0e58bf7058a2d9415b87b10e6a03720e5c06f2eda072c16141238a9a2edc197837b02462aea1bdc32f0a9a372c5db9425103a1ccc1bd4397865e153495082d506f61cc43a28de30727118c5d4437b91da02ec1328b2a86b323b405d826516510cbe54a8a970a9a2a2a196ca4100de2e0a17cca95148601bc5c242d3ad1e2cd2162c19d050e0c5a15fc6350c26280215ecb91172e0234255941115990aa62218445055a2cda12ec0e72d36574a0f1d0892baa457a0bbc17716b505362a6806a810f31dc5bd407d92e201bc5c1888b17110106073807f048a10ec020814d01ce344c221807d00b60f848a180872109010602d804104ba0aa41ee81e285530aa412e948b081216a42ce86d100fe09d4105935d24e50aa612e837701de01fc238844884bb010402d83e104b90a1613896b884bb240c3c840878436021a121c52b275508f64758864843b145c1b741e38f22076e02c861a83af108421183c50805038e0719228825b040409641c3ac2213e457941af88862f6a0d3d29b2cf5065630f86770be21bb40bd94b083230f7407d4183aa5634c20b0c3851ffd04ae01d8bd8807300e401b950c824f2dec1698a8c82471bfc9974109a54a199207dc5c50ac211bc2fe4075806e494403a40f581ce1842079c2691491032624989c3092103065ca8a8d1b9e2daa047cf5b1a4a470a046c195171e04ac5d9406b870a476a02dc06b00b64d740004087a282) (q (ReplayFast.packedGroup 6 0xd661ac83c5067e2ef41a28bb528062074399839d16ea0b8c52181ff04ca526c070cb2901760be4070439d86b20e741e2c0b115ad0e7619f8bbd06e70d149b28bb486b311cc1a282e31726000403f82f908463d6a1a2c34527be11bc2388b7501322a542318ba71bc22e121a2c34500022e4c1718a43080a2e145ce8471152a118c1f88ba6868b0b8c23882f908e20b8c03f82e3068a2dd4521847108de2a5404c8dcf17090d161718a43068a11c456b846f08c62a540da8099174e07dc5de86ed25423cc416a92150d4e3db21a2c46f16820d14b248bbc868b2d04bac8a952db22d5404c82e3148607c43768b8502ce1cc41ac42e385c60d041fc80a515ae2ed419f936517790cfeb248b4085c709b45ba425183f226843c5421f88e6026200ac015003e08e4348407380e60d041a99581068a58e419f92cb2d3600f498c826f04ca557420a89a702ba061c0ba949b125a4a84939892b006e510c17180b31b961b442b587670eca0f44b2b821f0f2e20ec6a2923f14f61534ba982df0d421894247407386a60dcc1ce85ad2596269c495856b125a0d14b1c955d28861d84906815d007a0cfc03d887f04ea09540638251049e1b7c0078305244a01cc0d683c4873b0dcc49583452c72557401b815d073a35944d3439d868a58e4aae92cb28861da439f833f2d3600f41e8844f01650dce965833f00fd0d4e49792ca868b4b2c19f8a1880e71054039433f81ce4b2a19ccbeb149e2f0c158c0bb01b5096e77c94991e79001e83b886d125e001c65b420587c6016a003c20500ae425402c919f02ba001c02d83e32399001e89080550c6e4604a17963b0ec247643c295d5055e0ac469b8006840b11148c080e72dfa115206cc2db110500a62b58372800300a400080d906a6081438381b507a21944136826f0e02108c2908c8081b300a400080d92c9200a400081b52c122cfa06cc689073a5924ad388870689000612d802907a2036425080ef067211c423787110132118c03f86ed067e35bc17288d105aa0b0c0cf800101fe28fc5488b8116a21aa4a78433f867e5b8459e433f81a24a8219cc02901de036425383d1011a067c4688b3e81df0364253825b00520f44077808d14820ce419f83d507ae11cc1ed895f0d2a50221edca9307ba2dcc37983da87bb05142328ba487b72dcc5c18a9300de4df21ebc6130e120b5423989cd008e247a1eac0d9094e03bc01483d1011a096c5208887170602645b983d39b9e2a4a19fc0ef01b2129c59f4339967e0ce46eb895e8673290444383390132184c19f8dd716c10cfe5208b73176a1bccb3487a90f3604e41558277288e0724a16433996e62a4c15fcdcf170503be06c84a104b600a415f8b7101de2cca15fc471057e2a0c518846f0132373c59a42bf82720afcb708a3e857f04e419c846f0132373c15f433988e25b8454842bf81de2e0206cc25b0052291c15f80d916f211bc04c84711532373c5c440d988de02642388a99148e118c5c48bab06720b546f195350e922e84434833f01b10ce63888d6e857f00a41e8808d04b60afa102c205033e03440e042bf857e067c4688b44857f291c5dc8b7906722ef444383d315322de416a82dd008e254404c82bf16890f4e0ff93ba86730ce44438a9886732ee45bc8a4702ba2f5c10082d506722d1212dc0a5005103be09c96e0805303bc462802904e20404136825b095a2b5c5388ac9159611bc47389e10131096e07788c5005209b4080827115b62ef454c8b790dfa07bc1e9846f0132188c02f87592a4206cc3a5402981de096c56d84a100522b4a12dc0ef095a128c5d9802981de23140148a2107aa096c9ef8471159611bc538806f07b5096e564847114e211bc1ea80991bc22b2a014c0ef095a00a45a240d984b62ef2014c0ef095a291c46280d908e25c7413792a105ca2e2454c8099177a00a45ac40d981de12b4462847107a606bc54c8b79148e11bc04c80d900de2e220d7cdd713fd03be07783d72c922cfa077c3dd09460fa4382963101de09b420683f7035e2e046a88b34835f11bc04c846302020ffc37a854d035e2a445cc8b7117460b7432c41af84e211bc2b0846302021c1434481af1aa21b84600836087ff09c42b081010e0a2ebc5638689035e1b841b043f9970a118c23783f901310dee1bd8a8687f309c44378db316e90fde136810108de0fd6b24830287d30f74251801b170228fc1f493df07ea2dc21f4ca3f170211c454883e908162ebc1fa8b7108de02643b8826516490fd62388a911b9e0fb6237809887d328fc5c0847115222e641f8846317450f761eb8ad508e229c41f4809915960fb413893dd08c60f7456b896f081a2b4437a8659159d0fb6565847114e228844bd83ed08c64f7c56883db87b60b5495043db83ee02641ed956315ae102c56743ed81322b2c510847114e2373c56443e987ae11bc56a43db8dea16b40fb806f11ce48621ebc4a913a21a241eb83db14e10f7616a82dd2c1e2b221edc1fb110a2b5caa888230f66208404c95e9253e2b221ebc9d10d1222142548acb09522b5c0808a2108e602644738cd30d790f562318ad087a7118c5d543cba4f620149a8428d8aaa1a2c2f3859b05190f1629e89ff055a0a8c3038298873711c45b9438d895a54a419293ce85ef2a7c53984ab154507ae1c6914881a303440df93bd0012) (ReplayFast.packedGroup 6 0xabc11489050ec21e14682807b1e75008681e81b7060a514c7e1809522e2178c11887670eca1e5c41d912703ae06b4191831f156e0f440f082df055e0a64083810b004107860ae819701ce35e20ebc1b7060a514c7e1903d0a2a55fc21e916c83830574a808196836f431418391268357111c8ba41918c8e192c32684b0831b21d40ae8cb7032d060e51b898516d105e68af917100e6090a0b2c33f1fd504ee0c681b6825f01ec36d969b03550196132867100ca02541568671041e09bc0e0407d872608a2032c671025e1714950820f00ca108c1e88421012a1af4277949b262e1c3493981d303a207b42328365022605e42a2843f0276162c36c85a9092a0c7403e825b05a6340c334822f02ca02e475c8a4082cb05945658c05036e1d343a78779103221ec2668bc682cb01bc54a80cf152501f61af8a79075207ec03e80dd0e621cd43a2884d02ca480c0a28c52827704bc2e292a1041e108c1e88421012a1af4a4d93170e1a49cc0ea81d303a207b41b281790a8a162409d840309260df453f805d2546103c0c1872506be01f406e87d30759060e12d82f909a255b413e413b87be108a032c12f0e1a49cc0ea81d306ca083c950809502f2526c98b85c50226002465c95030bfe235c21181d700ca100c1e886bd02760f04169825b05ee23041af83a90df60e22097c09502f2526c32180090682064417982a50206010c31b821d07a202840168cb703c20abc31a812f03060b843cc87970f7e1d9c113903d2a260db20f0c2f304de025415281e10e1a1194132927303aa074c0f6820f2e3a526c2a292b3053201941be826504de02e4268956d041209f619695ef0d9216449eb8b22843b02540c882f30e1a0a94081968108ca010c132826f24e607540e981ed041e5c746b8874726be103c2a281e107fa0a6405b8dd701720de453d8eb90ad908267978ef51ec222547af41918ce209b41378265038105e613782650ce206449ef844504da0254156854502f106461e6870d04da0644165867125420b24939417982f202e20e0c0b9254215140bccb171462387c59f410d8af6129c7154109803e005c3c840db817627f206ac591017609f2067ca811c3e285a065c0012c39032606a87530f15025e0fb93cc807300e47bd40958cce59f4064843d088e110c10e8097012a199c28e85ef019e158421b92df05aa22bc065959108e24e5c0e988ee819702c42b085ad07a2151406580990caa21a440f80db2a260e4ca4c82250eca20ec08488772a5904261c08383218e11048bb40db93ae35a2065c90d13ae3422064c0950886111c10e83d10cce147434c8617016239142b084370a6614c42d680130e521c0c13785e702f20c541ad87dd00720d0c4ac9128812f09c41b740958cce22f472285310cce519429980cf012a111c06485c50846135426b841d012e0702064c0951c8a199ca3280c9019649d421e859701b6033462d40db8a3a391427d80cf0cce51942239711087a082430b80db08ee4f4c2b040db8a661d742b785608197391427d84f7019e147431580c9888e246a04ace450a6213ec333946509ee14cc06784430a3a17bc04a843d18b60dbc2e285170b86043445780c901965b6c315809708ee02d418b975d109624345778af101b6288a064c66728ca49d404a836f021a0b542e185c5088609bc29789c50cce391462d843d0632032408440958cce158430b86671c8a13eca3284f7019e110c28e85c50026170c394810d012a0b540bc852f04de2602086ce450a6e04321e2c047141d0e8e8f78f5e832f3cec0b18fc282534ee42aa4013825214dc35e800900264ce42cc83a2825309c41e2935d0b8a16fc00481970e06033413786bd088614740678129121a1a2c30b853c878b1af4086c51702190e8e00486bf0989004e0099338873b49a432f435984a24d6c0278358871307fca8b8de712710dce37884a70e450da624387a883f707ecaf743598de60cc48c295551bbe188c28594e10a5617c441887170e2a20941b488330b260e221a2c3cb181a11ec6e8433fa0c2472c8de85a3238501368178f2f210a4514019804d0ae50b8e5108a410956291a047d1c3011e53848c442db88ee008ca8742b19f023f3c7f589971db90a0e0ee93a684d72cfc51882b1162d06a62118449050505260a48c911e2d05261d183a72199038620083df08050366055809d0c7502e65a081a905aa038406c8a9504160d145da833f177a02e4a01881b0ffa12ac37882e3148649e42338b63174e09ac5aa9273066a052431686cd084a099459480bb244656340c68495175d06a607080d9152a0d145da833f177a02e4a01881b10c61e3c1ac8099168249e409a8b6308ce09ac5d38b551ace50749e440d9868a2ed419f8bbd0172500c40d88630e8a03841ac80990de22d0493c8b6304d62d54312879305b6218406c40e181720cfc5de837316e902e656b80e1152a02e41ac834505c600240588b9303520b54a9382cd08ce2e142b084230d5a016c03941a981722dd419f8bbd068a22d45da40e195ae02e45ba835901320d145da833f177a1bc41718a4305ba2d040708b5502864e345c240e186b2026405c8b7505ba0d145da833f177a03845b181a9175e12746da40e18642202205cc35901320d145da833f177a0b8c52181ff02ea2a540588b9301722074399826501c1))))) (q (q (q (ReplayFast.packedGroup 6 0x19c2a29531074e1ffc00191bf088647142d191cc80c300c41d38003088647148e685a300c100c601885ad075501662878058832f1c24a3a418d946e4b94520415f867a29c201dc22d00761d9c27385248277039459a410194d229543ce8a2681cb588c238962301ca58940a782d50f962e0c5b48acb26ca2e24b108c552bbd039643f96252c46040407582d526c61b7c072842701da034c47e40ed80ce28e45be94cb170503ae1388a3901ca03ac03380ed027a2e0a076c0e5187603ac138806716d228e4126881d0e6620541348bc881d70394b129623029e0b543e58b352c920f3a072c4712c45007600e80d7ab3e0e9c8b140a980020af2026c53d0099029628c823c804b009400b80c68147063c0e7409b812a4192006c50b01f2173c6348221001a08f43b087630dda057c32287ef0e2e5bac21785530cf61164293838680771a9c3cf4027804e02a401d80ed04ce026ca9180a300b6065c00140a3804e03b483180a92912000c2f4818c8137009c0769063015200ec033809b2912000ca8985e916f5026e13880a5015209b40768027205e418401d806708fe028c831809b0091028eb158be11962248461a409b81da17a2013c18d01da009c000914280e331545e78a06804f002405480a5007603b413680e501d6009c287807118aa281c240868b063501c61d3804980b6000a013c271017209b413380a50202009c5608ac914e216440fc81fb09062b5416e83ec804f09c407680b904da099c01d8033015201242c585910b1a29ec58d8027063e2c641128c030ec22c0c906824f2169012613880b904da099c080804915022c6c0fc8325063e120c5968b19162e24840d5404984e202e40c68ab104da01245b9846f01da09b40c68271017203ac2b091c90af64f6c5bc404984e202e40c6800104da00ec019809b014a028c08080d7064a0c7c13c81f3044a213424187690eaa1cac0d580090092106c4ff8951061e095a024c1b1016e2f3c024813b02c601c20d8d6450a7906ae13880b904da040404c805f13c20dea0c6c0a9014a04041388acd151a099c1368b1f01722dac2c886fd031a58ac1928b97166e1a2c97096210c1a09dc5a68c350cda02620c6c0ed0152029456682711c3230d4108818c807703b401d8003035602a4a208209020232da0d5c0ed0076000c073c3d100b500ee07380ed1dea00ec05280a91ebe06ac566826d1e5e3c242b58b6b064a267a0d5c0ed0745065e07680d7200e38c483040298d4e00a20cac36700410636136899282f32fe4aef8bfc82ef1b1c4f9414d86c2311208ec59103f504664a8832102ed043ea7a87f72dd5042e23c963711fe127c56d4107878e040e2a68098813f4de43b69314811302e4000814d013102160378388810701d43c6914880eb23cc04f40598a12418a010c445000500467af89ed1e5d003e058805a80170d243d688630465000e8529173207a15ac010805900163cec89380e7001e45d404a91711b8213743b0920d04a6000c041916f0d56267c19583d1035a574a007c56b0a2a1a9c007920d04a6000c04182290ece1d943d2883b065648fc0d683d126d5003e35387a110720cac91f81ad07a20972005d127207a00840198515011243cc1148761241a4ab403a856b049e164412980850106004400587670f4a1e043c2871500b2010c70881e5001e431408181070216138411a90892c7a097c2308779083e457a085d03d00661454114876710861d843c28043043220940859171012a2a848ba410b97ea14ac844846122bd041e15791ed020d003e1298085001e002c127886b04fe0a0415a85d7023a097a083d03d0066145411487671086042a044d03d006601642b58515224e022414d82a1045243148ba86b50ec1022602c81ab00b2449c0688043207a00cc010856b10be1d843b2920d0d6a20ec12990c5247e020ca7783d102024daa03ad03d006615ac3cf91270d5645ba02cc0210ad640f428a8fc3006e016403a90f3032e08a43b0920d04a6003ca3c40759f86043c8b880591e7640f463480210ad61d8490682530016093c12a808900221d9441d82d50a2a3844893810722ea19ac04c807500e615246d695231c0616048448259032901d603a91e302be12e2087c2d5004215ac81e85150a8a02548ba88650ec21d9c3b2920d0f4a20ec12791270d4e5a442c383290b2206c42414059a07a3f0c01b80210ad6145402c82d5224e08a43b087690ece1d94906873f0f4a20ec129824f001e09540878545012a079c8ba90890d4e5a44a7d811f04b20ca40f78482821f008481e80370a2a08a43b0920d007a15ac12782530022002c95687850e2a0b548b884e3211209642968bf51c061a043139171207a00dc708915f02f201cc419925713f21bd49d687e70fd21e3c1c785d72791016681e8fc3006e00842b5851521e608a43b0920d04a6002c007808300b202548b891271f861e0c81e8fc3006e08a43b387a50ec21e1408c832703820b5c5fa908880b3002401e903d1f8600dc11487610f021e148ba818d298245b4862810f005a016402b81e3055e34da0c6d03d22ea3f0c0c690f28217449c8ba903d087e45bcb61916c804340f401091750f761d9441d856b224e041e91f800122dd00860db8305207a145404a94530bc645c47e18037004243cc14e8cdf052e0a4c84481070216) (ReplayFast.packedGroup 6 0x11dc36b861d036a1224968862f0bde2a745a140479d06011c1a0964d01d5011e06a8047029e3a0c16a80b580421f2a023c341016a035438486351d060b5459a80471ccd03562648341079d03361348bc6818b11c405fc341009102d60758e8281530d641ae94208137118c618408f83f21e2c3d688630ffa1d143d98358811b548c94489e880bb01d4015810308d20172041c3c107962eb203bc205205d01d68a28075040a44aa03ad1592066177c8a940218e36080c0108033833a169c436402180ea0f44009802f006621fc009807507a200bc2ce812304e201ec38d80210b8e1bac96d886d0e36167403a83d10406076c2d38467058501d638d8203004209c403d8075034a0a4438d8131029e09c403d807500420fac92583bf1a26112a03ac12300ea1c6c010826f0f6a09a415b407581621c6c13782a9040600840098123005e00cc2d5896d0b3a0674141898128ca04a45ea8adc804321fc38d82710262080c0d28013055a0a8c04a8443087a006403a93630d261b5c05880210152236203ac27110e5018604a8ceb05320aaa024c0eb133901066c4818c806b101c9364033807a0a12017cec30019008602d8123002609c413780eb007a019c03f965300ee1e440ca818700a63b0c22483970b96067c1418129013202340ad8d0e802709c49d940118b5600441e880032932009c04a90612c4e105491b87b90e2e1edc38a807f00e64124009906310fe00cc80385b1260a4f7c1f380ec802316ac013807f26ba004403980132c9609949ef84730042009c9ae82ac8043009c033800d00422f045f28be301aa2932010c00d078d004e006827508e211cc09d800d03750046013807f11720036041800d012a023c2e18269009209bc009800900420ab416a8011005e27fc33095650602010405f8d56805f00d48a14011806a450c02480ab013a00342df85c3011e004c1e8826f04d20254010891505560ab401a827100124f4c00882f504060c3404c8ccd184202d40ee80750342375cb4593e715ce00bc03040759b125cd44af4011a7a6003404a808f0092004c137826900420ab400480110cc205f2008c00d012a023c024801304de09a401082ad196e0b5401a827112be53945bc8183002100861388b1716662d1451880bb03fa1bcc1b9936913fa2cfc010841a805f000c1b583d1001216b45e98203110e169c017839d2b8a54b401d9512802709bc00680cd002600d404a81e9069602645b48acb13962d72024c00d009201d4145826f04d2026c16a807504e228c458b8b330d7a2d1437980da8137003403a808f055a2cd4009804116890126001949920c6003404a8003011e16b4832902f0d4e0122047c00d088a000c04d80c515fa024c04740c5813611140068095000600d406288410ed6344482f40c58b5a01042c2409b806a4712047c04304e20f44059813101a20f1201ac0350006020e006809500821af41458b44806b00d4000949880eb02540064035800216b483188c7006a0126b138342806b418c807856b10ce418c00685ad1dea00d4062809a801b00348e490b50ad641842d6854f0002470a020c07503d500c61f08002804311c4023400d84d200c400685ad008201241e8808300423e446638edc8043020c02483d10a8a00c400685ad00420d9c089408380920f4404180310a8a09c40108367032a56c2041c04907a20104018800d0b5a56d47c840498082151413789d900920974a04805906b626f458580ef1fd1016609681bf037a03d2024c0830a8a00c400680590b5a01241b38d1102261d8c1ec87171d02023c8464083809200c400685450b5a0d9c08983a7074501062a28031001a16b402080830006044c1ec89f10106000c9c18030811f548c047408380b200c401b822904de1d9441d80e70a8a26f4018800d00b2276413885ad01060edc0e283e116be4272020c059006200dc1148765107600342d681970082039c1db88772165065e2a2803104e2000c9c18195807a594c03941139a221d9441d95b1076e55ca041d239076e42c2030d383000500ce7409006806300342a289b104e209bc01880330006008402289bd00c211fc689892f0886407c0cb9225055a020c0e64061806600847c08003205e065401140338a8a0d9c9b785ab2a9100c6006900f0ad616b40188f810042278c2f4800c8063044c2a280331dea0034807856b04de26c42d6892f203e0184001962700610186497819701d500ce2a2902f00663e040308003137a016c0cad05f118e02c4a5f40618066019c33f800d201e15ac2d6803080670654006900f0ad616b40018035006317a41b8400da0c606c4001800d088a3fb2006c0331ebe01840d88003001a00c4847403380c200cc88981b10006151413884431a2600844a388d5211d018601991130362000c28782710b5a00847f6803700c23d7c2218d13239a077c8474061836200840308fec806706c401980211fda24bc7af8061835601848474033925e3d7c01981b10006143c2d6822b0ec61c5c7408021211e00347f641b1836206dc16a8367038216ac09941c19a5606da0d8c1b72226418c02c81c11a5606c20e0c3a7125e3d7a0d8d08f0b5a06c474041b7a31a0d9c831854500e601642d683b4836323dc41b400d80b2418c00684432399003674485ad10ca1d8c38b94e1231a00343ff91be8357)) (q (ReplayFast.packedGroup 6 0x18a20bfc13104064fda020c051008103560d280d482fb184c3868065036105960678a9281ab584406a81c2821f08ec0a440f98a9a5532071d1f503925cd203bc0772051002e16c800a816b031462180e2814b0b9c05a405580022daa018c03102ca05f410a817e80630154052905f20ca4174830850b29ea0d742e780f910a6216c42a810f0f7e1c5c23c847b20a2418c43f9007043614b42a888250aee1594470803124d1029602a8037014a46f48e58519196e05740d140a58a1e01540ee803704561d9c42180a5058e46fa02ac0e900aa3fac7f38a1f1f0108be0bf8fea82fb05f4830421582ca143c0ee864d221a168c88741dda38210c48e3417f82fe03a20bec3bb203d01ae00d87050d761a1c93486bd08861acc5f093b70d7a06d438288cf01fe025418a803525420d445718901036630dc035415b8c2e056c01a805b012a0b542fe8a7f06a608bc5bd40d583fa0352095d5a7042900e609583930071056e30b815b0d1600d497080190bc605f414a8bcf03ba0b04ad3929f03d904fe4e4813e845f260c32e415b8462056c0be83eb08ce19ac11782fe84630994a2a823104ca485a118c2eb02b605f41f592f108d6025401a82d500b617f400189b720c2470c2ef91c882b7182c00c80ab013a08c413282fd05f6080cab8823904c2056a118c60b006a08c417f8175029108c600c822f957255c2047cc190016311a020c04710790026004808e804f009c0204195804e06520c1c0270305033e01380ce845b009c1694227804e09aa0d4c0270351089601382e28447009c19c4221801213fa053c027014d070e01381c280f3009c03c421d80122f4a10bc0270445085600485428427002416642118012117a107c009073d0826004845c83f7009c10941f3804e11220f7c0090be507b601388fc83d700244f241e9804e1a1203dc02700f5079e0138c1e83cb009c50a41e3801233520f0c027127d077e013874683af009c66b41cf804e254a0e6c009098507160048d268383009c50841bf804e3622093c027024d06f601388928377002463141b7804e25fa0d8c0090d5d06ae00488fa82a700240a941a5804e13e20cbc027042d063601381c4830f009c6b84185804e55aa0bec0271c09056e00483ee829b00241d9414b80120c32059c0270165052601382748277009c10a402d801200b2097c027147904b60138a2e8253009c51d4125804e28c2091c0271465044e0138a208217009c51b4101804e28d207ac009061503ce0138a4081df009c50b40e7804e291a06dc02714a103560138a2a819b2e645678ba12ee22db2062c10b176623fc5d640a38666028a05fd533081e11da04fcf351dda3cbc1028f310bbe3ca201ac009013e00d4010808f859a052a01ad5a7006a09c46b880c504d2023c05f809f04de2214344812924d21af4a20886d005e04cc695824106ea100c023936b116633bc1b040c5813e1af444280350012147435f944110da10da05fc6bd012a027c0098271006a09bc6b888850d161af41349441026634ac120804700560074000962a813f1af430b86bd012a09bc04782d5060611c4626407fa076233c38c807c806b1af404a803510fe16ac38180092b4e18542a1403580fe185c13483d10e0622149dc868b012a00d404780c5119209bc05780a1088e04cc2a085ad017e092402386c11252027c21440bf859e1ed40a6407f812a01fc05f80c587c626f203fc0b10e0609c403f803d030a201c937812e817f185430b8095011e1c0c01a83d1001216b444283b3017e150413780a106060bec023823f0d8224a42148125013d02fe30b8095011e1c0cad388850d1600d40048543001209bc05780a106060bec4d48467130d027e1c98d648137052486490c3074a3c4a047c0510c162764b3c404784de2da40238b830682009c047809b0912027c16a800d081602fc06280ef0e661ebc1a3878b13ee0ba404c40c5817e00342058341004e023c04d8489013e0b54062863505d203341a387b10e6a03ba066c28d0629031604f809b06820fd205fc00d081610441a08027011e026c244809f05aa297452f80bf018a299c3c587b10fd6006c53193af01e502fe51382af14d25dc405f80c585d2293205fca63144e29a493d87ad0ffa2874533846314c250842128789286a0402047c08f0137027c17780c4811f011c5c1809f05aa02a423780990df227f4054809f05aa003420581b508de02645c485ad017a2ab44dc89bb011e026a054c0271471027e02382af004e039c05f80b5170628e40da8b89001a102c1a0864301d607f43c587a90ef21ec43f587ad10c61ff43a287b30b5a09a44928a8b16fa2c74054809e817f0d04073864301d61be405f8047001a009c07a936326e20354117827703fa1e2c3d487790f36036c57d811318664c54066411383fa00342ce8407185227f40e4838d187a1c0c2f384c1180e19d418f831081b7104420580da81eb011c5c180e70682190c075802709121e2c006840b0f621cd40138a3901df4f345be40e78132011c07340ed8b8a0032073c46f1705035605a8a650822004c0b986d2817f011c00680bf08162e0a05ac14f016902fe31a80d5001a036c20880be81b711c401740d5804e035431a834101d618fc04c8b890c3a039c50e8a6101b6377a073c1fd153a036e2f7824681ab0d0431a80eb0c7e) (q (ReplayFast.packedGroup 6 0xd4137809900c203fc03f81bf1b9e2bb203ec00d007600a420883fb00a204f401c8035030e09bc180830300c2000400e89ad0a820e640ac89fe80f35c0c10e403b8052014401c8047018500e601d805b01f6003401c803b0052003c066826f05aa00d40d780352506102c1f9837901ae232a01cc0290c1200ec066807902ba00e4777807d0ed21cfc76b84751e7900e601a815d005209bc01c803b00f2033400780fb01fa0bd416a81070d563be4066803502ba00a41378039007601e400780fb01fa0b5417a81070d4e1aac04c86ed0382281c30485ad043201f43b2876b107604142bc80dd0e62218c7b583570a921d7c30f865281fb3bf47a08ee52c76281c7b389290612003207dc0290c1200ec00780cd00f209bc01a80fd023627fc07d830500fa1d843b2920d107636ac0938f55255a3c3a093c5ad0d56144c7a8411b81fa00a401c800f019a0bd413782d5006a041e04c81c115b62de406e93410e7103f6014803b001e0334137803501fa2dac5668325172d03f601482d504de00e417a82e70076033400780fb00f2182403e8765107603f401a8107005205741378039007601e4066800f01f6182403e87690e7e0b5417a82e70eca20ec07e811b02c206cc8ed411b806a041c08d8160820f281c00083a722f503f60ae80350b5a04141c289970132070407e86a7020e2b240b88ac4820f07c408340fd806a2de46ab80fd07f602f45d041078dda1a9c1928b490c4a194c434881f10020cbc1f2846b16e504165b58acd064a161207dc03b0052003c01c82e704de00d481d8dbf0371033601d8029019a09bc16a803511962834000813d13590336014803905ce09bc6df403b88e200ec0064049880e00d40e089ff184204140668ce3017a041c5b9403b880e00a401c82e704de0b54233873a807309bc238802905aa3132014c08f027a00a413780eb026634ac07685ad085224a4360856b0a9e000400e4029827a04cc014849900720f440ef8a0a807304f405f81331a5616b401c803b0c6e091c2c2883f10821efc3b5890f21fa4a5480d403b888e00a201cd0fb204a2584ad84029827a04cc6958029012a0d8452b813d026634ac014809506c202fc1378035007200ec0588127141603ec024403b806a09bc09e81331a5600a404a8361140d00e61098a06805300e405f85ad02d200ec8139511203640240149018807716b40b790fd007643820b7d38301da09ca0b4d0fb204a25849c1413d80b60f8c0064107806a014407e8c5d13f904161ef86c281f70fec33c40ad812602ca02cc5412b36098a009c0ad00b20d9c05f803d069a0414009805101f60f441378049293224d207dc0bf01f6041605f9317020e0f7c08280bf007a0d344368c6703b6479436892b10291041e2fe8105817e03a62388cb6815b071c05f4059817e00c402c81c70005016601880bf020e016487d901b1b4a06b412e909921c20f441ef90f121ee02b435580e903b21adc3b9877721ea42ec1828479020a52342f6887f2a6610e202cc031017e041c870909921f6406c6d290f921ee1aac2e890bb10fe41fc09e83b907be43bc12e805901d2161cabf942f060a43d43b088f5291904f687090fb21ee1aac80d90f1241e21043b58dc0820f00c400140fb80420972018c0bf01f610ec222844302de00c207dc245017f3c8405f82051e3902fe7938eeb0bbe3c8a053c13d013102969508169014a029ca4d8cb6814f029403292a1014a09941b2870d0c8602fc07d927303a6103ca91807313ae2702052c00d0ac203ec05f80a5020e082c0a78175031609944ef8073014d041e950800d0ac202fc07d80a5017205cc08391c882e7003405c8cb70ac2021c15c8c852bf2040c6c940bfa5421c1cb25927304ca074cb268477017e548c94486bc81f74a8407d826f2c9659342b0817881f705fc07d800d02e505fe95081690886003405c92a1014a0bb404c822f020e10ec19f417988860bb416d40a5a542029423280a52a660994a91846713d5029695080a5088e019417640a5814a11da0b9c0650ac105a613785fc80f3072c03c414797122b2c6f78b6882531b242414077921201da090c2dd04a10306006814880f3034403c40a5826205ca003c0071ee901fe00087e480c30304094405785ba05a2020c06f0ff5008e01180b1028d008e05882f1001e11c42fe814905ea0b9cb3f82d52e12067c454928300b626dc001852f1551003e098847102fe226448d80350332067c03080a501da02c4055821d005e09a409080410046015ca91800f115a0072011c17f113204c448d8061040611c405282ef01da00d405880ab005e066413481210b3a08740ae81790806076c011839500c601fc31c85e50d9a06a203fc189035a03d42838b4300fe088a0c4c4fd0baa29da0bcc17f113204c448d806108e203b405880ab005e0664134812103360fcc0c441218b3a06644d881e32d8a548c45b91ea80c30184047c0510019018601a826f08e222640cf82fb001a09a4030839b077a02c445d84cb10361ff40178199043a04841be806307c90186006813104de0bec44c819f033200d40bf82d508e206b40ae8e83016202ac10e802f02421a041e48063004601843048aa70bde01fc604808f02f104862388131016207cc44c8199043a02ac0cd891b04060a0c27a81210313062411041a38b8e) (ReplayFast.packedGroup 6 0x7443c80c1245a08e4144821c80070b54001953308ce21e2001c02b0162020401482d5008a0574238804d0066221c00e805b25b637fc30481950005011604082d510f20154168891b0dbe011203dc239004901560a881550439013616a81cc8067080c09881cd00f600cc6d3965900fd00e601c800916f100e60268471011a2dbc5b4804d0216014c0448643007200a45448183196e1f3c7ae8b6d080a01547b5408d88c601365b980530112190c01c810b03fe1a64026881d109200a4b3b80170b690226029821f011a2de40448b6b0af60fb40c18cb7003a3d7a044c10b043e2a240fb809900a60224047870b08d226cc5b4818316da2a946be408f96e6014c0468b790dde087c544810b265e2da2044c053021602245ad808d16f22b243f683ed16e50236b2680988113375c5b88099011a014c0448b6d021602f410f8a890df6360c5b440898216087c54481f70132014c0448b6b00020fb45b99297103a212428d8b7911422c6c668891d003a4fd2044c099011202362378b72811302340448b6e811b014c085844d2cf6069c40b8b1b100600acb248b7901622b249a883b106750226232809880bb190c02e408795162df404b80a8810304e4015407f854600aa03ec01f0782007203cc2ad005501ce0b180e280d3500c40c88590e9e205c3cd84ab0cfa0c8c9858117255e209c015c05300d201cc599802b08c611c4ae6812515062cd459c83f1167500ae0348471166e01cc599806908de01e403e857b005501f60048b4480f301cc59993df00d101b6322817a809f07f41a787ad10c61ff43a2814526b64614090942109e2013c036854707162c24913407380d201cc0928b351b9e2a0c2388069824a01a458b8b3f034e014a034c265167e01a459980791586127c59e8dd70a7a577a03cc00101622cda034c053167e4c2441187b30012099459992cd113601e4600841b016201a203cc053167e4c2440e873308e608b406e40778d5259da039c46f168500ae98c822d2cfa00ac7b8406580ca00a2035c5910575001e35586a9000d018e1b4934280c31becadc405d8206014a001c003156a4e0c97f905c801b00344b14059801a064a029c00d017101460068086809b00341d04049801a0ae2023c00d078d011600681ec808700340f4403b801a372a01cc00d113900d60068c4a805f00340f3402d801a06f2015c00d186d00a60068560804b00340a4401f801a319a00ec00d0bf9006e0068abe803300345ff40178d4e01d2004d649002e002405780ab003600744e4964d003e0c0c1328018803f005c0048043015e02ac00d801d2c6a007c13289c90031007eb1a964d1ab10076b2686892c924a7c6ac401b801202ac0578043008a00f400b86bd0c2e59349dc843d2b4e006ca1a808111e25c14964815b114d006e00685fd012a04fa00cc00d01722c5c0928d8d167d002600680172c9a1af4b248615012a002400c830305fe09943838e6506a207bc00d8ca703f6169423b401b85fe0c0c1329523155d00660068009002e1af404a86050c2a59249dc95a7003659340ae86b3003e052417d814f00321394130810f047200bc0e28209012606340568029078600b41e8805901e20074158878700050066006814904aa025401281eb018e334400c828f18ce013200fc0172c92593413282270131002600b86bd2c92569c00d8009003e592c223800d012a22cc221846703da29fc0158b3701c2319c0398b34805700341e880ad0bfa14ba00fc00d0036002400b96492c9a00ac00f80910126028405b93331686272405c8b37158604945988b3f113e272c5a78b168057006c00480170d7a59249dc964d006a00ac08a8aaf2a465b9c2308265027624c2015c2cf005500d6b2493b92c9a1a44015cc590071006e006964d0f2221fc2d5856100a6003435e86152b4e04ac38381ec802f003438284712c9a1af400d9649277217bc01a8017007a02bc49d809500750076360802b128a00742148929013606cc2e84035801a1af42f79649036a11c4b268095006a02b40598109007700ec16a830304ca01ac05c8099011236b458f403bac9211c4b2692a1180200e611680be806b003435e8095276e59240da84712c9a05b432883031802052465b800d017214f402e8a56805f05342ba80f480530f7c05640218132060c74183d301e5003e0658b7a801b00a401e8109001e02cc0178029125e00341f183df011e21fc01e967d0042148c0dd9224805f00a465b800f04de023c0068067125e004c07583e307be00bc01e85ab10fe00d404a82690042489415b81bb0c32106c05a8d0e804300a40068067125e004c137802f011e075c0539612801f00a465b800f004100be074802981da00a402383510092011c0ea81d100720034028803b08ee04f401481f3005e0d441808303042e18fcaa180d100ee171c4a6840300c6116c088821c808f00a401c800d00a200ec23b826f06020c0c024802f008e01e4134808d02ad011e01d8049005e04f40068051007200a4181954308ee0c0431f8047006a0184000801d135a0e444ff820f034501de23b953f08660fcc1c881aa8093003401d80b107be0f4401c805100520c04023813d05aa16b404c8049013e01d44c880772e9a0e9c892403b801a135c01d802908220fec03e80d1123619e4b7097110b9609a4028813d0072)))) (q (q (ReplayFast.packedGroup 6 0xe46e78009002a051c5bd40158132000c01c8dcf1596000c04c80391b9e00245c480070132000c01c80532bd21eb44318dcf05ba1bf400a918508c62dfa00ac053000600e40fc80070132373caf487b10f4e005439a86fd0b5e00845c08497010d00863d588590f520cc433d806d0565005601c8325005a0d142824007800600e40048021000e03cc00a82bf013100560048003002a00840158007177200e456a81f9004e2d4c0a180351bae5dc45d64035977249ec3d880f307a2014c4b98b610626028c05d80bd00461c7c5cd83cb1152334457f807d1759009e0038bb900722b5419280f307a207e4029863505d200dc6e2897316c209dc0c78313245a018c05d80bd00461c7c5cd80830675001e01c81f900a600d416e82d70056026400381c1004e499c9a140078072001c96689ff006e2d649b28ac4806f0a1c1b18256800f014c01c86fd0c260f3c042806f2bbe06cc0038ada806b00e40fc80532bca1ec440f8201004f00e402981f90dfa089426740218162005601c8009005600d400a8b9719124d94b0c8acd058a2c2caef4015806a00ac001803903f2014c37e8009000200dc16b92e5002a27fc0e0802504aa00840138adb158a15ec3bd8177050e163494990d8804f01cc674402180020074859401580560024001803903f200d401b82dd05aa0b5c04c8001004e014c6c68023007e008431a801501b100fe000805312ee06741629409062e2d640d086750d9a15ec08689f30a8a17bc01f4027800600e400481f9006a00dc000802b004e0b140e7403780a6000494b88230f66579401c40358056000c01c81f90012014c01a8b91177203cc0008def06fe2b544af819d058a0c5c4e68b5304ee213c44d81430d925122019c0bb04ca008a001c00301de00dc54980332c9a2a640218a71008b500c132929b0045010e001803300775a040154003806e2a4c077805300722a2c01d80991406000c022403b807200dc54980ef00a6593454c936514e259ecaef881d15da2a0c42481a700460b14058801d151a22a46ea8a8e806f11bc019c005151500a61bb85228047008c593846f0051008e0118029800a2c72011c025025a014c37d8b1d29364cbc540402180722734b0c81191146254200bcb8900a6011c71580172ced006e00280a8803311cc002c00d08e20034014802b0032014c0818099000a00e400d800d005600640148053020602640028021007200246e78a990046000c0af832500e9008e004911f1ca244440198048804300e404c805305aa280c00dc0ef1bc2118c097400580a61bd40048265254201d4b6c82d50036039c091812d0c4a164400286a10b65006e02986f500de2a645408a85066e59ac2c88625108e12c443186c48033026465b802900ba00847b98023017e3dc477d8019004a00e41808255006e005c01c80ef0012280c00d4037855e1be405f805703f221943c587610f5a1e143c0874510c652d40b586571e2e050431082c1046e3c0a00cc05d005232dc01180bf1ee200847b9802b00120b9404f86a704ca2a6400c81f701cd006602e80192ac21bd402940198032036c3b88bc48047003465b802280671014547402385aa00240114021996e0034004802105aa008e950809f0072000c02f832502bd008602e802b196e00a405f82a1053a3dc477d809f1dc63c5c28a803701ee08a43b4873f006e047c0d98f6a801b026402e803b004200cc00680428043008401d802301320174029826503ca059403780f3054e04b2021c021007632dc04c805d0052007405280431eba352c0298265019e01bc0db4033807632dc04c805d00520b540198f5d001a0072019c0210076026402e803300a609940b2400d87a232dc0148f5d1df652640068f3e804300ec65b80230132017401480d500720114512878b00421eb43e88efb005232dc7ae801d07a252641d74045807209ecb2195df180221e40af8325063e2f5cb108a868077004c01c802301aa026402e80530076011401580550d9257bc56a96ef009a386202ac03900ba03540298045005600a403a872d2dde013631e95fa808b04a4064403b8056106402980130072008c04c805d005200ec03a89ff1bae031402283250d4e03e456a404580722ee44c696428077106404c801300460174014863d13fe01d2009c01305e200aa009c0290132017403a964b0026015404c805d008a00a488f803b0046092c02d8bb90d4e0132009c0450052026402e911100ce004a022c04505aa0154125964b0076014c011809900ba00a402d8bb9009a2d4c1328335164e01d42c8869d0321016e029805d00f6089470f9677284a016c352932080f7014c02e8355026e03e440d86c90b22218c374801700b709945964055826a00aa022c18105aa011401d80530416008c04c805d24e601e436785ef0056255402696770226048c0fa86250e590136029805d16a609943128b270c9e538cb35404580a60b54011809900ba00a403a964b00f207842f7967715c9008e01181750046026402e8265008a014c0b2806f01e604740964045996e00a47ae80b1003900ce0378053030a1e8c0794023813200a402e8003004632dc01080bf060601d47b88039032e575c35396491aad008e01180b10085000e0158003006621fc0264033800600cc43c847700f60842019c003005602c416a846308ce) (ReplayFast.packedGroup 4 0xe0008067006211cc0028003211605d400d4003804a001407240018002000c029800708de026437a8005015207dc1328023017600acb6c8b4b02ce1cc406f4007800e0004004801b002a003200dcb8301522e240228aca802b0024029801517721bec01040158002014c3778021002a0bcc59f4015800e014c377802115aa000c00a806f00021c3465b8b3f04ca019404f927300460c8c0e8927116c24f9c00d8b908043005400080030066360a00ac00100060614003800900a6039c079811300d20404132802300ca32f4017801500561c3493981d127ce006e309802902f90056179802a800f0004004800300a6001c0c2801501e609940118cbd016200ba00ac007000632dc000800900ca005404f807500de00ec02340158002001c004800300a60054132836500460b542c8801b004201845dc40218176014c4768735109a010445080b11721006e0018007030a00240298b8317121dec20b4015800201940048053013200145c18b89008e01dc00b400780020024001805308de001c0fb80051712099405880230ac62dea003c46f00350006003846f0036005404c80b100a6000c01c8dcf00122e240038207035a57a43d7884905ba07e437e805116f6513c2db800100462df41bf80d3192e013c2e5815316fd005602980030132)) (q (ReplayFast.packedGroup 3 0x36fc4ce400380560044006829f0012000c00092c90426003c13285ef00722d2c038861300160262008c287001a0a7c00180010426083400785ef0c2e212a007c019000100260158009004a0bc400040098012000c1098000801300ac004829f001b53fc000400980f2025401292a10002526cb25801301322e0c4eb80170151000e0158003000f04d40004003925e000c23880008007000c0008007003a016401e887f055a01fc2f1800902ea080c04e814b00964fdc04580c1032a003c33480e480130974003c0530002000c008801f10fe001c845949b002605d41328b89008e02a45c18acb00d6008a003ccd10049) (q (ReplayFast.packedGroup 1 0xbd4002800100560bc4173800a80070024132800d0006239400080030012099416a82ef000a11c44ce400d80060024132800105ce0bd4002800b85aa) (ReplayFast.packedGroup 0 0xac0038001000601fa000c0010056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33224 : (runProg 6 (evenMask 217) (s33224,get4 s33224 0) p33224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6217 := (m.poolC false [17, 45] [30] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 40] [30] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h70 h84 h86 h88 h94 h100 h106 h108 h110 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u82 := (R u88 (R u86 (R u70 Z1114 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,Z7171,(R u1 Z3 1)⟩,⟨(R u15 Z768 15),Z4710,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2028,Z5659,Z2028,Z2028⟩,⟨(R u106 Z2994 106),(R Z6531 u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3886,(R Z7343 u94 94),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1257 u26 26),(R (R Z4922 u20 20) u84 84),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2312,Z5980,Z2312,Z2312⟩,⟨(R u63 Z3138 63),(R (R Z6640 u40 40) u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4174,(R Z7656 u110 110),(R u65 Z437 65)⟩,⟨(R Z1445 u84 84),Z5161,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2537 113),(R Z6163 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R Z6768 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4452,(R Z7768 u118 118),(R u108 Z606 108)⟩,⟨Z1773,(R (R (R Z5272 u20 20) u84 84) u100 100),Z1773,Z1773⟩,⟨(R Z2775 u22 22),Z6291,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3553,(R (R Z7046 u40 40) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R (R Z7234 u82 82) u110 110),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4751 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2081 u100 100),Z5749,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3023 63),(R Z6555 u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u86 (R u70 Z283 70) 86),(R Z4012 u100 100),(R (R Z7443 u85 85) u94 94),(R u86 (R u70 Z283 70) 86)⟩,⟨Z1330,(R Z4977 u26 26),Z1330,Z1330⟩,⟨Z2356,Z6008,Z2356,Z2356⟩,⟨Z3186,(R Z6666 u118 118),Z3186,Z3186⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4210 u20 20) u84 84),(R Z7687 u118 118),(R (R Z485 u26 26) u42 42)⟩,⟨Z1504,(R (R Z5214 u20 20) u84 84),Z1504,Z1504⟩,⟨(R u113 Z2575 113),(R Z6194 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3327,(R Z6822 u40 40),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z656 79),Z4498,(R Z7797 u40 40),(R u79 Z656 79)⟩,⟨Z1821,(R (R Z5291 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u127 Z2846 127),(R Z6406 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3598,Z7110,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R Z7254 u82 82),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R (R Z4780 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2171 106),(R Z5788 u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3068,Z6580,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z315 15),Z4072,(R Z7587 u94 94),(R u15 Z315 15)⟩,⟨Z1369,(R (R Z5058 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6107,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),(R Z6703 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4244 u20 20) u84 84),(R (R Z7712 u40 40) u94 94),(R u15 Z517 15)⟩,⟨Z1606,(R (R (R Z5232 u20 20) u26 26) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2636 113),(R (R Z6218 u82 82) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R Z6846 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z4572 u100 100),(R Z7822 u40 40),(R (R Z720 u94 94) u110 110)⟩,⟨Z1899,(R (R Z5421 u26 26) u100 100),Z1899,Z1899⟩,⟨(R u88 Z2895 88),Z6454,(R u88 Z2895 88),(R u88 Z2895 88)⟩,⟨Z3641,Z7129,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R (R Z7275 u40 40) u82 82),(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),(R Z4862 u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2241,(R Z5887 u82 82),Z2241,Z2241⟩,⟨Z3106,(R Z6614 u110 110),Z3106,Z3106⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4122 u20 20) u84 84),(R Z7633 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5104 u26 26),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),Z6135,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R Z6744 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z576,(R Z4380 u26 26),Z7735,Z576⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5254 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6254,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3488,(R Z6868 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z750 79),Z4636,(R Z7852 u118 118),(R u79 Z750 79)⟩,⟨(R u70 Z1957 70),(R (R Z5542 u26 26) u100 100),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2946 113),Z6490,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3672,Z7149,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R (R Z7190 u82 82) u85 85),(R u1 Z7 1)⟩,⟨(R u79 Z789 79),Z4720,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2060,Z5676,Z2060,Z2060⟩,⟨Z3002,Z6536,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z211 1),Z3914,(R Z7355 u40 40),(R u1 Z211 1)⟩,⟨Z1264,(R (R Z4926 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2319,(R Z5988 u94 94),Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R (R Z6645 u40 40) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4186,(R Z7663 u110 110),(R u65 Z447 65)⟩,⟨Z1455,Z5183,Z1455,Z1455⟩,⟨(R u49 Z2542 49),Z6168,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),(R (R Z6786 u40 40) u85 85),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4460,(R (R Z7778 u40 40) u110 110),(R u108 Z611 108)⟩,⟨Z1787,(R (R (R Z5276 u20 20) u84 84) u100 100),Z1787,Z1787⟩,⟨(R Z2779 u22 22),(R Z6312 u85 85),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3560,Z7056,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3769,(R (R Z7238 u82 82) u94 94),(R u65 Z30 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4763,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2096,(R Z5757 u100 100),Z2096,Z2096⟩,⟨(R u63 Z3035 63),Z6560,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u86 (R u70 Z289 70) 86),Z4032,(R Z7450 u85 85),(R u86 (R u70 Z289 70) 86)⟩,⟨(R Z1338 u82 82),Z5008,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2363,Z6018,Z2363,Z2363⟩,⟨Z3196,Z6672,Z3196,Z3196⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R Z4216 u20 20) u84 84) u100 100),(R (R Z7693 u94 94) u110 110),(R u106 Z492 106)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5219 u20 20) u84 84),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2596 49),(R Z6199 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3355,(R Z6829 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z660 79),Z4508,(R Z7802 u40 40),(R u79 Z660 79)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5301 u20 20) u84 84),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z2852 127),Z6414,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3614,Z7115,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R (R Z7258 u40 40) u82 82),Z88⟩,⟨Z969,(R Z4803 u100 100),Z969,Z969⟩,⟨(R u106 Z2182 106),Z5813,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3082,Z6591,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z335 79),(R Z4084 u100 100),Z7594,(R u79 Z335 79)⟩,⟨Z1376,(R (R Z5062 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2454,Z6118,Z2454,Z2454⟩,⟨(R u63 Z3241 63),Z6708,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4252 u20 20) u84 84),(R (R Z7717 u40 40) u94 94),(R u15 Z531 15)⟩,⟨(R Z1628 u24 24),(R (R Z5236 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2655,(R Z6223 u82 82),Z2655,Z2655⟩,⟨Z3437,(R Z6852 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z732 15),(R Z4588 u100 100),(R (R Z7830 u40 40) u118 118),(R u15 Z732 15)⟩,⟨Z1919,(R Z5471 u100 100),Z1919,Z1919⟩,⟨(R Z2906 u118 118),Z6460,(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3647,(R Z7135 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z148,Z3863,(R Z7280 u82 82),Z148⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4867 u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u108 Z2274 108),Z5918,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3112,Z6620,Z3112,Z3112⟩⟩,⟨⟨(R u70 Z392 70),Z4140,(R Z7640 u94 94),(R u70 Z392 70)⟩,⟨Z1424,(R Z5111 u26 26),Z1424,Z1424⟩,⟨(R u49 Z2524 49),Z6140,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3262 127),(R (R Z6749 u82 82) u85 85),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4400 u26 26),(R Z7744 u110 110),(R Z589 u44 44)⟩,⟨Z1724,(R (R (R Z5258 u20 20) u84 84) u100 100),Z1724,Z1724⟩,⟨(R u49 Z2706 49),Z6264,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,Z6873,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z754 79),Z4648,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1989,(R Z5554 u26 26),Z1989,Z1989⟩,⟨(R u113 Z2955 113),(R Z6500 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3684,(R (R Z7154 u40 40) u110 110),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3747,(R (R Z7196 u82 82) u85 85),(R u1 Z14 1)⟩,⟨(R u79 Z793 79),Z4728,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2070,(R Z5713 u100 100),Z2070,Z2070⟩,⟨Z3006,(R Z6541 u40 40),Z3006,Z3006⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3978,(R Z7386 u118 118),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1282,(R (R Z4932 u20 20) u84 84),Z1282,Z1282⟩,⟨(R Z2342 u110 110),Z5994,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3164 127),(R Z6650 u40 40),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z455,(R (R (R Z4197 u20 20) u26 26) u84 84),(R Z7670 u40 40),Z455⟩,⟨Z1470,Z5189,Z1470,Z1470⟩,⟨(R u49 Z2546 49),(R (R Z6174 u82 82) u85 85),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3300 127),(R Z6792 u85 85),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4476 u100 100),(R Z7783 u110 110),(R u15 Z622 15)⟩,⟨Z1808,(R (R Z5281 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u63 Z2815 63),(R Z6326 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3578,(R (R Z7075 u40 40) u85 85),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R (R (R Z7244 u82 82) u94 94) u110 110),(R u1 Z37 1)⟩,⟨Z935,(R (R (R Z4770 u20 20) u26 26) u84 84),Z935,Z935⟩,⟨(R Z2108 u42 42),(R Z5762 u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3049 127),Z6566,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 (R u70 Z293 70) 86),Z4040,(R (R Z7461 u40 40) u85 85),(R u86 (R u70 Z293 70) 86)⟩,⟨Z1343,Z5035,Z1343,Z1343⟩,⟨(R Z2370 u42 42),(R Z6024 u118 118),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3201,(R (R Z6694 u110 110) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4230 u20 20) u84 84),(R (R Z7701 u94 94) u110 110),(R u106 Z498 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5223 u20 20) u26 26) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6204 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3394,(R (R Z6835 u94 94) u110 110),Z3394,Z3394⟩⟩,⟨⟨Z683,Z4546,(R Z7812 u110 110),Z683⟩,⟨Z1871,(R (R Z5305 u20 20) u84 84),Z1871,Z1871⟩,⟨Z2870,Z6438,Z2870,Z2870⟩,⟨Z3618,(R Z7120 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3837,(R (R Z7265 u40 40) u82 82),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),Z4837,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2204,Z5856,Z2204,Z2204⟩,⟨Z3093,Z6598,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z344 79),Z4098,Z7611,(R u79 Z344 79)⟩,⟨Z1392,(R (R Z5067 u20 20) u84 84),Z1392,Z1392⟩,⟨(R Z2478 u40 40),Z6124,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3250 127),(R Z6731 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4336,(R Z7722 u94 94),(R u79 Z550 79)⟩,⟨(R u88 Z1649 88),(R (R Z5242 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2669 u20 20),(R (R Z6228 u82 82) u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3454,(R Z6859 u110 110),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z742 79),Z4604,(R (R Z7838 u110 110) u118 118),(R u79 Z742 79)⟩,⟨Z1924,(R Z5520 u26 26),Z1924,Z1924⟩,⟨(R u49 Z2921 49),Z6470,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3654,Z7139,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3873,(R (R (R Z7288 u82 82) u110 110) u118 118),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4904 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5960,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3117 108),Z6626,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z406,(R Z4152 u100 100),Z7644,Z406⟩,⟨Z1432,Z5136,Z1432,Z1432⟩,⟨(R u113 Z2528 113),Z6146,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R Z6755 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z594,(R Z4410 u26 26),(R Z7751 u40 40),Z594⟩,⟨Z1735,(R (R Z5263 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u113 Z2738 113),(R Z6278 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,(R Z6881 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z760 15),Z4684,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2002 u40 40),(R Z5577 u26 26),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2966,(R Z6512 u94 94),Z2966,Z2966⟩,⟨Z3699,(R Z7159 u110 110),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R (R Z7227 u82 82) u94 94),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4738,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2077 u100 100),Z5721,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u106 Z3011 106),Z6546,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u70 Z275 70),(R Z3996 u26 26),(R Z7424 u85 85),(R u70 Z275 70)⟩,⟨Z1287,(R (R Z4936 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2347,(R Z6002 u40 40),Z2347,Z2347⟩,⟨Z3177,(R Z6659 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4202 u20 20) u84 84),(R Z7682 u110 110),(R Z480 u26 26)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5210 u20 20) u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2550 49),(R Z6186 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3321,Z6817,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z645 79),Z4484,(R (R Z7792 u110 110) u118 118),(R u79 Z645 79)⟩,⟨(R Z1813 u100 100),(R (R Z5287 u20 20) u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2834 127),(R (R Z6343 u85 85) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3586,Z7106,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R Z7248 u82 82),(R u1 Z44 1)⟩,⟨Z960,(R (R (R Z4774 u20 20) u84 84) u100 100),Z960,Z960⟩,⟨Z2135,(R Z5782 u100 100),Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z6575 u40 40),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4054 u20 20) u84 84),(R (R (R Z7484 u85 85) u110 110) u118 118),(R u15 Z305 15)⟩,⟨Z1356,Z5050,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z6698 u110 110),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4236 u20 20) u84 84),(R (R Z7708 u94 94) u110 110),(R u106 Z504 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5227 u20 20) u26 26) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6210 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,Z6840,Z3412,Z3412⟩⟩,⟨⟨Z694,(R Z4557 u100 100),Z7816,Z694⟩,⟨Z1892,(R (R Z5309 u20 20) u84 84),Z1892,Z1892⟩,⟨(R (R Z2884 u24 24) u40 40),Z6446,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3633,(R Z7125 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R (R Z7270 u82 82) u118 118),(R u65 Z118 65)⟩,⟨Z1142,Z4855,Z1142,Z1142⟩,⟨(R Z2214 u44 44),Z5867,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3097 u44 44),(R Z6604 u40 40),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4110,(R (R Z7628 u110 110) u118 118),(R (R Z374 u6 6) u24 24)⟩,⟨Z1401,(R (R Z5071 u20 20) u84 84),Z1401,Z1401⟩,⟨(R Z2504 u110 110),Z6130,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3254 127),Z6739,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4360,(R (R Z7730 u94 94) u118 118),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5246 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2684,Z6242,Z2684,Z2684⟩,⟨Z3463,(R Z6863 u40 40),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z746 79),Z4616,(R Z7842 u118 118),(R u79 Z746 79)⟩,⟨Z1941,(R (R Z5532 u26 26) u100 100),Z1941,Z1941⟩,⟨(R u49 Z2932 49),Z6482,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3665,Z7144,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3881,(R Z7321 u94 94),(R Z189 u100 100)⟩,⟨Z1248,Z4916,Z1248,Z1248⟩,⟨Z2295,Z5967,Z2295,Z2295⟩,⟨(R u63 Z3126 63),(R Z6630 u40 40),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4160,Z7649,(R u1 Z415 1)⟩,⟨(R Z1441 u84 84),(R Z5152 u100 100),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2532 113),(R Z6155 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R (R Z6760 u82 82) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z602,(R Z4432 u100 100),(R Z7763 u110 110),Z602⟩,⟨(R u106 Z1756 106),(R (R Z5267 u20 20) u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2761,(R Z6286 u118 118),Z2761,Z2761⟩,⟨Z3536,(R (R Z7042 u82 82) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z764 15),Z4696,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2010,Z5599,Z2010,Z2010⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6524 u94 94),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3706,(R Z7167 u110 110),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R Z7172 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),Z4712,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2029,Z5661,Z2029,Z2029⟩,⟨Z2995,(R Z6532 u94 94),Z2995,Z2995⟩⟩,⟨⟨Z194,Z3895,(R Z7345 u94 94),Z194⟩,⟨(R Z1259 u26 26),(R (R (R Z4923 u20 20) u26 26) u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2313,Z5982,Z2313,Z2313⟩,⟨(R u63 Z3140 63),(R Z6642 u40 40),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4176,Z7657,(R u65 Z440 65)⟩,⟨(R Z1446 u84 84),Z5164,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2539 113),(R Z6164 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3292 127),Z6776,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4454,(R Z7772 u110 110),(R u108 Z607 108)⟩,⟨Z1774,(R (R (R Z5273 u20 20) u84 84) u100 100),Z1774,Z1774⟩,⟨(R Z2776 u22 22),Z6292,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3555,(R (R Z7049 u82 82) u110 110),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3764,(R Z7235 u82 82),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4756,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2082 u100 100),Z5752,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u63 Z3024 63),(R Z6556 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),Z4016,(R Z7444 u85 85),(R u86 (R u70 Z285 70) 86)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4978 u26 26),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2357,(R Z6014 u110 110),Z2357,Z2357⟩,⟨Z3188,(R Z6667 u118 118),Z3188,Z3188⟩⟩,⟨⟨Z486,(R (R Z4212 u20 20) u84 84),(R Z7688 u94 94),Z486⟩,⟨Z1510,(R (R Z5216 u20 20) u84 84),Z1510,Z1510⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6195 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3335,(R Z6825 u110 110),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z657 79),Z4500,(R (R Z7799 u40 40) u110 110),(R u79 Z657 79)⟩,⟨Z1822,(R (R Z5298 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u127 Z2847 127),(R Z6408 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3601,(R Z7111 u40 40),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3823,(R (R Z7255 u82 82) u118 118),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z965 u84 84),(R (R Z4781 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5807,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3071,(R Z6587 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z317 15),Z4076,Z7588,(R u15 Z317 15)⟩,⟨Z1370,(R (R (R Z5059 u20 20) u26 26) u84 84),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6108,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6704 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4246 u20 20) u84 84),(R (R (R Z7714 u40 40) u94 94) u110 110),(R u15 Z518 15)⟩,⟨Z1618,(R (R (R Z5233 u20 20) u26 26) u84 84),Z1618,Z1618⟩,⟨Z2645,(R (R Z6219 u82 82) u110 110),Z2645,Z2645⟩,⟨Z3432,Z6848,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z727 15),(R Z4576 u100 100),(R (R Z7827 u40 40) u110 110),(R u15 Z727 15)⟩,⟨Z1900,(R Z5422 u26 26),Z1900,Z1900⟩,⟨(R u88 Z2903 88),Z6455,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3642,(R Z7130 u40 40),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R (R (R Z7276 u40 40) u82 82) u118 118),(R u65 Z130 65)⟩,⟨(R Z1181 u85 85),(R Z4863 u100 100),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5890,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3107 108),(R Z6615 u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R (R Z4124 u20 20) u84 84),(R Z7634 u94 94),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5105 u26 26) u100 100),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2516 49),Z6136,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3259 127),Z6745,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z579,(R (R Z4384 u26 26) u100 100),(R Z7737 u110 110),Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5255 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6255,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3489,(R Z6870 u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z751 79),Z4638,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u70 Z1963 70),(R (R Z5547 u26 26) u100 100),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u113 Z2947 113),Z6492,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3680,(R Z7150 u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3742,(R (R (R Z7191 u82 82) u85 85) u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z790 79),Z4722,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2064,Z5704,Z2064,Z2064⟩,⟨(R u106 Z3003 106),Z6538,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z212 1),Z3939,(R Z7363 u40 40),(R u1 Z212 1)⟩,⟨Z1267,(R (R (R Z4927 u20 20) u84 84) u100 100),Z1267,Z1267⟩,⟨Z2339,Z5990,Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R (R Z6646 u40 40) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4188,(R Z7665 u118 118),(R u65 Z449 65)⟩,⟨Z1464,Z5184,Z1464,Z1464⟩,⟨(R u49 Z2543 49),(R Z6170 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),(R (R Z6789 u85 85) u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z612,Z4464,(R Z7779 u40 40),Z612⟩,⟨Z1788,(R (R Z5277 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2806,(R Z6314 u85 85),Z2806,Z2806⟩,⟨Z3561,(R Z7064 u110 110),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3771,(R (R Z7239 u82 82) u94 94),(R u65 Z32 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4764,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2104 u42 42),(R Z5758 u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3036 63),(R Z6562 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),Z4034,(R (R Z7454 u40 40) u85 85),(R u86 (R u70 Z290 70) 86)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5011,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2364,Z6019,Z2364,Z2364⟩,⟨Z3197,(R Z6690 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4218 u20 20) u84 84),(R Z7694 u94 94),(R u106 Z495 106)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5220 u20 20) u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2597 49),(R Z6200 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R Z6830 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z669,Z4510,(R Z7804 u110 110),Z669⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5302 u20 20) u84 84),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2855,Z6416,Z2855,Z2855⟩,⟨Z3615,(R Z7116 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R Z7259 u82 82),(R u1 Z89 1)⟩,⟨Z1037,(R Z4813 u26 26),Z1037,Z1037⟩,⟨(R (R u106 Z2187 106) u110 110),Z5824,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3084,(R Z6594 u118 118),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z340 79),Z4086,Z7596,(R u79 Z340 79)⟩,⟨Z1388,(R (R (R Z5063 u20 20) u84 84) u100 100),Z1388,Z1388⟩,⟨(R (R Z2475 u40 40) u44 44),Z6119,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),(R Z6710 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4320,(R (R Z7719 u94 94) u110 110),(R u79 Z539 79)⟩,⟨Z1629,(R (R (R Z5237 u20 20) u84 84) u100 100),Z1629,Z1629⟩,⟨Z2661,(R Z6224 u82 82),Z2661,Z2661⟩,⟨Z3439,(R Z6854 u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z735 15),Z4592,(R Z7831 u40 40),(R u15 Z735 15)⟩,⟨Z1920,(R Z5509 u26 26),Z1920,Z1920⟩,⟨Z2912,Z6464,Z2912,Z2912⟩,⟨Z3649,Z7136,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z150,Z3864,(R (R Z7281 u82 82) u118 118),Z150⟩,⟨(R u88 Z1218 88),Z4894,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 Z2275 108),Z5943,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3113 108),(R Z6622 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4142,(R (R Z7641 u94 94) u118 118),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1426,(R Z5114 u26 26),Z1426,Z1426⟩,⟨(R u113 Z2525 113),(R Z6142 u40 40),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),(R Z6752 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4402 u26 26),Z7745,(R Z590 u44 44)⟩,⟨Z1725,(R (R Z5259 u20 20) u84 84),Z1725,Z1725⟩,⟨(R u49 Z2707 49),Z6270,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,(R Z6878 u110 110),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z757 79),Z4676,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1990,(R Z5555 u26 26),Z1990,Z1990⟩,⟨(R u113 Z2956 113),(R (R Z6506 u40 40) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3686,(R Z7155 u40 40),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3749,(R (R (R Z7198 u82 82) u85 85) u110 110),(R u1 Z18 1)⟩,⟨(R u79 Z794 79),Z4732,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2071,(R Z5715 u100 100),Z2071,Z2071⟩,⟨(R u106 Z3007 106),(R Z6542 u40 40),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3980,(R Z7394 u110 110),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1283,(R (R Z4933 u20 20) u84 84),Z1283,Z1283⟩,⟨(R Z2343 u110 110),Z5996,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3165 127),(R Z6651 u40 40),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z459,(R (R (R Z4198 u20 20) u26 26) u84 84),(R (R Z7671 u40 40) u118 118),Z459⟩,⟨Z1471,Z5191,Z1471,Z1471⟩,⟨(R u49 Z2547 49),(R (R Z6176 u82 82) u85 85),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,Z6808,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z630 15),Z4478,Z7784,(R u15 Z630 15)⟩,⟨Z1809,(R (R Z5282 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u63 Z2820 63),(R (R Z6334 u85 85) u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3579,(R Z7079 u85 85),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R (R Z7245 u82 82) u94 94),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R (R Z4771 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2110 106),(R Z5764 u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),Z6567,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u70 Z295 70),Z4044,(R (R (R Z7470 u40 40) u85 85) u110 110),(R u70 Z295 70)⟩,⟨Z1344,Z5046,Z1344,Z1344⟩,⟨(R Z2371 u42 42),Z6026,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3203,(R (R Z6695 u110 110) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4231 u20 20) u84 84),(R Z7702 u94 94),(R u106 Z500 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5224 u20 20) u26 26) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z6206 u40 40) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,(R Z6836 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z690,Z4548,(R (R Z7813 u110 110) u118 118),Z690⟩,⟨Z1873,(R (R Z5306 u20 20) u84 84),Z1873,Z1873⟩,⟨(R Z2880 u40 40),(R Z6442 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3619,(R (R Z7121 u40 40) u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R Z7266 u82 82),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),Z4838,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2210 u44 44),Z5859,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3094 u44 44),Z6599,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),Z4100,(R Z7615 u40 40),(R u79 Z346 79)⟩,⟨Z1393,(R (R Z5068 u20 20) u84 84),Z1393,Z1393⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6125 u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),Z6736,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4340,(R (R Z7727 u94 94) u110 110),(R u79 Z551 79)⟩,⟨(R Z1655 u94 94),(R (R Z5243 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2670 u20 20),(R Z6230 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3455,Z6860,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z743 79),Z4606,(R Z7839 u110 110),(R u79 Z743 79)⟩,⟨Z1929,(R (R Z5522 u26 26) u100 100),Z1929,Z1929⟩,⟨(R u49 Z2926 49),Z6471,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3660,(R Z7141 u110 110),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3874,(R (R Z7289 u82 82) u110 110),(R Z164 u20 20)⟩,⟨(R u88 Z1228 88),(R Z4907 u26 26),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5962 u82 82),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3119,Z6627,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z408 1),Z4154,(R Z7645 u40 40),(R u1 Z408 1)⟩,⟨Z1433,Z5144,Z1433,Z1433⟩,⟨(R u113 Z2529 113),Z6147,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R Z6756 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4412 u26 26),(R (R Z7752 u40 40) u118 118),(R u108 Z595 108)⟩,⟨(R Z1736 u42 42),(R (R Z5264 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2743 113),(R Z6279 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,Z6882,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z761 15),Z4688,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2004,(R Z5580 u26 26),Z2004,Z2004⟩,⟨Z2976,(R (R Z6517 u94 94) u110 110),Z2976,Z2976⟩,⟨Z3701,Z7160,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z7228 u82 82),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4740,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2078 u100 100),Z5724,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3013,Z6547,Z3013,Z3013⟩⟩,⟨⟨(R u86 (R u70 Z276 70) 86),Z4000,(R (R Z7427 u40 40) u85 85),(R u86 (R u70 Z276 70) 86)⟩,⟨Z1317,(R Z4966 u26 26),Z1317,Z1317⟩,⟨Z2350,(R Z6004 u40 40),Z2350,Z2350⟩,⟨Z3182,Z6662,Z3182,Z3182⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4204 u20 20) u84 84),(R (R Z7683 u110 110) u118 118),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1496 u94 94),(R (R Z5211 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2551 49),(R Z6188 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3324,(R Z6818 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z646 79),Z4492,(R Z7793 u110 110),(R u79 Z646 79)⟩,⟨(R Z1814 u100 100),(R (R Z5288 u20 20) u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2837 127),(R Z6346 u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3589,(R Z7107 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R Z7249 u82 82),(R u1 Z45 1)⟩,⟨Z961,(R (R Z4775 u20 20) u84 84),Z961,Z961⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5784 u100 100),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3061 127),(R Z6576 u40 40),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4056 u20 20) u84 84),Z7568,(R u15 Z308 15)⟩,⟨Z1357,Z5052,Z1357,Z1357⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),(R Z6699 u110 110),(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4238 u20 20) u84 84),(R Z7709 u94 94),(R u106 Z505 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5229 u20 20) u26 26) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6211 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3413,(R Z6841 u40 40),Z3413,Z3413⟩⟩,⟨⟨(R Z695 u6 6),(R Z4559 u100 100),(R (R Z7819 u40 40) u110 110),(R Z695 u6 6)⟩,⟨Z1894,(R (R Z5310 u20 20) u84 84),Z1894,Z1894⟩,⟨(R (R Z2885 u24 24) u40 40),Z6447,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3635,(R (R Z7126 u94 94) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R Z7271 u82 82),(R u65 Z126 65)⟩,⟨Z1145,Z4858,Z1145,Z1145⟩,⟨(R u108 Z2217 108),Z5870,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3099,Z6605,Z3099,Z3099⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),Z4112,(R Z7629 u110 110),(R (R Z375 u6 6) u40 40)⟩,⟨Z1404,(R (R Z5072 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u49 Z2509 49),Z6131,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),Z6740,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z562,Z4364,(R (R Z7732 u94 94) u118 118),Z562⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5247 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2694 u100 100),Z6244,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3464,(R (R Z6865 u40 40) u110 110),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z747 79),Z4620,(R (R Z7849 u110 110) u118 118),(R u79 Z747 79)⟩,⟨(R Z1945 u40 40),(R Z5533 u26 26),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2935,Z6483,Z2935,Z2935⟩,⟨Z3666,(R Z7145 u40 40),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3883,Z7331,(R (R Z190 u84 84) u100 100)⟩,⟨Z1251,Z4917,Z1251,Z1251⟩,⟨Z2300,Z5968,Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R Z6631 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4168,(R Z7650 u118 118),(R u1 Z421 1)⟩,⟨(R Z1442 u84 84),(R Z5153 u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2533 113),Z6158,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),(R Z6761 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z603,Z4436,(R (R Z7764 u110 110) u118 118),Z603⟩,⟨(R Z1761 u100 100),(R (R (R Z5268 u20 20) u84 84) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2767,(R Z6287 u118 118),Z2767,Z2767⟩,⟨Z3540,(R Z7043 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z765 15),Z4700,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2024,Z5607,Z2024,Z2024⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6527 u94 94) u118 118),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3716,(R (R Z7168 u110 110) u118 118),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R (R Z7177 u82 82) u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),Z4714,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2058,(R Z5667 u100 100),Z2058,Z2058⟩,⟨(R u106 Z2997 106),Z6534,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z206 1),Z3903,(R (R Z7346 u40 40) u94 94),(R u1 Z206 1)⟩,⟨(R Z1260 u26 26),(R (R Z4924 u20 20) u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2315,Z5984,Z2315,Z2315⟩,⟨(R u127 Z3151 127),(R Z6643 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4180,(R Z7658 u118 118),(R u65 Z441 65)⟩,⟨Z1447,Z5171,Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z6166,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),(R Z6783 u85 85),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z608,Z4456,Z7773,Z608⟩,⟨Z1785,(R (R (R Z5274 u20 20) u84 84) u100 100),Z1785,Z1785⟩,⟨(R Z2777 u22 22),(R Z6310 u85 85),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3557,(R (R Z7051 u82 82) u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3765,(R (R Z7236 u82 82) u118 118),(R u65 Z28 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4757,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2083,(R Z5755 u100 100),Z2083,Z2083⟩,⟨(R u63 Z3025 63),Z6558,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),Z4020,(R (R Z7446 u40 40) u85 85),(R u86 (R u70 Z287 70) 86)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4979,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2358,(R Z6015 u110 110),Z2358,Z2358⟩,⟨Z3194,(R Z6668 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u106 Z489 106),(R (R (R Z4213 u20 20) u84 84) u100 100),(R Z7689 u94 94),(R u106 Z489 106)⟩,⟨Z1516,(R (R Z5217 u20 20) u84 84),Z1516,Z1516⟩,⟨Z2594,(R Z6196 u82 82),Z2594,Z2594⟩,⟨Z3351,Z6826,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z658 79),Z4502,(R Z7800 u40 40),(R u79 Z658 79)⟩,⟨Z1828,(R (R Z5299 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u127 Z2849 127),Z6410,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3602,Z7112,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3826,(R Z7256 u82 82),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z966 u84 84),(R (R Z4782 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5810,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3073,(R Z6588 u110 110),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z320 15),Z4078,(R Z7590 u40 40),(R u15 Z320 15)⟩,⟨Z1371,(R (R Z5060 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6110 u85 85),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),Z6706,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4248 u20 20) u84 84),(R (R Z7715 u40 40) u94 94),(R u15 Z519 15)⟩,⟨Z1619,(R (R (R Z5234 u20 20) u26 26) u84 84),Z1619,Z1619⟩,⟨Z2647,(R (R Z6220 u82 82) u110 110),Z2647,Z2647⟩,⟨Z3434,(R Z6849 u40 40),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z728 15),(R Z4580 u100 100),(R (R (R Z7828 u40 40) u110 110) u118 118),(R u15 Z728 15)⟩,⟨Z1901,Z5442,Z1901,Z1901⟩,⟨(R u88 Z2904 88),Z6456,(R u88 Z2904 88),(R u88 Z2904 88)⟩,⟨Z3644,(R Z7133 u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,Z3861,(R (R Z7277 u40 40) u82 82),Z139⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4864 u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5907,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3108,(R Z6616 u110 110),Z3108,Z3108⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4132,(R (R Z7636 u40 40) u94 94),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1421,(R Z5106 u26 26),Z1421,Z1421⟩,⟨(R u49 Z2517 49),Z6138,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3260 127),(R Z6746 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4386 u26 26),(R Z7739 u118 118),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5256 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6256,Z2700,Z2700⟩,⟨Z3491,Z6871,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z752 79),Z4640,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5548 u26 26) u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u113 Z2952 113),(R Z6494 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3682,Z7151,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R (R Z7194 u82 82) u85 85),(R u1 Z9 1)⟩,⟨(R u79 Z791 79),Z4724,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2065,Z5707,Z2065,Z2065⟩,⟨Z3004,Z6539,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z213 1),Z3942,(R (R Z7379 u40 40) u110 110),(R u1 Z213 1)⟩,⟨Z1268,(R (R Z4928 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2340,Z5991,Z2340,Z2340⟩,⟨(R u127 Z3162 127),(R (R Z6647 u40 40) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4194 u20 20) u84 84),(R Z7667 u40 40),(R u65 Z450 65)⟩,⟨Z1465,Z5186,Z1465,Z1465⟩,⟨(R u49 Z2544 49),(R Z6171 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3297 127),(R Z6790 u85 85),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z618,Z4468,(R (R Z7780 u40 40) u118 118),Z618⟩,⟨Z1789,(R (R Z5279 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u63 Z2808 63),(R Z6316 u85 85),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3572,Z7067,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R (R Z7240 u82 82) u94 94),(R u65 Z34 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4767,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2105 u42 42),(R Z5759 u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3037 63),(R Z6563 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u70 Z291 70),Z4036,(R (R Z7457 u85 85) u110 110),(R u70 Z291 70)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5013 u100 100),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2368,(R Z6022 u118 118),Z2368,Z2368⟩,⟨Z3198,(R Z6691 u110 110),Z3198,Z3198⟩⟩,⟨⟨Z496,(R (R Z4222 u20 20) u84 84),(R (R Z7695 u94 94) u118 118),Z496⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5221 u20 20) u84 84),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2598 49),(R Z6202 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,(R Z6831 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z671,Z4538,Z7805,Z671⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5303 u20 20) u84 84),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2859,Z6426,Z2859,Z2859⟩,⟨Z3616,(R Z7118 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R (R Z7261 u82 82) u110 110),(R u1 Z91 1)⟩,⟨Z1038,(R (R Z4816 u26 26) u100 100),Z1038,Z1038⟩,⟨Z2189,Z5831,Z2189,Z2189⟩,⟨Z3086,(R Z6595 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z341 79),Z4088,Z7602,(R u79 Z341 79)⟩,⟨Z1389,(R (R Z5064 u20 20) u84 84),Z1389,Z1389⟩,⟨(R (R Z2476 u40 40) u44 44),Z6120,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),(R Z6711 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4324,(R Z7720 u94 94),(R u79 Z543 79)⟩,⟨(R Z1630 u24 24),(R (R Z5238 u20 20) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2664,(R (R Z6226 u82 82) u118 118),Z2664,Z2664⟩,⟨Z3451,(R Z6856 u40 40),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z736 15),Z4598,(R (R Z7832 u40 40) u118 118),(R u15 Z736 15)⟩,⟨Z1922,(R Z5510 u26 26),Z1922,Z1922⟩,⟨(R u49 Z2917 49),(R Z6466 u40 40),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3651,Z7137,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z152,Z3866,(R Z7282 u82 82),Z152⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4897,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u108 Z2278 108),Z5958,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3114 108),(R Z6623 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u88 (R u70 Z395 70) 88),Z4144,(R Z7642 u94 94),(R u88 (R u70 Z395 70) 88)⟩,⟨Z1427,Z5116,Z1427,Z1427⟩,⟨(R u113 Z2526 113),(R Z6143 u40 40),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4406 u26 26),(R Z7748 u40 40),(R Z591 u44 44)⟩,⟨(R Z1733 u42 42),(R (R Z5260 u20 20) u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2717 49),Z6271,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3498,(R (R Z6879 u110 110) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z758,Z4678,Z758,Z758⟩,⟨(R Z1998 u40 40),(R Z5558 u26 26),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2958 113),(R (R Z6508 u40 40) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3688,(R (R Z7156 u40 40) u118 118),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R (R Z7216 u82 82) u94 94),(R u65 Z19 65)⟩,⟨Z810,Z4733,Z810,Z810⟩,⟨Z2072,(R Z5716 u100 100),Z2072,Z2072⟩,⟨(R u106 Z3008 106),(R Z6543 u40 40),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3982 u20 20) u84 84),(R Z7397 u118 118),(R u65 Z233 65)⟩,⟨Z1285,(R (R Z4934 u20 20) u84 84),Z1285,Z1285⟩,⟨(R Z2344 u110 110),Z5998,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3166 127),(R Z6652 u40 40),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z460,(R (R (R Z4199 u20 20) u26 26) u84 84),(R Z7672 u40 40),Z460⟩,⟨Z1492,Z5192,Z1492,Z1492⟩,⟨(R u49 Z2548 49),(R Z6182 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,Z6809,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z633 15),Z4480,(R Z7785 u118 118),(R u15 Z633 15)⟩,⟨Z1810,(R (R Z5283 u20 20) u84 84),Z1810,Z1810⟩,⟨(R u63 Z2824 63),(R (R Z6336 u85 85) u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3582,(R Z7081 u85 85),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R (R (R Z7246 u82 82) u94 94) u118 118),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R (R Z4772 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2112 106),(R Z5779 u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3051 127),Z6568,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z300,Z4048,(R (R Z7471 u40 40) u85 85),Z300⟩,⟨Z1345,Z5047,Z1345,Z1345⟩,⟨(R Z2373 u42 42),Z6027,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z6696 u110 110) u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4232 u20 20) u84 84),(R (R Z7705 u40 40) u94 94),(R u106 Z501 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R (R Z5225 u20 20) u26 26) u84 84) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z6207 u40 40) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,(R (R Z6837 u94 94) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R Z692 u6 6),Z4550,(R Z7814 u110 110),(R Z692 u6 6)⟩,⟨Z1879,(R (R Z5307 u20 20) u84 84),Z1879,Z1879⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6444 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3620,(R Z7122 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R (R Z7268 u82 82) u110 110),(R u65 Z116 65)⟩,⟨Z1129,(R Z4839 u100 100),Z1129,Z1129⟩,⟨(R Z2211 u44 44),Z5863,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3095 u44 44),Z6600,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z349,Z4104,(R Z7617 u40 40),Z349⟩,⟨Z1394,(R (R Z5069 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u108 Z2497 108),(R Z6126 u94 94),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3252 127),(R Z6737 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4348,(R (R (R Z7728 u94 94) u110 110) u118 118),(R u79 Z555 79)⟩,⟨Z1659,(R (R Z5244 u20 20) u84 84),Z1659,Z1659⟩,⟨(R Z2671 u20 20),(R Z6231 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3456,(R Z6861 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z744 79),Z4608,(R Z7840 u118 118),(R u79 Z744 79)⟩,⟨Z1930,(R Z5523 u26 26),Z1930,Z1930⟩,⟨(R u49 Z2927 49),Z6472,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3661,Z7142,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3875,(R (R Z7290 u82 82) u118 118),(R Z165 u20 20)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4908,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 Z2287 108),(R Z5963 u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3124,Z6628,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z411 1),Z4156,Z7646,(R u1 Z411 1)⟩,⟨Z1436,Z5146,Z1436,Z1436⟩,⟨(R u113 Z2530 113),Z6148,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R (R Z6757 u40 40) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4426,(R Z7753 u40 40),(R u108 Z600 108)⟩,⟨(R Z1737 u42 42),(R (R Z5265 u20 20) u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6280 u110 110),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3521,(R Z6883 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z762 15),Z4692,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2006,(R Z5583 u26 26),Z2006,Z2006⟩,⟨(R Z2986 u42 42),(R (R Z6518 u94 94) u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3703,(R Z7161 u118 118),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R Z7229 u82 82),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4741 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2079 u100 100),Z5742,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3018,Z6548,Z3018,Z3018⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),Z4002,(R (R (R Z7437 u40 40) u85 85) u94 94),(R u86 (R u70 Z281 70) 86)⟩,⟨Z1318,(R Z4968 u26 26),Z1318,Z1318⟩,⟨Z2351,Z6006,Z2351,Z2351⟩,⟨Z3184,Z6663,Z3184,Z3184⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4206 u20 20) u84 84),(R Z7684 u110 110),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R (R Z5212 u20 20) u84 84) u100 100),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2569 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,Z6819,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z647 79),Z4494,(R Z7794 u118 118),(R u79 Z647 79)⟩,⟨(R Z1815 u100 100),(R (R Z5289 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2840 127),Z6402,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3591,Z7108,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3814,(R (R Z7250 u40 40) u82 82),(R u70 (R u65 Z62 65) 70)⟩,⟨Z962,(R (R Z4778 u20 20) u84 84),Z962,Z962⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5785 u100 100),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3062 127),Z6578,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4064,(R Z7585 u94 94),(R u15 Z309 15)⟩,⟨Z1364,Z5053,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z6700 u110 110),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z506,(R (R Z4240 u20 20) u84 84),(R (R Z7710 u94 94) u118 118),Z506⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5230 u20 20) u26 26) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6212 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R Z6844 u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u70 Z702 70),(R Z4560 u100 100),(R Z7820 u40 40),(R u70 Z702 70)⟩,⟨Z1896,(R (R Z5311 u20 20) u84 84),Z1896,Z1896⟩,⟨Z2891,Z6448,Z2891,Z2891⟩,⟨Z3637,(R Z7127 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R (R Z7272 u40 40) u82 82),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R Z4859 u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2223 108),Z5871,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3100 108),Z6606,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z4116,Z7631,(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1413,(R Z5102 u26 26),Z1413,Z1413⟩,⟨(R u49 Z2510 49),Z6132,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z6741 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z565,Z4368,Z7733,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5248 u20 20) u84 84) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6248,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3465,(R Z6866 u40 40),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),Z4628,(R Z7850 u110 110),(R u79 Z748 79)⟩,⟨Z1951,(R Z5540 u26 26),Z1951,Z1951⟩,⟨(R u113 Z2940 113),(R Z6487 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3668,Z7146,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3884,(R Z7332 u94 94),(R (R Z191 u84 84) u100 100)⟩,⟨Z1254,Z4919,Z1254,Z1254⟩,⟨Z2302,(R Z5970 u85 85),Z2302,Z2302⟩,⟨(R u63 Z3128 63),(R Z6632 u40 40),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4170,Z7651,(R u1 Z426 1)⟩,⟨Z1443,(R Z5156 u100 100),Z1443,Z1443⟩,⟨(R u113 Z2534 113),Z6159,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R (R Z6762 u82 82) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4440,(R Z7765 u110 110),(R u108 Z604 108)⟩,⟨Z1765,(R (R (R Z5269 u20 20) u84 84) u100 100),Z1765,Z1765⟩,⟨Z2770,(R Z6288 u118 118),Z2770,Z2770⟩,⟨Z3542,(R Z7044 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z766 15),Z4704,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2025,Z5621,Z2025,Z2025⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z6528 u94 94) u118 118),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3719,(R Z7169 u110 110),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R (R Z7181 u40 40) u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z788 79),Z4716,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2059,(R Z5668 u100 100),Z2059,Z2059⟩,⟨Z2998,Z6535,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3907 u20 20) u84 84),(R (R Z7351 u94 94) u118 118),(R u1 Z207 1)⟩,⟨Z1262,(R (R Z4925 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2318,(R Z5986 u94 94),Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R Z6644 u40 40),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4184,(R Z7660 u40 40),(R u65 Z446 65)⟩,⟨Z1452,Z5182,Z1452,Z1452⟩,⟨Z2541,Z6167,Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R Z6784 u85 85),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4458,(R Z7776 u40 40),(R u108 Z609 108)⟩,⟨Z1786,(R (R (R Z5275 u20 20) u84 84) u100 100),Z1786,Z1786⟩,⟨(R Z2778 u22 22),(R Z6311 u85 85),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3559,(R Z7052 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3767,(R Z7237 u82 82),(R u65 Z29 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4758 u100 100),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2095,(R Z5756 u100 100),Z2095,Z2095⟩,⟨(R u63 Z3031 63),Z6559,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u70 Z288 70),Z4028,(R (R Z7449 u85 85) u110 110),(R u70 Z288 70)⟩,⟨(R Z1337 u94 94),Z4980,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2362,(R Z6016 u110 110),Z2362,Z2362⟩,⟨Z3195,Z6670,Z3195,Z3195⟩⟩,⟨⟨Z491,(R (R (R Z4214 u20 20) u84 84) u100 100),(R (R Z7690 u40 40) u94 94),Z491⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5218 u20 20) u84 84),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2595 49),(R Z6198 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,(R Z6827 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z659 79),Z4504,(R (R Z7801 u40 40) u118 118),(R u79 Z659 79)⟩,⟨Z1834,(R (R Z5300 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u127 Z2850 127),Z6412,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3613,(R Z7114 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R Z7257 u82 82),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R (R Z4783 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5812,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3075,Z6590,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z334 79),Z4080,(R Z7593 u110 110),(R u79 Z334 79)⟩,⟨Z1375,(R (R Z5061 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6112 u85 85),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),Z6707,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4250 u20 20) u84 84),(R (R (R Z7716 u40 40) u94 94) u118 118),(R u15 Z530 15)⟩,⟨(R Z1627 u24 24),(R (R Z5235 u20 20) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2652,(R Z6222 u82 82),Z2652,Z2652⟩,⟨Z3436,Z6850,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z731 15),(R Z4584 u100 100),(R (R Z7829 u40 40) u110 110),(R u15 Z731 15)⟩,⟨Z1918,(R Z5469 u100 100),Z1918,Z1918⟩,⟨(R u88 Z2905 88),Z6458,(R u88 Z2905 88),(R u88 Z2905 88)⟩,⟨Z3645,Z7134,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R (R Z7279 u82 82) u110 110),Z141⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4866 u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5915,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3111 108),Z6618,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4134 u26 26),(R (R Z7639 u94 94) u110 110),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1423,(R Z5110 u26 26),Z1423,Z1423⟩,⟨(R u49 Z2518 49),Z6139,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),Z6747,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4392 u26 26),(R Z7741 u40 40),(R Z588 u44 44)⟩,⟨Z1712,(R (R Z5257 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2701 49),Z6260,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3493,(R Z6872 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z753 79),Z4644,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,(R (R Z5550 u26 26) u100 100),Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R Z6496 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3683,(R Z7152 u40 40),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3746,(R (R (R Z7195 u40 40) u82 82) u85 85),(R u1 Z12 1)⟩,⟨(R u79 Z792 79),Z4726,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2066,(R Z5708 u100 100),Z2066,Z2066⟩,⟨(R u106 Z3005 106),Z6540,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3976,(R (R Z7381 u40 40) u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1273,(R (R Z4929 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2341,Z5992,Z2341,Z2341⟩,⟨(R u127 Z3163 127),(R (R Z6648 u40 40) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4196 u20 20) u84 84),(R (R Z7669 u40 40) u110 110),(R u65 Z452 65)⟩,⟨Z1467,Z5187,Z1467,Z1467⟩,⟨(R u49 Z2545 49),(R Z6172 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3298 127),(R (R Z6791 u85 85) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4470,(R Z7781 u40 40),(R u15 Z621 15)⟩,⟨Z1791,(R (R Z5280 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u63 Z2814 63),(R (R Z6322 u40 40) u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3575,(R Z7070 u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3774,(R (R (R Z7241 u40 40) u82 82) u94 94),Z35⟩,⟨Z917,(R (R Z4769 u20 20) u84 84),Z917,Z917⟩,⟨(R Z2107 u42 42),(R Z5760 u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3045 127),(R Z6564 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 (R u70 Z292 70) 86),Z4038,(R Z7458 u85 85),(R u86 (R u70 Z292 70) 86)⟩,⟨Z1341,(R Z5020 u100 100),Z1341,Z1341⟩,⟨(R Z2369 u42 42),(R Z6023 u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3200,(R Z6692 u110 110),Z3200,Z3200⟩⟩,⟨⟨Z497,(R (R Z4224 u20 20) u84 84),(R (R Z7698 u40 40) u94 94),Z497⟩,⟨Z1553,(R (R (R Z5222 u20 20) u26 26) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2610 49),(R Z6203 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R (R Z6832 u40 40) u94 94),Z3392,Z3392⟩⟩,⟨⟨Z677,Z4542,Z7807,Z677⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5304 u20 20) u84 84),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2860,(R Z6434 u110 110),Z2860,Z2860⟩,⟨Z3617,(R Z7119 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3832,(R Z7262 u82 82),(R u1 Z92 1)⟩,⟨(R Z1045 u22 22),(R Z4817 u26 26),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2203,Z5834,Z2203,Z2203⟩,⟨(R Z3092 u44 44),(R Z6596 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),Z4092,Z7604,(R u79 Z343 79)⟩,⟨Z1390,(R (R Z5065 u20 20) u84 84),Z1390,Z1390⟩,⟨(R Z2477 u44 44),Z6122,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),(R Z6712 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4332 u100 100),(R (R Z7721 u94 94) u118 118),(R u79 Z544 79)⟩,⟨(R Z1631 u24 24),(R (R Z5241 u20 20) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2668,(R (R Z6227 u82 82) u118 118),Z2668,Z2668⟩,⟨Z3452,Z6857,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z741 15),Z4600,(R Z7837 u110 110),(R u15 Z741 15)⟩,⟨Z1923,(R Z5519 u26 26),Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R Z6468 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3652,(R Z7138 u40 40),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z159,Z3868,(R (R Z7287 u82 82) u110 110),Z159⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4900,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5959,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3116 108),(R Z6624 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u88 Z398 88),Z4146,Z7643,(R u88 Z398 88)⟩,⟨Z1430,Z5134,Z1430,Z1430⟩,⟨(R u113 Z2527 113),(R Z6144 u40 40),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R Z6754 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z593,(R Z4408 u26 26),(R (R Z7750 u40 40) u110 110),Z593⟩,⟨(R Z1734 u42 42),(R (R Z5262 u20 20) u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2719 49),Z6272,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3500,(R Z6880 u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z759 15),Z4680,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2001 u40 40),(R Z5562 u26 26),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2965,(R Z6510 u94 94),Z2965,Z2965⟩,⟨Z3697,(R Z7157 u40 40),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7226 u82 82),(R u65 Z20 65)⟩,⟨Z811,(R (R Z4734 u20 20) u84 84),Z811,Z811⟩,⟨Z2076,Z5720,Z2076,Z2076⟩,⟨(R u106 Z3010 106),(R Z6544 u40 40),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3984 u20 20) u84 84),(R Z7422 u85 85),(R u65 Z238 65)⟩,⟨Z1286,(R (R Z4935 u20 20) u84 84),Z1286,Z1286⟩,⟨(R Z2345 u110 110),Z6000,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3175,(R Z6658 u110 110),Z3175,Z3175⟩⟩,⟨⟨Z470,(R (R (R Z4200 u20 20) u26 26) u84 84),(R Z7674 u110 110),Z470⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R (R Z5208 u20 20) u26 26) u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2549 49),(R Z6184 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,Z6815,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z634 15),Z4482,(R Z7791 u110 110),(R u15 Z634 15)⟩,⟨(R Z1812 u100 100),(R (R Z5284 u20 20) u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2826 63),(R Z6338 u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3585,Z7104,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R (R Z7247 u82 82) u94 94),(R u1 Z43 1)⟩,⟨Z943,(R (R Z4773 u20 20) u84 84),Z943,Z943⟩,⟨(R u106 Z2116 106),(R Z5781 u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3056 127),Z6572,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4052,(R (R Z7475 u85 85) u110 110),(R u15 Z302 15)⟩,⟨Z1355,Z5049,Z1355,Z1355⟩,⟨Z2401,Z6028,Z2401,Z2401⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6697 u110 110),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4234 u20 20) u84 84),(R Z7706 u94 94),(R u106 Z503 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5226 u20 20) u26 26) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z6208 u40 40) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3399,Z6839,Z3399,Z3399⟩⟩,⟨⟨(R Z693 u6 6),(R Z4556 u100 100),(R Z7815 u118 118),(R Z693 u6 6)⟩,⟨Z1880,(R (R Z5308 u20 20) u84 84),Z1880,Z1880⟩,⟨(R (R Z2883 u24 24) u40 40),Z6445,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3632,(R (R Z7124 u94 94) u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3845,(R Z7269 u82 82),(R u65 Z117 65)⟩,⟨Z1141,Z4848,Z1141,Z1141⟩,⟨(R Z2212 u44 44),Z5865,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3096 u44 44),(R Z6602 u40 40),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z353,Z4108,Z7622,Z353⟩,⟨Z1400,(R (R Z5070 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u108 Z2498 108),(R Z6128 u94 94),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3253 127),Z6738,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4356,(R (R Z7729 u94 94) u110 110),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5245 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2678,(R Z6232 u82 82),Z2678,Z2678⟩,⟨Z3460,Z6862,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z745 79),Z4614,Z7841,(R u79 Z745 79)⟩,⟨Z1932,(R Z5531 u26 26),Z1932,Z1932⟩,⟨(R u49 Z2930 49),(R Z6478 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3663,(R Z7143 u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3880,(R (R Z7292 u82 82) u118 118),(R Z188 u84 84)⟩,⟨Z1235,Z4910,Z1235,Z1235⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5964 u82 82),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3125 63),(R Z6629 u40 40),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4158,(R Z7648 u110 110),(R u1 Z414 1)⟩,⟨Z1439,(R Z5148 u100 100),Z1439,Z1439⟩,⟨(R u113 Z2531 113),(R Z6154 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R Z6758 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4428,(R Z7755 u110 110),(R u108 Z601 108)⟩,⟨(R u106 Z1755 106),(R (R Z5266 u20 20) u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2756,Z6283,Z2756,Z2756⟩,⟨Z3524,(R Z7041 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z763 15),Z4694,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2009,Z5589,Z2009,Z2009⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6522 u94 94),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3704,Z7162,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R (R Z7231 u40 40) u82 82),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4747,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2080,Z5746,Z2080,Z2080⟩,⟨(R u63 Z3019 63),(R Z6554 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u70 Z282 70),Z4006,(R (R (R Z7442 u85 85) u94 94) u118 118),(R u70 Z282 70)⟩,⟨Z1324,(R Z4975 u26 26),Z1324,Z1324⟩,⟨Z2352,Z6007,Z2352,Z2352⟩,⟨Z3185,Z6664,Z3185,Z3185⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4208 u20 20) u84 84),(R Z7685 u118 118),(R (R Z484 u26 26) u42 42)⟩,⟨Z1503,(R (R Z5213 u20 20) u84 84),Z1503,Z1503⟩,⟨(R u113 Z2570 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3326,Z6820,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z648 79),Z4496,(R Z7796 u118 118),(R u79 Z648 79)⟩,⟨Z1817,(R (R Z5290 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u127 Z2841 127),Z6404,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3595,Z7109,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R (R Z7253 u82 82) u110 110),(R u65 Z63 65)⟩,⟨Z963,(R (R Z4779 u20 20) u84 84),Z963,Z963⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5787 u100 100),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3063 127),Z6579,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4068 u26 26),(R (R Z7586 u94 94) u118 118),(R u15 Z314 15)⟩,⟨Z1366,Z5055,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6106,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),(R Z6702 u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z512,(R (R Z4242 u20 20) u84 84),(R Z7711 u94 94),Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5231 u20 20) u26 26) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z6217 u82 82) u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,Z6845,Z3418,Z3418⟩⟩,⟨⟨(R u70 Z708 70),(R Z4568 u100 100),(R (R Z7821 u40 40) u118 118),(R u70 Z708 70)⟩,⟨Z1897,(R (R Z5312 u20 20) u84 84),Z1897,Z1897⟩,⟨(R u88 Z2892 88),(R Z6450 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3639,Z7128,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R (R (R Z7274 u40 40) u82 82) u110 110),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z4860 u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2224 108),Z5872,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3105 108),Z6607,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z4120,(R Z7632 u118 118),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5103 u26 26),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2511 49),Z6134,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),Z6742,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z567,(R Z4378 u26 26),(R Z7734 u40 40),Z567⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5249 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6250 u94 94),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3467,(R (R Z6867 u40 40) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),Z4632,(R (R Z7851 u110 110) u118 118),(R u79 Z749 79)⟩,⟨(R u70 Z1954 70),(R Z5541 u26 26),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u113 Z2943 113),(R Z6488 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3670,(R Z7148 u110 110),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3885,Z7333,(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1256 u26 26),Z4920,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2304,Z5978,Z2304,Z2304⟩,⟨(R u63 Z3137 63),(R (R Z6639 u40 40) u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4172,(R Z7653 u40 40),(R u65 Z434 65)⟩,⟨(R Z1444 u84 84),Z5160,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2535 113),(R Z6162 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),(R Z6763 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z605,Z4448,(R Z7766 u118 118),Z605⟩,⟨Z1770,(R (R (R Z5271 u20 20) u84 84) u100 100),Z1770,Z1770⟩,⟨Z2774,Z6290,Z2774,Z2774⟩,⟨Z3543,(R Z7045 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z767 15),Z4708,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2027,Z5651,Z2027,Z2027⟩,⟨Z2992,(R Z6530 u94 94),Z2992,Z2992⟩,⟨Z3721,(R Z7170 u118 118),Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33224 ok33224)
