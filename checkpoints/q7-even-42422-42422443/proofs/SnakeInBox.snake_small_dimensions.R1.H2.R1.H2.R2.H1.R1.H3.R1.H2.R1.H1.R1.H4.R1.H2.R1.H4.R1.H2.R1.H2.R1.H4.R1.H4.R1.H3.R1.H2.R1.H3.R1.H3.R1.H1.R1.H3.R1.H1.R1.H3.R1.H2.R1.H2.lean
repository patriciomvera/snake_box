import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s31261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178869) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 117653516222488) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 860285395295158292) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 11006705700) (lf 16846315731) (lf 16846315731))) (node (node (lf 9597722763) (lf 981874339434151964) (lf 9597722763) (lf 9597722763)) (node (lf 16040452267) (lf 837769590141796396) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610195) (lf 765702099425329160) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980599003) (lf 118759201898546) (lf 16980599003) (lf 16980599003))) (node (node (lf 10403094675) (lf 1117010366271782998) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 1135002771931168814) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626206978131) (lf 6272631652368769122316) (lf 67626206978131) (lf 67626206978131)) (node (lf 3293443) (lf 1098986069003403332) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569877) (lf 9150666003643397701648) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 1080983764853276736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 7231952420594004721684) (lf 1876069) (lf 1876069)) (lf 3309881))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 918820090991181852) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 882810541734133802) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712114405) (lf 103365233573926) (lf 16712114405) (lf 16712114405))) (node (node (lf 42334217805837) (lf 136352529055788) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856883) (lf 109955995140140) (lf 12550856883) (lf 12550856883)) (node (lf 64327672045589) (lf 97863514603528) (lf 64327672045589) (lf 64327672045589)) (node (lf 139105067049149) (lf 9002893914660080746552) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10182981046450943836164) (lf 1116971880478343184) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 9150485880549023481910) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 6936777489418304241676) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 9003002015344788996178) (lf 3178773) (lf 3178773))) (node (node (lf 121506840682645) (lf 112155286667288) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681115943859833552900) (lf 9298122893429356281928) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 111060607123476) (lf 16040911047) (lf 16040911047)) (lf 3178821))) (node (node (node (lf 13221666949) (lf 837759150552727568) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 8855274910680699322396) (lf 32438747504683) (lf 32438747504683)) (node (lf 15973564614) (lf 12819333180) (lf 15973564614) (lf 15973564614)) (node (lf 9150697582724241866934) (lf 6789203553321033809962) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 918820095354028164) (lf 918836589504331834) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12685041813) (lf 963882476215304236) (lf 12685041813) (lf 12685041813)) (node (lf 135804116066455) (lf 972885277557686280) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105595) (lf 7969876248729490063420) (lf 2105595) (lf 2105595))) (node (node (lf 13745439023113) (lf 1116971880478507024) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010609527555859234970) (lf 981886979388473402) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718491165) (lf 882782499758440460) (lf 68725718491165) (lf 68725718491165)) (lf 3473695)) (node (node (lf 221207) (lf 918834384642424856) (lf 221207) (lf 221207)) (node (lf 13490512007) (lf 1117010363385823316) (lf 13490512007) (lf 13490512007)) (node (lf 16040943819) (lf 91270471270436) (lf 16040943819) (lf 16040943819)) (lf 3293523))) (node (node (node (lf 13745036271623) (lf 10939269144) (lf 13745036271623) (lf 13745036271623)) (node (lf 24741897609229) (lf 918820091528314908) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033618231379) (lf 738667307118723080) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641107641) (lf 108863060230186) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1140973577) (lf 918844286085726280) (lf 1140973577) (lf 1140973577)) (node (lf 1098981675520901268) (lf 7379517380278345973806) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 5973385241) (lf 118754235842568) (lf 5973385241) (lf 5973385241)) (node (lf 8658034801) (lf 7969885260326791331908) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550643867) (lf 1134986279256588304) (lf 12550643867) (lf 12550643867)) (node (lf 11658900734477227884572) (lf 918844280247222336) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 876647) (lf 7231862348601457147924) (lf 876647) (lf 876647)) (lf 3506477)) (node (node (lf 2214830097) (lf 131948912050200) (lf 2214830097) (lf 2214830097)) (node (lf 7047028805) (lf 115461539381256) (lf 7047028805) (lf 7047028805)) (node (lf 1958063) (lf 8117414159328276348964) (lf 1958063) (lf 1958063)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 138546787287064) (lf 1351717) (lf 1351717)) (node (lf 99740291233316286277107722) (lf 945860935041040404) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2007157) (lf 6789167522324991524902) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 95668450738220) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 100061195714604) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995624981) (lf 11006148616) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 7305757431078695960632) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161207443) (lf 1117024662070427760) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 837769591886659638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 7969732107153134878732) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 118760544075846) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 837755296490422296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 918844280784126024) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 101165002326036) (lf 7852564549) (lf 7852564549)) (lf 3440955))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 11745419399) (lf 1080949679992438812) (lf 11745419399) (lf 11745419399)) (node (lf 51132458639373) (lf 1098983323848310826) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147479) (lf 107763280150566) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000834017453136196747268) (lf 918829992434565166) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16308986035) (lf 119852807749676) (lf 16308986035) (lf 16308986035)) (node (lf 48934106587159) (lf 891813885987192840) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664395965) (lf 111063023042616) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85771907383428) (lf 7379400270195359711248) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 9150503894947532996662) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 7305739392490930634764) (lf 6241869853) (lf 6241869853)) (node (lf 3326229) (lf 990910672257384536) (lf 3326229) (lf 3326229))) (node (node (lf 103914386137229) (lf 131948911886360) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840311429) (lf 9150666034429723279432) (lf 125907840311429) (lf 125907840311429)) (node (lf 15503777959) (lf 115458653700116) (lf 15503777959) (lf 15503777959)) (lf 3342661))) (node (node (node (lf 1006706695) (lf 89619862028304) (lf 1006706695) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 918820090991345692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130855441318030) (lf 1098986074036666436) (lf 130855441318030) (lf 130855441318030)) (node (lf 70926621122665) (lf 6936804527508742930474) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3154239499) (lf 1080966176089964602) (lf 3154239499) (lf 3154239499)) (node (lf 16443138197) (lf 117653516222508) (lf 16443138197) (lf 16443138197)) (node (lf 1108004270018969750) (lf 945864778902454280) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2056439) (lf 108864268189756) (lf 2056439) (lf 2056439))) (node (node (lf 48932092846101) (lf 819734301314039824) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227823600260169882) (lf 7527172404258653405242) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 111060070252556) (lf 139103053766813) (lf 139103053766813)) (lf 3227941)) (node (node (lf 1319067) (lf 1135007169977434136) (lf 1319067) (lf 1319067)) (node (lf 14430036103) (lf 1135039055815114836) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 93469494558756) (lf 15772246187) (lf 15772246187)) (lf 3424599))) (node (node (node (lf 9739988966106397196292) (lf 117658683621400) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351112876580225060) (lf 9150503880653881835548) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 102158438020456222074355730) (lf 882782497342062600) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9445854497302812229816) (lf 9002983978956046925866) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10035172900632860393480) (lf 1080973874818842696) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 837765193840148526) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 14764703752) (lf 8120901705) (lf 8120901705)) (node (lf 8657969217) (lf 7969939303522319876164) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627467) (lf 8855337954478412857360) (lf 12550627467) (lf 12550627467)) (node (lf 16980091037) (lf 1080973869248479296) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 9002749779680795328532) (lf 1892581) (lf 1892581)) (lf 3457327)) (node (node (lf 4362346521) (lf 109956800512024) (lf 4362346521) (lf 4362346521)) (node (lf 57729259970569) (lf 134153237331976) (lf 57729259970569) (lf 57729259970569)) (node (lf 17181843694) (lf 8117450188125295378468) (lf 17181843694) (lf 17181843694)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1135026961187029016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772377291) (lf 12819005460) (lf 15772377291) (lf 15772377291)) (node (lf 13724936103172250681444) (lf 7231925408891845099558) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7453250302387237781643) (lf 109962102112300) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1974417) (lf 1135007169977434156) (lf 1974417) (lf 1974417)) (node (lf 51133264076869) (lf 828755793682972680) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727732084829) (lf 846777891995222072) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 7748434236364146507923) (lf 819734300642705424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 100061195796534) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 9002749775282748817420) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 118760812511306) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 981870486713761816) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 9150503904843137646664) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 103364025614356) (lf 16443547813) (lf 16443547813)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 89619861889040) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 819740898383806492) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793800333) (lf 1098983324385181746) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130791) (lf 111061815083046) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720901) (lf 1135002774548742190) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945163411) (lf 918844280247222316) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104419557713690646) (lf 891816085010481160) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1153060609606779068) (lf 9002956965054864048184) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3691175955) (lf 8855139796094808195088) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 1135007169977679926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 101164465455116) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 1098997064119681112) (lf 3391773) (lf 3391773))) (node (node (lf 6936696433977169445004) (lf 95661806960664) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026930679425286276) (lf 981896874993287244) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960349040712) (lf 9002983966861419020308) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293511))) (node (node (node (lf 2617368583) (lf 1116999919636250640) (lf 2617368583) (lf 2617368583)) (node (lf 129204361715851) (lf 1116978477548437532) (lf 129204361715851) (lf 129204361715851)) (node (lf 630801) (lf 14497079384) (lf 630801) (lf 630801)) (node (lf 66527500640313) (lf 7305757423382114566186) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187983) (lf 112161125400640) (lf 1187983) (lf 1187983)) (node (lf 16443187365) (lf 1080981565829988396) (lf 16443187365) (lf 16443187365)) (node (lf 66526426882133) (lf 13288128520) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023615) (lf 972880880585080892) (lf 2023615) (lf 2023615))) (node (node (lf 84628054252200188107210760) (lf 9297978747454954586128) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723839311931) (lf 9298059835337991585850) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553297944732) (lf 972854492306014220) (lf 138553297944732) (lf 138553297944732)) (lf 3162407)) (node (node (lf 1269911) (lf 1080966172666970136) (lf 1269911) (lf 1269911)) (node (lf 4899528773) (lf 9298276037806919712880) (lf 4899528773) (lf 4899528773)) (node (lf 16175194347) (lf 7231952429390097743908) (lf 16175194347) (lf 16175194347)) (lf 3490139))) (node (node (node (lf 9740205143287027277828) (lf 89620667007004) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 25841409253391) (lf 1116978477548601372) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361344659) (lf 738671705165299720) (lf 133605361344659) (lf 133605361344659)) (node (lf 2056315) (lf 6936804531906789441586) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 112155823800387) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 900815588623450158) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043081) (lf 6051198665889813790732) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249018097) (lf 9002956971651933814852) (lf 17249018097) (lf 17249018097))) (node (node (lf 1286173) (lf 8043699229632225706000) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 963882476215304256) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 9002758786880050085908) (lf 1925351) (lf 1925351)) (lf 3277107)) (node (node (lf 532513) (lf 1117002666804314136) (lf 532513) (lf 532513)) (node (lf 57730333745161) (lf 882810539720867852) (lf 57730333745161) (lf 57730333745161)) (node (lf 8255332435) (lf 111061680865316) (lf 8255332435) (lf 8255332435)) (lf 3260777)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 1876133) (lf 819740897712635932) (lf 1876133) (lf 1876133)) (node (lf 1679437) (lf 11006369828) (lf 1679437) (lf 1679437)) (node (lf 16712114419) (lf 101166210285606) (lf 16712114419) (lf 16712114419))) (node (node (lf 24740957921293) (lf 117658683621420) (lf 24740957921293) (lf 24740957921293)) (node (lf 63225878470707) (lf 102260219002924) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972254741) (lf 93465468026888) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020102025499227422780) (lf 7969876246530466807864) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10182728842672787832836) (lf 79170474541072) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 1135007169977516086) (lf 66524816023577) (lf 66524816023577)) (node (lf 990912328639266970) (lf 9002758782482003574796) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 8117540285406610391122) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 100059182366744) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681115943860034904130) (lf 1080973869248577608) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986815079) (lf 882786897804951572) (lf 7986815079) (lf 7986815079)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 89619861536784) (lf 4630814725) (lf 4630814725)) (node (lf 1515687) (lf 9297978754052024352796) (lf 1515687) (lf 1515687)) (node (lf 120960038027404) (lf 105015709335608) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880247) (lf 120957419880486) (lf 16577880247) (lf 16577880247))) (node (node (lf 702640716170477700) (lf 1135007172595253302) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416606373) (lf 1080973869248479276) (lf 12416606373) (lf 12416606373)) (node (lf 135804250415303) (lf 12616957960) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056879) (lf 120958627840056) (lf 1056879) (lf 1056879))) (node (node (lf 12282159239) (lf 900799095143497744) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 9298239977124063477814) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369885) (lf 846753702739410956) (lf 8389369885) (lf 8389369885)) (lf 3522845)) (node (node (lf 8117414155484147122316) (lf 1116988373152940056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736542807803314182) (lf 8855419052257054507084) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925227) (lf 1098959680724336660) (lf 1925227) (lf 1925227)) (lf 3293521))) (node (node (node (lf 11208417415) (lf 13086588952) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981793255562) (lf 8043681221830785957916) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583899665) (lf 1564776) (lf 7583899665) (lf 7583899665)) (node (lf 136905775554745) (lf 846770195413827626) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1171591) (lf 119857706909760) (lf 1171591) (lf 1171591)) (node (lf 16443220117) (lf 1117024657037197356) (lf 16443220117) (lf 16443220117)) (node (lf 5973401625) (lf 115455700910088) (lf 5973401625) (lf 5973401625)) (node (lf 8658067577) (lf 120958896275516) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 918813493921579024) (lf 6107144219) (lf 6107144219)) (node (lf 35738221912093) (lf 1080966172667183162) (lf 35738221912093) (lf 35738221912093)) (node (lf 761945) (lf 9396092940) (lf 761945) (lf 761945)) (lf 3162411)) (node (node (lf 1564823) (lf 112155286831128) (lf 1564823) (lf 1564823)) (node (lf 4899528713) (lf 105015306240008) (lf 4899528713) (lf 4899528713)) (node (lf 1958123) (lf 828752498369429540) (lf 1958123) (lf 1958123)) (lf 3408225))) (node (node (node (lf 2885804043) (lf 900809546141335580) (lf 2885804043) (lf 2885804043)) (node (lf 11142328850567594852366) (lf 9298140883638609985564) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 945837291111350280) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255266875) (lf 882803390479368242) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570207763) (lf 119857706909780) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 963865983540953134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354006221000) (lf 7969660049559096819724) (lf 136354006221000) (lf 136354006221000)) (node (lf 3195139) (lf 9002983993249698086980) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 981863889644453904) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564855) (lf 119852807913536) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 93468420816916) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 303139) (lf 981896874993221656) (lf 303139) (lf 303139)) (node (lf 13490503876) (lf 12818939916) (lf 13490503876) (lf 13490503876)) (node (lf 16443662547) (lf 8117540260117842952228) (lf 16443662547) (lf 16443662547)) (lf 3375473))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 119852807913496) (lf 1368227) (lf 1368227)) (node (lf 58829040082955) (lf 860288693830090772) (lf 58829040082955) (lf 58829040082955)) (node (lf 16846315699) (lf 1098968476817358884) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403029131) (lf 1080953531236483100) (lf 10403029131) (lf 10403029131)) (node (lf 11745419407) (lf 100059853537324) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369429) (lf 828752495148040200) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980598971) (lf 11946229810) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013707411) (lf 1080983768276009050) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 9150666020136072118318) (lf 135801968418967) (lf 135801968418967)) (node (lf 12765561280206010400794) (lf 6789140486433576091660) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3318163) (lf 134153572876356) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569869) (lf 9298239956233342550032) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 1117024657037197376) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852597349) (lf 7748461254658811691028) (lf 7852597349) (lf 7852597349)) (lf 3326265))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 85767544471580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6241755205) (lf 990896932791222314) (lf 6241755205) (lf 6241755205)) (node (lf 16980549861) (lf 7748515307749944885286) (lf 16980549861) (lf 16980549861))) (node (node (lf 80999653353768227677749252) (lf 138549404860460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 112155286831148) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 11945787400) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224719069) (lf 891813888269008952) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182981046451145187332) (lf 1134986279256260624) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 2039993) (lf 9298059833138968330294) (lf 2039993) (lf 2039993)) (node (lf 6241869909) (lf 97865930522636) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 14093713490) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638221) (lf 5637505048) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907840344261) (lf 8855419050058031251528) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 7969939277134040809492) (lf 16040911015) (lf 16040911015)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 89619861864464) (lf 13221798021) (lf 13221798021)) (node (lf 25841543503883) (lf 9150422815860589019164) (lf 25841543503883) (lf 25841543503883)) (node (lf 13557612686) (lf 107764958167108) (lf 13557612686) (lf 13557612686)) (node (lf 2039929) (lf 6936777505910978658346) (lf 2039929) (lf 2039929))) (node (node (lf 918820095555379332) (lf 102265520816186) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16443220147) (lf 1080976068271767596) (lf 16443220147) (lf 16443220147)) (node (lf 1108004270019068102) (lf 107759119400968) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105591) (lf 8117450201319434911804) (lf 2105591) (lf 2105591))) (node (node (lf 31338296188949) (lf 1134986279256424464) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224227824150620029098) (lf 1080966172667019322) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 105181121517887267174711324) (lf 107761535320076) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3490079)) (node (node (lf 221199) (lf 100061195714584) (lf 221199) (lf 221199)) (node (lf 127008023060679) (lf 1080983764853276756) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 6936741473815424745508) (lf 16040943787) (lf 16040943787)) (lf 3342675))) (node (node (node (lf 40133852209159) (lf 109962102112280) (lf 40133852209159) (lf 40133852209159)) (node (lf 33538124898317) (lf 7896125283639350624284) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020456222141603906) (lf 747674506507681800) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303956054201) (lf 115460130095146) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1140957193) (lf 109962102210632) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476094877844) (lf 819750795330633774) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 66526426865737) (lf 14496235528) (lf 66526426865737) (lf 66526426865737)) (node (lf 1056889) (lf 891820485338775620) (lf 1056889) (lf 1056889))) (node (node (lf 14698127515) (lf 7527172381168909221904) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 109956800512064) (lf 12685107357) (lf 12685107357)) (node (lf 942183) (lf 7748371182666264117268) (lf 942183) (lf 942183)) (lf 3359023)) (node (node (lf 4362346525) (lf 136347495432216) (lf 4362346525) (lf 4362346525)) (node (lf 4899512329) (lf 120959097602056) (lf 4899512329) (lf 4899512329)) (node (lf 1974385) (lf 103365099356196) (lf 1974385) (lf 1974385)) (lf 3539297)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357404677) (lf 1080981565829988376) (lf 55528357404677) (lf 55528357404677)) (node (lf 14698520779) (lf 990896931314827284) (lf 14698520779) (lf 14698520779)) (node (lf 68727597867093) (lf 6936741474914936373286) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476885643) (lf 100066497314860) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 963870381587218476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 846767993437601800) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250171) (lf 7748479288848530505784) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 1135043456478969976) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 9150422830154240180278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 8117306059743079727116) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211529) (lf 120959567364166) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 85766202163224) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 7896125307828606435400) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 9002839851673342902292) (lf 7852564517) (lf 7852564517)) (lf 3473723))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 1116978477548273692) (lf 15503581351) (lf 15503581351)) (node (lf 121509793849541) (lf 990896933328093234) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147447) (lf 9002893904764476096550) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321394720907) (lf 95668451049518) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308920467) (lf 131948912050220) (lf 16308920467) (lf 16308920467)) (node (lf 12618104419557713788998) (lf 101162049536008) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1153060609606975708) (lf 7969939296925250109496) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237015) (lf 7526974222785304559632) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 9298077847537477845046) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294557) (lf 7969822179145682452492) (lf 51133398294557) (lf 51133398294557)) (node (lf 3375385) (lf 120960775323736) (lf 3375385) (lf 3375385))) (node (node (lf 121506572181645) (lf 136347495268376) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026932878649893058) (lf 9298239987019668127816) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1108016365720617126) (lf 9002956945263654748180) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162439))) (node (node (node (lf 1543577607) (lf 963859940119330832) (lf 1543577607) (lf 1543577607)) (node (lf 90068884532266470469812234) (lf 85767544635420) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 630857) (lf 13557555274) (lf 630857) (lf 630857)) (node (lf 66528306077785) (lf 7969822195638356869162) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154239495) (lf 1116994973108994106) (lf 3154239495) (lf 3154239495)) (node (lf 12685090965) (lf 131948912214060) (lf 12685090965) (lf 12685090965)) (node (lf 1108003719927611542) (lf 972886377069330440) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056431) (lf 111063291478076) (lf 2056431) (lf 2056431))) (node (node (lf 48932092846089) (lf 819734302656217104) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548349) (lf 8043681238323460374586) (lf 1548349) (lf 1548349)) (node (lf 139103053652125) (lf 115458116829196) (lf 139103053652125) (lf 139103053652125)) (lf 3260709)) (node (node (lf 1319063) (lf 102258876825624) (lf 1319063) (lf 1319063)) (node (lf 15503777927) (lf 9150666042126304673878) (lf 15503777927) (lf 15503777927)) (node (lf 1126030764498567338) (lf 6936777502612443775012) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490135))) (node (node (node (lf 9740205138888510980100) (lf 117660831105048) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351112876580225036) (lf 9298077833243826683932) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 133605361377491) (lf 972854491231649800) (lf 133605361377491) (lf 133605361377491)) (node (lf 1121531563521802424) (lf 120957688315946) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9731956877) (lf 1135017068199903304) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796967) (lf 900815587818078254) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973286937) (lf 851976) (lf 5973286937) (lf 5973286937)) (node (lf 1056833) (lf 8117513256112264724548) (lf 1056833) (lf 1056833))) (node (node (lf 14698111115) (lf 9150485859658302554128) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198940) (lf 1117002666804314176) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925349) (lf 7231871355800711905300) (lf 1925349) (lf 1925349)) (lf 3506479)) (node (node (lf 270361) (lf 963880277192015896) (lf 270361) (lf 270361)) (node (lf 7047159881) (lf 860268902083624972) (lf 7047159881) (lf 7047159881)) (node (lf 1990771) (lf 107763145932836) (lf 1990771) (lf 1990771)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 1315106069256880132) (lf 1117024657037197336) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14698504331) (lf 1098983322371915796) (lf 14698504331) (lf 14698504331)) (node (lf 13724918087124272316500) (lf 97867675353126) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1155085) (lf 109964249595948) (lf 1155085) (lf 1155085)) (node (lf 16107552912) (lf 102258876825644) (lf 16107552912) (lf 16107552912)) (node (lf 64327672078421) (lf 846770192460890120) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329235005) (lf 103366441533496) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220629) (lf 79169132363792) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 963870381587300406) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003407855819) (lf 6936723446222775697420) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326217) (lf 120959835799626) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 1080949679992307736) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 9298077857433082495048) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 7748515297854340235284) (lf 15369543845) (lf 15369543845)) (lf 3375425))) (node (node (node (lf 4630618117) (lf 89620667195420) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 7527091322972686172188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120960038027460) (lf 882810542673657912) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712130775) (lf 115459861659686) (lf 16712130775) (lf 16712130775))) (node (node (lf 112709673787525) (lf 837769597188259894) (lf 112709673787525) (lf 112709673787525)) (node (lf 133603213598867) (lf 109956800512044) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748167) (lf 945859281344233480) (lf 119311441748167) (lf 119311441748167)) (node (lf 1139548161054572732) (lf 8117540271112959230008) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5838921751) (lf 9297861653864642740240) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 8855419040162426601526) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820701) (lf 9002839847275296391180) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 134154915053656) (lf 3440925) (lf 3440925))) (node (node (lf 8117288054694580748428) (lf 900815587817930776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026932878448541828) (lf 1080976068271833164) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196222757368004680) (lf 120956211920916) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342663))) (node (node (node (lf 4765048839) (lf 1134996725959720976) (lf 4765048839) (lf 4765048839)) (node (lf 129205167022219) (lf 1134992876326354972) (lf 129205167022219) (lf 129205167022219)) (node (lf 7583932433) (lf 120959097700444) (lf 7583932433) (lf 7583932433)) (node (lf 113643749955258445950812216) (lf 7748479281151949111338) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11745222795) (lf 112163272884288) (lf 11745222795) (lf 11745222795)) (node (lf 16443187349) (lf 1117010363385823276) (lf 16443187349) (lf 16443187349)) (node (lf 48934106603545) (lf 13556596744) (lf 48934106603545) (lf 48934106603545)) (node (lf 1958079) (lf 118759872987196) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 7379535378184181071888) (lf 1269787) (lf 1269787)) (node (lf 33539064438813) (lf 918836584202731578) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616763637916) (lf 118756651761676) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3211559)) (node (node (lf 1269903) (lf 1116994970222805016) (lf 1269903) (lf 1269903)) (node (lf 48933166964805) (lf 105012755791880) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194343) (lf 7305739405685070168100) (lf 16175194343) (lf 16175194343)) (lf 3244381))) (node (node (node (lf 1138699) (lf 783715955829489692) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 1134992876326518812) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970954113218) (lf 765693303332175880) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615707) (lf 101167015591986) (lf 8389615707) (lf 8389615707))) (node (node (lf 1543675923) (lf 1080976071694614604) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258023) (lf 9150485876150976970798) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564376776) (lf 6789068428839538032652) (lf 14564376776) (lf 14564376776)) (node (lf 141304157634800) (lf 8117540277710028996676) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 15944730714125) (lf 8855355968876922372112) (lf 15944730714125) (lf 15944730714125)) (node (lf 516151) (lf 1080976068271767616) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 6789167512429386874900) (lf 1990887) (lf 1990887)) (lf 3309875)) (node (node (lf 10805813393) (lf 1135017065582231576) (lf 10805813393) (lf 10805813393)) (node (lf 119310502125765) (lf 945860934504169484) (lf 119310502125765) (lf 119310502125765)) (node (lf 7718199347) (lf 8117513238520078680100) (lf 7718199347) (lf 7718199347)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 15369281669) (lf 837755296490553372) (lf 15369281669) (lf 15369281669)) (node (lf 5167996997) (lf 12819136548) (lf 5167996997) (lf 5167996997)) (node (lf 16980549875) (lf 7231970444888118886438) (lf 16980549875) (lf 16980549875))) (node (node (lf 42333143965709) (lf 119857706909740) (lf 42333143965709) (lf 42333143965709)) (node (lf 11289668611578869858322) (lf 1080966172666970156) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327403610133) (lf 11408850952) (lf 64327403610133) (lf 64327403610133)) (node (lf 14020102025498824769596) (lf 8117450199120411656248) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 83418980732527781374738436) (lf 963849490866044944) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1405189058262908952) (lf 7527172402059630149686) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1126020867820241050) (lf 7969759128750899150860) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3293453) (lf 118761349382226) (lf 3293453) (lf 3293453))) (node (node (lf 121508719730843) (lf 102258474057752) (lf 121508719730843) (lf 121508719730843)) (node (lf 97926090784102505085681668) (lf 1117002666804412488) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 107762072190996) (lf 7047274567) (lf 7047274567)) (lf 3506497))) (node (node (node (lf 10000375941) (lf 734172510832263184) (lf 10000375941) (lf 10000375941)) (node (lf 1515685) (lf 837755296893321244) (lf 1515685) (lf 1515685)) (node (lf 120960037978252) (lf 12819300408) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577781975) (lf 11140923430) (lf 16577781975) (lf 16577781975))) (node (node (lf 7526974222789667537028) (lf 102265520652346) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416606357) (lf 1117002666804314156) (lf 12416606357) (lf 12416606357)) (node (lf 119311441649815) (lf 1098981670956531720) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007735) (lf 9003002001051137835064) (lf 1007735) (lf 1007735))) (node (node (lf 14429642887) (lf 918813493921415184) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 900822184887844922) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556749) (lf 103363488743436) (lf 68725718556749) (lf 68725718556749)) (lf 3359007)) (node (node (lf 8117414157133615890572) (lf 837769590141796376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821732469624815622) (lf 9298140910026889052236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960523) (lf 134150351650836) (lf 7449960523) (lf 7449960523)) (lf 3162451))) (node (node (node (lf 13355901063) (lf 95668450738200) (lf 13355901063) (lf 13355901063)) (node (lf 1053944578863022218) (lf 8855337961075482624028) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 925713) (lf 134153237332072) (lf 925713) (lf 925713)) (node (lf 136905775325369) (lf 103365502009386) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433743) (lf 131952334995520) (lf 1433743) (lf 1433743)) (node (lf 16443023509) (lf 1135039055815114796) (lf 16443023509) (lf 16443023509)) (node (lf 66526426882073) (lf 14093533192) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658067569) (lf 9003002003250161090620) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107389979) (lf 79170474868752) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311917) (lf 1116994970223018042) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585337443753328672) (lf 1098955282677825548) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3375405)) (node (node (lf 1564815) (lf 5637668888) (lf 1564815) (lf 1564815)) (node (lf 48933166964745) (lf 105015708942344) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943791) (lf 101166076067876) (lf 16040943791) (lf 16040943791)) (lf 3440993))) (node (node (node (lf 2885902347) (lf 918823944650850332) (lf 2885902347) (lf 2885902347)) (node (lf 11142328850567594819598) (lf 9150666010240467468316) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 972858889278226440) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 107764085456946) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422773267) (lf 131952334995540) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 981880382318870574) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16644776136) (lf 81373255860236) (lf 16644776136) (lf 16644776136)) (node (lf 3219847) (lf 120959433146436) (lf 3219847) (lf 3219847))) (node (node (lf 33537319477269) (lf 1080943082922999824) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564847) (lf 131948912214080) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 7969795161945964691476) (lf 1990851) (lf 1990851)) (lf 3522871)) (node (node (lf 319523) (lf 1080976068271767576) (lf 319523) (lf 319523)) (node (lf 118760746303684) (lf 1098983321835044876) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443662515) (lf 118758262374436) (lf 16443662515) (lf 16443662515)) (lf 3457393))))) (node (node (node (node (node (lf 90119) (lf 3309941) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 131948912214040) (lf 1400995) (lf 1400995)) (node (lf 12175256454401242972170) (lf 882810540257738772) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 16309182643) (lf 134151425392676) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476770955) (lf 1116982328255512604) (lf 11476770955) (lf 11476770955)) (node (lf 16040452263) (lf 900819985864507436) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 882795691481792520) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 134152364916786) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161191059) (lf 1135026963804553306) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 837769590544482358) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696388745191374874) (lf 6936714439023520940044) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3326211) (lf 945864780378947654) (lf 3326211) (lf 3326211))) (node (node (lf 85835946946058649289785356) (lf 85764859985944) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705568800) (lf 1135039055815114816) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258181) (lf 7969822183543728963604) (lf 7047258181) (lf 7047258181)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 963856087935975452) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167947789) (lf 105014769811498) (lf 5167947789) (lf 5167947789)) (node (lf 1135043461982863588) (lf 7969876236634862157862) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 81000833945388945089052676) (lf 837765199141748782) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16308953267) (lf 5637668908) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 846777889042399240) (lf 1761367) (lf 1761367)) (node (lf 141304224719037) (lf 108863999754296) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537312403) (lf 702640709660016656) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 918834385179476022) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 6936804511016068513804) (lf 6241869901) (lf 6241869901)) (node (lf 3277077) (lf 1098993765584797778) (lf 3277077) (lf 3277077))) (node (node (lf 121506840682637) (lf 117653515894808) (lf 121506840682637) (lf 121506840682637)) (node (lf 112713432342661) (lf 9150566955237920948296) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 8117513229723985657876) (lf 16577781959) (lf 16577781959)) (lf 3260741))) (node (node (node (lf 882795696851353733) (lf 900827137522073616) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 32438747488267) (lf 9297996768450533867548) (lf 32438747488267) (lf 32438747488267)) (node (lf 15973564558) (lf 13153894463) (lf 15973564558) (lf 15973564558)) (node (lf 66528440393833) (lf 7969795174040592597034) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1171471) (lf 963872585778118714) (lf 1171471) (lf 1171471)) (node (lf 12013838485) (lf 1117004865827602476) (lf 12013838485) (lf 12013838485)) (node (lf 972895731106496662) (lf 13153894408) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105583) (lf 882808888037507132) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 783705505637187600) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 1116994970222854202) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766861) (lf 9002893890470824935436) (lf 139103053766861) (lf 139103053766861)) (lf 3178789)) (node (node (lf 516111) (lf 981884780365135896) (lf 516111) (lf 516111)) (node (lf 118210990497927) (lf 1135026961187029076) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250187) (lf 7969759141945038684196) (lf 16846250187) (lf 16846250187)) (lf 3359063))) (node (node (node (lf 13745036271621) (lf 112161125400600) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538124849165) (lf 8043699236229295472668) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438002440724053245970) (lf 828739301008310280) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153058410315284696) (lf 972870984980430890) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 2214731789) (lf 981894680869027912) (lf 2214731789) (lf 2214731789)) (node (lf 1098981675118133396) (lf 9150404811357684154414) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 48933972287513) (lf 1098997064119549960) (lf 48933972287513) (lf 48933972287513)) (node (lf 8658034753) (lf 108864805060676) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627475) (lf 900799095949033488) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 963880277192015936) (lf 16980091067) (lf 16980091067)) (node (lf 942187) (lf 7969732111551181389844) (lf 942187) (lf 942187)) (lf 3408175)) (node (node (lf 270365) (lf 138546787123224) (lf 270365) (lf 270365)) (node (lf 57730333745221) (lf 12818645000) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584211049) (lf 7748515306650433257508) (lf 7584211049) (lf 7584211049)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 1315075282931302404) (lf 1117010363385823256) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 15772262603) (lf 105013293416468) (lf 15772262603) (lf 15772262603)) (node (lf 68727329300565) (lf 7969759143044550311974) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13624369291) (lf 102265520603180) (lf 13624369291) (lf 13624369291)) (node (lf 1433745) (lf 1080963973643681836) (lf 1433745) (lf 1433745)) (node (lf 46734814781461) (lf 972868784883023880) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 7969840217733447778360) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161240211) (lf 702640708586242064) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 900819985864589366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 738667311682322444) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227913) (lf 13288407110) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663780156267462668) (lf 900805692213133336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 8043699260418551283784) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 7231970434992514236436) (lf 6778560549) (lf 6778560549)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 12282290311) (lf 1134992876326191132) (lf 12282290311) (lf 12282290311)) (node (lf 112713566560397) (lf 105015306682418) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 108862791794726) (lf 7986667575) (lf 7986667575))) (node (node (lf 112709673787531) (lf 981880387217866798) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816619585683) (lf 136347495432236) (lf 102816619585683) (lf 102816619585683)) (node (lf 12617969311018801217558) (lf 12348489736) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1153060609606975676) (lf 8117513249515194957880) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3691192343) (lf 702640712344371216) (lf 3691192343) (lf 3691192343)) (node (lf 94902964506261946789871642) (lf 1080963973643927606) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605853) (lf 8117396131735627300876) (lf 68725718605853) (lf 68725718605853)) (node (lf 3424537) (lf 9003002018643323879512) (lf 3424537) (lf 3424537))) (node (node (lf 121508719730837) (lf 138546786959384) (lf 121508719730837) (lf 121508719730837)) (node (lf 918844288368394372) (lf 9298276015816687157320) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642313) (lf 8117540251321749930004) (lf 66528037642313) (lf 66528037642313)) (lf 3211591))) (node (node (node (lf 2617319431) (lf 981874338628845584) (lf 2617319431) (lf 2617319431)) (node (lf 102816082649227) (lf 981870486714056732) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583932489) (lf 14094426194) (lf 7583932489) (lf 7583932489)) (node (lf 66528306077753) (lf 101166478721066) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956875) (lf 1135009371618508858) (lf 9731956875) (lf 9731956875)) (node (lf 16443220153) (lf 136347495596076) (lf 16443220153) (lf 16443220153)) (node (lf 1777753) (lf 990900775847247880) (lf 1777753) (lf 1777753)) (node (lf 2056383) (lf 115461338054716) (lf 2056383) (lf 2056383))) (node (node (lf 84626873552489231146975240) (lf 8855256889685120040976) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738222026797) (lf 8855337977568157040698) (lf 35738222026797) (lf 35738222026797)) (node (lf 138553297944780) (lf 9002956940865608237068) (lf 138553297944780) (lf 138553297944780)) (lf 3309861)) (node (node (lf 1319055) (lf 900822184887795736) (lf 1319055) (lf 1319055)) (node (lf 8486466154191170060422) (lf 9150666044325327929434) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 97867541135396) (lf 1957999) (lf 1957999)) (lf 3359067))) (node (node (node (lf 9740205143286557491204) (lf 136350381572120) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351112876580175884) (lf 981870486714220572) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 120410953375891) (lf 76972793364488) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410315055288) (lf 11409358890) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10805715085) (lf 112155823800355) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796951) (lf 95663149285422) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901657) (lf 134148204068872) (lf 8120901657) (lf 8120901657)) (node (lf 17249050873) (lf 945863680867319876) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698373275) (lf 9298059812248247402512) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 1135017065582231616) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 7748380189865518874644) (lf 1990885) (lf 1990885)) (lf 3162419)) (node (node (lf 4362346513) (lf 981894675969933336) (lf 4362346513) (lf 4362346513)) (node (lf 5973286921) (lf 860285394758287372) (lf 5973286921) (lf 5973286921)) (node (lf 7852679251) (lf 9002893903664964468772) (lf 7852679251) (lf 7852679251)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 1135039055815114776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772246155) (lf 882810541331480612) (lf 15772246155) (lf 15772246155)) (node (lf 13724936101522781798484) (lf 6936804525309719674918) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 42332338626571) (lf 112161125400620) (lf 42332338626571) (lf 42332338626571)) (node (lf 1466419) (lf 900822184887795756) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 882798990016725000) (lf 51133264076821) (lf 51133264076821)) (node (lf 14020102025499227619388) (lf 9002857885863061717048) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 15944596496403) (lf 900799095143333904) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023607) (lf 981884780365217846) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855771) (lf 7969741114352389636108) (lf 138003407855771) (lf 138003407855771)) (node (lf 3457291) (lf 13556842570) (lf 3457291) (lf 3457291))) (node (node (lf 121506572230805) (lf 1116978477548142616) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 963880277192114248) (lf 1728707) (lf 1728707)) (node (lf 134155788124324) (lf 7969876226739257507860) (lf 134155788124324) (lf 134155788124324)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 10939293740) (lf 2483200005) (lf 2483200005)) (node (lf 1368229) (lf 8855256896282189807644) (lf 1368229) (lf 1368229)) (node (lf 990904631520952460) (lf 945860937456959544) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130743) (lf 9002956955159259398182) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479126669) (lf 100066497396790) (lf 112710479126669) (lf 112710479126669)) (node (lf 8929061901273685835922) (lf 963880277192015916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415315) (lf 972880879511109640) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609204125884) (lf 118759604551736) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12282159251) (lf 819734300642869264) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 9298140897932261146678) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369933) (lf 7969840193544191967244) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 14764802140) (lf 3473693) (lf 3473693))) (node (node (lf 8117414157133615939732) (lf 918829986595848216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 1117004865827668044) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044872) (lf 9003001981259928535060) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3162443))) (node (node (node (lf 11208351879) (lf 89620666875928) (lf 11208351879) (lf 11208351879)) (node (lf 837765199679471754) (lf 7527172387765978988572) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 925769) (lf 14765514844) (lf 925769) (lf 925769)) (node (lf 113643749955258445145505848) (lf 7969840210036866383914) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1171595) (lf 10939433024) (lf 1171595) (lf 1171595)) (node (lf 12684927125) (lf 1080983764853276716) (lf 12684927125) (lf 12684927125)) (node (lf 5973401673) (lf 972892974139195400) (lf 5973401673) (lf 5973401673)) (node (lf 1153058960071049406) (lf 9002983988851651575868) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1946378251) (lf 9150422809263519252496) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860077) (lf 9150503897146556252218) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135028616763637916) (lf 9002983962463372509196) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3309863)) (node (node (lf 1564827) (lf 1135009369000722456) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 105013292728328) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974511) (lf 7969822192339821985828) (lf 1974511) (lf 1974511)) (lf 3318163))) (node (node (node (lf 2885787659) (lf 837759151358033948) (lf 2885787659) (lf 2885787659)) (node (lf 11142112669538808283150) (lf 8855419025868775440412) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 981902380672499858) (lf 846758097832804360) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615675) (lf 8117414167024857743410) (lf 8389615675) (lf 8389615675))) (node (node (lf 1812111379) (lf 1117004868713644108) (lf 1812111379) (lf 1812111379)) (node (lf 93694038668630720082395158) (lf 918829987132964910) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16644776150) (lf 7231790286609372577804) (lf 16644776150) (lf 16644776150)) (node (lf 3162371) (lf 972885278631592004) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025429) (lf 9150503874056812068880) (lf 33537051025429) (lf 33537051025429)) (node (lf 516143) (lf 1117004865827602496) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 6936741465019331723284) (lf 1892515) (lf 1892515)) (lf 3359031)) (node (node (lf 10805805200) (lf 112155823800344) (lf 10805805200) (lf 10805805200)) (node (lf 118760746303684) (lf 105012756545548) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577896691) (lf 115459727441956) (lf 16577896691) (lf 16577896691)) (lf 3342697)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 85766202294300) (lf 1368103) (lf 1368103)) (node (lf 5167996941) (lf 1098983323445657636) (lf 5167996941) (lf 5167996941)) (node (lf 139104933028069) (lf 7969840207837843128358) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 42334217707533) (lf 131952334995500) (lf 42334217707533) (lf 42334217707533)) (node (lf 11289920813158002606098) (lf 1116994970222805036) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672045637) (lf 846774590507466760) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067245789) (lf 882806689014251576) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10182981046451145187346) (lf 981863889643962384) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1515703) (lf 8043681236124437119030) (lf 1515703) (lf 1515703)) (node (lf 1126020867820175514) (lf 8117333081340843999244) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3326221) (lf 9002984000946279481426) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 4295327768) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 1135017065582329928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 9002893894868871446548) (lf 7047274535) (lf 7047274535)) (lf 3522881))) (node (node (node (lf 11074117765) (lf 89619861700624) (lf 11074117765) (lf 11074117765)) (node (lf 12349391012) (lf 7379535384781250838556) (lf 12349391012) (lf 12349391012)) (node (lf 16040681671) (lf 1098983324787834936) (lf 16040681671) (lf 16040681671)) (node (lf 16577781943) (lf 1098969576328986662) (lf 16577781943) (lf 16577781943))) (node (node (lf 918813498284261508) (lf 900822190994817082) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443187379) (lf 1135017065582231596) (lf 16443187379) (lf 16443187379)) (node (lf 135804116164807) (lf 891820483057057800) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 12348883000) (lf 1007727) (lf 1007727))) (node (node (lf 14429905047) (lf 79170474704912) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 918836583665762362) (lf 138001394393259) (lf 138001394393259)) (node (lf 51132995575837) (lf 7748515293456293724172) (lf 51132995575837) (lf 51132995575837)) (lf 3408159)) (node (node (lf 270363) (lf 100059853537304) (lf 270363) (lf 270363)) (node (lf 14430052551) (lf 9150666036628746534988) (lf 14430052551) (lf 14430052551)) (node (lf 8255266891) (lf 6936723459416915230756) (lf 8255266891) (lf 8255266891)) (lf 3227987))) (node (node (node (lf 13356032135) (lf 100066497314840) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 9150485866255372320796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271052548505616) (lf 16376127604) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 141303956283609) (lf 882798992432857130) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1187857) (lf 136350381572160) (lf 1187857) (lf 1187857)) (node (lf 846777896962130068) (lf 1135043453861691436) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 5973385289) (lf 1098993765584617480) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 12617318460) (lf 1056893) (lf 1056893))) (node (node (lf 10537361555) (lf 1080943082922835984) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 9150666026733141884986) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 134149814779916) (lf 843877) (lf 843877)) (lf 3391789)) (node (node (lf 855771900466610318) (lf 117653516058648) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 57729259986953) (lf 105015977410568) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958119) (lf 7305757420083579682852) (lf 1958119) (lf 1958119)) (lf 3473761))) (node (node (node (lf 5033517067) (lf 89620667334684) (lf 5033517067) (lf 5033517067)) (node (lf 11745452199) (lf 9298239962830412316700) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076883) (lf 9932275720) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980599027) (lf 108863597101106) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570453523) (lf 136350381572180) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 1080959575597416494) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 9002677717688710758412) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 9003002007648207601732) (lf 3260675) (lf 3260675))) (node (node (lf 33537050976269) (lf 1116971880478834704) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 136347495596096) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990819) (lf 97866467393556) (lf 1990819) (lf 1990819)) (lf 3178809)) (node (node (lf 352291) (lf 1117004865827602456) (lf 352291) (lf 352291)) (node (lf 14497161414) (lf 860277698713649172) (lf 14497161414) (lf 14497161414)) (node (lf 16577880275) (lf 120957285662756) (lf 16577880275) (lf 16577880275)) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3342709) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 136347495596056) (lf 1466531) (lf 1466531)) (node (lf 12175328511995280900106) (lf 909832138022010900) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9224480056519836713138) (lf 6567806593440074252326) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624254603) (lf 1134996726765027356) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 918834384642424876) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 972867685371379720) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315707) (lf 7231970454783723536440) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 1117024659922944112) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 7379535399074901999670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388745191309338) (lf 7231862344203410636812) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3350935) (lf 972886378143219782) (lf 3350935) (lf 3350935))) (node (node (lf 85837127537679366701088780) (lf 819740897712504856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 1135043453861691456) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 8117396136133673811988) (lf 7047258149) (lf 7047258149)) (lf 3391803))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 981870486713892892) (lf 12282355879) (lf 12282355879)) (node (lf 6241755149) (lf 12819185706) (lf 6241755149) (lf 6241755149)) (node (lf 2023543) (lf 882796793409601574) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 95668450885678) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 117653516058668) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587207) (lf 882806686598234120) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224522429) (lf 909828286778523704) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537312389) (lf 702640711002193936) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487979) (lf 8855355989767643299894) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369947) (lf 7231952416195958210572) (lf 8389369947) (lf 8389369947)) (node (lf 3293461) (lf 134154512400466) (lf 3293461) (lf 3293461))) (node (node (lf 121508719763613) (lf 119852807585816) (lf 121508719763613) (lf 121508719763613)) (node (lf 125907571875973) (lf 9298140907827865796680) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 945837292588253204) (lf 16577781927) (lf 16577781927)) (lf 3293509))) (node (node (node (lf 1105927) (lf 918823943845543952) (lf 1105927) (lf 1105927)) (node (lf 90068884532267570048622626) (lf 900805692213428252) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15973531790) (lf 13154902084) (lf 15973531790) (lf 15973531790)) (node (lf 66528440295481) (lf 97867943788586) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3154255887) (lf 981886984287633466) (lf 3154255887) (lf 3154255887)) (node (lf 16443138213) (lf 1135019264605519916) (lf 16443138213) (lf 16443138213)) (node (lf 1108004270019068054) (lf 1098986069003108360) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105535) (lf 107764756545596) (lf 2105535) (lf 2105535))) (node (node (lf 48929945329673) (lf 9150368766067990708240) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150619963546) (lf 1135009369000771642) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733389981) (lf 108861046964236) (lf 121510733389981) (lf 121510733389981)) (lf 3195173)) (node (node (lf 10551816850932691550222) (lf 1080963973643681816) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15503909063) (lf 1117024657037197396) (lf 15503909063) (lf 15503909063)) (node (lf 16846250155) (lf 8117333094534983532580) (lf 16846250155) (lf 16846250155)) (lf 3408215))) (node (node (node (lf 40133852274697) (lf 10939432984) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068316684945203691532) (lf 8855355975473992138780) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 102158438020455122562727954) (lf 846753699786227720) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153058410315284664) (lf 118758665027626) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214731785) (lf 1080973872671359048) (lf 2214731785) (lf 2214731785)) (node (lf 1098981675520786580) (lf 7379535394676855488558) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 66526426865689) (lf 120953259130888) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056881) (lf 111063828348996) (lf 1056881) (lf 1056881))) (node (node (lf 14698111123) (lf 8043681215233716191248) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021021) (lf 981894675969933376) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 90169885884436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440943)) (node (node (lf 2214797329) (lf 918844280247222296) (lf 2214797329) (lf 2214797329)) (node (lf 48933166948361) (lf 1564680) (lf 48933166948361) (lf 48933166948361)) (node (lf 1657395039200723048) (lf 7969876235535350530084) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 1315106069726666786) (lf 1080983764853276696) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 13758980235) (lf 9932627988) (lf 13758980235) (lf 13758980235)) (node (lf 112434676557187077582389332) (lf 93469628776486) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624500363) (lf 10939269164) (lf 13624500363) (lf 13624500363)) (node (lf 1974447) (lf 1116992771199516716) (lf 1974447) (lf 1974447)) (node (lf 64327135158293) (lf 11140382728) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 8117414170323392626744) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 79167790186512) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 918834384642506806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 90169349013516) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260681) (lf 134153707094086) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736230924) (lf 918820090991050776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 8855355999663247949896) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 7969840197942238478356) (lf 16443547845) (lf 16443547845)) (lf 3277117))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 783712102706954268) (lf 15503646887) (lf 15503646887)) (node (lf 121509793849485) (lf 12819251250) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130803) (lf 7969903258232626429990) (lf 16712130803) (lf 16712130803))) (node (node (lf 112710479093899) (lf 1080959579020197934) (lf 112710479093899) (lf 112710479093899)) (node (lf 133603213631667) (lf 138546787123244) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104419557713788950) (lf 882808885621522440) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9445872513900345000124) (lf 115461069619256) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5838675991) (lf 8043483056850111528976) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665770) (lf 1116992771199762486) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820749) (lf 828739304229896204) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 14496366680) (lf 3490073) (lf 3490073))) (node (node (lf 121508719730829) (lf 819750793317302296) (lf 121508719730829) (lf 121508719730829)) (node (lf 8412634141899923931268) (lf 963882476215369804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196226605860044900) (lf 118757188632596) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260743))) (node (node (node (lf 4764803079) (lf 1116982327450206224) (lf 4764803079) (lf 4764803079)) (node (lf 129205167055019) (lf 1080949679992602652) (lf 129205167055019) (lf 129205167055019)) (node (lf 925773) (lf 1098993770618060882) (lf 925773) (lf 925773)) (node (lf 66528305946681) (lf 7231970447087142141994) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956871) (lf 109962102112320) (lf 9731956871) (lf 9731956871)) (node (lf 12416491669) (lf 138546787287084) (lf 12416491669) (lf 12416491669)) (node (lf 5973401685) (lf 108858631045128) (lf 5973401685) (lf 5973401685)) (node (lf 2023663) (lf 8117540273311982485564) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252200188107210772) (lf 9150404794865009737744) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738222026781) (lf 9150485882748046737466) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510666272924) (lf 8117540246923703418892) (lf 121510666272924) (lf 121510666272924)) (lf 3326245)) (node (node (lf 1564833) (lf 918836583665713176) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 9298276025712291807322) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 6936804524210208047140) (lf 7584210991) (lf 7584210991)) (lf 3391835))) (node (node (node (lf 9740205143287027277830) (lf 138549404860440) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1433647) (lf 1080949679992766492) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 9395339272) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153058410180837560) (lf 134151828045866) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 87970662170764) (lf 112161125466188) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772698647) (lf 1116988373153087534) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426767385) (lf 16375513096) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249050865) (lf 115461874925636) (lf 17249050865) (lf 17249050865))) (node (node (lf 8043618171440365453450) (lf 918813494458548240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 112155823800384) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 91269397528596) (lf 1876131) (lf 1876131)) (lf 3195187)) (node (node (lf 270353) (lf 1080973869248479256) (lf 270353) (lf 270353)) (node (lf 7047028745) (lf 860288693293219852) (lf 7047028745) (lf 7047028745)) (node (lf 7852679219) (lf 108862657576996) (lf 7852679219) (lf 7852679219)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 1351813) (lf 1135043453861691416) (lf 1351813) (lf 1351813)) (node (lf 8634058123378647646346) (lf 105014367158308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104933028083) (lf 828753597881057318) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 42333143932939) (lf 10939433004) (lf 42333143932939) (lf 42333143932939)) (node (lf 32439284424723) (lf 918836583665713196) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327403610181) (lf 972870983906312200) (lf 64327403610181) (lf 64327403610181)) (node (lf 114852675792889672658288700) (lf 7748515317645549535288) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46731190542357) (lf 918813493921251344) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 1080963973643763766) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126020867820241098) (lf 91268860657676) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3178765) (lf 134153975529546) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 1134992876326060056) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 981894675970031688) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 8117450179329202356244) (lf 7449944167) (lf 7449944167)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 102265520676922) (lf 4630683653) (lf 4630683653)) (node (lf 12416508069) (lf 9150404801462079504412) (lf 12416508069) (lf 12416508069)) (node (lf 112713499443340) (lf 990896933730746424) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577880279) (lf 118758396592166) (lf 16577880279) (lf 16577880279))) (node (node (lf 112710479093893) (lf 963870386754863158) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685090995) (lf 981894675969933356) (lf 12685090995) (lf 12685090995)) (node (lf 119311441748119) (lf 103361072824328) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056891) (lf 9002983986652628320312) (lf 1056891) (lf 1056891))) (node (node (lf 14429642899) (lf 79169132527632) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 9150666024534118629430) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241755165) (lf 8117414146134136815628) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 16375513192) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939724) (lf 95663149137944) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47833655336967) (lf 1135019264605585484) (lf 47833655336967) (lf 47833655336967)) (node (lf 13282196226605860028488) (lf 9932963860) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3195211))) (node (node (node (lf 13355835527) (lf 10939105304) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422562) (lf 900805693018800156) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 598033) (lf 1098999268176199772) (lf 598033) (lf 598033)) (node (lf 136905775554777) (lf 8117414162626811232298) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11745222791) (lf 117658683621440) (lf 11745222791) (lf 11745222791)) (node (lf 16443220133) (lf 1135026961187029036) (lf 16443220133) (lf 16443220133)) (node (lf 8120901719) (lf 990907372917112840) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 990895279094595644) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 900799095143661584) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 9298077849736501100602) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553297830044) (lf 120955675049996) (lf 138553297830044) (lf 138553297830044)) (lf 3326247)) (node (node (lf 1237135) (lf 109955995140120) (lf 1237135) (lf 1237135)) (node (lf 7047028807) (lf 105014366601224) (lf 7047028807) (lf 7047028807)) (node (lf 16175194287) (lf 8117396144929766834212) (lf 16175194287) (lf 16175194287)) (lf 3375457))) (node (node (node (lf 5033271307) (lf 89620667170844) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852390) (lf 9150566931048665137180) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089988771729391762) (lf 882786895388639240) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332411) (lf 103366038880306) (lf 8255332411) (lf 8255332411))) (node (node (lf 3422724115) (lf 1135019267223158860) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 9150503890549486485550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136354006221000) (lf 7748299120674179547148) (lf 136354006221000) (lf 136354006221000)) (node (lf 3187075) (lf 118760409858116) (lf 3187075) (lf 3187075))) (node (node (lf 51129237069845) (lf 9298077826646756917264) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564859) (lf 1135019264605519936) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 7969759133148945661972) (lf 1990891) (lf 1990891)) (lf 3424567)) (node (node (lf 1335331) (lf 963882476215304216) (lf 1335331) (lf 1335331)) (node (lf 118760746303684) (lf 9395757068) (lf 118760746303684) (lf 118760746303684)) (node (lf 16846332147) (lf 9002956954059747770404) (lf 16846332147) (lf 16846332147)) (lf 3285391)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 30239724199943) (lf 900805692213264412) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458688581) (lf 12819152934) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980582645) (lf 8117414160427787976742) (lf 16980582645) (lf 16980582645))) (node (node (lf 24740957888517) (lf 136350381572140) (lf 24740957888517) (lf 24740957888517)) (node (lf 11289920815357025861650) (lf 1135009369000722476) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51132995510293) (lf 882803388063301640) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067245757) (lf 107764488110136) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10182981044251920580612) (lf 1080943082922508304) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 8855337975369133785142) (lf 16711622839) (lf 16711622839)) (node (lf 1126020317460381850) (lf 93467883945996) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490065) (lf 120960372670546) (lf 3490065) (lf 3490065))) (node (node (lf 103914654638229) (lf 109955994976280) (lf 103914654638229) (lf 103914654638229)) (node (lf 97926681115941660810297348) (lf 9150548940839411433544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 108861583835156) (lf 6912794663) (lf 6912794663)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 819744752043212816) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 7527109337371195686940) (lf 1400875) (lf 1400875)) (node (lf 13624729743) (lf 882810542942093372) (lf 13624729743) (lf 13624729743)) (node (lf 16577650871) (lf 134151559610406) (lf 16577650871) (lf 16577650871))) (node (node (lf 918820095555379338) (lf 900822184887869498) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685041829) (lf 112155823800364) (lf 12685041829) (lf 12685041829)) (node (lf 118211661586583) (lf 945863679390810120) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093889000144529899582) (lf 134152767569976) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 963870385950048390) (lf 1080943082922672144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 102260219052090) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718556701) (lf 7969876222341210996748) (lf 68725718556701) (lf 68725718556701)) (lf 3440927)) (node (node (lf 270351) (lf 900819985864507416) (lf 270351) (lf 270351)) (node (lf 15503794375) (lf 1080981565829988436) (lf 15503794375) (lf 15503794375)) (node (lf 7181262891) (lf 7969741127546529169444) (lf 7181262891) (lf 7181262891)) (lf 3277139))) (node (node (node (lf 891803995751956615) (lf 102265520603160) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 33538124898341) (lf 9298059818845317169180) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 666609712007053320) (lf 1728595) (lf 1728595)) (node (lf 141303956283577) (lf 107763548586026) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1140973581) (lf 138549404860480) (lf 1140973581) (lf 1140973581)) (node (lf 1098981675520901284) (lf 819750793988456494) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 8120901717) (lf 990910671452045320) (lf 8120901717) (lf 8120901717)) (node (lf 8658067521) (lf 134153036005436) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361547) (lf 1116971880478670864) (lf 10537361547) (lf 10537361547)) (node (lf 68723570745373) (lf 9298239979323086733370) (lf 68723570745373) (lf 68723570745373)) (node (lf 942181) (lf 6789140490831622602772) (lf 942181) (lf 942181)) (lf 3457325)) (node (node (lf 2214830105) (lf 119852807749656) (lf 2214830105) (lf 2214830105)) (node (lf 5973286981) (lf 107764957872136) (lf 5973286981) (lf 5973286981)) (node (lf 16040911023) (lf 7969840206738331500580) (lf 16040911023) (lf 16040911023)) (lf 3490145))) (node (node (node (lf 80396297311661228071944203) (lf 963859940924637212) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11745452175) (lf 9298275991627431346204) (lf 11745452175) (lf 11745452175)) (node (lf 48933972369477) (lf 1098959680723648520) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980599019) (lf 115460666966066) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659219) (lf 138549404860500) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 1116988373153251374) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 6125057699778824273932) (lf 51133398278219) (lf 51133398278219)) (node (lf 3285391) (lf 13154189380) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 9150566924451595370512) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 138546787287104) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 6936804515414115024916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277113)) (node (node (lf 417827) (lf 1135019264605519896) (lf 417827) (lf 417827)) (node (lf 14497161412) (lf 860280997248581652) (lf 14497161412) (lf 14497161412)) (node (lf 16577880243) (lf 9003001990056021557284) (lf 16577880243) (lf 16577880243)) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p31261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c623a1c8150e851bd640a86f48f7720543dd46bf905e1afa3f4c82b0d7d1f9e41686be8fcb209c35f45678fce159a3a1c7e50acd1d063f585668e7f1fa42b341c78e86071a39dc741038d1c5639f81c68e0b1cec0e3407f8e2a01fa005c70500151c06380800a8dfb1bf400546f98df2002a37ac6f50015406602087aa865b0dc4196433186e20cc2199c371066510161c5840488130e2c2044467871a119a79dc4991e7540160f890049feb0ddc7fa4f7f871e3dfa7efc38f1fbd3f661028fd899af0ddc66b4fdd872a3f727ccc6eb1f313f0e2df8fc29f5718147d54f9d87263e727c1c3871f0506ee1b881ba9f270e247c94f81807e3e027bac38f1ee93d662a48f5885170dec1454255840a095212cc20504b1095e10282569e730e4c79c43af871e0eba1d5c38f07550c261bc8308861b0de4186430f86f20c3a239c39508e50d261bb834886870ddc1a1434186ee0d02119c2030465096e102825a88f70e5423d4475872a11d21e6c39107990c1e1bc830686170de418542b5840e0ad212ec20504b9105e1c9841688f30e5423c50178baa3d527a5c3931e953f261028fc89f0b0de47c2501580821eda7dbc0f7053a3edc09050138fb61cb6407872c8e7b1cf40e350118a623f8a807c037073d40367df839e8f971f843e54777901e1dda805c613073e1e9c402500981ee3f9a6b8c17d1a2d35b66b68d70a00f1c9c40245a78b4e199a06bc0d701a6008a1cfc387073d4016375855a9fff1bac2708533022e3fbc3988ffe9dd33fcc2f44e239c46120424d84971b25388e711848f09163652711cda309463ba2357c6810a921aba23bc39508ed35b68028d6d0946388a802c48f091635aa801c359200314cc7f14fff83c60d3c0ab81889ffb123c7754ffb8946123c7764ff98dc6137c2998fef03ca1f8c0c487398f3e1ce27f1c1f11fc53fde0ad867b08c214127fac683068535ee26f81171af6363c1938d769fe7174c2e8857e9fe31f6c406c80f10193fbe0f285330ab53fb613e82569fd7367477c84831de13c866da8efd091a3c827f4c6c30d921aaa7f3c387006e047c7df839e88ef181423b4a43953a2944521834d145538d631d83c3099135c66b88e35091a38aa23bc10f08ed3f964f189d3069a26aa7f1c6eb0ab63e6c7a84fd9872617242bf4a9d9fb22ab41a78a9c9fc300ec7b94f7f807e3dfa1a2c37706890ece21583b29fbf010c1d94fdd820a11e27edc5a70b461b5214ec1ff05393f661a9835916893f5e1ca810508ed335e341834499ab335466b848319bd335624a848919a93f561ca84769fa7166c02785b31fa301b47e7c7f30e231f543884fcd818e09ea1a3c377068d3f2e1bb8683068d3f262e4808f04b53f1e2c285b29dc3177c2ed857e87370e1c1cd496392c6295404c8ab09c97392c77a83dd1dc1392e1f483d51e0d33ce725814b028e33ca725cd2b028a33e26b9c3e90b0a0e7a648cc911ae6051c7254fc58d921b043364fc383fa01f412547a78faa1e9a10ac0f9006a123c10a8fc19eee047a393c7d50e4d3efe3d487298f221ca27dec6cb077a11027ddc4df0ab50e0e36e836f03e20d6c1c14fb98dbe0e027dbc76d0e413ed606186ed0da93ece0a581471b013ec60a3849b023d1db640a876c9f5f03440774fad8b163c0a7d5c10f08f50be61b982f89f531c2c3d14fa7899e13644fa4f9986de3e627d2c02d07390ac60118f5b05620c2a7d1cf5d004605740ee476390521d8a7d0c1cf03b603ba398c7d90cff207439840c38cfe19f42bf40bf817e003c0614f9f8d0215243584f6981b63da27cec087082d3e6e3cd87df8fc21f7a7ccc1f107093e5e01d8f6d004506ee33d815b066106e60dc81c903753e5625180f70241084e2c382129f27167c02983ba9f2308447c7c06b102f1d1c385c8170e1519be0fc8745042519ae33786c30cd53e360fc82129f171a043554f898206008a381c7a70e063e1e3a682109f0b18fc09e830a87631d14108401f803e003c1d84f838b1200dc25183a09f0315ec2b68f7f88620eca7bec48f01f2048210ac58b04293dee0f281c70ab61cec41487d69ef304847bbc74b0e4b1fdc3924f75807e0eba408c72f0fc220427b9c08501713dc62168cfa9edf021413e82589edb040407f81dc9ed71db440a88008f7f16cc3a8c7bf0ea13da62f084448d6b178422443ad871e0eb2359c6b30d821ad23abc05b00451c1e38387569ecf1d543d8c7d50f611ed640a87b48f570e3c1d946f78dee1eaa7b1c7ab0f7f20543f647b7871e3d8a3acc8150eb11eb63d687b68f071c1c3c1477d8efa0c6a37fc6ff0f7d1fbe2cd83b88df71bec3f7460f8b66158c30747718dfe1dc23d6c6fb0f593d961c783b08ea7205c3a94f638b1e0eca7b0c8150ea13d7e2ce85b29ebb04dc09d80229eb704e409a80229eb31a047abc1630a353d562058444838b07140e1867506661a647a9c785105220627a8c36f070503a604c80e89e9f138426f84cf14193d360e581d1036d3d2e0af8163082d3d2675484211d3d3d1e0e681d3036d3d1624e84851d6108460fc82109e8719440a589fc9e831b1c360816106893cfe22d896292d311444b44f3d80aa01640ee4f39807e3ce279dc47f09223692678cf3b1e7a009c0158cf09e7b3cec638803118bd3cee014802f006a3182214cd5308523caa79cc42d0765) (ReplayFast.packedGroup 6 0x13a426f89e896bb14d429b852f14e52c0e0b0836303612bde1bb816103b925fe06c85d5210d25f60b0834692ab074c1da843f095a117c28c49098a6213847f149078dce19cc293869890a3241c22d8af7211a25d486a8b55121221444aa905f12fe25f4291895f069a3f8c2708920928f089c145485190a2213c2a5868306ce058466b86b10d6617ec3628447088a0efc20686230afd2426483908d15ee25d482f8b5501aa036406d89470b9e116c0e980c50a96213c428897f121225541b38f8919ad242612082790eca1e1c869895e920f423457b897520be152c5aa8907121226045e681ef16ba074c0e680d501b2036c581901f1e8e06d405b81250045407e1b390dc96bb423457b897520be2f344c0854b16aa43545ae843b0872103c5e390df0a46435c1de83f31796133c84e8cde96bb07bc82f8bcd1212241c05780b721be3da486b842d081a0f04011815d16ba0d9c1538cd696bb435c1de8bcb076a17845ae825b05162e0c113834d07fe2cdc80f84cd026618b48308796a1bf07bc581909120f243765ae90cb17052bde8468af715b203441468b0321362e0c04980ab03e2424483c8b5d04820d3480f90db8f2a1d741354af7a11a0344146909b0156113c848907915ed424612c85d9212143660f88793203d435e2f080db088d2d565aa8ad8a1ab43544c0845512d5435622d8457175140d606a90349f1307347a381b5016e3e22869c34d0482411a868c19f1ed9433e19990c71ea143360f890cb84820d3433d815b203e432619990c78f0e1e525ded0bf1779251e22d894696ab116c4a04af7812602d45de8b5515ee2dd4562875b8b9e0d34120826b0eb61d7c3b1879904f206fc813507986ce41e2862c1f1203d141e33d85068b9b1e4c3b182790b9a17a282fc54520bd430e2a585e90d960da435846b984820d34135875b0ebe1d8c3cc82790d723d4285fc44f08aa2e424bad0bf1302113c4ba50c182c2335a85fc45108b62ef285ec793070942960ab867b0a520ccc852818aa177013411250b98ce61a6285bd0a5031142d609a8306a16314c40f590b0a16704f426450b189c242be2ad8fb90d2d42b617c877b0d7d42ae20586c10d8a42a628e81d30889429e39c818aa14b1cdc3c650a3807602e2850c1d30a391c7638e87a8a13f1bec3d1509d81c6353a84dc1f31f5d42662709004a12f3ee42ad509586b24202849c72d0f2e0e12848c5c90889423e2d283cca06f1a0481b508d8dde35ca845c79102b219cc0e384a90a09422633f818aa10f0f0422343f5877a0fd2842c6b121071b2c2f450819ea2062c39b879a9f4741541cf477181623e8a37ec7710df9057e0ae815f004541fe0968150a0fb058c0db507b8bf23f5a83cc1611f9541de36186c90d6141d631b86d48bff17fc36a50738b6641c637d874687631bd41d8506f82ae0d3c0c5504186ba4102836c1570cea0cca835c58f1ec941a636f90679ea2419634c87f70f29418e1208332a0c31f24258505f8d0241760b19036a0b707cc05a8faea0b300fc1d650579f1a41563a787a8a0a70e047f58150a0a33d6c186504f8d1a147a826c62d026612c2825c40108710ace343816505660d22824c67f0e791ce639c8824a08f056c33d8332a04b1d8c3c2902504f1141e0ad8506a08b0ab41835043825e0542820c6df1ea140fe0b1851ca07b16a41e6503b83a603ba81cc1590a5a19cc28350378816147281ac40f012140ce2058f689fa71fe43b187851fa609e2818c40b205f05b4346851ca05b0ef4221502b877a111c36784c8a053078c813c6e91ea1409635e83328e3f1c7c3cd50239ea24086136875f0f31407e3758f50a03b1cc40c5501b82ae062a805c08701813fb6340851c8d6f1adc7a847ff8f3a1ffa7f5c72f0f353f4e0e183329f9b19cc2824fbb8ab61a647dcc7f70fb13ec605a81b29f4b10ec21b840b0aa13e5604784448fcf071c3f34f918baa111a7b7c589201535ce2ea85e8905f0ef4264482d8dba20ae29c855a84d31d7413448298b1219ba158c3790561183e2c1860e904f0f747e9481d80563e4240dce231fd520560148fb0901f1b8c7dd40e983c203a2404c02d1ae5200e1018fec87670e4c1d947fd86ea3f323f7c36f1f7108560fc82148fc30e1c7d247d587121fba109c1f904251f4601b8f948f3f08147b7429b83fe0a6a106c1f904190e161b7838484f30dd413c424783fa091a125c1fd049509260fe824887770e241dd42fb86e60bea112c1fb0449088e0fd822284f70dd413d427586ea09d2203c38b080d0bde1b982f685eb0dcc17a432f86e20cba13bc37504ed083e0fc820e853f07fc14f438186de0e021bfc36f06fd0df61b7837c873b0e1c1ce4399870e0e621d0c387074111961c6846487730e241dc4463871a118a234c38d08d11e763cf879c8ef71e7c3bd41c78fc2071a39bc7e10e6d1e463f087d08e3f1f8438f472f8fc21cba005c79100151d3e3c8874e8e3b1e4438e47138f221c4a380c7d50e011ee63ea87b88e371f5438d47c18faa1f0203fc7fd00fd1fee3fe87fa8ed31ff43b4475f8ffa1d7a3e4c80f0f911fde40e881a8f9f20743e74787903a1e1a3aec81d0eb91f9641487e48e0b20a438247cd90521f323e2c8290f891e1641487848eeb20a43ba47eb8fee200a3c7c7f70f1d1dfe3fb877e8fa720243e947199012)) (q (ReplayFast.packedGroup 6 0xae403d8c4680ff051c036407b85ba0b94617860900fe304401c858d1f1a1d2c3c787450eda1d6460f80f7091a127c0ba825f064e0a6c7e1829f0aca17ac123824b04e201ec110832302f61892110c56b18aa312c6218c4c82f70c443478361022e05ec6194175a23e309a03fc58d00722a646248f8d01ee0e1c60f81fb06da0de41bd87450e9a1c9c3d38121023e0e7c1d0817b02ea0604584834f16222bb417882990442087c3a186f50806032403f873a9613307c0fd837706da0de41bd8b0915d22cfc178821f0dea03241918b5b09de1b947bd4c4981ee0c442c68039183e0ddc1bc825f064e08445848b3f0e9a0bcc39387a70242047c1cf832302f62d6c2778c3e95330ddc88f8bff04be0c9c54c48138f3a204a621c42f227930fe372865310261e741c24c33983e0ddc1b682f1038e1e6c4e589d3153f1b941c2407986ba2a7a028c1fb00f201440054c15820a04a25f0c56b0aee1892383c7070f512f7e2b1829c85732f8415c8c1a953b1bd439042b9858e0b146248be1225a2a7460a8c13189e316c8c7848d057230f45f483e1028a3f9a54ec2c5189244b41bb86c70da218245ef8c11189a00dc25180f90bda08ec61d82bf1882199c54e8c58980b3d841114a9d8c9a2a74309900702412f7e30483770d8e1b4416282bf0572301461f8c331886199c5ef864d028a3f92624cc490b0616246214c4997c230542c28c5b0b0a0b1c60b4c15982a0b1c6244be1841246045f051b18022006c05e51af802a02f28c7c0f1231d461e008801b018145ee18b831916212fce02683e3231901a6026814500d12f865f08c58935f0c5418c89ae97e301340364be1a25a2fc401c8be1059245ec08185eb0576084c3a6874b0f4e1fac5f9803b07c20e7c09481ab230d2fce5f98bfb17de122c8b3c64d0c252f865f88209225a2f8460491670916304c15e91ad983e087411e516780720e1c5ea916b101130d601c8c2184261d343d38c2097c32fc401c82130e9a1e9c5f084a318412f8601c8c1f042644b48b38c4f057a30d45f0804d07d243ea8b3c74d0f4e1234610c3e1073d2fc65f891670426083c01a8c05223e0b04610516797be1d1c37d874d0e22307c2ce837b009a00ac1f79166a357469c3a2519d87de46728d4c06b1f9e16c28d3c59b07ba013c37b83b8a34b19442d951a387fa3d928d0c149023d443e36986c7221d467e2cd85b08f5b1eb4203519d809e1f528cdc5f91fa946661898934a32f3e3482ad055073946560d480c0a3272c3418b8b6aa32315dc12e518f81f20ddc1bc912d056a17ec627518d805a0e7c7d4806aa31700b43d487a30e261bec03683171f8d462618b83191505461e62e849d18a946161bb837906f6452e12b914b04a9460e3889172a30346042c3858518294606621858d182d45fe1f48fc69843308412f8c3ea2fb03f437a517b86ee0de48bcc10305692046408814ea2ef1fac30951758a1211ca804c4a3201145ce027806ca1f700d40a290faa2e33e8c7c6516f809e0514036516d80ea029a8b5c7a922d31d3c109516780d616c406e85e3052545961bb837b22c71724047825ca2c300ac1095071a0e216c28afc5bf080d45764fe914fa29e2ca285ec7752179453e189831716e9307e8a78c1ea2af03dc3d7900710291ebe2c191568dff1bfc3d7515b8b0e41cc1095159902e0842488c911062a244a8abc5ef226d45560a389f0a2a7162c62d40978e8a1d3437a8727012e04828a7d14f0da6076c22351518e021d328a7c37906f645362d4805d0465445601a81452229452e2b880150465452601c858d20ae0e828a3c74f1f1945163a7820ea287190c27d5141829601b289fc07701531d3438d80a8a27b14247ce513b835e0ddc89cc6a906d544de325849b0c2544a60b89128a26b0af411e51338b1e3dfa898c35715252b7e3a587eb0c2126c656f8317136144be2fc8624a25b0ddc1bc912b821e181415a51298d1e0daa893c03f0f55449618b89e4a2470834890c749014d2c5e5c18317162d447e1bb837b223144765568313151d446e08f90070c251d2638c8748a233021412a511782fe048288ac11f1eee084a1ddc3dd0b36013c1dd5113806a047c888cf771f19443e2f4910d86f60a4a885c4b31fad442636386d10ccd441e2f78612a1e7136c879510586e219d43f251038eea1e4a301c46f099517fe30185fea20319d434c50ff806a083287ec0b503e606da87dc06d102e3e323abc1dd02121d5a87cc3b507f143de0b6868d0a3542be36e90ae8e3f0334067802281d303a438f83848663055c33a8330a0db0d7c120906ca1eb14e40c550f3825e18a425750f1852a43be30482e4a1db16341cf50eb8ef61f8a874cf5b00460a8c1854f97810a08147cb50e7828e362280ec1e502b214a480e855aa14b079485250e5862e04b431582faa1c7438c75e864f1e6d438e32586511d7d2f365e68a0709ba27c25cfca0d173d438627584e9132933e60c0818319f12b5e8708ad70a5228b2870c5270a72289a506c4eb1419437e09e84caa1bb149c4cb50d583d605425cfd0d5173e13b44f550d589ae13644f84a0d89d21354506509d8c52194a545c12d025e2a2a084c10d02120772843cf111aa6108477b50618a6a14dc2928a78a03f407c29a8539131d407e4ff8537132d10a62148ef29f1313ac2708b9a979b) (ReplayFast.packedGroup 6 0x1ea2600c6a90aa12ffe00a80b882f700e40bd4bfb823e2fbe803861497db1ac416686aa97d70c2c18682a5045e15fa3bdc77b0a5214e45084b118e321c3254cd15900e126461ca8faa8d371b7434d482394e6149c536481f8d1a05b41a348018dbe19cc83347c380ba40f23e0c5310c16203c7f886528f770d9466b477ba1ba264235fc6f10cd919261cc85eba13e16c22ddc1c9207515562c19136894f014c111446984c2326a17bc26505ed119e38d8f8688cb0cd47e444638d9e17a21dbc6810a2d0bf62c3821085ef05f47bc821082f313b44fa40518b92105a005c03f008601040128011001e00342c783a9074e002c028848f19de00340078011004a014424781791ab9071619184fa82f300340078011004a01442478e05001a003c008802500a2123c79b856b0b020714108874d0e221c6c1f780e300e201ac0028178838b03e4012800f04ca098476f8e6f04b60c9419a8e850be617ac14f4179822e0184051405180a236da04bc4fb02621bc436a405198fa15b42b585810ad233ec028809682e715340b18556828315342ab81630a3d04c627d863309e5025e6dd8d671b4217b48b084170e8a1d3427e86f70f761c448ce8d9f079a129423483ef01c6001c0354051871a01dc6dd8d670bda07e48b087450eda01442b085bb0b7a16fc6bc80971afa03f414f86f5064a013412e827d1add025e6dd8d6722c21d1c37d874b0fd61d147b084811b5e07e42f68c0f071a0a5404b804d17a61bd41748131056a0cd4173831102e6192432290ac812f36ec04b814102e70fbc2d941419ade0a54607864d0c9219143058d890d7e0bf43bd82f7056e36441328a90812f36ec34791430c2101468b087450f6a01dc20e840680170094007800d1532002c63e805119f5018e2ce804d044501462b585810ad236ec6b380511b3e0f740278b89234e1c243a2806b013a0842028c5ed079a129410980630e8a36843dd8051082d018e20e809680a313f4231400b8ad616042b48025001e00345888051191231bc00591690f85002e2f680f908ca119c25284fd079a105c6688cd3094e01dc671800b076e10745c440518bda03e42c08beb00c601447c687450e9a1d2c3dd87270fd6119423388151efa185430984a509fa05c40bf868f0c8613dc2aa8f2a80a316042b485ed01f20e3460c8dcd10020a7414f87c1100a185489b86130db219d4321864517da1f0c3948f7d023e05f40bc817302fe050434c881f10461ddc0e381c500a2193417d47c18bda03e43d887c108ca12941e6919d1bdd20062f680f90ee61db439387c110022054309864317d91bfe23386ff0fa9018e2b4858100c617b407c8bfb100220143dd872708ca3df408f84a502fa2fbc0a283cd07ba374c15b8ddc97f715a42c080630bda44dc309864317da1f0c3948f7d07de2fbe5c480a115652fb62f680f908ca129427b8dfa80c717b407c838d03f23e343a2874d0e96018c3dd87270fd6119440a8f7d0c2612940508643079a2e2427b83dd1e112fae2f680f91a1e3e343a2874d0e961eec39387eb08ca119c40a8f7d0c2a184c25284fd02e21a3c29686430aaa13dc6a74bd38b3a42ea588cb111ab92cfe2cd83dd0b652c4607c85810ad200941c68e0519de445475f8b111d0a38140fc8cef1f1a018c15b82651dbd2c4607c8025001a17cc7c687450dee1eec23284a5079a4674787409787de2e22031c74d0e4e047c04b80631565025e04b8abe953315a4012800d1b6e2a6479b8f2f0ad616042b480251c0233ac6ac8b110bda03e4012800f001a119423384a509fa0f3420b8f0d1e2a013c03b800a9623451c3e1400b83f217b407c838d0dea002c40087c308ca184c252864309ed2a6654c83cd094a33ac79b814701f217b423287c316131ca408f4a999e1a2a641ed8cea953327a40a38cea8f1f1b2436187438c461ab2046c08d011e0d1a399c63f21bd1c0e018802b18d10ca607e829f065208422f5c3291f19100e3a9874686db17e42848fdc86c3163401c8f8c80f701ec62343298eda1d1203dc07b18360ae460f80390b1a0ca45f68beb01ee0d841b68bee86c30d84251840286c30d84201c2cd17f50d8615c8bed01ee163401c85ef06c23e321b6c2eb1f1a1d147b0876d053a158c112804d17a50ca61bb83290806300424f84a318560db461844038652100c2f58703093e3032381c329080617ac6068c53094644ec62d45eb983e16743998703181606bc2f58c030e860b3460947438b1a00e41c38c1f03f617bc2458f8d18121d143a185b90b7e310c60345eb983e16742c6803905d63e343a28f610eda0894003829d0bde17aa381c49d0e06304a399c49f094617ac0d78c570e070b348d645eb86ee0dac62e86a918a915960f190808807447c1bb8bff093e128c6118c2906db06bc89c43298b1a00e41948c21223e30921b0c3770e9a1d2c39387eb024244a430a432986520db461643298b1a00e4610836108060d2c62d858d0072307c7c685ef01ee1d143a6874b0eda1c9c3d387eb053a0a7c3e8811f073e0e8430a861305d60bcc19481df09de150436c818b0caa20343994403981a0db62c68c3486c33044617858d00723e3407b874d0e4e0b3408f8c3b028a2f9a14dc2eb18750a66888812082eb03f40ba42218b1a00e4108417b8e060e820bac5f308cd01ee6208bf91836))) (q (q (ReplayFast.packedGroup 6 0x45be2ee916ea51f0aa41a2528d94520d7456d4acd8db2182c3294a919b5211fc6cd44ef86262a42272c16d06d5138e2718abb1356139456644e389c613bc2738ab289c7267c27189a2854b0c7411382a4a51700ec09442a5854a0c22944c6c50d9e0c8c30c8666a3132a841898a84872b0e541c884c2a23b462488e528789be48d44d1485990ae21642bf48a1913e22842bf528583320302941c2a506154a0618a91daa4ff3d74264527d8c161a5a93dc52f0a622b1a92ac4c924aa130a93cc08904b1406e3ec80a10cfe406a39cc69703131ce40c45053825e414a93bc7870e7949d633a832ea12f425c88050b183d61f0430586bb216149ce08b818ca3d30c8c8f45271863a49a2937c549207d20464088652a4db0cd412b526b8136287a934c2a11f09499e09e830ea4cb077c36c853909da425c34d44af826612ba931c7310ab549860978bbe94e31384538525f809e0eec92ec7b300d5496e36e85310ab52cde18c8313166d21ae0f9886a896318b425852598a720d747cd5257863a0b9a92ac13708f1494e15087baa4a3028429b901aa49f0744187524d825a0be2925c06b0df31c2c37c501b83ca0d4c80d52498a3a145c0b38fd4a48f18a425852458eee0bea921c59b22b5490626c8bbea47f013c8f2919ea47b3db409f523b9ef239b291cc62b062e195291bcacf0a6a2afa91ac4e109da2b3254cc02b153148ce08581dc9e933d246985231805641741ee804f1f1d48be388806a8807100c7c6522d827a0c32915c3e319d548a6015803118dd302601c8c08894f167c253522789da47ca8b6c7cf0f29429e018846722d90f560ac90a721710f4e1ea8ce319a20f4c66243d587aa3b941ed8ef687ab0f541f38f08a44b3b4c65c81471b21488e19a82e2831b06340de818ea44300d410847438d961b143a1521f8382062290ec77705f1205607b881482f7128c0bd4bcb942613645e5521b93ce2d8418c8b90a4330cd41b5521796d22c7c18989eea42b0d8c06052139c0232241f48deaa4233af465683e91d3d414e0f49052a41f10c41d651f1810647c2906c5450d55482e8ff9209942613845e3520793c613845be520582da0d227d4cfa900e1480e02691d8a403167403187518ea216c28f5c6e503d247aa8ffc4ed09be28128fec62b0f8147ee02d84bb07993e2627584ed17512f367c48bcca3f31c2403551f78cc216525ffc00d17fd47d626b89a4a3e726ac26c8ad2a3e3065c05c504389b6410a8f7c083032e03028f6cabb06322a828f5d0e522060e024ccc315133147a636286cf0c42199a8f3c029190946ee0d780be9f3740147cd91baa3cb3f3c03551e38c9a3cca8f0c01b0171477e113830ca3bb198427d51db8c5619528ecc02d00d6475e7d487e0a3ab05841a251d3864e3a0a8e8c7a71869473e04280bc953b0d445514121953a048278bcf031e2e10846ae51cd868e25f40b480c0a39700b41f491c9809a018c8e3cf8700d547160f981b0a38717bc07b829ea38317ac1ce51bf81ee44b22bdc08b04b10ca62f9832881d307b407442b18af60ac284cc6372131459e2c1916697df12245f74fab8b0a3eaa17bc03105ed1f0636c87c0a1eb079487a50b18dba42c28dac4972369333e1f18cce8fa707943e9417b8b1a05ea89cc52922713e262768f88a37316348dc51a38272468a8dec3592051417601582fc8e0700e438146038c6e180a198c357066141060f19040a06f151481b48098a8e41721c3c387101146ee375837ea37300e41ce4c358b0a30d28dbc03f085a402a8dac58907ce0e7a859c509082d42662be857b1eba008c1e284c89e0b148c84c4e4b881e03542214cd98c7e42ca3e0c4df0f810be631582f8999333641f783d71991336678283d919b10f467258ccb07a233028d9c1d1039606ca8d3c54708f1015e02b81dc92e7115c22a844b12e5468e116830ca34346845ce84e113e5468626e84eb141144de0f980cf03b932f689b8cbd199e0f5c6614cbd997a44de1f19136997b333c65e518f81ee0a6289bc3ef07b23b8a667c3e107a2333a435c0d103b921a60f4814e8fa714a42ad47bd90d221ac2bf454389ae44da0bac4ff02ea150c3e987bc92031364480518b89c214cc6d651718b92023c2a58549082d45be2ec857ea12b07943759094a2d317ec3125147810a096a89ec6ed0cc944ee34182a106ca0d140e88306a27305640f2818aa0df078c83751378dc642727efc5931fbd44b62f7829ca253163c89349798a5225e288ac0f9222544462938800853300d414c50df83523f8286ec02b1f1942b63d8874ca10300a48b750678b26010c6344fdd9eee3f7282ac587222a001c87d503da0e23e3281dc1a92145401e01a8f8c9fe303e424191a09fcf123c3094fe58076163c8d14bef83021a4c5f747238e161c8a7eec035023d3eae01c83e522e13e1e7b087089efb00e48b84223809a16cc3a882229ef3021412c47b38e261eca6eec03f1ec931a61f98f6498bb0a347b94c558036003c0944c4fa13e3f1a626c04d103931261498239051530d61f487e098670b6c16a86ac98630fa48c54c298b3a16c2612c1f10dd6308e1c28f9b20093086166866c96232c440524c138b0e3046018821082eb13fc0ba4c0f864e3f0a588cb1100d5302e26c8bc0981341541084c0780a6167c1dc4bef8bda2fbc7be4b099612) (ReplayFast.packedGroup 6 0x235445d84f5025235ea4cacc2322dd204e96a86e32035063e14682910d961b1435686b10a9e4cf429086cf25ba204c53d8a43268e1e6c91a89950e6e063c05088b7976a13844fe4813a6464a5436586c50d5a1d0c30d885110264c2c45b53459a76396c1308de2a6832984270898e916f1b3c8b7882f1e9e219e276886690bb0d3c1ac8a9690274c8c94a885126161b1436586ad0e864b74372861b0d9e17648b7882f17d621741c28813116d4c8e14682910d961b1435684cd0d62153c99e852126824d1499153438d9e17648b783bd2616007422190b309954cf6367881f260e05b43dd92c9057a0b1c00a933ca52b1b2c36286ad0d62153c290885105220a3494a9133103e4d0c1ff534794863f8a9a1c4cd26824d0c9a2cfe3069e0d642278a96a6871334991c44f147e4c8c51053419d823f8a99fc35316794cf6962823ca6771b4c986c10908e93b069868a29069a29024c3c319130d308e009801d018121465e6885105221b2c3628c2326761484760533ba6761b3c07781f303e21bac7f190050fc61e7453d838523da0c641ac898ca6772d842278b68a6470d347f14c238d961b146118ec18d621aac311861b059a0b5c11e820322dd308e42882911d82308c9774ec183e603ba611c52118460eac99d87429847214414684fb25ba176429086cf26164cf4311861b0d524c8c5f5916f1d82290c42e8c22a67b1b2c36286ad26770d2c7f1485185221b2c362933b0c46186c8b78bcd0026007406083690d62148442888cf08aa236a428c1f10406080411e831110a2308e3728c22a6770a4436586c50d5a1aac1a592ef179a4ce62908fe2a66f4b7453d86e51ea147b68f6899ea66b07a40f1898c9b4b36942458d96a59f013c96753338b1a480a998c52911c91dd636586cf0ee93026374838494e3163460449c1862a0c644e0499594e22652997c4a323194cb60818128a657090413b53298d8a1b3c1919312a64f080c100823ca64b168c2bf4e5d87c63972991c365250e4c64103916ea6330d941549286a62f137c4ed501b96e62aac527931920362d0a977d31708aa4bba990c0b5263f152c2dd90fca317045c8c5531d90ee45ba98dc9e1089e276298ccb730a6e293a98bcb7308962da242ec319062a217298ac44f13cd1fee3fd85e69aff051c6bf53138c3e199a5e0cbc109b2281a988c59d22b519a630f8668a61f102c22147ff8dd2179c3ff9026a61b0d641a78a9aa13b4c0c1fc48b78c12186c329909d22de18ac45b52f5815a02cc7ad4beb863a4a5c5f550a784c2429a943cff5250e335a086c6d30d9e3d740ee84c7021a4bd4011530b83964c260eb80eea60f0c7495d4a7ba5ba29ec18893072576290c862530793a643141ac911d135529ee1be83850dd229ea7d5c4971f554c1627689e6a6074b941ff506f8c5212aa5adc4ed131929ee53d835915b128de1c8838f07ed062633a815703121a624e9ca37062626520c7d06f031e274c08b8b5aa60314b485c4b0b93a60c4c58552f9899a4be297fc5c10afd42be30584df0a6242ba506ca0d07a14bf6029822490571b64276882a9c6b38d42bf52fb8c360b9297cc395173d2d063398b40a5ef04a416e52b992ba113c4ac495f821e11e24a7c2a125720d124a4c45b08a22dca488c94f12220c6418b8948929f257c4908313129d4bd606c8f5d25e70f2402f5159a2b201b2978c3c100bd261e4c58315130d26ee4e583151375425e29c9096a5df113c5b052ed89f63ad2975c6e507014b861c892e0a5d34ba45358351147d4ba692c834f16ad21ee227887b0a6623ba17ac12d05e92f2e5e584ed09ae282a973c4b307f14b961de84f4a5c710846cd52e187262cde0688442819f033c02f49c7938e0c544f04b17966e2c5a783c02b1f1e0832665cf0707de0f5c6654f0799c20f6478352df96d22ea418c89eea5bb07c40f281eb13154b6e8d190e887cb4b6c1f283f1195d4b6e76283e7196d3b067688ec107d232d212ec5c304b94b6629b8b88a5af14a42998b96a5271b9c94952d583d62782969c019002a00341168f5b00bd4b465c28a4f06ae2d0a93fd1a305610e561ca927ea59f16148ec52c58da61b2c36292c4a59b020c04081dca59700fc05c52c98b860962963c08b03b94b167ed8232a5871aac16b86b0a5830afc1a452bf8322030295ec4d714014aee15087bb2573074418552b7801a005406052b580764ace060801b02514a9618b92a4a563193479652af840a081c46c920511754ab636c84ed0a6a156a90fc6e50632487a955c31909ce4a82931c12b061d3dee29481591ef5406e80d855aa1eb14e493190f4a553170c12b52a78f961e6a90fc359022e14ac90f52a58db2077c27381170c16204294dd29b053d3fe601e8f7290171b2c36286ac8ef30d8c15491d48eeb186c303472f822e3fe217cc2f90ef21dd43ef872f1016203c0a784a10ca54a8e27084dd133d1fbe0f1835d0fde204c566521f83be487c1c052a1822e07a41ae853f0fde487e3cb879b0e5a1cdc90f4811825a18ac408529f847e0d222bdc3430af60d1294ed25914454a1e0b48258a43b487438a47398a7e1ce291ad287246a26aa94dc06b0e221dca94cc16106c60a841a252978406081c18452958b863de2949c1df0ab61f6c3ec872d0cfe487e90f814ea16f0cc41ab8157216d4a460158f8f20b9)) (q (ReplayFast.packedGroup 6 0x49be37386dd170929362998523149929d6299852314e901a60148068997f163465f524d8c724a0a152c639054948b618b924ca36b00b48da47798d0e1de2913c68124dd47d631f922c8c0704dc30150c186ce43023abc3910ead47ce8f9922723e9448e74f84251a613d3e371855a978300c4891490183564ad2436cf4f257a2f023dec7bd120221b23dec4ed09ae1ef295ec4ed25794cb64d184eb15654ca64d184d915914c1e26784e113494906217900a90bb2a8c42e8a209dcf38049838d589a93352420e84251dcd35266a1841b1a9133661de8cd8a32f206c711849908fe36aa5bcca4b0a522de20a8c1511fd60df2792c58d0072465a69ec48f1a7936e65b7835914c135a6792848d1b71358e209854e989b358c6268d689ac7122c2518d629417490450284cf141549062709240a64b0a847fa532384ca347a98ec58707ba013c7c753199bb634c41308e4ca60b009c8e352ff9cce354c1308dfaa5f335640be8db6a5ab187c27d5295984a2a928afc07d22bd481e2c58c32a1cf3b045554e559a6a377c1308e549edf12747b750cb809a471a7d1c2210b1a00e47d14e038b12380a80dcd811b16122c6c14ec588621aaa72ec2e7265a0b7a6e6c5871e6d337620d8cd2997f16147004cb78b0e163477f4c99883638c264ac02d1edd31fe63f84a3091a3ac263fcea1091e3a5a63ccc9518ee31e42458c7e992b3254251848d19b93256663848f197d31362468df69487132c27a4a379bca35842478dec90c7267c4eb89cd1366432c4f645a39122168c47184e110c528362c38c4c93a7275c2708b628e871b2c36286ad0e86186c7f94987869e261a433c44b08aa23ca401c5d91f3a2cda334d3051721168e47188cf200621e20c7c18f192a0f8464c418f87de3972086c10d196e0f84657410d87de0f8c7624091821a063c90386690d961b1414680910d621aac4e98a4306ca188c30d823d0406168c4018a3725fe10e2401d2a9083203745e692f88eeb3d3c4334091851a04340c792070d9e200c51b85bb20360e941d1842b0eea080c11c85a307fa4a5402e92c521d203340484775831e481c086880320360e8c51b8669141a3734100823b07fa17643ba4c0b8296439a3bac5a10afe0ef430d8f4f0eea438c6054dcd941a063c903810d051a200c80d842b0746106406e8a37079e19a411e83fd0b4248d496a84691b9a45ac98c8e011b92160c1318e050d52378a98cc587260f0984736516b9a1e161c6ac446998de11a46444dcda60e45ac85382631b9a0b2c6f1516b9b9230cc7074dcd804e07f403a90a704c637046f88d671bc601341c582b700d645ac6e653079a1e345c619c04d1f1d28360c79207021a200c80d842b0a8a0374506823b1866354c71b8ce31d6a3c446d7802703f601341c5807700d21c2437a80f701f23a044af8f1aa5f3354c6fd8ce31cce009c89152d5840a4a562e18257263215fa80dd2d507ed200e9038669179a406c0c7828d021a481c20c80dd135608d43678f2f1aa637ec67180270b0e3e3c89180471cce4b142e193071005406e0c7810d240e19a494a8219042e3d945e6841901ba4b5480d5295a40e19a45e68a0da40e03744d58f2f1c6e37ec671804d0b0e3e3a4d5cf2f07de338a334c6c50d9e0c8c33447759e9e4af4503410d831e02cc056920708320374367828d01d64b843ba931d021a080c96d92c500ba0ff41ca92f9252a28344d5531d8d8a1b3c334410d81ba063c90380ad016603ac07692e10eea04326eacd65028a37527c7c02b1f1e3e3247ecd95028a3a62433c86711f93ea63f0802d1f514c6e12f8ed2a59f4b3c77b8f0309023bba967d2cf08fe125c79352cf9e66122c78d410d847a086452185450219406e66589ab9dee3c2479792cf19c50436100810d057e26aa3bac419064608e411d89d308620ffc5e6901a821b04348b7933b0ee9406e77b8f2f19c616141f1901aa62f013c0268e2ca40f4ca4903495f8c0a257a96ac43d086d448e03a826122454b0e01a8c76a52b10b42214c338d961b14619520985ba1aa41715207831e13ec84e83a507460fcc06892e1031e481c22186cb0d8a17041d986ab1486186c11e82032649481e4e9842b088545ae07b86f8a03700b461a91d90f5201343a782131b8135ee65c8edd1bc63b1c016916b18692fb610c8a7b8c4616524cac995148e2a841a98b3a93571b2c36286ad0e8626aa521c6cb0d8a4b0a51ed11d1339274e36586c517d926ae30d916e831f4ca40c749998a522ec24cac99506b20d3c54a4995943e0d3451e498782ae159245bc201042e008a0c7d2e101a2063a43dd11d133226aa428cd31083a3aa2409c31710211cbe4c389d2831f0a440c7834b06d2204c311861b10a20da41b2834b0e5d214642888b711ba21ec8b748dd976614cc53348b78a6e14bc2278a6e90a31b3c99b879b0fbe4b747f188512412113c47a916e90270da41b2834b052222dc397c9950e5e2dd42278b828e5f4c6c409844f16de292459e81570e5d22de36286cb0d56148414886cf25ba4cdc3cd87df26722144904844f116d21468ff880f09da113c4fa418f90a21b2c36286ad0d62063c0f980ef226642720c7c6cb0d8a1ab430d87430d622144146854f267a063c46e4995a40e13b498b48dd932a23748b74995a55226548b79343263a004c010820710c2) (q (ReplayFast.packedGroup 6 0xb7aa0ac1d1039606d2a09cdfd04be39aaa08c5d508811ad606d86b4a81f0a849d5540d899a3092408c28f04b105760ae81250369182e30584e71021502e82c8765036543ae0f5882b21d648b2911d22305cd50261a890aea80f13a426e8b7c865f19d419754058cba1bca968c6d50a264f6a941c6210cd5312e1a8910094db149429b852f14d910862108c4a9a7f108c2138d3ea1ab13b4096831721a924be22d892e92670d644994a41a5a24a0c520835d16bd4a0e1a79282a80737ac20d8df0a80312647be4cbf8bf211e265bc6cf0d8a19b220ac0d50829187665b8cbf1bd5185e30b861d0afd478e8f18f2ea7ff13b44d453fd9d2e120475044939b3a124c6cb53fba7f636bc24b8dbaa7f712642518f32a7f3096412a93f78b8e0d122f5c6fb18510e661cc859d0bd54fd6212803307394fce9dc8d58a7e301dc05353efa2d20b729f5c037073904de1c883c3026e4faa9f6c5ef053d4fae263846f0afd47062c2859d2381105620a84449efb16347be400b875a002c1d553e981a24e229f3c54b08754ce62f79338a01b403400152678c7e499a627c3e9189e30d29f2c50912bd4f8e1de9386a2e7052c8b95141809a45029f0c5a904723e141194feb9fd624e29efc5c50a1e105a9eec08f0b9209629edcf6308f11ece3d991728a2314440ca854ea307460c3a653d98a1211e2814c34f20510f5629683d4a553095406a92a8a0ff0c4c83f53d78b1e0f3c1d542e184760b829eac7b705c917fe2ff82b4865b055c196511b8bda03e488d53d383e606d29e8c0d120560ef498583f7279f10b459b4a13962e284a9e6c1d106894f2e36f81590a5a15929e4c34f2052055c864528f8d0e4a3a9e3c3bd166d4f16026918d8b0a0fa48c653c38a964d7a963c2550113022496353c18c3e19aa239c50b08e54efe6c4848d1d3d406e63f901a91a7234c4688022a12707a484953bd884e350a9b3c0fd26cd4eee2c3820ea773109477f53b79ab219346ae523da47a07729dac6c909953aae687825f1a3d1c762128033073a1c740524a3d947a2b1c1a88a96947b0d6c1a68b5690f721ec51e4e998b0a162479b4e038b0a380a3a4c03104221d240514d859d323aac2468d84a767354c20e8f10a7632a8c562831913414cde1029336a75f1bc4190866ca75b0de409a9233275718d418553a985460c1a9d3ce5f1bd609846a153a58086164c1d753a3862626a2548c4250846355a3eac7d51b5e3bdc2468f1a8fab2a4424c84831ddd150e27684570f2e20343e4872d0632116c3719247025e4d442a190d50b06013c3ea53a194c214e45db53398b3a0bac2d987ed1ec21db41128007053907f60fe80750de9429e02193388f9f038c853466f8b1619ba3e3c7cf0f8d41961618f8482d705ac8324825904a1a529c5c2d7058e0d12841c6c121052c5627d84f5077a4e2a4e2cb1506320c544e24b1593be0c5c58a539f87e64e42262c441098a11129c5d38b088d4e761de83f8a7371a142bf84110a393f0687f803501ee3f02261c3bd09851fbe18a87eea73317dc2fc8f56a72f05b43468344904b20943ce8f50a72b18cc278882ea72715bc2be8624a723163c1d5538f8bba0f1c223534d8d8a1b0c9a6506582ce008a262c1d3087e147a261c4c50986075c3678446870341941c0538d877e1774223538b83ae132a850c44108861b2c850504f82da413a0c4c35703111a1634286890afd4e262ea8444a70f0344223538580823d929c1c6cf087a132a9c0c013004204a29bfc4b30a1242cc2bb8472a6fb00f405c537b87fa0eaa9bcc1af236d4dde2ea93758de217a29b9c01702514dc604380bca6df12cc239536d81c648729b5c081010e111271ac38f074638d29b4c03b035649029b3c5f305394d9632883f10b6d4876013806a9863167402687a118623d8485d40f381ea03cc07b921ca5534aa48b18444a6c7185c30e916ea6c30de431a86d480a3023c028535f86d21aca9aec6330ccd4d6e009801d017949ae79e82329fd702749354f638c0217f436a4de5890e37926f9c48b1be53d4e7a983328dff07841af8099031519561ad8f508be3049409380d6865f431c19745e583da0d347a845ad868a0444346868708e5140637581f1070a1e5c40686290caa49540978f630b5a0c6431486eb03e20dbc2f28c25070a1e5c3c9872d0f921f94434924721e617c428080f9009e1bfa7b1c3191fd51f563cb87c9248e467c7b187d4a6b318c4317857ea6af1bac0f79093029d4d5637693538262199a75bceab1d6e122c74c53518c52136c32a534f8c664d361de882f2697075c2234feba1aa3fac7cc5255825e18a437283850f2e1cb43e4880d10d243cc2478652a48f04bc26d9246a22b0a4c06d85e1222944f67f58c088cfb1a0433e86c909e244f430e92550786030a9a4c3bd21ad4d1e18c8f9880e312fc02d83cc80df01c4000806ea6870d8c4be533d824e02dc0dc533b8b4a1b5299cc5931ec94cde101828aa22b3da47e4828a9eef07b47a84d69806a3e347bb8118912735a478048919122224c01150cf8cea06fa813c5fb05691d9602083ac861f08e418741bf869a090437485cf0eca09e40df81c3219d1d963b287630f0e1e4c19981bd204d048e2f48292823b163424691148007048c001811ca57b07e40269151a2a208320b9c173238a155a941c35114f9) (ReplayFast.packedGroup 6 0x42ea179c01d002602e44578201040a4c8c6e4418d8026007405c8207040a05347fa8201115a4d120a6c3d5029a06341208880831b0bcc39c818d0a62230a0c6c14d031a229c103820104060814009890b268a378c7108ed903564d6c06e8cb928824f54763490b85e6242c45d818d114e1ce476c8547118e07c4400490b914e05341ea820511e7090472d46ff852223ca0c6c2f3114e1ce40a683d5031a21dc43a82410cea1b7c6258f5320d1063617988a70e7205341ea8205031a22ec120815720da395c3c687850e6e206437f91011086242c46d418d8e7241043ca88810fee1e6c39b8d21114e1ce40a682011bc209840c64d21914e05341008205268a308c20c84311af5242e453814d0402081400993e924824d12440c8a728a50bce103820506820584a1b873905e6215629c888085e7081c102834102c2242c04982f30e721b7c0a983430ce2229c2b2906903d22152440c52711010bce10382050682054c0b0924f286e229c39c814d07aa0dd400e82030026236445a88770a5a0bcc42180b9286a02648248d1305e23482179c207040a0d040b088770e7250dc46c852d249e22d41a18671114e080c71088a7040a396c1ea88a70e720dd410382730522236c36d86991cee0bcc40c490b914e0534457c201040a4d12453c739029a081c102835b06be229c8a288768e730534103820511be1ce41a68359119a4514443473991be080439c8311063a0c8c45c886f121607a437292eb0f2e43c427388fe8e73081c10283d5029a1ce412088cd06820584010820100264bda39cc8df040e080c1028e0b1c86392417588b924c6242c18c886e848b19c43398675255d05361038201111e228c36f88af029a21c40f190410f2a1fdc12282dd05be044c304944f113650dc446867502ae1ce444b4245a0821e6c0f187df0646215c415889e829b228c457888f0dbe08040a6831106fe1e5c18e83231116215c44f81e921e2139c44b414da1de223445188af111e1b7c41a83d5040e0804101820505ba0b7c0898857272607a49d78f5111161e5c189812d0e5a39c46e78e151c92053414b824500564af2a28c31107aa0dd418e83231116215c44f862b23d609cc3f250ef840e08148a248af911e081c10288af06ba0d040b0887085e70bcc3f2418d840e08040c6869b022643ba931c20704060c849d748af915e223a313c62724c551364668527118d512631487e4a49f081c101820506860d04364924e8f7b15f4103856f0af2080c2ba926728920c7c3de5449840e080c933857d0ade15e42ba93af0f7950ce29188d4a797081c101812b05e2222c99bc31d060d1f9e19582f105e61f9a424c84924b7137c92d4ff78dde17a21eac85b07a9308645888810a4621f2458c5290a6623e2457c351111922b64568871069e2232456c34d06b221d2455cc210cc922a60f68c08914f223c46f83551175229647c887d112e235447f809927952226009856f1ec921ce1a88f7690b7036c2f093368f8f1f1c7fb43d587aa21cc44488a710b6400c455485ba89a216a1eac3d506d222c4a2888a71156242442d43d5a8a208144448201268a007400988a9017222a4a288205111208049a2935b07aa22bc45382070dd643143ca87f70baa17a436086ef1e82202445888a5115a149c62548a987aa0a4445743d5a8a222241028201268a178c14983d5016a113c45443d5914e1ba4444809328a221cc0f191bd0f2a1fdca2488b107aa22b4a1b88a50cea50caa24c8a70dd2081c2bc9287114a51244c35453840a396aa28c889114e0d341ad88a5288e22c2a27c52d0d2d513627088aaa8970bac69151018db64402a1bc16d286d512629988aaa88f081c10283651fe9511620590a8a88702449f150b78bb60a2a7e9c2410b9e3f4c2f3433183be0cc429c878d216e1f7c0a49426a1e318ac096872d0eee20340a7922d0ca6044c87854418b1a0f8c619543f89661f0aa1ec345068250ee2e38f789dd30e3c3788ee8a8431364a1054398cae197436a51978b3a161c2d94e2388b6113c49d4db18c6216aa40dce231036465c6d85437840e08143468348a86b078c0f08842a86714e434c54318a3e14643408556a85f4d346b9542d8b7606c289ec1e9227a21a2970c589073d0e463168390871f4b841c7541d8de2199a1c9c4f30cd50e3e1c78392a6271bb49894393a83a0e4aa15c6f1052550a631a830ca84f1b742ad5049818e412437f54258c6a199a17cc1eb0dc618ac09682f89e3b00b478e54098c560c543294f1388363c4a9dacec708363b2a409c1e710253d4e0de8f52a17319d40f894088df31be40364fb983d23022474d3b509e90e4623084ae871f0e3c1c883f8908b1b741ad90051f7242e21c9c84508b60e4c47454238dc61f4a809d0131e9d50860978868a55b07ac956541f8c5648b49f686529dd7120c775447d88fa364aa0ec38f072232f29fec35d27953ac69fe849708fe3ac2845c36f21161e6c82046978ce61b7c34b50c7a18e0cc29e6c0990ac94ebe31a83088edf0bac9b3876f0ea6167a8a2c16106810ec60fc803100ee0ec2403d145100d43d636e90f4a5fb0a8418483070d924f32618cc311869427e2c28c35213e467a8ebc635275d3c768eb806c8b3f167c97e4db19b62123478e541b8cce506636486aca32f13348cb439387220e4ca0854178542))))) (q (q (q (ReplayFast.packedGroup 6 0x21860f388609ca31a049064d9789b6414a42ccdad1e76365a2e6c3d50482031c2e688589c9f14b44004e0b8a8e058c7054e49a60e4ca202bc05b00ad390e0af81b29c1707cc7d84e0381b2008a6e5c5371849370e0f790ae9b7b02c48e248078b16201c8b340018002001c08f4d758d021ab2690c14d069621e446793310ac9324e04192be99171b3c36286668f8f07e48a845b7815a03ba2dac5b70aba16d203fc02900fd185e2d0933a87231f1c1c8438f871e185a625c38f27351a161c7868482d70e3c0b54771871e1dc20afc38f02bd19f61c7867c97d70e3c9ac45f1871e17c24c3c38f20a1242e1c793628e870e3c3a14903871e4bd246dc38f17d522de1c788b691a30e3c96948c9871e4b6a461c38f22dd1c7e1c7871e91830e3c87448b3871e3e5a458c38f1dc122be1c78ff2915b0e3c7da40c3871e030a453c38f1eb522861c78f5c80470e3c011457f871e15fa44ec3e127e922562949094911b383c1308d1682a307a40a8488b8c6613c435f488387aa233c86688e49103075436a487589ea0ff23a9c1e50ea521ce0f290f490bf07b41c248598dbe21ca42bc05d27c120de278934e8cf315f433c42b18afa0ac241ac31f281d11ce300847290671634701482b8b0e401a414c1352751200e375926e8fcf0d9499244158bb2105206bc38f04de0f5406b47538dba425a39fc039105119ee40193868cf318e493f457987ba497a158c63905610bce0ef882a84f703649784273862647aa0c6c6e5250105360c6908d02990636179827b031a0f541ba857d0ade15e42ba86770cf21d4c3f3888f113a222c2e786e9218a1e4c39f90fd02c6226c33d87e50c5609ca39fc73f0fcf09ec10283d511e60bca3a9c18d05e609ec0a683d50afa0084100856f040a004c2a585490f5611e439c875304824d147298e4f091a06ac6ba4753829a06342a5873f913a113c44a473987aa23e446a90cd112d19e60c686790e7206ac1038201063a0b7239cc14d0406081c83b831d061119e60c6867703e6053433c854920f919e6103820324ce498c179827b07aa0dd41008205268a223c44e8899113e226c2e786e90c5219ec3f290d885e70f5413782f305260534377818d05e608141038ff5111a080413d934526b6152c84242f3831a053499082f2865743f405a85ba85e7081c102814d1fea0caa13dc18d040e08140a68ff504f619e439c80b505e60d34195c29106550bce13d818d0e7202d414882f28e73063484d827a8cf309ec0c68679112a02d413d818d029a19e498f88948cf309ec227862684e709cc4504627852222722b3c0d108890cae464844f11810bce46d844f11a109ee13d82f306560d342b3815b03da0f540638375040e080c1398857113e1b9418c83850f36071c096812f1116499c44c456784f60cac1a68677029a1bbc0c68f9f11350cae0a686770dde06341958f9f11b10cae447818d029a0804102832b0a9650cca09432b85e6114446842f384f6210c1a6883c84f7081c102814d1fea09ec13988ca84f7081c102814d1fea217c1038205029a3fd413d86e5117509ee1958207040a05347fa884104f60bcc459432b840e08140a68ff5063222ea179c207040a05347fa820324ce231427681e711764954461427b89da081c102814d1fea21040f38201062e22ec1c290f10f2d09ce0a682070402187c19182de84e30c5c87887da831b0bcc0c68207040a05347fa88ad111d0636179887103ca081c102814d1fea22340ab818d04f6081c102814d1fea22341008dcb06560f541018dbd04e209cc2b3888b111e0f541ba820704061bac862879b0f26071c31387e48acf0f54138827306ea1cfa13dc2f310e207941038205029a3fd44468157031a19e42b3888f07aa43143c9876301ba080c148889d0b9e09ec06584551e0e322a2b3c3d506ea15f42b785790aea09c439c888b111e43143cd8567038d1ce61ea8271040e080c933889907aa0dd42be856f0af215d444790c50f36071c09788588cf30bcc43881e5040e08140a68ff5111a055c0c686791cee0f54139883d018e0dd4195873911161cfe3f386eb111d1ce61ea8375040e080c9338899111e1bac86292630f26512444f4679840638822b3c12d10b10bce0c682f3040e08140a68ff507aa090443a88af0126308c2b390c51175159e1038205029a3fd43cd87372272231c340854521561ac2179c207040a05347fa83d5048221d41ac88ba831b0bcc0c68207040a05347fa83d50cf20a44447883510e2227445693c90b9e159c8144679840e08140a68ff507aa223c438883d115a055c06390c5204a1e4a33bc3d504de0a4a179c18d040e08140a68ff5111906361038205029a3fd41ea857d004208040fb820305e620dc45d88ad031a43147058e431b8603743c98763052223242e782790196032422a88bd192600ac03587090dee1bd460380fd1ca2394c1de8fd485e71ce439f82f28acf1e4c33c86770ec609e406580c90acd1cfe1a982910e7e024c61190a50ea6240c46c86e71162261a3a9c205029a151472b853311aa436c862473f840a0d4c10093448e730bcc39c834d10ed1ce610283d50522220c1018e0b0b9e20cc43b8c93218a06fc02687930cf219dc2b38763019209e22b3c2050402370c1038e430406382c0fb8e59192616742c3802b0e7e159c3808753052e) (ReplayFast.packedGroup 6 0x297a47bc1a503320772472c8e506b60d6453948f586b624ca2aec02d009a1572472cb7f06be292a46fc92706be258246cc3dd247d157603591d90e12157460248d7827e0772469c4a31ef9233e5f588ac919b0d7c5b648cb809a16748d448c995d626cc18c8af2918f4b3405e45058206008a256c0ed01d60772255c7db0fae1f243e684ab095a1aec0e08504918b030c35548bd9fba43fa45dd21905c502a6054820c91732c5c4e38a12916b162c80344678062119c452c03127e1228e0568022910337bc6a382611cc1145628a8880913f39440b7489b84ca354a44cc5390a4e2962448c16902ca008a260c4c1211d223e18983191651221e89b92b6910b1c7c07748838b9e4caa43fc81f12bd21e67ec843690ef0fcca1f40d781ae0a2a437c27d27b91e0e0e98f4b0bb2111a168c04f07ba0b423c0c5831ebd0b460a2802900d908de16882371db90b4676e83f1197108de16887810fe61fd43888783046e3a4c65c814b063608d4710804d05d601fc73b82c51b2108de1678cb91b2208dc03f47818f0208ec749478185a21e0476f85830b661674437478185a20b6c1638d911cee052443b87810e2232e4014914110dd21de18d82eb10df08d471042d18ca2192c74982d11dbd218619f81dc90ab16248074237809a08dc71047d189461f447df92e090a706440ee484f909e214c6d5849d1b25214e24284871b39213e6d28db4909b0c74464484b8c6613c433648499092212c0a581471abd212e641814918e121266ea8c86908f1b6493e48439ed24242177d06105dd21069ee902e907f158420345018632140237ec0770df920f68908c128e9305f4132874890771d1c37d919e907317cc14f48318056456a3e5c4cf09c227aa3decb6509b2275a3d0cb9509b227a23bac0e326391dae2c490088e734a3c2bf46b788fe0f9c7d1469780562fc208fc0f7023d18b67c187a10eda03dc2f791bf0b123e0c31687a5062e45da33bc037201918b67c180371611173630f84f48a0f49dc83144d79f4e27dc2708bae895f2ee42918bb285df0bbc535852714c90bbe294853917750bb6176853313310bb6532852314c10a7600691ae852f137c7f741f7859a41920f1c62d095d06ee6ae82611cdd04ce30f86ed1f1504ae31086190afd032e06589b709da2bfa065c4df09c226e2064c1452235031621791ba813f05341a583d5026606ec429944706d2210c420883b107a078c0ab809f0f1a1e6c35b9062813f06ec0998853288e210410382030f96031404f829701fa20fc9339263109620e4879884e818b06ec0998853107a0f54a2388410482081c1028e46813f07dc0dd813310a6053441e8369107608141008831003a004c05c83d5288e2104120812b019603240628d1f013e1c043b986f50e8a080c1768f8d0abe0a7498c82eb1c1d0bb60dd813310a620f41ea94471082090410082051b9103161ea81bb029a04cc429883d06d220eca2388410482210c0f1834b06220df43ca875d04d606ec0998853288e21040a6883d06960da441d83d51086078c188837d0f261e14869884d0256031413780a1108e405c149412b837605340998853107a0da441d94471082055c1ea884303c60dd426b812b063a20e441f812d038d04ae0dd814d0266214c1b4883b288e21040ab883d09ae0f54120884303c60dd41038203040a04ac41f82ed1c0e390417781c685db0f541ba8203040a071c17882ed1c1104ae0dd814d0266214c1b4883b288e21040ab883d09ae210c0f183d506ea081c10183070256071a0ddc1bb07aa09bc8468292837704cc0dd81ed11bd06ee099814d03762334a1b8363120a221c0ac88a30132237c0a6834b0b9a1e6c39b85068b9b05341a5820104060df4188823c8a0f062c29588a4837704cc45181bb02ae056c443890511be0f5406386b90126027447b8245881609120ddc3d5018e135c1ea8375040e080c0e3812b03764cdc45c44d787aa09040a6834b0ed61e34254c2790d7a418a0ddc12d10dd04ce09981bb0ced09162a38438837720f442183830f361f7c0dd9377109d06ee0f888488267234c347814d026606ec1b5943710a906ee0a6836308ae06ec3478531048a1ce4a2642458a4215f4010840b02c620241228518837714c447141338cee234c09981bb0a8e42ac6b942459f7a3f520ddc5d507aa031c0a6834b06ea06ec4478861048a23641b188bb02b6418c3c687df0f22071ca1385071f9a115c20084a9119e11041de88d6837705341a581bb11360d8c7f18457118e133447285cd269a1bc43ba41bb83da1b7c0a6834b1ea21e543fb87930f0a1e6c2ea83d5018e0dd410186730d2e0d8c22b87bd26ea135c869815b0376227c19981c727963f8c327864b28a2385a26bc14d0696232c7f184d7099a50bc46247bd8042006400e80131122220c45e41338baa05341a5813310ee3f8c22b84cd10f24dd4a17888509ae21fa099c14d0d1e0daca1b81ef06960f541ba8899013223d446c86dd203a056422b84cd0f7a348482488b5026650bc46b48f5829a0d2c10382050dbe4f340a99083069122660a6868f06d650dc0f783d5018e0d2c0108019003a004c447889b1fc6115c266908b112250bc44c48d388a205341a583d504de008400c801d00260a4c46985d503da1b7c7a8879b0fbe17a437888f524b623ba729c3cd1979)) (q (ReplayFast.packedGroup 6 0x3efc36a475386ae1d4a978c99d135a49644c2519580764652971c2e306ca0ad2970c2a300452b5e56b92d2a5b702ac0588022a5a73e6c85852bda57a2672960c13b0ee13a460a68e9105cd4a8e951932ca50f22842564add85424a1a1a7ca2b06ba2b7203cc34f00f11ac636586b0a57f04940938022a57b26b41ae8984a55f07cc05a80ee956b2af41ae8a1e934b2ad426a84eb13493b4665a83ef1da14a16372837e956b267c26c8ab4a503240c1865241a482172a448c5d3095920f6018883c8ba7057c44845d18ba2174c93fc12b191549f696b8a1e9fb7307c7ed527b832e12b293bc9a1158e2a8c4848abe8a1f143c2a6526f8b7610e4933d3dd069142c6556899d155e42c45525237a4f648da6c6c583119532be6578e87028a363292fc14d119a27040f991c515ee3a460938d5e9d130f0c1e28e609b8f05ac28c4d0b9a16098c6e34d1d84ca097c68e4e5582be48f24c4c34d06b20c644c44a3f869a0d6451f4dc59d1232946e7931d1d2134de72b8d3704c2378268dce551b8a346c12f8d089b8b098c1328dc4a4b714e452b4fbb8dba3eea927c52924b22f12824c0b5141316ec8244a039406149c5044151825a054290fcf6d025129b62708b8885db29b417651af96da2eb44f98b9d174e487c52f490392064c2a19cc36b067246ba91fc4f507fd3dae7b591068c7718ec2d54fb58c763ed2696c423084a34b290cc14d071e1ab290ac665059a32da8b3d1671911418e0d49062a41b226496b8a5ea40b1b1c36985e894f3148c53c4b8b971637023a8c59d0ea22f4a8b3d167193547ae450803f192d22364468dc088c71b0c231417982f22ed28f1c36b235f0a841a447178e2e02928d4c8cd02c227028c9c197066e0daa831c2c120c53aae9a28eab04c609946e4489191220daa8c2c5690ae618928bbd1771e1a0fbc668517787ae0f6467540c9805203228b7c3e32665459e12f8cb8a2bb07c48115151a636399a64ccc991c51453e0598022a28344942a851399c323a9475487ad8b7e1eb2892c36b056e423a3d6c07d0f5a301a707ce4d04be3a4a5c5ce0f04be3882522c4d9171528ee5908a4514760d545294e479af2391c72f876b1cdd4486687841d1be1226e769889b1bf5446e1328d309e133a4c1318e4c96a30afc847486186f221825a3cce31e5e37ec98e8f0890c304f44308f84875f095c12a856b075d29161a6835b148928f651e8b3d06aa2dda590c35906be0d4c5a349c193822db41aa8b3a93830d6c1a68b50937f27044f889bf062a275a4e0d19306260c64590488fa2ba223c4e089d8911f223c8a751018292052c6394d2f9ce20c2a62fcc5f1a5d43f6960836aa1eb172c2bf50afa15e0daa84cc08b04b5180e84c81370c0543c61a486871f1536d673b8db4992700ec649411d828a04721d7c00f075d43be150836aa1d31b2c1a4900ca1b7021490a9118a1b30adc1658110a1a718fc42650d19c6e338c77b94411bf5425e36490969b4b369496350af856e0d222d3c5a70cce18d4119477181561dc2852d3dd0acd41962e39064a12f172c738508f8d1a4812845c2bf069205a40b288b6a10b16ac2bf507da59a030283acf7320d302141b182549acb00546b25065867a095a831c34906d541862078444a0a712e427a44c1898210fc0ee4d559aa219346aa505180ae0f32824c1f3036540a60a38cac8fdf18ac3f74f5b8d423d6a812d185039a49e42b8926a86731b2419c830aa03b0c7c807c12b0ccd4036048836aa01315cc7ea4ff599c63bdc1f48f2e9fe718d418f93129fbb127c2518dfe9fb3127c4274fcd909e128c790494b92b62464189894a9f7f41d431d857e908b149c4224fbda6a613ea58ccb19170d3ed61e185aa9f6307bc6e186bb0f813e1e7c3806c9f4f00f48e74f9f88de13d27cbc1eb12250ace15983491f171a2c2bf4e078ae2381a5cacb9518fa05246714cf3a1c6478a62fccf318be05246354f5f9b6e366c1f48c7c9a9b12342518d4c99fb3d8c67bc1091fa933d667a8cfd091633da7adc6a70da934be6798c649a5734ac3258d2e911f223c7ad4f5da5c636827adc317161d3d4e0d381f49e972dec502831316593bf608c872300dd3b86770849f09423a82770ce9b09463aea6c3c49d1b0d3a3625184a11de539de24c849b092a3bf2738c63d0c7215fa730c6851cb305ac28e4e418b8a1b5270bc4e7159938269fd8ef69c0f15dc32046598cb2197c36a4dd5998a4c747724dab8c821b526b2c01b027d235e6f38d65093e37e20c9d0d1033e064c46b4da58676077232dc65b0cc61b525b9c35f13c91de62ed88b10ef2096a594cb7302962ca2260c05b09812b965278353168526e65728313137136762fc936e9b272fac3334d7f814202744944d778132291a6afc1250e3d348632685832671325e1fc84bb07fd31d61a3868b0e71304e5ca8eb4929b2534189895c980b284c364931297e31a0c5094bbb810a50f412a4bb9810602e258cd125163123d68a68e8891bf23d446f4b95829605146d74b7398ea052465a4b29828a363a593cca51afe3a3258bcc97028a35da584c083250929cea18854e846f08dc7694a6596e60c4c5934a4b843a307c0ee88a724d5284e30f86ed0d59271e1278739829a086439c499982be4f4a499c1d3039a06d2482c6c90d82199a466c905119a291a482c35b06b2) (ReplayFast.packedGroup 6 0x122c6cc4cf58dde420c3564a97815e2a5a51fccf51a9a34f46a24743947e4cfc52445e98dde1d0c2f44eb7809a167475b546d81c6232a6adc64f0ca2356aa35c4110a9d51a606186aca5e70dac160908ea3c314cc612504f802247826bfd08f27ba413a4b1cd7f12c52dce5b992f313152dce1ac8b72819319342c180c8a8cf2a8c4d08a21158e2afc9558ac4960b0c5c5825465866e0c1a7f5c3cd20a200540b74ab5919a2ad26bfcd7f1fd5406e23b901a96fb2a8c18c8ac4965f2cbc1898b7ca8c7122c6fa546199164dd2a2fc19b0aad51766ae8d171a42348aa2dc3bf078e13ca6bbcd7712ad516616b823ca8af0d6c48444ef935a13bc5574b2b96ee2cac18989fea31346244874a8795460c4c54346939d7e1a4c75c4b2396da27cc1898b22904b1b7c4125455858e08f2979c35b132d0f961f291998522027c2e8c5d126e946268cc89369dc346244cf4d878276361a6c5c1ef284d339663d84a319c9361e06c92f29b033b846c08d871b15514e4b5831912290f9684e84fb07c9513604c872f8e5e28c44c5831714a10f96a2a9453289a42741f289bf23ea13e4a2b8d832435515e84e944d28a626fc8fa84f923da0a3c11e83e508c610dc18493dd057e399aa29d09d09f6514ca2ac3e51fe9514e11e944d213a26fc01e8463130e51462ea936aa89f2e6c4f4831916c5513684e83e525d9512677b84231e55511e1e08415116d2c661af8359163150f649b89410632243a845d08b06d550d614793dca77f223c2288910a5c74e7427a4a9780ae008a20fce9f1d72107c7544a3d947a2a5a8d0c1ef03ca24326ebd3bf1d5d269674d8f251bad1ef67928e8687cb133411e92e3179a19ac35f8633134a1ef416b861f0f420f941ad91a08f7b1ef427584d513b94b8e26683fe93ab27544f28355139505e60bc84e109be27f27e8d2e305cd3ade7e885b09d633ac475b517985be45e417347cb801a0f323d0c7cb0f4150cea1980a1013a24b2a19ca61013225ba128c2510515145628a81dc914702cc45153d9a7b2360424d8ea0a81f06a405f51d180c6472c3aa809d23a150262f094089ccf354c73382631da545468a88dfaa813036c145540787c63c92838c58722c2167483853ffa70a10da4eac35b069a27529f8c4c710d94dce0069372a7d339c418453e18b0a3af29ecc4970932362a784cf091a614f569458c55020203fc25690a29c1f383c6ed511b9d26446c6ed53d3820e0ad2932c085018134ce04384328e471c8c0014d2b9a5634ca3fdc3bd10d91f760f586e30a720bcc1af92651f761f7432686bd0ff54f36042828185024b229e5c8c30acd4f265e6889a9e77230c2204eeb9a1e05f46b34da396f229e6299853114f121662128ec688fb3cec42c849508f9216679d8eeb10b136566ca8da3090a36b2248c491092536c66d8812aa77b09946ac53a9984a2d829d0cc2516c5313654893bd1df528de6268a36a07b161c2ce903ca4ef22c4145467d8c660244376867d0da92a767998daf091e3c6a54bca97158e2a7493b539b8b163cda472c8e527272b3c552835d1445140e0ac8502a7030efc8b9c40d0afd069e0e891728337069c0cd81dca6df05340d493808567059415953638d0a146a919c5cb0255439e36886c70cc9425e0d1819703b93c861bc810721693bc636790969d83008c083c10724652b967608ae521cd213e790884f09423bc27aecf5d19f541ce2c3907304214d6e859857727b1145628a9306882f170420b4e418dda199a1c7c38f0aa117062e08e40a6b311545c4535388561eda9a7c8c3270d4d162848474a677171c2e18658a6634cc449e5339922e116c4fd5215a1ae4f728c8c6cf0d8a48526c9c6ed1b252ad655a8aa09a9f353c0be8dac8c5b128c316433f867e464415a48798ae215ac2bb8878a1df0b9c87782e294bf14cc2988a5ea66f1b2c04890aea6671b243608664a53b4a745674e239c462b0a998c45b1595381e70386d4a65b25bc22d8bb2a657230c22353258d96111a6cbcb6f176a27d45d786e51b2d4ba69ff8ad8a2e7072c0d8502587b645ca064c48f0191365e18c8d9685f30c5c17c44d18db213421b9c1e906e53a3624d8e8c850f0a1c81247d1806e1f4292ac6e5281116de06685b6a41f1a1c97450ed807e483a416c1e51059411609a9044852f1b8c14b4fdb807243b277cc509085615ac20b801b0ada11e2455c21d1fb5182e455814c87630e2c1d844d1862e182a1b9c4d124a903ce1b980f28b5b05942d6450189b61402460d29711811d0e0a6874289cb13948f14ef3869e2ab273bd11927ba2bdc0d284329b073bdc2128d52892312446c144939de639dc2494ef39de63be42508d9488ff11fc6c084831d2d4bde9928eb89b6b0a4404f92f69b07125c6da447f88fe12646c144dd89ba1f2a994c30b252e229a697cd2f04060c1a778c4891fb23bc2992c4231d3d261e94b8986a6472eb44f9831916d934b66969323084e349a974c2a906851c7e0a6871e86af4ba41ab53239a5a3a6a69fc2a706810e0636f8380885334fc2145321a80e2dac26f8b62a63f228426352f7915e43d27fec1eb13b10d5e59e8a4906ae2dda09bc021026d3c867908fcd1ffa213a5aecb5d25ed4c6e45084b300bd4c1e08493daa5ef4e84298853314d5291652284d509d627da522ca4513cd4bd696d8f4c9f7f))) (q (q (ReplayFast.packedGroup 6 0x5302a62c05b027d52fe07680eb079e0b9406e83f3007e47bc86d80570f5616042b794c1298605c405587710eae21b478d8dfb1b5e38dc24494bea987449417654c199d237f46198e38a66f38a46f58c33198943468688a09064607145e6918d96ba3caa868c23904760c8c06e9059038a2f348684dd59baa3f7604893869bab08ec17283231baa0fe47ee85bb14120dac8c69215266e4e1a8c6c0dd205e0bbca504fdd87fa0b9401f91ef095a4e1c33d86cb0a3612dc27a4dd585ca37542dd8a09270e2cdc90a93369bab416406e8cbd1baa52842118f25231a3f746b354bf9866328c8c78c7ca97b323c71d8dc1263a38b2a5dd3fb1efa359aa5ccee707e211a2a5bc841211d52d64408ee70af211a26b2d0651aca3692703ca290a7a2b2a6b2cd650502381c12c43db87e20f6c786518d9c0237bc644804f2319375677f8dd51bd54a369468aaaa96702ac3b894b19142033aa57c0291b1952b627a92e709f5492e25b8cf6a0a70a4422789ee8cb71a847ad865b20a544c607b924a955f44c4557524b8712013c92551c7a38e2f4a320c59d044912f625e85a50bfa1902a55c0cf099611b401151e5a3ca16ca613c263184d52a69ee92fe8e3f06b438f81a0a52b30945554d85a3e64a5223fc47f1b09426684c828aa94f037455a8e959d2a378a9fbd27927ee4b1a30bc61707993b6e2a78c4c9daf14cc2988a2c9d2b32e476e931d1d913a3e853949b05bd39d66188e208fdf2acc5428aa11576287c3f78abc9c3f3a3c73a8e1f1db6348476b4e8b9d163a542458e86a94b080c02e8022a9470a3483054a199d237f4785931d1e69527e8db9488a93b4a248f488c2a937163c9c2514f9842453c17654999cf63c0c77f8e291a423a7a526c469274e0fa47734391949a0e426a2cd450995525e52d844f14a9335e74c8eff0b063c0a650c99519ae2ad264fd49719420f8464f549787de0f8c73c4ad39dfe0fbc6624a8f951e41345695495851a4f72958c651256143de773846907ba220253fc7c304790d3e1a7835b06b229fa344c5870b06381228bd0f71f92096c3448516a927226c76e864b1dbd524656c844f15894e6e9cd8f8ca91f37ec3258e04a1f31f2487c92469f2f07c47cb4d11887e425a554caa9155e40e450e4d0d984a2a0a42cc8591a752dde91a92d2834b02fc0d288c6952734346884391954e2a0c554839115251346541899d155a13445574b75984a2ddc4ec8b750dba07aca474f9783de3e5a1c0c35b0701523e6128f4f161e09c44ec4a03828e280aa46d04f2515522e89285528f67003400b8d1c8a831ecc1dd41898a820622a44c3f308854fbe9f782e6a1bb1b2c28e501d877e4caa7ecc58705313f36388800700d925360208e5c910f253448f47c7812a01843e34779a4c6407235ac2050ef11246443829c88fb133424840558d6a015219fc4cd08f9022e045833e8cab19547e642b380420aca32ac5211fb118ee2c590dc85f3137c17c437386320dca2e1c5dd0c75094636f865481a7034c128428783a60a1a144c5c30511141610385048dff1bfc04f48e7813e0a4447348fb813e0a4447d46278c4e027aa0fc317283d497e1a5925ea637003498d46038ada180a80ec63520391de63bc92c89497080c52549c7938e31d2099c54502652b761b28adca4331bb490c4151862605427e6c3971f99130636884c09fb30e5c7ec4cf3862233ca6d5c6f31b55208e53c8822a8f717848d0cd1d1d8529dea3d8a7f0a4e29da69bcb7f0eb62f2258cc87b15df2c6439749b993722bba68ec3c11f59342e8d08f4e94eb34746858d36925f29d42998523125d02a601880a8a90f009c2bc530580c601340719304a90b244422d88b8a90708ac1455481a3be075c4a3547f844e035aa3ec23928120a4aa3dc5390a522f3a750cf451d4121767c284f48e871d0c42e547988b6249295cd1b1017e41e415a4e239c461144227893e9293252495c51a183d64682a3bc22705250a2614492789a3b347469b5475a8e20ffaa39c22723e951c69a484f49a8b1b0c6a2546f845a04e413d533f9ce215fc461822f254b0efc2d544058f6a1012903c2330479236e73888daa0c30fe48a6823c9ff70efc2ee84409e33111422185dd079902ee49980ba9dab37dc70ec8c308890156220844300aa4b126efcddf1daa38749038cb492d325cc4b44da79b5a3cb42478f189067369c4198dea8a2b12dc25a85149feb074c2234fad9bee111a274c4e909d627f27b3cd4d16c53cfe62a8c15263d3b0e0118df720c137fe2f78ced95be083a5c7cdff07c20f8c67647238e4601b24b4cb8f089e25a272ac1271ca9194e371865298e30aec9cb4a41805a00dc638435794820d5a701c1d3039a06c21efc3df1fe937fe66383ef1e0129062278a409bef03547014df380aa111a5c7c9731e7e2e3a680c1070bfd18ee1e3863a87bf0fb41ef83eb198506860d0819503b9320668080e3190137b60718c329bd3192c9884bd781c62f5a6d3c8331f5935364eb8a4716d64a9458644859a9a12146d34de59ec63f5a6f0d2a7248d369e6f28dec9a9b37fc6f98de893bb37845388ec2937b26f44e589df0722277228cc1630a31121624e84851bed34363258d0c8b3f3d9c2cf4d458d921b3c3688fbe90ff21fc895491b88b6133c270891a9a7b02fc093819d118d224e4498ffb1b4e) (ReplayFast.packedGroup 6 0x13f614884bd889e2ae21d7c25300b50a9e27d93e309e9016e03982b700b60a9c17cc0b502750a9e03982b7052a0c8c18e823b06220a9c25e823909fa23941d7889b05f113f667884fc8b473b446ef44fd9da62f3491a83cf1dba38846f19493262112f618e832300e6016c1538311097a23941d7829509fa2ad41ff842d0862168c51d902f14f23caa2d1c3af05f113f647283af135512f61918073056e016c15380b3015a081c7698bcd10da0ff445083c50046042c256444da5a642c476b929c854f08ec22681c5051a133402d8073056e0a541038323063a0c4425e88e505f23aac51d93dd05520a9c21b83a507463b5217cd2f11de63b5c17c8d0c897b13d41de80dd1d2911360e2823900b601cc103832301d603b405680b3020e008c27a837d878a52c219ec29108aa4a3202dc073056e081c191831d04760cf422681f3047204ec075810725b6016c1e083fc80b7016c1be413b83e650b202dc1f3040e03ac7ba81070ada4b6c15a8af70276016c5cf8e06889b0c8c19e8291089a11760bc844f241511362ab918c880b081c07580b1015623dc083931f29890ebe1d78b7309ce0d3e1a78b8706be29421d7cef309ce4af21bec3df08990cf603982b7064608e419e81f3285a07cc10380eb0162041c96d84fb09ea0f14a59433d84760c741918073099a0adc188833d06fa05cc5ae84fb07e631345ba439188964b621bec2b701ba05cc5ae94a0867b08ec191807301d60cf497284fa867b0adc19e94a7293e0fe219eccbd236e2cda039c323063a08ec18882e5051a08e41d7807301220cf420284bd06fa4f44436437d87fe0e941fe83b5079e16ec9858cf106d24b74048836508320d2c18880dd09fa4f7421592ff1bf6083481b83c127c61d343dc845d0dce168c22f85c506fa0e4455245c58f2e1e6c3e487df151e41bc5648fef1449168e86c8ec3112e30846d344bd8b760b941b4834b179a13f49ee92ff179a0a4481b84bd08aa2aac5149001159513f60488566897b49f44004405880a033c1ff4405883203745e680cf078720cc1ef8136867b01cc129c32309ea02449f184fa819f10b42b34073875e08e4146823b06460c74067833d2136106406e807310660ffc1ef8bcd026f04dc7928e251866330209bcde71b7e480c643407385ca0dac98582910de601cc4368137179a45042a883a507fa0f141028d7f08da11ac01182531c6904de436930b087249bc2e286c90d9613242638bcd25a20e8c09b407385220dac3798cf108320d2c18880dd078610ac8a085511e5e419427e8d7f168e12f436a92c900e637ec1098745080a3c421e1c43924de4f7434692ff15ad0cf6172834b06220a4407580ed015a02cc05a836b067a0ffc1ef86f30786168c8a0887d1ac90f0e5e687ef296e2f3490686ba867b0b9405a836b016602b407680eb085a10c4817833d179a21b41e783fd07460f0c1e288d501ba0acc8a794c2867b0b9421880b506d610b481783111e56208c299924f16f1033e1d78239051a08ec19180cf067a4b8c27d48019f362a8219ed30b19e20b941a5831101ba0cf40f98a091606148496384fb09ea0fcc25294b516ed0cf69858cf105ca03741b5833d286e35fc27d84f5079e0e941f984a5096a52ac03988010d1221046f78579191121061098745297a1bdc6198f9319a1200670081f91e1a3a0c6db913119d50cf6172836b26160a44379855109f613d41d183f324de1b24365833d09963ed415993da8d7746bc4008d4d266a0df43cb8795101a1fdc42088470d762b32420c9f125422972400c9e914ae2d8c5cb81df1001033e1d78239051a08ec1728323016a0dac0678841295a35fa420c23b064608e41d780cf016a02cc04982e50aa252b427d84f5109e0fe464b8841078a2242067c2e5016a0dac05980ad01ba10b4218902f09f613d41f988f9095a033c0b2914f294123e606e88a11842528246ac20510fb22846d2484191fe23e443e93fd11a9196e52e8b6b174a4ff45d643af847208ec1918841075e0f7c1ff844d9066037499b94bb27f63df46fd8c891c02523c8aa43af847621041d782e5089a02447ad81310cb60fe254ec5771f39113611d844d075d21061d7828d04760b941a58323063a0c444208dd506ca02447ad8fed153a4e1c3fd8bcc953b2a7495492fe953b14841489387097a43441de8a9d1b0943467cd92ee9fdb03ac9bc84449bab0b946ea8fdda136155a703c0dd168d375601f81af21b6522a420c3af047607141f98fdd089b0b942ab81af21350ebe11c828d04760c8c6ea8841075e4c0c1e782e506d20d9422683f31c0e4aa41f983cf01ba3cac7f68ee70d1253027f6c3bd23e5381e954855905224bfca4883bd11ae109c6a948d785222b0c4d08aa30a022b02226c0dd007e46dc8f78fed05da1eac2c094c0875f210411d82e506ca0da419188d7075e07141ef8bcd08522d245c489e716c23ffc52a43af91ae210411d82e506ca0da4146832305220ebc0e28bcd25fe3cac22690d1292d113696c844d1c0d4b6622a8ac2a1a314dc55848d784760b94420836906960c8c188829120b207141ef8bcd25de525c7cd92d90926235c29e8f249083375411c828d04760b9419190d1297e28241e780dd1082530ea6086891e6921061b594c310820bb2a5fc3cf05ca0374a5f883307fe13d464b927b16ba)) (q (ReplayFast.packedGroup 6 0x315c6158c3718a60f8c69044c9983e13244858be918b6108c618490b983e162424e890b17b22f941f08d2092172fcc60f44c9983e30f45ed8c39093a4f120ecd20503b244320edc2cb0479076606e805f1836311c60f944117cd017e48584c926de481460f821d03b2076c368803b09f613d41f9805f099604146c78c1489933614628890b240a0764368803b26de21b42638f3f099204141e28d8fa5b644326c2cc51179a242e1919205183e087411e9327058a447c2c9910d05aa2f3c60f821d0d9a1b4c368803b1d1e406479c85cb016a3054485860707e642125e7c2db05a646b2349c6931d252cd65e783171669157e1f885630abe46923dfc7bf17a50a2622082890885337e13e823c891f3bbc781848f1b352ad67598dad028a337a549c10727a62ad417f92cc90332a4c684416b82d611e23fcce2104ca345a34ac20722ca023c760464788323f7a2f3c6e10b9e0d5433a85e70c8e3f4a2f3c6750dc244143fc88190bce193434a4d7f8f1e39c26b4c57f1162034a6b2c6a91c8117b62f68fe69a9f187c1918e4080c3001c0308d689a1b163c6ee485589462152415c8570f85205e4158145102d33e60be8404800712540c08002902f205c0374ced884a038c8b74cc9914a1c6c3a690fe98e30f6487d4c2187c64fd25c3c0e300dd20ee2c3905d07ba20ea5bcc23905c52dde0a5806e863f0c7c9d5487d847621f25bac23b16b708d45a3cfdf07c92c0e1e790a695bf10b47ba48d78522235a566c5ed0bde39fa564d19d215a417255ccbcd1d69030e06190f484bb22c412e4ab5804608b415a4a8f8d865062516c45712dd28ae026889094532f349764a2790da289627a8eb48f970eac1d685690f9508a6114829294470a4c510c2830479287e1008293046a49da50ed24b03b9286e48286aa943305349608f4c930b00c489f8c10924b162c56f8f8c92171b440ec8c5121ce4fc2438c1d302c2426240dc1b910361012285c3ef240112ae4ca8fcb156911862859306880b1014514890b28f11016148840510e212ac55c8b0314420e94230897f1d86413c566490b8956288c2028ab91442118406885231eaa289a267c1e909b618a418c8c3e880b26142ea8a2908b624941488a29080a2ae451080d1143a133c51584ed063214046128a25077a4c3c56444cf943a17642ee86d310e2288c27084cf0622016c612890b1dad133e36286cf10e2403a255ca1f080a115c547446195722884267840b144e28645818a290dce116c492938727c626141da8a2503d613642ad84ab08c2288a50ccab91442102c513840d10e20e942158a23234228641f98447270e435c7fa9279124a116c51493751fee28ac5168673143a370c85c834b1a7e286a50cca23130a138479544cf8ace110449283b503de115c22d8a1f14520ef45818a2507e6288c7fb84cf145a509c3ed87c9209a28644c2924723ae28aa581c291124a115c4c28a1f07f20ef451282910baa2874492937514562bde2a1934695af0e941ff4acd8a4217544388ac9086b102c21a90a91ff60e8c3424ac9944e148c5114ab9889e11445148a8f8522249253ccc2516d1296627681eb2026053a528d0c7208123fe0f88ffc91af235c55548f98b1633b246bc29111ab4e8c5464897a3ea223a358c6c50d61141e1b880c70a0d2246015915890fb08d41f2484792d6026452e447b9ec63efc23d484189765312391c2cb18e11c7e8a68df30465171655c845b1271168e014872289a32d6c52e44bd9c424744763445d8a961aca1e1c06b1f9e2cfa02dc32300b50cf605a93d480b7016c22e930b0b76168c22e834100b608ec16585bb05760c7414681130622315419e93f91d560f0c04886b301a211149c383bd085648fa1e1d2dd246a11349c98ed7184a134219ec34108ba016c11d82cb047212f427d833d01220f0c35945a3859606da22ec341016a4f5402d433d81ba138c2d1833d15690d5e12c82550b8e47521a0c84100b60b2c98585bb036e210414685bb00b60b3c15d82cb06823aac62a93f88683210402d82cb059e0c441a085210aae202c22e85c509f50d0662a828d0b760aec165831105221acca338c4d203215ac12c8341246a0d5c22644bd838a4f220dbc1f3036e0494093871e87230e4425e8ab09083016c1678841029a00ec64980eb01da12b47b6884701564b6c450805709ea21b47034847a56a016a420c2cb00b5206e40d8cf91a9d206e6c78d3502fe3b3a2e2d3e323e61712400c98d14b23c1452b4405880a287a3f7c53325251526a5493b289fb1154533440588aa28a21d7c00b1991094e5dd8161223104de21886b280e70214848405b86220c741918073056e016c09b813b0d66094c09d86b30a92257c29083af0a92257c05a81f320b23dfc1fe878f0809094e05580b1040e0c8c0cc928709e904de02d8073047604dc04882b70d66094c22e83c307fe10ac2b343c3883208e419180dd179a159c21583c288bb0a340488323062213f43f7829108b91fbe35985212616226c068902b0b8913f619184fd09c6429475544fd8522226c1c884fd15611ee61f99386875f0ffc1ef881b179a4e8209bc05b075e024409b86bb07fd04de02d8073056e08ec1d78091064608e414680eb179a037435d883307be04dc27e915126d6424235dd1b70acd171614885c5089e4a522e2c8d71589) (q (ReplayFast.packedGroup 6 0x125e24b84991b751b4e07b817d02310b961e78e5285c30b841724289a1ae4f7414446d1885a4dc2366c49d1b751b1e2e28455127d016e02f805a8cdb053431a92fd282e253c11786210c323e2a2d9c07301dd13466ae8edf04ca3812210ce6f04c63572044c05f01110dee020803b08750a6e0e89464836306c48bd89c3062a276a0d8cb2f140d033e3db83fe80bf06c406790a700bd06c614d805f019e163c6ee81b085370a6c62c4379a70a15b48854377a12621a214dc37717ce307c0268c1b053645847c7874701ba1bec61485e322190dde1f78be68537161c8a941d5a1c21342067c0cf0476075460d40cf8362017c369829b1876443c067837905fb223c9df82b9889e0a4445c429b80be06c460f821d0da61b1c368866d22120fcc2c785ab1e72442436686d3264e447c91941d5879e443c06e8c59183e161c6198be683633e84887407b885634f202fcbe700f621f402f910d01263e8202fc1b100f621f4886823b188e0ae40ea8bf5185a30e402f82d7181a316c0a2876a83ab037411d8c1f009a00b41f481cf00d61c243898f610f522f4c60f82d705aa07544098c3c83ab21543268c0280f701ec8c08c1f009a311c01681b1043a07541f4829b01ba01ac38987a9047a0b2c1668f8f17fa215460e429b988e46040ea910d183e0fa42ce802d0bc6365446585b1013a1fd43a7905d17ad075660b8c1e839f013401685850b3a0fa48f241b1839e07541bc8c5905fa08ec43e910d01ba0ddc1bd8bdd17b621ec14d910901260b6c0d88cf917a90a6e62382b905350dee06e8c1f0b3a311c2c28379005a01341f4806b0e261fd42d9864310f630ea14dcc1f0b3a16141bc8be718760a6c1f4887b0c861efa1bbcc47183e0ddc15c8be7053600b402683e9238d0dde1bb837b18822fe4613916308410bf617e807b1c86306a17ec07b188e00cc62c8c1b05fa1d343d385851139305e6768c1697f3307c5f38c3118750a6e60f829b185d01ee5fc805f00f5393607b81189c8709946204e358bf2442a455c69d0d4622aa712c4b3233500860108017024a390a59fc64d167d381e6b3825f1af137fe5c489e709c24ea26f9cd9f02fe351a6f3ced9244a1dea6efcdf7088537560bf8ce89b7f0fc403f4d719ae238826d2c4b31b491dae1f1876a9b5700f49324da7873e1e8c37d87a50fd6184c2b18fc69b4b4d1400d937e97f7126c0a3802917f536561f491c09b1f124c746847d093e3cb21ccc585073128461f78a1087870f7402783c2834b2c2425681a49b1b01449cb8fc89b0b0f8c3f047d198fa328c67787d1198935d601e80c08ecf49143b34d698156064445384ac9a7f0c8c3354a2b809e28aa69ecef90f56003c008935a9a4f21bc7734ca9806a22d48898fcd0e992fee07b85ef17f5315e62b85570a9e13ec09886ed1eb635d262bc5570d461a7409886d497e7005465446038aee180a1c6d26317e5007600e8d6883ff0e340ff425d840a09725f4c05f1a79006600c8c568bb714c45f4410b82ca34fa045c10b0115034e2ed80d290a7067402f88529a3b46a492f47dd89da1f723b8c1f30ee132a600c931a8c0715f43014c57801a3472629c58b1bfd31460a69468980f017c9ea433f867e36525b9cb732579167e2cf8c06986f340c5388d269857102c2b34bf38c6a21325f4c1eb09c2509a044c08904b12f962118f1287af0f5c75183d919550f5e1eb83ef19512f8e5988062959f101476b8539159d2f6648a845b13dd2f3e37186eb16d52dfe22d8b6896b74a9c7dc4b359f8a32dc2e547078e0e1f82515c077004e038c1dc91f89123052c448481385d63a12112c02b05fa1d1c37d85870b3a0fa47d1917f044a139c51542258b3a013401582fd0e8a3d8411287470df61d34388858707d245fc0358c2914561b8440945eb87de161c015804d25220bf43a384530bd52cc6026858700560fbc3aa8f610e221e9c3f6806b0fc2114c6144ab181c60fb440e4a9781c6480a50fce791e02470c6cc46b9818e1ae2508c0e31b1922ce2469148907f24ec22b8ab08d6b074c0e681b28cb7211c32d4449837210121dcc7b50dee013c41f83b887cb17e492542cf91423512145d2690f860c220ffc1ff22f906aea4682cf013e017c01d8191033a049422481ab046a0a2c1f282928517429c7ef8a9707f906ae10c828f046a027c2f886b50bc20b3c16d84490cd6067402f8191013e17c40ee81ab26be00ec1458085228e229c45085710aee171c6d546b5833a064416282d500be45144e3824d068a1ad445986c900ae16aa25bcb3514211126167803b013e049425b802300be06440ce8f3d00ae112410c829307ca3ce4a0845d7a2723932264c139060d12de1678449052602bc5ad444983220b1416a82db059e00ec25b809f033a017c2f881dd114213241a2812500463cf402b85d719160a2c7e484489217242c7508eba9217242c756848b1d35242e7a284871d2d22b6598831316fd175e04f805f0322067401d84b70be2077445084f48993241427a44b7813e17c404284b70d96132225bc085013e17c425b84c9846a0a2a25bc085002a067402f8191013e17c40ee82c5059e0b6c36782850bae0c2472a8219096e181c50f41d9a0ee1ac4456405f80be06ac88792b50da610bc2b3405f8126017c15c8c47240a2f3c60f81d90476443406e84c917c6) (ReplayFast.packedGroup 6 0x13b45ae855a95fb160c65445558c9600d445a915b0e96158c3f5855495f70a4451a89930626293a52cc0b7015e296257ccb47047929661568022945b166c66649358522027c76142fb92820bec49a4a2b829240a2457c02b258513162ea840b098a12cca0845ff85c60d8c2ff489787b228aa342c6850a3611ac62545df912e13e2061c3690c46030a181c4cd19b22f32061c5fb040e030c4578ff68187030c35183028187030c16481b8818728b4163829315f210b452c82930d6217ec10382c91266177c0614af9945a0a4c16385fb040e10cc16482bd12662be47e485df22e52be666f9078945b28b483c8fa70526296613e9134945b41dc2fd82c9282a28b404291cf04aa004413e82b5057a0c32516c6b120ee17ec61892b8860728b42a5869d06ae0b1c149830314b23aac7114a59857a0a4c1638cde860717ec16382bd0a960c0c66f92b886070c0c06d88f6945b17ec51683d505251dc60758770945b0a4404f88ae936f1edc008919a91634e1c4db43d584de0f544584a1b83a6380c35481b28d4b52b458a469f8d4a1a7c1ab49379bfa127c6b348058c36188c46147c190f63ac2366c50526511b1e3768a1a8b8b1b1c22b85c489270c8c602447d88fa124c6c786cd1b591efe266866b179918562258a2c85f7243c3158317025a1b8c27681eb126e1f043df8a590e5a1ddc406889d029e48b417d92552472013401485ef0942160c30a880507de48ba52cc9370f2e4d1a3dfc317025a13b47cd900514b20d2c3ed81130eee20343df47c18c560c5c0f587c11279297e52f925b17392bd6191823c81f3051407c8489222519de1f9906a87d30fa42c28145093e060433b4af18352301a1bcc3f306f1143628682048b1316246d347fd81a21dc484d47678ece1ff2576c6751681222e26b888b02f12ba66138e2894033b748e98e6c89ab13ac26a8a0095130ed48264a2f994e29c464143b980ee10741dc49b7a1ae0a4a1d7c3af1979251636593df08891f4e2ea88368197032c099894508b64ddc57e40cb95da28bc3e980cb136e2a2457f8133128a114457a85d51fee2bdc6128b0115f2149c1de8afb15c7102ca084a8995fe26dc18c8aec945f2bf4099845b12891f4e578813308ae2512099c28d02650e16544831313450cc60f992bf1b7a0b840838022826733dc1488afd0266113c57a413399da2bc44db8cd507aa04cc188831315c618d47f9890306162c0441a829515d20cc482d8a2e826733541488afd0dd226dc0f483850f2e1e6c39687df19fa2be426c9421184a044c2909049145e49643e98b0102662bea67ec4f127a133de66a829115fa1ba44db81e915fe0c6467b8cfd070a1e6c3ef80cb0a022be4068905b077a4c3c517942315f533f657a8291089e2bf267bcaf119db0a4422a8afc99ab0a345764c65a33a013c92e4c5d8ff233fa62dcdf31e153166142829298af3afc6c48e73195a3af48ab8eb4988f21eca2689109883084c9cd41db85aa076a61ecfe91a9d30ee10991610062319261ccc7d1baa31ba2efc5df290530c6149831d290130be8b0802b230530b62ea9444897312e427b4c27884a345a60fceab0721017e02f8d68983b017c62b41a580be069260dc05f27a50f9602f83e490d7017c4354c1780be487a549c05f1525076602f81d888c3017c230433d80be0cf250cc05f14310d0602f8340836f017c0db447b80be11ea30bc05f0c2d303602f93f69807017c9254bfd80be344228ac05f0a292fe602f8de497eb017c72a4be780be517a0d0c05f03412f7602f8d0097b7017c7f548f780be23da463c05f118d105e02f8416820f017c083419b80be066a33ec05f0cf91dc602f877097af017c99d4bd580be33da5e2c05f212d170602f85c0965f017c93d4ab580be3d6a557c05f20a128ee02f907c8327017c0c9465980be1962467c05f119d287602f8f3c8923017c24844ad80be12b202bc05f00ad281e02f943893b7017c91e489580be4b1a2ffc05f0bfd1d5e02f930c8e73017c96646d580be44da04bc05f012d16ce02f87568213017c084459180be3db21abc05f0da9077602f81dc8677017c67e428782b22252140c9651566026452b420580be2872045c05f03224afc0ce805680b3017c0428739040a337c11e8f7904aa15c419d866d04660164045816105021242045cf790ae2301c1ab808b05b90a0602f8739040a337c0428255050250eca1c8f790ae215ac11e833b0cda45342c8823300b20a1c73b459187fa377219dcf790ae2021412a943b05020cec1b1835726c220d4a1581cb03ae16ca1abc05f046649ac0768bfe840b1ce41028fc506ae21f411a847f1ff2270c88a447f810a0a340759090867f0cfc23f814519a9081602f8235010a0a0439c82052872195c2e3812b28b616aa1abc05f0b2208d404282810e7208146ee835728720fcc2e38db086af164401e8f391bba44cc39c8619040a3f141fe83571d1249221abd133010a0b1c16d82d713b60d5c4118de711ca2dcc2708ab493b7164479c8f68938705849c54739810a46145f0914704b2337c10b82d70e72058462e493f87e610ca411c8230a5214cc29c8bc48d9b127c36648139476204a44ec1e920fd204e202807980f22aba3dfd22d24aa0a5430482e08ed70c6497546698c36188c2bf42ad80220ab499444e989d219a2389d3811c39)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ff432f860a86830f7c1a087d525ee2e2228dc1af035204d41e9833f06460d0475a85591d710d0690b8b9526290cfe4df833f04720b341b1834122290cfe97b84e91d6904d636b82910da20f7c231908313d20b3416b82910da20314043903b047a1afc1478bcd1f2e21bc75a89bf05860c2c0fb813503a2466c1a4833f0a36218a4f4c3df16c635cc37882cd173627a418c8a288daf0a4406286d1010e40ec1a5847d1ae61b5c37786f107be2e744b28b9b16c607bc7bb84510f362e243ef840b172e149c5e68f4e95fb021486f833d23292a4e31a898694eb32247d18cc494e7353c09893c094d313cc3ea4a678dca1b8455541898db60622224c1130a4205fc2244a63a42a3aaa530c14d1fc202140c8819d0a0a008c5dd827f0b2129562068f3a9493024c8254a418eda3d84175912d000e1902519cedd14274ef470049bb828e126c1f88afc8f030fc43c0473b8c9a162213cc73b0ed209e24dcc45b14b526c61fc8f69229926be5728455132925f622d8ba886030c0411e47bf8f7e3ad24b9cb1b089e2c7a474d05313cd03ce07986f4918f06b42ab46f38072290201bc037006a479a331ccfb1ace09846bc41b3a57e06ca04bc3cf012e25ca15acebd142232b20d2c1b905de29d20ccc0ab114e2f12083c6630de502ee00589b1118e06640d280bb282a40642b58f9d03ae110a05dc9af118e041c4d8803f0f6e002c0cc81a5224e15ac2b68323063a3e748e780bb08f20ad45f482e0856b0ad4474897c8177049405d8442918f041c01f87b700b600fc4d888c703ae26e2248d4610921041e083814d007e449c2b581991f3a002c7ef87b713620b9c0928dde820f3f7c4d8803f0352068c46381d7224e1edc2b6836305c6041c15a82e305fe08f24d8c0bf135f0664005867a8adf045c6d940bb81d6020405d41a58332153c0cc8f7f0ad63e7401f87b7001606bc2a6880b0881066601f800b13621edc7bf856f135e06640d280eb015612b445084f5088e016c64541a5936200fc4dc81d7034926e6368948920b126be05f803f13622c244d8803f1efe461c07680eb0ade3e0410289af143a008c0439430935f00fc3db8fdf135d26c64d8800b224e15b44dc86d1214126e60b180eb01da08149928f56936300fc61180bf01824adc8db80eb01da020c72c8dc70c020812463cb2f0346231a3e5cc7d030233a2005c3f320b20fcc00580978baa420c04b400b8f9626c41f9800b1e46336c9d28df522c21d3438d8d4b075a00944dc8e6304c201d44b480dd014605c460e85bb087a29ca4dcc3f3274a1f2c1d6800f00160eac2b58f2319b637d48b087451ec20964137827d00c638ca4d8c3f30eca1f2c9cf89b113723c9c66d93a51bea162c6a580311b5212840bf88b505321d34004871b01c6109c05249b987e6002a4d8c7cb07e6002c78f47cb87e612cc3e54517811e145c02849af80b608f24c7c2911eea15bc01f91b10da237dc9c4434f869e3bca1abc02f0052319a195c357065524ae77883088da300fc3684811a09e3dcc06b478d8e121a8e7b0876d17be42ea199c157038e1e34199469d886e35240f145d18402174230dc3ef18c917a61b28bf0806700cc016803918c1141e01d85912949080e216803f010e01742d48203236e02f40af80ed01a20a3452544919fbe0b9c80c85690ad615b4841828f047a12448bc823312fa0054408449185ce118c27d83f300820b7c148809f047a213417f8be9092203540d044919e8e3e4222ec1ed03ce26721abc9bb06322c12195cb0b1689056e0ad8506827304e4188861f120a0da4509415d8c3e4d5209cc311065604e42a58369267a41dc8d188c1015e3d340dc830b0592117209cc36902720cac2f4815c832b22dc904415d862251dc89d911482730da40a6832b062204e40ae8305032a4c2c1834305833202c405588a709590656188832b027202441b4823505be0b7434e86a3032a0d5c18281b682bb0c44195813906d2053404882a302ba124430d82ff12561a743518356925708d492b8e910341186e1958369029a0c4409c82a302ba12440f99309061912460f98369151e0b24a16415d833202c405592db114e124209cc369029a07cc0ae935f20ee186c95d8139061a0c2c16481b9126602c45494139829a04e497a44c9845a1322399cb2f026a4b6a195c73306d224ac2a5898f06560a4a4c7c733051a5212495c7330e7b22e4227888e8e670a449df86ef218518fe4dc89af1361144e29889f48953055c12084a889fb422439e41e39492263c0f184fd14c60dcc53044fd8a26295422b84fd052224aa289c1e314d224ac524898f063213b422d8c2514ce0ef4a08851315fe28ca289c3bd0baa18fc39982ed16ba144c377835695ff29a44958a4903c6263c9a38797101a0c642768c25025a49549ab84a114c129a60f1829114ce1b844c793e31492024457f41e3a682263c0f183111602299c5348a491f7211543cb8a550f922d1c1908a3307fa0ed41de8c08968f2d1c49581e314d229ae330805a83c72c04533934108b624ac524898f1602299c5358a3306263ee422a8a550f2e1f240968a69184a44f40f18cb707fa4f8c1da8c09a09a298a0f1c4f114c2298c24481e2968f2c0422d8a6694d72924534898f14c23fcc202945714d52d0620885ca96034ddc5344aff83d20c64604879b0fbe) (ReplayFast.packedGroup 6 0x38847098d6f02fa03dc0a28efc8ba3118c14885e30c1219342c1941d191e009c07183ef12d623642da8e2d0fe60fcc3888b771c6d0ad611d82350bc618dc15a82db1d7a386475f846119590ad62f18235047618dc43e828f211a362401782170432174433f82b48d0703dc2f7929a856b3afc15a8e188cff420c23185dd05ae0b1c5f0912f0af6095c78486490cee3a4c40981a71485192691a8eb48c6f177411d8d308bbb17745ba4603a34623022eec6030bba0a440d5887d0da210c449993888c071774057823b007a0a4404f82d706c60afc43e8593046a0a3c2319069283a2134301863710da3ad431f887b0656244422b82411cca39147348d211c1918de04f88a1105e3d92301c87d05221b4483394108bbb00f4148904f017e2ffc2ba4449812611222bec1cd143515d62ea893487730f641dc4079964201e2010c011004115ce2c18b3e888f1b0422343f78ad20fda2b7c6370c05035e00780d6846315d4118456d807222ba156c01b055915060f4876a8033005c00c451585aa0b5c6dd444da46a1132289c09d0f8d135e20c8eda897f1614324437d801a0df2257cc0d03b912461a58ca088d705346bf4461804e2842145c2a10515111e3658460836f06dc8e243f78ae6407219dc51506750f960eb83e487a3216ca3d41c185420c1a0c3c84f0265058e4be896a826b1114365903e80e3070414881870ab21484223816303e612440389387026a0f4443388eb11c614ec47043d183e6015c290940b10d603443fe84f317aa51241e880ff07be29a45c443d1a5b6426a09ac5730ada15f43428aae80e314842ac81870382111c248816303e6502c43586cb0bba3d5c81f8071026a11ac279944907a20fda09ac1f301a221ac2908c0317aa286409e8135213512460b1886b03e603447ac81090922489c9c386c50bba1ac42578c0317aa04f409a8fae895f15b42be93991189124625f900900e1111e0e08291088e14dc2259496888f070414881e311ba14cc9ac41c192d217547fb81c108ae11441fbcb930a622e220e0c1c10a6a112c4b641c192ee14c44b7418783820a440c3844b08aa12ba0e0c1870896115c4b8852312dd061e0c38b8d0a462e220c3c451089e14944b382911745053e3ed87d90e5a19fc0a781c1030d0eb606883bd205a40ac1fb91b726150a5e1d789fb052e27fc4ec83ad03c6407c1ae8fe308aa13344f383fd077a135a1d6c29713fe27641d68447047e27641d789fb218a116c3ca89170eba07cc06880ef012609ac4d044478a8207cc7d7809311fe276414b89ff075e27ec22389b513420d6c3ad8251139e1e543fb890713f20d8c40f4447851a150214bc29713ce0ebc22a89fa852f0ebc4fd8491088e27f44d083af13f6276428981e3237a1e6c3ef829713e9144e2b785128b4f51bc3fe456f8c1204e422389fd012205e44ec88ff187e18a49f189f68a2721941b4809103e603447d787b3016202ac0af8330888f144c30f81e313b226841ac8541088e273c34186ed0d5614847f184cd00b619aa2a0c3af2671111e22385138c3e04e437683af10ca27d41b489d90d5e27e42918c2509ae19f499c449188b6245a223c1e313ea14cc1d789fb10ca26841a9845b122e19f426b8fe313b10ebe2238311075e27644fa888b092227fc29883ad1fc512462238311075e222c4fa89d90272078c80189a0888f17547fb89d90922111c612449182f2135c3e983ae888f144c4ff43af8522245c22b89e6836705cc0bc83af1d6a06cc0b983fd1996486a1d7cfdf03660a440b980bb012e13d425283af0696111c2a082890921150655f89a1154635cc48486ef158d124667881d31dce22042a08468888f0ebc0b984fb15f213d41479019058215a47c2897f04650ebe7ef83af008240542488e5c875f05cc7ef82e70b1e42349f743ab8082305a0d9c28f15f2453411a800b052205cc0d984e9131e1f0c75a926924364aa422b92ff127506ce6b986ef0d8a118c1478af9229a08d400585e30dfe05cc0bc942f115606cc1d3884d26d603547ca92fe836740643d59127001e4bfc954825917c2488a0b9c1b30cd640549419127196e4dd47ef817319be0a3471181d3267105ce0d9928326f63f7c11e8cb726ea4534a3b81b325064dec7ef823d229a19ac80a87b7001e449c9e0930b106a4eac12a8a3d05863aac6c88173103628ac4d041b387563f7c00581b31916435c993823d270e50ac3d985a683674c9c00580bb0b1e40543db800d001e527499386191dd2187c503934f0365074e2349319028a198a0d9d32d2672111c22081d3039a4f7c0d981e316ba15ba1d6c35b13410eae560939119164e943b2800b07560eb42b6801115fe0ebc3788ac4875f4d747ea83ae95ff2e2426682e706963ef43768b9320222d82562d38712d12b069c8866a93d340f468948ab95462b145608abf06e626823eac08525951c0e6378c8904ca32e206bc01b010a035a36bc63111563902130cd5704c239aa118c5690ae208c49f446bfa7b23ad232fce0927f6366c24d8f028c17182c01580271a1d182e30580311911182e9148c60806700cc3818c85004e341a28dd45b025513063768e50868330945b6433f8ec61e142544135835e068c0cb940b035e068c0cb81a9026a146c21f8057155e13045e2843d097e145c1a083df067d0d061a08c4900b6)) (q (ReplayFast.packedGroup 6 0x23c4063821f0e0a03ec09081e31b7212a4074815502b22d4c032870117621dcc3919397059a507c9f681471b7504860b8829706462ed418e8b2516de0c44067896f03ce2a7c3cb8777245a0dbc0968793018e1c1407d90e5043e2034396862b0dca08ec55f8615171223b447884ed21aa194c8ed886900ca160c1de812105320a241218dc88a030ef4179c5ed07f9033e28081e305222ecc0678bb50dc20a5c30a8b8901ba2afc5b78db9063246f43cb880d05e62ebc6cb9351099e0d0430483b5263a0fe402d8fdf1bb50bce30a8b8905e6510c5db42f385222ecc55f850103c62dbc8de879b0fbe0a5c06782f3176914060678bb516de0a5c1488bb30c2a2e24477850121362ebc05580b11142169a067c61517121a8c84d80b10d5e016c33080ce8d5f18545c4909b03e603445b7829705222ecc477817307fe0fe426684f1076a0f045d792db275a2c941898b5b20991a8e5b782910c2a2e245d98abf03c636e48de87970f920c8c0b983ff07f2133427883b51fc62ebc8268b251fe62d7230ac61508aa2eca30ac2910c29181e5a8836a8843108476f453f85d61a8c3be4441885a110228cc7310a7e0264939446d8a4e362a138c6d903be0bcc2768270868307a46f08a9e848b0a3c06541eb8c5e181a06cc4ed16da0c643218341173a297c0f5896d175a27cc5b6934709da1e5c3cd87c90fbe03647828ba683d72eb45ce89f303d61f8c3ce934716d907ae0f586e309be156c0388523016a09145d340d98dc607ac2ad852100e223ac22d8bab202e102c06c80d52142146412283b5016e491c011846d17410e161c28aa48d57107444b466d884a2a5a332c45708aa247a0b5c1dd021205aa313cb29164d14be43d844c82633904098866a8a4b2ea418c8b6889a726fc22a88b887230a4439e437392f224b2091c3731586048c565853d02e21aaa091caab080a0dcc561852f02722b6c2928acb080a14bc09c8adb02462b6418889a906262a341178a9b06a20e4456884d31fc508be1b192fd05424a641178f410d161de2297c373158614bc358412382461012292c53b1595048e555862715b604e41b98ac313520e4456893470d621e5c29287c915aa048c879462793520dcc56186ff25590dce565862713520e4456883731555189e56c8713155626a4313876b06961994358831102720c4c56d8a8d06a218d454d91a30cda253c15682170d963b0a332c76b06961c4c3ad8ad50cca1bb430f86ae8ed72aac37589a903d63d443cd87df0ed62b547828aca8ed72aac1c88ad1135213647f1871320be19963328ada8e271014355853315951aae555839115a226a426c8fe30d561ac2387c71326550e461c889a88ccb14c456543918e1e07ac3328ad90722388c565876b0dfe203a3b5c5310a462b6c82f8ad487230e4455545a7a0b64f1c1de878310d514be2978aca8723199456c92e901ba4d1c3cb872d0eee20341c883cf0e4a2a3438786270b4d1c9618c812d031a495444e90e5295e21a21c8c3910e1d1996387866507221c923adc52315951c9633285c48723416c1c8466589e24d3456584f10c66212c33283110c3e2b6c29886b115551c3e2028aab159613848f08fff06220c4c54d926915191bfe3f1879d268e2aaa358cc25159613844d446ab95562b9494686ab24a62352355c1d113520c641898ad9106a2a32342c67f0c9a33ac0a28db68cff36ec0a28cee8c8f055c27e4641a08245b481c463788164f1a2d6cfd508ee16b22f9c03f0faa2ee41a445ed81760fe22e8cc51035e2312091c45f1eb1022e19182d300b608ec2e88123035205342f685f301160ff22f9c5d1010a51f22f6cbcd0bda06a40a6808b051245442e245ed815e25a22e8c5d10246118ca2881a9029a00ec04583948ba3048c191886d063a049416981a9052206ac15d8191033a33d4841828f068a2eec8a885d103ba531443a8ccb152a2aec5598aa121722af22e8c1250352053401d8df68247048c19184f4824700ec0d48123029a228405780bb192e0712091c1910076048c0ce81dd020a06a40a68df682470644256819d03ba06a40a685d109961b0c36785f1024517460ce8739056b06a40a6808a84c317ec60d410f84c237f2052cd21194501a68718cf31d69002611a887d056a00240348219042e3d942ee85e318de0f3c0528cfb1a2e0514014804d00da3adc38485831ec2357432082c72895029616d82c528b901a62ee8d5880130ad48468219042e08ec43e8235052246642e8800900d2009c02680e307de01ac3848f6117a60ba4488406980d217742f180a5021e17b46778c7d058e44bc017817d1946336c17585f30ede3edc66884830cee338a2f6cd91197600bc163912f193a32cc175876f26ce32c43b986770e4e3fc465a45afa716204a087c2db19dd02962ce864d0b0616bc3f68a41014a0b1465140a58b0616bc3f887eb0c120b8463e85ed19b632e4302810f069e06e48d387aa80d3178c16a82d7057e01a4677859d0bc619342c185af0fda29046514069804e0134071846107de36ec74280a500d5002611a887d04760ad42e8919908c60a4467580e300123b7416a82bf1b6e3a0c03480a581ee0bac3c64009801236dc162830912210026013814502fa01a4387870d0e4a1c6408c80090c8e02922e8ce3b0ba238fc64782d7058e0b6c01380e307de) (ReplayFast.packedGroup 6 0x2e94484833f1012295a372c291175242fc3728ba5219a2aea372c0d1261e30ac36786c50d9602448d1861710122eb47c28a5d052a294234dc67303e227c44e6869b11d21cc44f980911856218a34dc9f10ce607c4a298bd908a2486c84191ed10c620244c4944f179a40044c64673851a514c22d828f25bd0dbe137835b0b9e1b9418c836f1ea21ffc3c987950c9a1f943fb869b0ce61484a5b89ec8e630c6414889ef051a232486791ec8443088410693bb00623502395c0e3186d1c9627d87be8e47208c1b588131c3d1c563bd831914ed1c4e4a889610626248a332c66517b11ab61f986ac8b170b7ca4d82dc8937162c6e6419b956a066c2a84497892e331c63b849b19811c165c784a31ebd125e24b8ce48e0347d423b90b51fa916866a482970b422d8453686ff80e23f8a2d0cd490dfe32f4148886725de034422285d90b4249fc14b8291177a0c6490846ff8dc6043237ccb9f09f23ad2375c23f04d51b8e166805a8dbb0b5c34283c3997a0f0a36cc4e114f10f0e11a82bf05ae52643e88cd707864c5c79b932f1b6d0f0e66b9499005a073c1e18e2c8a1b41ac02d44798a1a11e2358c23506111abe3748a6715591ab611e86ad0b523da411940fd81fa20e2356c05d07f91a8e0d68c1480b32f845eb80588cfb322c9ae8bf88ca73da44154637a7ca313230ac09301c611a2309cd31084e3ae22fac035207917b61918a728b4f0c4c51c45478b0e20c42b1861287bb0f746174543851a45322a0c5c9216d14e607b86f889e715dc2fb85fb0af5131e89786250bea131a26cc03f0179133e8808b16898311a497f814b26310e0e8a88f7911350dde8a8911911350d7600280a6865f381c6c842a79a8a13d20f7c08726f900de01b8d6083db44bc27a8be1059d070e5e288f70d6504ce66e8cc48197116c010c1331792032c537802112f6048c04c8b7b050e2f0c34086eb06b23ddc3cd873703861bb430f86ad06ca2d6492884c100c904ce0e180cb14de1a3c0998b7a838728145e3802112f6115c5cc8b7b15ee0a4c9a48bbe826b13cc75a40cb804225ec0f78bc916f6114422b8065173228140f680cb177e0cbc61285210385032e010897b08ae2e642288065026a2dec0f78bc9025e136406581ed2842044c61285210a4e24cc2a18bc283db00845bd81ed12f5032e010897b0e561cb43e287db019611b45e141ef804225ec22b8b99027228145bd82931f320cbc3cb87c9004225ec9a490d7177e0ed457b904d178e3fcc5964135804225ec22b8b9908a2019409a8bc90a960d9c88a829303de08e49a484f50c3e1b1a09aca05069600845bd832f12f6115c5cc845100ca048c1c184cf0f2e148429387c9178612a420590a1177e04d4097895483df0084502813906ce445419782391d69070e29384a9178504ce5e486dd004225ec1ae81330f363dda099c5390fbe4014010897b08ae2e6447d82a71415032e3ed802112f607bc819840b01960dd4063871502a640dc5e4882d1b1629bc2908135095242844aa8bbe80432b2c0e18b7b0a820ddc1e78a0501ba3e643cb872d0eee20340108bc906d2124c5e3920b0e4a2cb418e8132804300840328a0506b614d41978f9a8a83070c5bd8a6f004201942a08a0b1b951506537802100ca14dca0683ad06ef2e64010844b00c900861bb81f3016a15042a38e0b11f600840938df70a87102c09a43778a82048c5028b7b03d229bc1bb8bc904a21e6c3ef854310590dde1bb85408a87281450584eb0c6e2e622a0c12316f6281447d8bc320b629bc1ac85410a523f8c505920b09d619f45cc4541978629bc5bd812306b228140f48e4f1791133e1978fe28387070c7a544a9877a102c8504377812230aa197d20b141613ac5cc88fb054f527441b4133854e09bc099897b140a079c5bd837714de04e4a39832f1f322efc2a18bc686ef28142548b5906ee49a493044a9854e048c5bd835909521e6c39b826f026625ec04c828724a22f0c8198064854f2dec1498a0501223fcc5e3831923fe0a9c75a44a9940a15047f98bc686ef494c1b28a0516f6074441a8bc706321b940b4816505420c7426488b724d20b745df811309b60dda13ac5972209070e502831102662dec0918319178e070c13a84a914dd09d65028319178e07a4188822f02722d645e4834d048209443c987630f0a09d493a821d052a4eba0e1ca0516f60c645e381e9024604cc18881c3095229bc117813916b22f241a682410cea432412844a982462dec50281e902663fcc5e482510f361e4c3ef878520da2d649348a0b105907b60f680dd06223d2c5028319178e0a4c197c635044e0a948ef8123275e075c14a82a116b20d342308ff3128e2f2411f832f04a111868f483d4868340f470d42459a0a27a469c421f9aa2342481e8d1482ab192c3c0412187c619b207dc5311f7503a6376941a80cb033c9968b6f00ca06cc30a8b8901d24e745d740e980ca03a48cc8bb481d303a418c829681d3033c4b781ed00ca06cc30a8b89153e1e5c87c829680cb178c067896f0c2a2e24188832304760c7414b8b6f176a2c940f386e5153e1e5c3968777101a43940748baf099e0d04821935108c20ed4032903d05e6343a074c245052e0c8c5da831d164a2dbc18880cf12de079c54f87970eee48b414a90e50f261e143b1880d025a1b941b78abf11da))) (q (q (ReplayFast.packedGroup 6 0x7045818fa483830c440cd8201293a159c2068c05185608d406885bb261606dc05281c1241a3474763842b1db107066028201293a085c10c83f70e1e46842a8812b18ea0aac391419b8b760804148819b10f622e414682190c7e134c22780d12136223c397870f0aee0704947832b04ae0d4c47941c189a60a4410c88b9089e223c84d872f046a4c2c13d86e70b7608241a582d5057e070445b90351c960ef411f886d03623fbc13487d88383134c14880d1040222e4227888f0e1e426c39783f7051a16ec985801b022242447cf85fd0c0211c423782b3036221b487e900d0a66400c55a918b1379066e188930b0522066c11a830723ea070404182c5057e2e7c27c813b135e3b42163c235105222da0cdc3112616080411a821911b620a42ec9447270d029618885bb261608041cb82350336029410c81b7071e21ec1868307038220a446d82c7151e18a48f6944707f10e3e2dd930b036e10141488123072e0c44a1485a104c70c441ff83f909e2301426683b509de20b43ed87e30f921e74820899d154e2a0c54584b081d3426c21b843b087a10346158fa5071e03a20cdc23503360f8c1f08c6d084a0e5c16a82d7057e179a0cdc23b072e4c2c131819b285248fc041419b872e08ec131819b09a60b5c1c9419b872e08ec13183ff09ea4c2c13d909b051a0e5c1fc823b04c616ec10082d7191624142b393dd21161b1c16a819b04320afc6c98111288d098e8fa939d0b760804269909b051a18cca4e82d7057e39042b3890524ce0daa0cdc47708e616ec98593dd22ea14249a283490aee17f400d90b320b60344806819a821b0e5c9f08562814b08ec1cb828d046a12bc1e7810d04c616140528563a246149606e8cad24063862131c39701ba4fcc6758e3b1ab2480c1318e991cda0b6c9ee813b1b6e05f434e40a5847608d425783cf021a1494647823b051a08d425783cf021a14942b182db058a02946774563872e04ec63e8c6f04c605f464d93dd0d3914962c280dd005a158c0e785250cda0bac9db82c71a45158e2c280dd184e1f847d491d90f4a051400287eb1ade0b6c71f864d189e158c3088d1706be1c72086c397021912be11a823b072e12bc086c10d1dba16142f488591cea32e22f4cca51a4a19b470a44af84764c2c2578f090c5a1a0468e80830bd22652340c3e30ce70f84675462d8b764c2c0db44af851a0e5c2dd930b27ba352421b862d03c607cc8e282c5095d18b621b829106b24bba314c36b102604322f3cc9f1ebe18b45c745e5881a4f2a29fc0f70a7d173e015915b0ac624922e3c0051079017e01d805f114e28ea2d2d2bf2569168622a8ee08a1f143c50344d38522134a2cfc14d05f2357c9574525a1962f4a26ec0b10331136e41480b5015a02cc481898703ba0c1c0e086c3113e464a26aca5f0d664b5430f8bcd1da512464dc8928879b00ec5304375852250f42288b7d075d0cfe75a931923e50cb600493188613137426a87a084f30d2c4098b73129e2bbc88e41bf852240ec699940e832b027c72c903f17fd06467f0808b047905a60458c0682cb313421d8064825f09f48a54083846226fc18888c923da0dbc2e784db037e4c8c09c808303220cfc17489d7148e077c59d824102ae04bc14a832d0f121e2c3e4876904ee08742cf91f5248e2d92097c2411f0a13245b2812f02ca031c4ab8091270e1f0c1e685a5061105961ba8278810706fc99189bf06220a843dd8365257613240e8816902ca41dc0418194837f0dbc11891ed09b623240df89bf0bce0cfc4eb8b3b25321f7452341bf846226fc18886c90d9606fc15085e486df056c96f41bf91920dd48f6867102b626fc188836f032206fc29283190b9e1b8459d82410bce4c8c3408b67208e1e2c3c387690fd2220c314821d23ea2d920dfcb6b17522bcc0df8b4e86df275c4f781bf139906464ca81391381020e18889bf01060b14044c235060d020e4df831106de4c9c044803b095a03b407580831926064408090d30c06008c367863d045a234461581c117b50226044849123d9136e19f8b6a892326fc1888eab05820cfc7c289d709ee1302044c36f046226fc9ee84db0b7602240f984910ad6315412c4491a7fe4e146a4921a81134f7404488950ad6171c1509299270a4ffc24885a089b703ac039436f8462056c1494355916e0b14264429b84320b149f4428b916e0afc2644231937e0c44113815b051a08c488a836325f908c64df828d03ea0c44a39822705160a8497e829b04620c2455786cf02b622c2145d11502b70cfc148895702b6114490d415b86aa0a444df8311067e2dac4ab89d716ca079c26d812f179e0a3c2ea88c92106118c7fb8375018e47b45b6828b148e202494c8b6715da2cec4e0815a85171d4c7bd8b3b16ce0a2c5714355867e17544df927116760a444ab8b6b1fee2db48f6867506aa370ca27433f937e0c4419f82a10dca0c641b7869b17b10dbe37289bf06220cfc934831913d618a415084c90ce623240f8829111d227bc8f680d106de3c644f9840d15b91b964df8311067e0a842649269173e19cc3728291175247b485f80d11e324f7420587e7174a21145d646e58542058c34dc5d508c61796145934b06150cfe33988c9179e26fc188869b06322d3c372945302c6114406385d52436420c8f68ff7138217948668bad0f26) (ReplayFast.packedGroup 6 0x30aa074c0e901ea08f207dc2651a8503d607a8eab0b760a3402d92a927ba0af41a286cb0acd03d698585bb036e101407480dd00b60b4c07a8cf11dd608343a6871125f204246b780fb18f904260be8d7118de03ee02683ef00d503d676e8d911ae232e46f183ef141903be409844c81d303d42a1831d01ea150c98585bb036e0a44074828d01de20ac3e182a125520c0c4d784fb1a363b448f68eb481df0a34074930b01ea150c92685bb0b5206dc0a69303014a0fcc2c7857f0c4a494c06893cb25520ef438784111d5647cc80c854f103503a698585bb036e03d42d48543106a0a349268291029a03a4a4e8567255203ec2bf812b01de165207dc40d183d03a698585bb036e03d42d48543106a3fcc4098edd051a0c7c32182e901ba0f3c0748d3f1bc60b24678862704261d343a587110efe01bc18d8ca481d30f3c98585bb036e05341f980e910b24aa42ab8b5d1d56277207ac5bb047203ec07a930b036e05341fc83fd014a042427a93e3278e4d3c2fc93828213053408640fb821208e40a680fb021b52749c340fba61616ec0db80dd0512134c07d4109847203d4985814d249a4d3a07dcdc507ae12aa07ac23901f603d40848621197a020c51441098b2a03ee98585bb036e163c052858f00b503d698585bb036e0fe42c7805b011103be31080a5929a0b9a044c3f9074e0e8c3db8e5c805f029416b8089005e02441b283690d76080401e823b01220864146911901ea427407740f5920a1b1c9208d9281df08ec2f684d30e49029611a823b005e0afc16b82d51f5e0864077819b014a190c989862f01ea03ec66283ef293103ee6618d991cf2389c0a2853e81eb07341008fdf0e1e429a077c219042e0afc16b82d5005e037408680ef1a7e03d436340ef85ae0b5415f80ef18ad03d61d990a720ce04446558ea71ab21aac75140ef821a037483384f5094a34c475e8cad290e3a92044c23b046a02240758201007a066407682d7057e136c93280c1010e08644954089a6160afc044402f851a03d406880ef03e60b5c2dd802f0476066c6458905214a43f207ac2bf01d600f40178291040203d4192836b016a06640a1829714ca03d4192836b016a050c07681af007a03ac1008199005e223c47f82d7047619ac26682970c8608d416a81970212045433a80ab02e203741a584550dba19fc07d87d1293216cc5668c9482870a440a18149889e048a0a1c201005e0b5c01e80eb01da0b5407a832506d606bc0cb81090156050c2d9818704de09048348d791936063c0a28e468287042401e80eb0402066405a817105aa00bc11d80dd197a0bcc4df86430785045605580b5012613bc08a85b3197a0bcc59141158522061c4278d3681eb03ac01e802f05220d2c104820101ea02d41b18199022a2d5c2278b5e822b02d40a48093022a0c4c0a18a8082930a445a1844f1679050e0f486df20450456049829113a2272c4cd86db22b903d616b8093005e08ec148834b04120dac0b681d1022a03d40a1847f0c0e43f41318671120a1cbc45c86db04da1d7c41087990d32410429689de82870a444f284ef142a265c4e491bd062a1e5450b875d120a4a7c13340f582da04540e880eb01ea0a34039802f05560b5c049823b0696181c87e8143120a06140ac84b6822b074401e823b0402240c93290fd0d921ac207ac0f50c0e36ac9e68c2a81eb00bc148811501ea2bec0ac8b8106262cca07ac115037a0b5c049802f0696082436d81df028a03d42029023029103d607a8145022e05644e2827a83bf0b540ef802e822b0b5416b8093005e0d2c08a416d86d60b5401e82d7012600bc11d834b04120804256815302da174c13484c9022b04540efc5151b6e31f46be83ef1a4208d46b74185841213bc15581df030a1cd43af826c822b04540a182ab8b4e294a0a1c117115904560a282090286052408a81170d0a09ee6518ceb19de4fb42c18f6a829328c465182eb046a323a0a1c14902861b7c4399023080909a6148826913c228544c993fd141d09a6131826913ca265c374877b0ac909a636d826d0ebe20843cc826913164c044ef42698db64b747a84263880a269c4ce93fd135900be11d82d7005e3afa084c593016a449a017c109046a00bc15f82d505ae037475e81119b1232b462b802907e6186c752402f821200bc16a8d89057e4e9405a836b064a3af406e8e19195a39cc1f78029009a1a0a017d30b05ae08d416a82bf051a362408893dd04c60dac1928ebf1a6238646568e731d5200bc0fd804d01ee4fb41c586fc84c707cc1b188948223042402182bf05aa0b5c2dd930b0402098c1b581f3141222140888fdf00f6106462b90a7079e08d41f985d684c704240218593057e0b5411a82d70b76080487883490d921b2c2d58c6918ad0426084810da42208d40868e9e821303ac06e80ed051a0b5411a81091d3e3af470c93c5195904266c482d71b0231fc35f81af0212111c23c85771ef2181c8458bf308e901e6146819b040201e49ee81c1a93a159a03cc0d10b764c2c0db819b062208040e08269293a235c9c3856708aa3b84602826307ee4e545678fdf07e610ac63a8e4900f23b3a134c1c10b764c2c0db8404838316ec98581b704d22bec22a844f0382078a134c19b014a09a47ef8311180a3b1c1af8d4301422caa134c19b0b764c2c0db8311180a)) (q (ReplayFast.packedGroup 6 0x3b404183fd294a150c17f873881e706ec70240d98bc6161c2d887f50e9e488482e8c7c818f02bc0fa87388137002400fd377037a026c0b6801f04720a3c04d8187037a4ddc0ad85e306c60b2c1668cf125523b9c234888d0cc61a2402681fb207a3adc2858c2911961d4464081e70486090406387ed169e22fc079401f8136061c0de828f01b24ddc0ad832d22364f741b1885104ae09540ae856b003e21e204dc18701b2026c0de835b21060a3c9bb815b03163b740c6823d194a383c6e7916122321d1494c86f7233a23d20c6c0d9013606f41ad818b1dba024c0c3937702b61b7c1bf87950eba08e40458d910dd6178c8b38b8b005240f46f1418b830e06f414780d926ee056c1b181af035244640e881d50316082c01580351b12063463941d581b206f404993770136056c36f835b20420dfa0c6d3770136056c36f835b06fe1e6c3ef8797101a1cb414782910bc60c740ae81d5031a09044a98b4f09da35cc23690ab169506365798ae109da09cc44e850b031907564d982411399057604d85e302ba0eba0e8c36301260a3c04d82910bc610640ae81f11366245435c89cc8317061c0d781a30352065c0b893770136056c06c86df037a0d6c1bf8797101a118c84185e311ce0a44792818b047a3ae46c48e9f143a06cc01f86d1015e213472c802303a203c42988fd883173c940c381af032e4ddc04d815b01b21b7c0de835b06fe1e5c40690830522178c18e8239059a31043a386fb031640f479a81d10a3a13ec3688bcd1de907462938559163a06345d2418b830e06bc148809b03e20a3c1b1937702b6036436f81bd06b60dfc3cb87770f26420c714803f0da206544318e3b0bc61a242d885b50b32165c8729105160d061e9bb809b02b6036436f81bd06b60dfc3ca875d051e0a442f181d10472062c11f8187012602fc7f08f7322321f541338419004a0c9430e8f251f1a1d143b681d5059a0adc50f903d1ad638448e18e2a83ab178c1a08edc830f0364147818b27ba08fc0e8823926ee026c0ad86df037a0d6c1bf87950eba1e6c3ef85e303aa099c0c39377037a026c0ad80d90dbe0d6c1bf879b0fbe0a3c0c593dd03aa07441658cf10472178c0ef84fb043d077e9bb8bcc83ab0a444238963087214840ef809903a9077e48a84ed1a15062e0e882390522026c0f8937702b6036436f81bd06b60dfc3cd87370fbe420c34785e303be3aac7738469111a0b34165818b0d1233c4a3641df83a208e4148809b03e24ddc0ad80d90dbe06f41ad837f0f361cdc3ef90830d1e178c049818b1dba459c5c590711bc5062e89290af0cb648340a9818b03ab075468541d1a6ee056c06c81bd051e1a3c14886f9047a074498c8e0f17fe02fc1b5841924e245349628055088210bc2058899134907460de823d26ee026c0ad80d906b60a3c34793dd1d260dac19a8653051106f604d80d926ee2aec4cf81bd080a4aac55941bd81360a4449c86df26ee056c42f879b0fbe420c4cf8abb1272138c956846d107e202455b416d89f64f2206cd377211a2eb406c89f2813742340b68a470522255c0de8b6101362db49bb815b017e074469841bd954242340b68a4716da4ddc5b5800903be06f418e82b7161a09c44eb41bd83be0a540b6908d26ee056c1478009037a233420c8a4716da2dac0f4836b05422c3487589d683d30a447078dcf0faa1ef20efc28f001206f4841841903ee077c2c581e883ef4234575800902da2db49bb8b6b0522255c0ad836b0be607a4165831d04722c344eb8d4d0c5607dc77f8f251c0107de09685e303ee0e6425f85970ecd07de6f585e30ada40f471441e980124ddc0ad85e3047a20ac0fb82131ba207a475242139e4a320c84f8dd283ef37647928e9c83d3178c2c3919f0fea1d3c8b08cac837b42340b681bd06d64ddc0ad82911aee077c75e823d1a0632b41968c3b066a1d1441586f7233a34a20efd08d02da4ddc5b681d1863a3d9a0ded08d02da0a446bb88cd26ee056c2f18d25001208e468281878e0600ac122416da11a0a444ab8b6d26ee2dac0ad8aa10012061c0b6911b2642071444d416d869605b20c3d08d16da0a444ab818708a22d8423185d526ee2dac0ad85e311ce4dac05b884d161a47f45b1418783ce275a0b6cfb116c505760ac937702ba0564148816d030e11444b5418782ba05b40f482510f361f7c956416d82b2056c0f482510f2e20345c88b1b0c56385c5c4415d83d205640ae815b02da0c7433a82510f260d6c36f8825195a3af42c180091bb645843a386fb0b6a16c4322827482db05640f4815d02b605b41c0818702b60d6c11c8e9306c614d45a4416d83d2057412887930ec60d6c0de822702d906f60ac8187863a0616004823c82db1af4338815902b608740b681850d2208e47498eb9035e0cb411f827725322b9a0c2c2391d7d05b60ac815b04723a4c0fb86f882bb05641ad86f1064218d4a0e8609104a19c42ea936082b305b40a1802113de138475a81590db214c40ae8baa82db00844f784e1030a296c0b68b68830b008409c8bab0a6227bc270815902862da490b8fe306a208bc5a6416da006048a0acc36f028627bc7c492ec828727bc01084e102862eac1888b690db247842918a5b00e2417c5d1414393de0c4401084e10a6229e208ad0c106ce030c359411188be140a084c40b21ba) (q (ReplayFast.packedGroup 6 0x222039c01300be4c2c9d8828d00860a5c014802f1f0a0c2c367856727ba13d4260405f805200bc11e93270086004ca3783cf01a20a340398733230e017c1ff803f236e47bc0ad90e90acd017e014804328de4b9402f4089a552074a02fc0d1051a01cc59b93870cf6021c36786cb0122465494b818b09c9010e14b8029005e0d2c009888f02e6528c14892ef0dfe0c4c2758972805300a402180cf0052426c021801300be223c0b98297150e04e4595829109c2515c2ed92ef161e1f6c0de82f30f922a245b8405f802600a409c814d00860a5c02f813b016202ac1c6884d114e1b24367886b270e4a640af8a3d078201742ef862680bf07cc0938125110a02ac02f40438b3e049c17c40298052010c0858c05011200a402181092576468c6028091029a004c14b8743197205140748d9126d61692084c0290122042c021814d08d618e483b878f021251ac2b3410b808600a400982911fe6020c08589af25764bf415092690c7a08b411a858b05c9042e009802900863fcc0418cb907de3b72021c0290026010c60284d28213034438740438052004c602809101d2159c9f191b7247d00a601481090086053403cc28d047a453408640298212010c014801302160a3403c410b8c8603440a68235031a05cc2c981bb0c321c3a03cc643029a0864a4e8079270e159c8a68adf0319042602180290026223c269887b01a20534146863f01d201cc084870f04320e8c83040e9833603a2084ce5b241e0904195404381a200a465c814d00260a340218edd07de020ca378089052e05146c8810b0212066c16280730b4a021c11a892a82170864084d2b501d102260a6808d04320e8c9818088811b240c92685e511b5010e014814d293a010c9c38567046a03a41018d7a808718d465c8edd029a004c94093af047a39d40b98297058a32ba014c8130026010c01482790d9e159c58c828d05424f741a1402996e60d3c2768317063200a41da82911006204c96e814d0d921b2c343868b0d1a159c6d184010ab61f6c3eb87c90f9a491c554808d0afe0864074936b1f3a02cc4268aee811b16a41e392fd1625010e00980291026053402186c90d821a2c7e2851b0ccd010e40980130052010c2b380d1011a0424310821901d20b9c11e80ed0a0d04264098109002600a40218567011a2dcc0a69495051a207c0858343068e0a842dd914d026210345438d750aa60bbca0941318afe08f41e588b6821315dc154828d0af5010e0a686cb087a17642f091e90af60aa49e54029902605349c382890d9e1b2c907827923d24d3a009c1e7002608040178593008600a47ef859f214e0fcc08485bb1d2604c4409928f269d04c60178c0501224f8c0e8410983ce004c01490a707e64f3c7ef402983ce004c8538eb500260804098802910da0ff408483c50ee1042675a8109005304c400981e70052164c10081730c3210b49e541318052004c017930b0b7606dc7498131180a3f142d74131802600bc2dd930b036e3ad4084c3ad10d900a60f38eb50026429c33580dc8027079c0098029026205cc084842b11120702084c889026a16ec21c80d1213604249c7840d02561b1c0e74131802628a2014c0131452079c009813d02e600a410380ad007e04d483588a10262464c2564029807e41ac19e82e280270a340f38013007e03b4075802902e616dc957820a8053004c0f3802903ef3ad406ec86d077a0ff2014c0dd01760fcc0e8833d094a36246568ea5005215e475e401383ce07dc98c801307e60a22009c28d03ee4c649ee80131d6a4f1c43641f78026079c06e81f680274c2c09e828d03ce08f400983f3229a19ac16193aa827b079c09e817303f603a41d2828d01d602d4056820ba93e08f41fe838d229907ee0f3813d051a03a407590ed05223434363869300e6383c0918455157904f609e84fb157204f614681e7047a07ec07680eb04163ad41fe923510da4534707813d10c22252105c1fb01d602ec05a949e83f7037488d81f7a46a376c6568ebd1d6a48c41f98ea483d34c9c2d480b3015a292c33c85d317da1c3a0f3d21103ce08d474f93e10a49079e74f8cad1d7a30d43d4874f06c2376a0efc0d1261d0756877937318aa1b3401d930b01d220d41b541d190ea13e20e7c8231d7106f627883f4837719ac64587b8834f01c46ff4135861204d20ccc68115a5063601780dd1dba32e471081cf1d8d062e07580b1060a06644cc4187a4523e32009c0dd1d7a32b46ed931d1d4900360c58557001a163c0c587b70026002c30c8f3b1186143a006c58f230a45a43db8013001a3f7c05d800b202a435c0c382cd10ba481a0c3c1a7030d062e0c58b5d1fbe02ec0058dfd1e6a3c2c6ab877519d1062e2c79015017646cc35a87b70026003c00581870cae19740c584170885062e9cc932a830f163c8978be1054d05764368f2a82b305747ef815882bb14dc0b94159a7ae155c0b98613202a30e46d98dfd1aae3cd4053c0e3102d026e04d815880630f3c01880930b0e32e4071818702ba2a6494892310e9a1d2c0028ec90e361fac05383f30832109c20e8ed31db23b2c0a3807b1b223b3480a8edf0c9612042a341879972061c385874722c1061e0498cb901c60f3c018806f00d6013402787f91d9208e41f98e9302963b4a0b6c02b01c60d74558415d8b0e41746088c6682b7) (ReplayFast.packedGroup 6 0xbc021801701d603b4009805b0472011401480558cc213d41de91dc808b004c02d8661029a005c11d80ad016610c42c7906b0cee0af40f684f523d60df497d907702d6132a021c0130646004c02d80150b1e005c218823901d603b40a680ad0166011402191eb06fa15bc263816b20ee4c7a021c017002600548db84310086016c15e828d01d603b411d841910da015434792fb17aa3b4c6d78f2b1e223c6c7408181091205d202ac01300b600542c7823b0c4a2f842798383102614ba022c50d0025010e18e8012805f301c00b401587fe0f7c00a4029997a0fe400ac013052200540a14017802e004a00ac013002a005e11d86e301e9005600980150dc6053200ac0130622113c00b80b5016202ac03893a9099a13a400a8a44802f1b9c148801725de291c017852900522d9a017c9d30026275c52392dd01260c442ad814f022e2d8a00bc44f00260c440d380130622005c20292a323c22aca00bc013015a02cc04980d10622005c0ef840b18561b2c0148c25005e42540a9851f01da16ca017c98d09c2295a014cc2b0522148481889af201a135200bc01306223e643cd87df1002004c1888f990f361cdc0498359050e27b496b9273172d00563b8863307920e52009c04300260054225809a802b004c20c8291002a00a4017803d002e36ac060808726d61b2c8e6804315ca4ed405d82368087113c009401780860ef41e0932701a20fdc00a8029007a005c009829103e602ac96d815f051a292c7908055008a113c5e540558572004a022c043077a005c5124043802a004c20c82f28053004c20c801505e6004c00b8419077a13d44368eb50052005495a9187079e08f41ff803f0f6e056c5bc4029802a004c20c82f303e60a3400a80ab01624c9c11e80eb0b5201740af8a4a802f0054009841905e6005c0f980b101560a34014823d01d645349d694a48053005c0f98015015602c4009841905e64c9c0178fdf07fe13c401480d1087a08d454983c102be276c0da8945140e0cc2014d3270381005e00a9327002610648c392b7002e00f401180870381005e0098419002a0bcc146823d229a18d42d4932705223fcc95a90ef0c4204ac30c912707fe50142e093ca802b4c9c9858045001e006c44281f300aa00bc00a801700be00a200ac055264e0114007801b110a07cc14685bb2616004c20c8415002a352489193dd072201cc19c8bed267d0056022800f002610643db8045264e003c00d888503e60154017828d019a0fdc00a823d0466315420a90ef16f2024493693e3008501ce0098419249a0e4202ac28d00260a4403980e910a24f7402a4073808a003c009841900e61edc0dd4073a64e0114007801b110a07cc00984191a92358c6264045808a0a342dd930b264e004c20c80d1213642441fb8073272a01e462681bb202a163c4db936303b23f7c0ac81a5080901e699380d107ee004c20c854f128a01e42ec8b4080f348642ab4073851a03448488013052203a402acf090291011614685bb264e004c20c802f00aa005c068909b212201cc6a48c4d224601149ef839123c651bc970920880e70a340178055002e0344848909b0b764c2c009841900e60eb419f8391067216ec02a8017005e426c14680d12122004c20c8073264e0eb419f839100f20fdc34780910ace020c171866910da10441768f2a810716ec02a8017005e426c14680d12122004c20c8073264e0eb419f839100f251bc985924d07ee0f3c15182c300460e9c625886d05da3ca46718f2d2562173c6fc407981a200bc0098419128a478c904809106022ad2039d30b00261064005807300261064068938701222f9a039c055002e13d4009841900164c2c99386130722434c92683a7269d005e017828d261608f40398017275645341fe80791a9e020a00bc017058619aa00bc073002e020c16186c68107004c20c800d037501e614686cf0c6a18c438f4017805e08f414680790dda1b5c6b286a9284a08cc31780171fa101e600984191fb901ce017930b00261064a518c4d0c6a35940688be680ab0b04017802926164c9c0098419061618e402a8d2f00e64f2c208901909ad0156985802f00524eac7c2828d0ad60964021c013052221b427a92ff029100a614685bb2616004c20c823d20c201043d5856904661b549b94013a64e01e4014802f0026020c26994a301120a3403c80130106010c82d872f09a621ec014802f07460e940d88533047a453402a82890766043a044c043002601e4041905b09a600a40178089236e1ab459b408980f2004c04184d3005200bca51408380f2010c00980890d9e033c9c38567085a023404184b907bd023604681c90086033c04486cf0ace10b49c380d101660a3401491a128de07a441440cf8b76023604486cf0d92010c1468029005e416c046856727ba478c3118fe9085629ea044c043120600a48d1830b05460a8404481f3201a3b0c02191a312060c2c15188a300520a8404481f306d6403455a843b07520232044c0432346240c18582a311463eba03cd327011200a401780788113010c82d804324c6240c014805f906a3fcc1b54043852e017c03280290086498c017807303c6045c31a8ff303aa2d742ab82d91b6501ce06884dd2135017e014834b0522017c97784e90dfd017e00993b1051a010c14b8029005e017c03982c10542))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c4368eb501aa06d422881b3074a15d400d860281ab175400c9377012e50bc1fe83bf001e0a3c004823d10da1c7c841846301aa03640d983a30aea006c15682b1255206dc6da40d9883215249b5827881ab0e9401f85490365003e04b942f26ee21b404b83ff26ee08ec00783cf04720a3c2ea85e3063a03549b5803f04f2098c1098419086211144998255059a036463d8c8719c217d464640d99bf6178c0158c410e8a1ed406c903d1e5d0366706915f1c5d0356678821f19c6038c140889b1e5e0b3434488cb1c6d025e06a809708c64ddc2ea83f3282201ec58a40d5a6ee4b8a04bd377012e4b8c00783f31f22504413186b4812f420c2ea8ff726ee025c41184f5098a2d7204bc009001e178c1e78097083202fc62683f30512043c06a80d91bfa3cd441d8f0a81b328b4673409799d2002423193770baa025c27a8b15077a52b4a08828904c6043a04bd377099a17547fb9083012e10140078db3022e0514472844c812f0a5c5b992f1133a30b404b40d59bfa036479a40978e2a3f8a007cd7326ee041c9a6886d001e025c37786c10d86175400c80d5008215d400d80ff0202040c1a2828f00120ddc0a9887b02f203ba0a9c30f0d99035608383fe801f35cc36193770baa003c06a8b15182a0104a5640d5801e35cc377855716ba4ddc9a6815c801f054c04b8d730dde4ddc2ea8179001e006c06a81cf27120ef4047841310da13d4733854d246e3caa0bcc5d5003208b20a9c5d526d600ec05e4097812e175400c8d7305961b0c9bb828f001208f4083942f07fe0ff48a686cd003603549b581ed271206cc9ee833f06ea21b42a44107812e35cc36193770baa4b8c1f981cf020a2c5204bcd7326ee175400c80410076003c37786c30baa08b47d2855716ba31340bc86a51e550196662842518dd003605d800b1fbe00348b581871a1d00360068fdf272202ec80a80650e0632e463e815319f10196032800d1fbe025c9c8800b202a038c08380310b0e099440e9231000a1d246cf4065801a3f7c04b800b017633ac5198e011e1a038c0278f06801b0aac7ef81af001a1aa480a80bb001601941538db702fe3cd2032c2ab001a1aa480a8ce918fa109c03282a90912336a153c0e3263a3c2c62d8427054d0aae7ef81af0176002c8b581879a8e356463791ab030d0aa63db8011001a466c25a82430d3d06be05d8d0f1912041e154939107e637bc07187b7004a44a480a8de3035e3bac0838df100ee0ee438b42a9a02a359c00686a91bfa05fe213817f054f0da40f141af87e640546f18a631dd610140a9c00d07e640542be8f9103cd041ea0191292241031e083861f018e13d2083d129211a0ffc0e840c7a11a020201bc6f30ada00da040c50103a1007e00f8239017e06bc040811502790206040801f020e007c07a80bf035e068c2f081f501b63da419d8516810302041ff801f007e054c0fa408183a2007e191801f04f2098c0409388803f007c179831d017e06bc0a6808b07fe0b3406382a717ca21045fe42a780ca52b432a40c7847637ac00f83cf0bc608e405f808b0ada38a481e8efe803f08ec00f85d526d609e40cc40138026031a151c0130be504560098114853b004c248429b80260f32149c013107d005600a829a8523004c332428d80261c4a0cac0130329064600981908503004c17d41638026058a13dc013125d07be00981ee84f3004c26c4277802a174213ac013110d09ce009837284e3004c1404269802a2952133c0130fa9098e00986d0812f004c04b42598026204212bc01514b1095600990748187004c06142518026311a122c01318b1090e00a88048483004c2e2422f802a1c3a116c015257d08a600994768357004c0d5421380264b2a105c015059d081e0098a228407004c1144201802a10d20fdc01508f507d6009947c83e7004c5f441ed802a46820f4c01527d1079e0098e2283bf004c99841d9802625220eac013290907460098968839f00547d641c9802a37da0e0c01517e906f6009891a8377004c82741b7802a4e020dac0132879069e009829c834b004c8c4419b802650ca0c6c0131ea5062e00a8e6082eb004c4a5417380263fe20b5c0151ce1057e00a88ce82b7004c46f415980262ee2095c0150255054e00991ce818b004c062414f802a057a0a6c0132361052600a8bea828700542f8413d8026445209dc013122104d600991f08263004c8dd412780262d52086c0132145042e00989748213004c7f040bd802602f205cc013017102fe00980be81eb004c14940ed802607d2075c013123103a6009891e8047005401140d1802624f2067c01312850336009890e8183004c4a040b58026254a059c0150afd02c60098922815b004c4b240ab8026255a04fc01312d902460098938811b004c4b34089802624b2041c01312b501e6009895c80e7004c49040718026249a02fc0131261016e009890c80ab004c494404580262602021c013130500be00989128053004c4ac40178026247200ac09f0027004c017804314d600bc02180130052005c05a801500b601140148013293619648c8813a808b00a4009933329360b3409d4043805207cc27d80431f5e416400a402f805e010e82d8028805f004c191802903e6004c7d7805b22524c0c1794029805e005e009805b002e44a40148055002900be009805b059a) (ReplayFast.packedGroup 6 0x3c5200cc019035b45c408a8fc88033070c00c80f50bc2077c9a481ad281208d412283f3039509163358139067d072e07a9409046a06b400c93e702724c640ca41c381ea4d2430f80c321823f240d68252803303d42f08019048a092c13180f501b6070c2ca81cb046a00f409e94090d2a4302122c24b0489094e09c8a268497098c07a93490b9a0ffa122c0f50bc2077c1df82770dda098ca3a40bb817610b410fcf6901e906be1f98085a1ae03d200dc1af0bf2021400d856b04b64b9c10f401b835e17e489784f1233611cc10f801b04ba281a120c26f01e9027e04f823388b6026a114cdfb14e23bda10dcdeb1cf60ca477740ff8246116c0484009801203fa06ac00901a9032e00480ca81030024040408f8012023a103c0090539080e004829082c700240b141f5801209ea010c0090041079e00482748247002409141df801222c20eac009048907460048240839b002411441bf8012081a0d8c009040506b600481f4832b00240f3418d8012077a0c2c00903a9060e00481d0827b002409e41798012482a0b0c0091415049e00481268217002408540f5801203d2074c00901d101e6004807880bf002402f41598012293a09ac009170504a60048992808b002402240438012010a090c009146904660048a0e821300244f040f1801229f205bc009142902a60048b8480fb002459c407780122f42028c00900a207d203ac04d1b7d01ae0b881bb1c49016613493c080af293487b94b900164bfa01fc0bf003e2f1425d8a7e801f06b40c68c168013003c2ea93750012178c04d83ef07d613ec67140358d124c640798469110219344134009801200d46ac803f19d639b4153841901c62f0201fc00f007e06141478ceb006a356403586ab1e1a4534200865305424aa201ac03f0412423403a8077006a2bf40c2879f00b222ea01ac075037601dc84682a708320dac02b8db7006a0b0c847807d086232fc77f88b31e4501f603a806b08020a9c84182a3086500d66db8035211a01d401f91991d7a082415384191e6e43bc620874d0f4e3e0c77f84311e6a12840d84057a106015a03bc075211a00fc0358edd00ee39b412f881323320c949078fc30eb21d1410785810c4a126a03bc03f1dba01d48468209054e1064409826702120b741508eff030a0a3c8a68cbd1e4901d601f806b08020a9c20c8185051e33ac09480a91dba01dc736911902c201d40e6938880ef00ac03e825f041a01dc3a240a9807e33ac01582a700d60a3c0948185016e02bc0b88ebd083206a40cb81a31b6e287403a8145004639b4078807d02321c8403bc7b5080d01d650e879f223215c4119846304ad01ae0358edd1e2a0a9c20c80751ab210b403b4075a86a39b412f82a7083201d405481831e6a10ac03bc2b11dfd01ae15384191e2a50d4736806b085a35641548bc080d73c5415384191dfe01ac6db91491e4a127c24c848d09463cd47978f231e6e14246ce8cbc80d73bfc78a9435054e1064035821b245629c2035c42f037d015e846803b02b205e201fc2a7024201dc2168f15055e048415380770472420c216806b007e065411d828f19d600ac02b819104aa36dc1338f351dba094c15e849b1e6e2fbc4af8f2280af01dc153828f025233ac015806b1e6a1064736807d00ae3b7412f831d041a1d143ac87b5049610241928a0109fe44ac79140579cda0484153807719d608e471d806b1e6a420c216803f032a423420c82cb026a36dc8578171015e068c02b83cf0f5a3c3449f8f2f092a280a02bc12100ee01ac79a803f0bc6026c8bb80571a1a008c24d8f3701e2128414c41298b7216fc91d407780d60a9c21c8d5900120a9c20c828f27ba33ac0718bc11cd900260048e0080d704841538009085610c420c8d591c023c5467580e300d601dc5198467199216049ff8db680ef04841538ceb047238ec02684311ab210ac78a80770716002470081f924520b2c1668db71e6e22d43a282b70dea03dc741406b82420a9c2158f1519d610c46ac86ab1e1a08e471d804d00ee0e2c0048e0103f2038c9148419079e0e941f982ad00d63cbc0b887090e1a1bd438c80f1114a04a45198db7056e0aac7414121824217747008eff054e1064158d40719d50abe11d8e00824308ec6ac8eff0c3a08e471d812119d50ab60138b108557051c29c42a7801e0a9a154c0e319d50a9e67585e301360a9c1f68f2e854f178c04d917719d6178c04d800b07c63bfa10dc0091dcd0766079810f093a4e9a014c1d90052115c5b041d9801e0762047d46f0bc2036c11389471ed24e3409e8541011e411401182a70436337a153c0b3055e07a213cc3e71b05041e08393a684d317b49bb832309e209a4249836901da187c3768ff30cce18bc07a827905aa4dcc1538bed036f08f451083f91362276c0db8510854f28841d5427989261bb430f8c8b1fe60da4076836504f20b8c1038bdc84f308d409e42698c3e30f210fcfd70b5907b62678c90839f178c35741b381164a2a0a9c56b02a506be0e583e4833f17fc17341878056144a0bfc371066505e657e906282bb013c63841538aee09a2083c663094603ca081c477146d04060cf80ec81ff337c07a40ef9a56356c6aa40d988b614a404640d596fe02aa04bc5f70d1602ca007c09707fe00240078097285e118c2ea937700320ff411e83bf051e)) (q (ReplayFast.packedGroup 6 0x6403c80b9813234ea05ac0b102b203c400cc275003102c6058815906b603c2058c35901d101f603e845b02b501f60108edd04760094058807d015300546c8407d804232e476e8217007a01541e7802501da061405886431b220b6c60b827f0842160c05b8e208043086411d8055079e00941a582bf03b6023405a851501d6008432180d900fa032c0ba407d8c1a02e2010c0210032079c0548313121201f2054c0a902b214642ed40eb804a086411d82bf011a061205ac025043208ec15f808d069602d40108019022e04841898158816b02d406cc45b051902d622d801702ea242408b8070802b20a400a80d306a902c665c803d00aa0f3c137802506ae051412b8e208137009404d403d807a3da2047c055011e061201ec03d00d602ec02a83f903de009421e843f081a50249c688711f9202b61b189c681570ffc02a406b80aa0ffc1318f6880ab01ac02a89ab00aa02ac1f68cea81570fac02a409f85960b5466f409b859a5162046c8290516034c0f440558136116c05580252812036c046835906b60d3402a809f016a06b41268842811b009404d80ab008a190c1188f99281208fc3ca87f70eba09ac0c19033015a0234483809e815b01143218231250a1e6c3ef802501d602b408a813c815b024c022864304624a143cd87df01d610e496e80ad013602c406c8206815b026c022845b101e02b2075c0450a42152c96e880f04e103a61af80a880d7450c022c06b0332429c012823d0646011206ac0fb1bd50336012826881930d644f1404580d6115422b8044818b009477380b7111902e60128c7d1b6e02dc6b74081804a08f2035c163010208ec539806a816f03d4137859d044502060b1802515e901ae04f809b01ea036c2f0818301aa116c7aa835b03e24444046405b9a1e351c914924280af016c00c402581ea00947b440359dde331477f8d9b01923c0a012c235006a015c2168025016e366c01a8057085a02dc040861d085e2b4c77f8cc51df637ac82a90fb102e057407c8495094201847728eef1dee01ac78140b7806a015c216861d085e009420c80b70172127c79a83e127d61ea43a79007126d02e601a8057085a1874012803708323d7c05c839c816f00d402b842d0c3a009401b8419074202dc05cc025006a015c3d4874f085a187401b8f8d1acd02de01a8057085a187420c8025006e0e843d48729010210bc0499149242638046448dfd183205141f48fa91e3a09b407380e1000e012c3b0811b02ee071a040c2391bb608e4012803500ae10b401b92111b1210bc75c8e9f093e10641cd861d20ad015e4378025019a0c440e980170032116430a805708d2198c01a841922d6343c12d8f25274e10ac43b810f01f2352a02bc86f004a033418881d308d2198c01a92ff002e0fb430a8ee71a1e4154a008495274e10ac087402590de00d42078057019a0c4407a81b1144208b401280ed0b21009601a840f10de015c0d880cd01ea08b4773846907de435c0ea840d08161064a52802500820dec9d3861d073a1ea43d287a30e9e1fac37d93a71dce3aac600855101e6165434786a10d4e193431d81fb28c6183a02bc03b017203d411c81b1004606745108590806b08d44378081017e00d402b8239016d020611a8239037e015c0628bc5039a069c0a68081027d031602b8235047200d443780b781420b640e94057846a08e443791671d56383c04380bd00760cbc0a280a0806b08d401a403d810e00f405e4035847200d404380bd007602fc0a6886f05ce03140d181d5039a06fc0cf86c126860b8c8958c1b1eae2a7201ac86f01e60334773864d00ae11a401a8881009e166c2b988310fe61c446878615243900d643780cd01e63b9c326810b10de033401a81b1039a03d405b8eab0582015c1888a2101e63b9c326866b0cfa4d74482800b03d6064c30b860b274e16540768589036e076205bc05701e63b9c32683111d560bf4376866b0016182c9d38589118e076201ac86f1dce0334188846919e2074c05b803500164bfc335802f1e85033611c9318816f33c44378d2701e6015c9d381070e7502c62058182814300bc14b40738246116c140405b88b6005a00cc05b003202dc09180f502120d6c7f1820302c205e42f0883680b7006405b853100410066101805b0252006407a405b805e0a5c091820302ce046400b8099050e0422017c451002f04e40d480170a9e028200bc0eb00e600bc13b81a9002e04e402d80e9040603340588493069643147f1879b099a06f43c881d70222130a066c68f0c824ff42a88a4880e701cc017813900b603ac26f9003019909de0d48017027214a402d41a981d2113c14b903301e90286066813900b60a5c05f80a10a6e355a0b3c5452156059a09cc02f019a04e4058835b01ea06a40754139805e09ec9e181390c3e03ac03984df04ee309213dc27b01d106a607485311fc6080c9a481bc8117022c0d581a905bd09de291905f04ed09ee227829684ef005c22d8118822310040884275921200820b3c40b206e39442a283b702ce12a48cd401980323da2134c2db0479099ea2a93ae83af4e540eb902c84bb362474f84a31d7d096e6a38d311a1e31bc0ae8cfa84af018c0268f8684ab1ea43a78ebd20ba376a129c4b31979092e51f8425091d091604d844f0525072e4af8cbf05c5070e6db8f3526d2) (q (ReplayFast.packedGroup 6 0x3a746cc90fb028a420402682151dc6389ca1f8eec814f027c74f8d9b1a86029c662409f95a60f8438293f32291026e091809988b6069203bcef70ca23bfa035c45b0245010e0128043047a05c4065804300d600841e78099004a03d4137916b00ee026c1658cf1064603746358f2f1a2a033c05b4077a2d603d4137802518ba1c0c519845b240101ae0dd80bf004203d41ff83a507a1010e021802100d603d2021c021013208ec02b8c5f019a19ac07782d50086008404c809f06be116c03b409f9a6a32e40a58d24808703d405c80210132010c11d806b004219ac03c8d308087010c05c868f019600841e78099019245ac0628025047a03d404f82b701b23cdc7978e8319d62fec6db40d999e2009406c8c6118d633bc6f48c6281b345ac07a826f004a033c05b8d16819f206462087451ec2018c68a864b1a31031623480f325fe3b9c32580c4819302e4065802102e202fc06486c50d963b141ff40c9819600840b880bf01ea009456b8258808702e40658021079e02640b8849301b2010c06780bf026e0ffa021c0f502e201ac11d804301de317c06440d982e2026406580b91016124c07a8021079e0364067823b008603bc1ac845b0269036601280d70219033e01284d10e06317444d916b1466192c05b40b9804202640b880cf05b608ec02b8c5f02e60b5c5ca80b8819f033c1668080819f033c065802102e2090c9b5821307fd033e30f80cb1d56008444d87fb0511032e22b823281733ad47078f09195a06ac60540b5824a008c07a8143034202e411e81cd016902e607a8143034204940118235002a02d642090d68163048c5508ee1227a267a011c1c5064613d411c8023013902b672f8a711b910276010819481270744038c05501e90166091845b019d00c601882e68067073443d4031a04e0b72016c05928e203d2013c12308b606d2009c1af002600841e7823d039a0164140887b195a448c3954013817e106460381bb004203b41e7823d037e18741fc81cd01ea210400981dd004e187c43d8a2f04aa1f8474f402785ce0b8c19b903302dd00860128033047a0c8c038401b806603d41378025079e08f4013801b1a1e0abc6e093051911006e013801b004200b476e80311a7500b601083f3004e48a40128033047a03d413782cd005a323c6688cef094e3d84337402d805a0094019823d00420b341f9802701ea09bc1e79317093648a40128f8d1f1e1d147b080e300c6345a016c025006608f4166849b004e0f3c6758d591bda38ea010c02724520094019823d003603d413783cf0c3a00840568093005a3bfc6ac8f25013a30ca056c0f504de006c0138021004a00cc11e83cf198a0b3467788d3059631f2016c0f504de024c031802d1ec2350c39f82cd1ab9024e0128e29059635bc46982cd1c7d00b607a826f01c64722010cedd1972008469d4027804a00cc00d80f504de0f3c05d861d005a024c76e8cb91d8e3884013806281270f3c01280f504de00cc00d80bb005a08f400f841901263c947144093806602ec012823d059600dc1e780f504de006c016861d01263bfc6db88d3059a3cda049c01f083200f4047cf25198900f607a826f007900b630e823d1bc60abc6e08deb1912007c03184190e0d009e0168402803700cc01283cf069608f401380bb0036459c66281910696322463e88d31e4a33bc15e84191b1a04ca00dc033004e02ec30e80f504de009400d8deb1c523bfc015803d8806018a00dc033004e02ec30e8025047a03d413783cf007a006c157850b00c6472c3aa845300bf1e9c6c2401b879e3c9407a826f079e00cc012823d004e02ec01e8be30846106c0e188d30846097c1e78033004a08f401380bb007a18741a580f504de30cc7be8453091a142c7918e6d1e6a006c79b403d869600945c58dc1032235bc4698f251c7e106464c82bd1b19009e07a826f0696009c019802518ba1c0c50980630eaa1ec46878b31233a03541f98d46804f0d2c01980f504de00941e7809304ca1c0c6e0802701c64724509403381ea00f411d805f011e00646568d310066038c0ad408f847601640384043847603d401e80431a490226427816480470ef472581531b0e170c1fc83a3074a02cc105846f0045020e944846080bf03d402f807080fb05ac2d5407181ea01c427a40798622023c07a4071a692015202fcf69043203d402a8025281217842e48fc910e2052495280ac8067017c0198099002d017e019809900fa133402f80790106045c3f7405f813203d48f08c25033640cc139403381ea178403e809300aa1334019805f00e20224612844f0a4207d410081e2806701f4019823b01c632b2019c033013a02640f180b101ea015401285e11ed24d2486b83bf081a08f427a83f323ee057a058c033013a02640f1809301ea015486b83f31f4900ce07a8055006602a61f990d68067024c07a805500660f3c137802501524ee457491c900c902a607a8055079e02a46628f25191102a604980f500aa00cc1e7826f004a02a477f91c91c5102a607a826f00aa0f3c012855d1e4a370203ec025062208f407a804301ea006418880250432016415f808d04a1010e01e8055079e09bc0128edd197234ec0138e2104ae00f465c8d3b0032124c11d8025028a02a41284021804a12f200cc03d004201f405880b5003202e40214019807a) (ReplayFast.packedGroup 6 0x4401f8ca318de08e46479229041200a438193bb0e8e1bec3a687270b0e32e41708c7d02fa03dc17b8e4d00a633a402b9391079e465c273800d19c5015e20c842b130a334a029c03f18de00a463e82090e06112201fc02904720044104802b007e28cc76e820d0e9a1c9c7418d591c7601340118f2f00c636dc169849b156100fe11c91610e9a1d1c38886fb00a61064011808105a6015c3b2803f01230c8c06e40818046014c8b0874d0e2200a411c832300220b8420c93910122037401f4063828e1b4a029d1610e8e1bec3a6871b0e2200a411c802300a60b4c02b808104ca161c0314053804645843a68711005208e404891610e9a1c6c388858700a502466a98d1700ea33ea040ce211dbe0554769407f892a463a029c05304ca018e0b6803f807e38da02bcd531aba055468b40539c4200fe026803187de4db2014c23905960b3401480bb01ea09bc0188ceb19de31f467183eb0aa900c6008802b18821d343938711006200fc7978e83102a36da01fce3d1e6236ec02683ed00fd00c60158c410e9a1c443a28f6100c638dc04889bb1add00a616682cb041233c4620874b0fd600c4014801119de33ac63e8ca30f5e338a014c03119d6008401882cd059608246788c410e8a3d8424d8239002200a420c8ca30016323c6378c7d19a203dc1c48053094e07f41d8826f19364f7466940298042133401882cd059608246788c410e9a1c9c3a2876d0e9e126c1a58239002207e46778c8f18de31f4651859d01ee46fc8e185ef01020bc467480290856334c1c58467130a1d0407280df0b7e16f40bf40298052054414b4031859a0b2c1048cf118821d1c37d874d0e221c9c3a28f61002200fc04e82cb059a00c201fc03f08320b34165820919e231043a687110472002c02b8d59262e3c341ec936c80af00fc20c800b00420b2c11c8057012e17ac6b78e2d01ee0e241ee81872639025e0088ac91cf900fe16682cb041233c4620874d0e4e004401f8097013b3cbc7418db7102a3cda04bc03f059a0b2c1048cf118821d1c37d874d0e221d147b08031847200c4048ce3f1b7601d47994031806226ec02fc0351c6d00fe010805f007d015e16682cb041233c462087451ec2015a040c4a1222d017e16682cb041233c4620874d0e221d143b68f610936017c6db8d591e6e038c3e791c308ce39b41928fc91e29017e1f7805701c6171c9b64057847200d468b403f859a0b2c1048cf118821d147b0823900223a0c70980358482018a018cd6f02aa36ba008c0350022098c10f4011807e082400882bb057a08e4191831d19e203d4620826f0e8a3d84039820914661c0c03187f8802300fc01a8209047a015c16485fb0b1e017c0dc80c327de03d40e681d519be08ac05980811f8a4d0c018801126a6172a040c58f04124fbc701865d0cae1704222405f841208f40128057059233c410687450eb200fc04080f504de337c510822b044e017c2fd80350b1e02cc2dc8209047a009424980ed159e0984192881f048e15440f68b731cad020601a8057041208f407a8a2104560a14113858f0102025c503916900264b52040c0ed04c1017e019864880af00fc02b820905ce00d4020823d004a03d40d88cdf0a0a053c81a819480af00fc10480a5006900fe15b82c3058200fc02f8cad1b123ad40a3805680bf19ac104823d00670094019403f81ea00d40548209056e00de11e802503a100d6104803f0c3a08e418880f504de00d414a82bd05760c741918595006e3e343a28f6100be020404e860508ee21fc89583d5049e02cc7da8055012102766b6889300c631e2040c0f5010202ac04080f5007e0c74191805f06220a541ff80918246073c0488a8515422aec4cf845d217a48b2040c0210319017e1e7805503a100fe07a8209047a089c66f8035052a017c43f809d059202c4104823d044e009466f80a7043a009404082091066083c3a687a7016e00fc48580b50026154440f8812816f009404d40b1841208f4012809e814f34fc3e0409f88aa048a04ec20901ea337c01a823d044e017c43f8209047a0094113809b1bad02060918091150a2a844cf8ee11152440c17a405f81ea017c104823d004a3e8c11383851d3d019e54280b1025a267a02fc0f5041208f41138209047a009402f89a3195a019c068405f804a0e12022c2091136134438191b501aa3b1a01fccb91dba3a2c1c38e86806b0b0416182b7006a00fc1ff403580be00fc01a8209106600dc7c6874d0f4e01141ce8fdb083204c423e404583a2011477b8e9f0c9e3c0a02fc3df007f0adc01f805f006a082411e80251f4629c420c8131017e19540cb81a30c0a06fc102405f841208f401280f503a20fe40ca83bd20662644247818c807f00d45698209037e0f3c1048705199e452420c803e806b0adc01a805f079e03142c683cf041200dc01082111f4629c43a687a7010218dc05340819eba215478b403580be0ffc02f808108320fe46268d492246369401a4081813a33141048833086e119405b405f813e082441980810172017c13c80c58cbe3df202fc209006e3e3402f874c8173125c03291488103027c66280b9041202041ef899e81733ecc47e40b79a861f3c72f40a798f2308451f409f8412020404f80a71e4a3e8c5488d4927ca092a053c09f04120204110874d0e2220cc0538f011986)))) (q (q (ReplayFast.packedGroup 6 0x106400083cf0ec90016015800f0832000480a8c410e8e1bec3a6871b0e221d143b686f70006082400b823d004a0044089800b22ee00bc071936d000a001c02780a31d4a39f47878f0d03ca193462993ed031216d2007c00f002e000401580030022082411e861d004a3e343a2874b0e8e1d643b6877f0df600d401b83df1e4a08a474f8e7b1dfe224403b814b0abe0014003907306360a7c2b082e9064a4534097826f049202b201bc209000608f402e80250c3a004457882df1af638d414d8037079e3c940568e7b064e086a01bc5a9105647ec1418853180d00d6015800f002e082430e8f8d0e8a1bdc65e8f251dfe46747724017800200d401b8039202a005c0578c5480730824001801115e20b7a01bc0bb1fca0824001823d004a02ec034866b07fa2aea01ac209000608f405d800100220f3c01b949b1056022c8db8f68801f00e4007802b0006082411e861d004a3e343a687110e361e9c01f8035001e00ac104861d1f1a1d343d3803f000608f400883cf105609f4104861d0f9e063a022ce7b03fe3bba01fcd43186a356201cc00f0056000c104823d0c3a32f40128f8d1e4a1d346a187110e3600d2007c0010056000c104823d004a08343a687110e36003c01c949b079e00d41048003047a0094091802b041a1d343888d531a62052c22d806e807b348c9b38d4a8073003c1048003047a0094034866b024d00de1ed8cca801f00ac1048003047a0094106874d0e361c443a286f700020104007949b0cee0f3c01b400f80560824001823d004a08343a6871b0e221d1437b800f079e0fcc01bc035005d003e0018209005608f4012820d0e9a1c6c388800f013e00d2007c49b0022000c10482df000200ac11e8025041a1d1c37d874b0fd601046ae8d591a4634c43268573220e351c1bc882b1a960a0c243800f1aad00d6071835d26d900be6ac919d1a8d00a69db805a802f0ad4086400d88320912000c003001a00a4017800d00020f7c00b8f251dfd005e001800d005200bc0158209000608f4012820d0e9a0034014800107be161c00b87470df61e9c61a82291d3e116c9b2400180060034014802b04120044171823d004a08343a687110e4e163c0008ebd1d0636dc7978ff1023e409479184951e1a17e479a85a90166482403d8be100122cd2000c003001a00a40178003001a0004014cc0b1825000600b82970052038c015820900060044171823d004a08343a68711001a0fbc03687270002005c2c3806103c205c40258049008e001c2c787470df61d143b682dd069600d41d283fd0b5200dc24a8483007244cc21681bb0316072c78f40399a462fdc69884fd0abe055c14f40378b1e354c899842d1e56062c29589a6806b000c104823d004a267a014c02b0412000c11e8025041a1d34388800d07de01b400282970b0e1c6c3a287b51b1236bc328816d20e63dc42b084071b4100360018209047a00ac012820d0e9a1e9c0068029083200c60018209047a00940ca4029872e46e461a83cf242232f47af943f023a3c8a006c00304120044015823d004a08343a68727005210640068d9b1d3e39ec0a28fc11c9a14f40b88efb2412155a014c02b0412000c00882e3047a0094106874d0e4e00a473d8d9b1d3e051472681710e223bfc1688ee51f82311430e87450eda0b741a58ad30062205c87d8d4301c2039c02581bb1c4a3bbc07e84890c8d00a601a800d01760824001802b047a0094106874d0e2200dc0148ebd1ab205145c340298412000c11e800d006a00dc05d80250b0e00c412d83f3005100de001802500220f3c1f791770ca63af47418877085605147918f3509123f0201ac209000602ec11e802519f636dc018c02b041a1d34388803101c6171a006c2090006004400682e280530824001823d004a03fa00fc209006e000e01a803f00060b4c677802319c63eac6754003807e00d41b0874d0f4e00e42c6800318fa007c671849907be0e7a00fc03f003e008463e803d083200d4001832319d6019406384190412337421183e1010e33a453a848d17c242cc66d401f804200fc63e803506c21d343d3800319de007c014403f807a00d41b0874d0f4e000c11c802307be3df401f811305960b4c96781050366011402691b51c7e089479b404d8832421c214850900a100fe01a800300460f7c7be865f07fe01c401a8f7d047200f420c8323007e031c5f0804d1b6e123424f841b1e463cd46218f14809b00d47be803d0836108c2f58e311c7235bc621848d1c6500fe11c803d00062ba42f593f2807b00d41b0874d0f4e46e43399407006b000c66282391c523bfc01582090c3a00f200fc00306460044170801f083245248dc849718f20f3c12984f6805301940bd40038022082411c8029007e00d40018cb9009a0b4c0c8808b0936459c8db820f0e8a1d640088ca319a6303c64d404d997233ac05d80110b0e328c6718ce90f9601fc63e4003807e05a40148011007e00d40018edd017608e47418e3b1e5e3cd46db80f7009a051c0c08495117a168c1e78070806b44cc218890105c1000e01f8169047200a401f80bb22c21d3438880530e4e1d147b0805707e200d40a380030d2e38e201ac0351add015e11c803f017645843a28f6100bd014e6c88e2100ea3b4a01fc03f19d600fc11c9229191e014c1698cef0046338c1f58de880a7) (ReplayFast.packedGroup 5 0xda40094001800203d400280210006063416b8123046a0afc10c808d05aa003404c825c801b06bc002c00100060b5c33580f5046a0afc10c808d057e0b5c16a818518ad00060008003047a0094002800b09e203d40e681b1037e075466f822b001e063400682d90202070497985510eae1212006c4f1047a009400686570cba04ac2e089b0801b00341c28006801f0fcc0ef400d8002040c171400b80020014001866b25060b6430c8849037e08bc05040078002376a002c001000608f401281cd10f6376a001c023000208ec6fd832301ea024402a84e2800300c400180010832007c1e7808e80070824001823d004a00046568005044e001c0d24005810a00141048003047a0094000801110ae392467140078412000c11e802500d500161f9801e800300140018209047a001c007841900160004006801707fe004432940178076021c15a900a801b0014001800d000e000400580cd07be005c1ff80030412004453f8f851dc1005e0008003001a03340038005001e34b474f8eb51e921adc1b68eae801b000c0028007041208f41ef80690cd60ffc01a400b800e00141e9800f0006082411e83fb004a0032003c00b0002003c20c8003041208f4003803b256604940f981cd1081001e0158005041218747c6874d0f4e1d143b68003047a002c000800705b238d400b8c21004a00446918d3b1a9600f419482e9064e453413e8d1e802f082430e8f8d0e8a1db4001823d004a004473d8ec704363bbc19393671cbe0ba466f914c800f00ac00282090c3a3e343a687a70006002c0038001001e004400b8f7d2246308420c8d231aba4edc2f78f6f0916355c6a58da51a91005e104801100060b7c11e802508323a7c73d8eff1e0617bc326880711f21a3c29d88c71df5002e0038001099a001400784190226000c104823d004a002c01d89012566067405e81a7039a06fc04381c100ce107c27880328017003c00080050056082430e8f8d0e8a002c00b80290e9a1e9c6104029800a00ac104861d1f1a1d1437b802e802f1bdc01580111dfe350c772804f263a0eec04a84a520f60112005c02b000a082430e8f8d0e8e1bec3a687a7000e002c00b8c21041200a46ac40179dfe3c0c2b98ee4801700ac00282090c3a3e343a286f700063af48ce8ea4800f112c0074005801e1064000802b0006082480a823d1882009400b874d0e8e1c4437d800500d219ac003800b006e038c06040379ab2354c2da814b08a601ba01ac0251575002e0038003001e10640009015000a01a40158c410e961fac104823d004a004416f80411d7a39cc75a8ebf18a6151c29d84811d721a8c7574007801e)) (q (ReplayFast.packedGroup 3 0x6c00c866b1f8a270c16d8237172a2752004c007046a048c004866b04ce0262004c123000e024c0008099042e08d46028023001620a400a800d0e024bf40088267071a0fcc7e48905003e022421b8140800f001c11e8025037e008c004800f0135003610b82351052072410c800b003a2344163800d00fa005a011c08301e9006600c80f4802b005407a401f81ae03d200ec3d501e9005e00e80f4802751cc07a4011a8fe03d2007c94701e9003606980f480170a9407a400581b603d2000c003000200b400180012782001411a80f506d2086415f808d001621ec09d80430e5d002e00193c103ed001600580030002) (q (ReplayFast.packedGroup 2 0x160008079004e00060498009195a001c10c8001180a002c3358eb51f8a0b6c30c8c0b000a3a4c4ea89c316e5002e00480070432024c0008c05003613c40058619000b0654002822e8017006c02c80010016419c042400b80361a4c0c6800b035602d47d285568017406c1704009800e024c0008c050012) (ReplayFast.packedGroup 0 0x600140498007000200840fb4007800200140398013144d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31261 : (runProg 6 (evenMask 217) (s31261,get4 s31261 0) p31261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h54 h68 h76 h84 h86 h88 h90 h96 h103 h104 h106 h112 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u39 := (R u103 Z1977 103)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s31261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3842,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5036 u76 76) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u113 Z2955 113),(R (R (R Z7290 u54 54) u116 116) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4170,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1159 88),(R Z5340 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2139,(R Z6749 u68 68),Z2139,Z2139⟩,⟨(R u127 Z3153 127),(R (R Z7625 u54 54) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4686,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,(R Z5493 u106 106),Z1382,Z1382⟩,⟨Z2301,Z6902,Z2301,Z2301⟩,⟨Z3325,(R Z7767 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z690,Z4901,Z690,Z690⟩,⟨Z1629,(R Z5744 u96 96),Z1629,Z1629⟩,⟨Z2541,Z7108,Z2541,Z2541⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R Z5079 u86 86),Z935,Z935⟩,⟨Z1931,Z6310,Z1931,Z1931⟩,⟨(R u90 Z3006 90),(R (R Z7351 u54 54) u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z267,(R Z4308 u86 86),Z267,Z267⟩,⟨(R u90 Z1262 90),(R (R Z5363 u86 86) u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2155,(R (R Z6815 u68 68) u116 116),Z2155,Z2155⟩,⟨Z3213,Z7651,Z3213,Z3213⟩⟩,⟨⟨(R Z484 u26 26),(R Z4749 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u84 Z1429 84),Z5615,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2348,Z6960,Z2348,Z2348⟩,⟨Z3412,Z7839,Z3412,Z3412⟩⟩,⟨⟨Z710,(R (R Z4943 u76 76) u86 86),Z710,Z710⟩,⟨Z1737,Z5778,Z1737,Z1737⟩,⟨(R u113 Z2632 113),(R (R Z7150 u54 54) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z5135,Z1025,Z1025⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R Z6526 u54 54) u118 118),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z3068,Z7411,Z3068,Z3068⟩⟩,⟨⟨(R Z298 u86 86),Z4478,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u90 Z1320 90),(R Z5384 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2235,(R Z6843 u68 68),Z2235,Z2235⟩,⟨(R u127 Z3248 127),Z7692,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z567,(R Z4797 u86 86),Z567,Z567⟩,⟨Z1494,(R Z5658 u96 96),Z1494,Z1494⟩,⟨Z2368,(R Z6998 u116 116),Z2368,Z2368⟩,Z3464⟩,⟨⟨(R u15 Z731 15),(R Z4982 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u103 Z1798 103),(R Z5841 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2738 113),(R (R Z7186 u54 54) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3704⟩⟩,⟨⟨⟨Z146,(R (R Z4078 u76 76) u96 96),Z146,Z146⟩,⟨Z1082,(R Z5158 u106 106),Z1082,Z1082⟩,⟨Z2084,(R Z6714 u68 68),Z2084,Z2084⟩,⟨Z3113,(R (R Z7459 u54 54) u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u40 Z360 40),Z4554,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u90 Z1337 90),Z5433,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u48 Z2255 48),(R (R Z6875 u68 68) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u63 Z3269 63),Z7736,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4858 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1525 u26 26),(R Z5708 u96 96),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2514 49),Z7043,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3533⟩,⟨⟨(R u15 Z760 15),(R (R Z5009 u76 76) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1830 40),(R Z6006 u68 68),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 (R u103 Z2852 103) 127),Z7244,(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R Z5041 u76 76) u106 106),Z864,Z864⟩,⟨Z1896,Z6146,Z1896,Z1896⟩,⟨Z2965,Z7295,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),(R Z4254 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1171,(R (R Z5345 u86 86) u106 106),Z1171,Z1171⟩,⟨Z2143,(R (R (R Z6762 u54 54) u68 68) u118 118),Z2143,Z2143⟩,⟨(R u127 Z3164 127),Z7634,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4724,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R Z5591 u106 106),Z1389,Z1389⟩,⟨Z2326,Z6912,Z2326,Z2326⟩,⟨Z3351,(R (R Z7789 u54 54) u118 118),Z3351,Z3351⟩⟩,⟨⟨Z694,(R Z4909 u76 76),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5754 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z7116 u54 54) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z949 84),(R Z5085 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1942,Z6346,Z1942,Z1942⟩,⟨(R u63 Z3024 63),(R (R Z7360 u54 54) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z272,Z4334,Z272,Z272⟩,⟨(R u90 Z1268 90),(R (R Z5368 u86 86) u96 96),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2193,(R Z6820 u68 68),Z2193,Z2193⟩,⟨Z3222,(R (R Z7665 u54 54) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4758,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1464,Z5623,Z1464,Z1464⟩,⟨(R u48 Z2352 48),Z6973,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3420,(R Z7843 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z714,(R (R Z4949 u76 76) u86 86),Z714,Z714⟩,⟨Z1757,Z5786,Z1757,Z1757⟩,⟨(R u113 Z2636 113),(R (R Z7161 u54 54) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4022 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1046,(R Z5139 u96 96),Z1046,Z1046⟩,⟨(R (R u103 Z2029 103) u111 111),Z6566,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z3082,Z7423,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z314 15),Z4502,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1324 90),(R (R Z5397 u86 86) u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2240 u111 111),(R Z6850 u68 68),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3253 127),(R (R Z7703 u54 54) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z581,(R Z4827 u96 96),Z581,Z581⟩,⟨Z1499,Z5663,Z1499,Z1499⟩,⟨Z2384,(R (R Z7014 u54 54) u118 118),Z2384,Z2384⟩,Z3491⟩,⟨⟨(R u79 Z742 79),(R Z4990 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u103 Z1809 103),(R Z5851 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2745 113),(R (R Z7200 u54 54) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4098 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5163,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2109,(R Z6721 u68 68),Z2109,Z2109⟩,⟨Z3120,Z7482,Z3120,Z3120⟩⟩,⟨⟨(R Z374 u24 24),Z4580,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1341,(R Z5447 u106 106),Z1341,Z1341⟩,⟨(R u48 Z2259 48),(R (R (R Z6879 u54 54) u68 68) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3273 63),Z7754,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4865,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1545 90),(R Z5714 u96 96),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2525 113),Z7052,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3540⟩,⟨⟨(R u15 Z764 15),(R (R Z5014 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1834,(R Z6026 u68 68),Z1834,Z1834⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z7253,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R Z5050 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u103 Z1911 103),(R (R Z6162 u54 54) u118 118),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R Z2987 u26 26),Z7322,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z244,(R Z4274 u86 86),Z244,Z244⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5351 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2147,(R Z6781 u68 68),Z2147,Z2147⟩,⟨Z3183,(R Z7640 u116 116),Z3183,Z3183⟩⟩,⟨⟨Z455,(R Z4738 u76 76),Z455,Z455⟩,⟨Z1394,(R (R Z5601 u96 96) u106 106),Z1394,Z1394⟩,⟨Z2330,Z6916,Z2330,Z2330⟩,⟨Z3357,(R (R Z7810 u54 54) u118 118),Z3357,Z3357⟩⟩,⟨⟨Z702,(R Z4916 u76 76),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5759,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2576 113),(R (R Z7126 u54 54) u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3895,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,(R Z5116 u96 96),Z961,Z961⟩,⟨Z1968,Z6446,Z1968,Z1968⟩,⟨(R u127 Z3049 127),(R (R Z7375 u54 54) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z284,Z4366,Z284,Z284⟩,⟨Z1277,(R Z5373 u86 86),Z1277,Z1277⟩,⟨(R Z2214 u47 47),(R Z6830 u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3227 u118 118),Z7677,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z524 15),Z4765,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,(R Z5637 u106 106),Z1470,Z1470⟩,⟨(R u48 Z2360 48),(R (R Z6980 u54 54) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3452,(R Z7847 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z718,(R (R Z4955 u76 76) u96 96),Z718,Z718⟩,⟨(R Z1762 u106 106),(R Z5797 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2670 u20 20),Z7166,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1065,(R Z5146 u96 96),Z1065,Z1065⟩,⟨(R u48 (R u40 Z2045 40) 48),(R (R Z6682 u54 54) u118 118),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z3091,Z7435,Z3091,Z3091⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z4518 u96 96),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨(R u90 Z1329 90),(R Z5405 u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2245,(R (R (R Z6854 u54 54) u68 68) u118 118),Z2245,Z2245⟩,⟨(R u127 Z3259 127),(R Z7724 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z590,Z4837,Z590,Z590⟩,⟨Z1504,Z5671,Z1504,Z1504⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7028 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3498⟩,⟨⟨(R u79 Z747 79),(R Z4999 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1819 40),Z5872,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2834 127),Z7228,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3739⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4126 u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1141,(R Z5176 u106 106),Z1141,Z1141⟩,⟨Z2128,(R Z6731 u68 68),Z2128,Z2128⟩,⟨Z3124,Z7567,Z3124,Z3124⟩⟩,⟨⟨Z406,(R Z4595 u106 106),Z406,Z406⟩,⟨Z1355,(R Z5466 u106 106),Z1355,Z1355⟩,⟨Z2276,Z6884,Z2276,Z2276⟩,⟨(R u127 Z3295 127),Z7758,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z671,Z4871,Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5719 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z7067,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3559⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5019 u76 76),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1838,Z6062,Z1838,Z1838⟩,⟨(R u49 Z2929 49),(R (R Z7270 u54 54) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z5075 u86 86),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1924,(R (R Z6225 u54 54) u118 118),Z1924,Z1924⟩,⟨(R u90 Z2995 90),(R (R Z7341 u54 54) u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z261,(R Z4290 u86 86),Z261,Z261⟩,⟨Z1248,(R (R Z5356 u86 86) u106 106),Z1248,Z1248⟩,⟨Z2151,(R (R Z6790 u68 68) u116 116),Z2151,Z2151⟩,⟨(R Z3201 u54 54),Z7647,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4744 u76 76) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1413,(R Z5607 u96 96),Z1413,Z1413⟩,⟨(R Z2343 u111 111),Z6931,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3375,Z7833,Z3375,Z3375⟩⟩,⟨⟨Z706,(R (R Z4939 u76 76) u86 86),Z706,Z706⟩,⟨Z1733,(R Z5771 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2596 49),(R Z7134 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3974 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5126,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6482 u116 116),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z3057 127),(R (R Z7393 u54 54) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4466,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1316 90),(R Z5379 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2223,(R (R (R Z6837 u54 54) u68 68) u118 118),Z2223,Z2223⟩,⟨(R u63 Z3234 63),(R (R Z7683 u54 54) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4789 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,Z5651,Z1480,Z1480⟩,⟨(R u48 Z2364 48),(R Z6989 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3458⟩,⟨⟨Z722,(R Z4964 u76 76),Z722,Z722⟩,⟨(R Z1788 u39 39),Z5808,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2700,(R Z7171 u116 116),Z2700,Z2700⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4060 u76 76) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),Z5152,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z2049 40),(R (R (R Z6702 u54 54) u116 116) u118 118),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3101,(R Z7441 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4534 u96 96),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u90 Z1333 90),(R Z5415 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u48 Z2249 48),(R (R Z6871 u68 68) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3265 63),(R (R Z7728 u54 54) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4850 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1514,(R Z5690 u106 106),Z1514,Z1514⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R (R Z7034 u54 54) u116 116) u118 118),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3517⟩,⟨⟨(R u79 Z752 79),(R (R Z5003 u76 76) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1825 40),(R Z5978 u68 68),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 (R u103 Z2846 103) 127),(R Z7235 u116 116),(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4150,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1153 u24 24),Z5186,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2134 u106 106),(R Z6742 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3139 63),(R Z7594 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4654 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,(R Z5488 u106 106),Z1364,Z1364⟩,⟨(R (R Z2293 u76 76) u112 112),Z6896,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3319,Z7762,Z3319,Z3319⟩⟩,⟨⟨Z682,(R Z4884 u106 106),Z682,Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5733 u96 96) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R (R Z7080 u54 54) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5024 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z6094 u54 54) u118 118),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2946 113),Z7283,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5037 u76 76) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1881,Z6122,Z1881,Z1881⟩,⟨(R u113 Z2956 113),(R Z7291 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4178,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1161 88),(R (R Z5341 u86 86) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2140,(R Z6752 u68 68),Z2140,Z2140⟩,⟨(R u127 Z3154 127),(R (R (R Z7630 u54 54) u116 116) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4698,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,Z5506,Z1383,Z1383⟩,⟨(R Z2317 u47 47),Z6905,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3326,(R (R Z7768 u54 54) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z691,Z4902,Z691,Z691⟩,⟨(R Z1630 u24 24),(R Z5750 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2543 49),Z7112,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R (R Z5081 u86 86) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1935 40),Z6334,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u90 Z3009 90),Z7356,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z268,(R Z4310 u86 86),Z268,Z268⟩,⟨(R u90 Z1264 90),(R (R Z5364 u86 86) u96 96),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2156,(R (R (R Z6816 u54 54) u68 68) u118 118),Z2156,Z2156⟩,⟨Z3215,(R Z7657 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R Z485 u26 26),(R Z4750 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5616,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u48 Z2349 48),(R (R Z6969 u54 54) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3413,(R (R (R Z7840 u54 54) u116 116) u118 118),Z3413,Z3413⟩⟩,⟨⟨Z711,(R (R (R Z4945 u76 76) u86 86) u106 106),Z711,Z711⟩,⟨Z1750,Z5780,Z1750,Z1750⟩,⟨(R u113 Z2633 113),Z7158,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4006 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1026,Z5136,Z1026,Z1026⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z6558 u116 116),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z3071,Z7412,Z3071,Z3071⟩⟩,⟨⟨(R Z299 u86 86),(R Z4486 u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u90 Z1321 90),(R Z5387 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2236 u111 111),(R (R Z6845 u68 68) u116 116),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3249 127),Z7693,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z577,(R Z4798 u86 86),Z577,Z577⟩,⟨Z1495,(R Z5660 u96 96),Z1495,Z1495⟩,⟨Z2373,(R (R Z6999 u54 54) u118 118),Z2373,Z2373⟩,Z3465⟩,⟨⟨(R u15 Z732 15),(R (R Z4984 u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1799,(R Z5844 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2739 113),Z7191,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3706⟩⟩,⟨⟨⟨Z150,(R Z4082 u76 76),Z150,Z150⟩,⟨Z1084,Z5159,Z1084,Z1084⟩,⟨Z2104,(R Z6715 u68 68),Z2104,Z2104⟩,⟨Z3116,(R (R Z7477 u54 54) u118 118),Z3116,Z3116⟩⟩,⟨⟨(R u40 Z366 40),(R Z4562 u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u90 Z1338 90),(R Z5436 u106 106),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2256,(R (R (R Z6876 u54 54) u68 68) u118 118),Z2256,Z2256⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7738 u116 116),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4859,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1532 90),(R (R Z5710 u96 96) u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2515 49),Z7047,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3536⟩,⟨⟨(R u15 Z761 15),(R (R Z5010 u76 76) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1831 40),(R Z6014 u68 68),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2859,(R (R Z7246 u54 54) u118 118),Z2859,Z2859⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,(R Z5044 u76 76),Z883,Z883⟩,⟨(R u103 Z1899 103),Z6154,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2977,Z7296,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z237 65),(R Z4262 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,(R Z5346 u86 86),Z1181,Z1181⟩,⟨Z2144,(R Z6768 u68 68),Z2144,Z2144⟩,⟨(R u127 Z3165 127),Z7637,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4730,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z5596,Z1390,Z1390⟩,⟨Z2327,Z6913,Z2327,Z2327⟩,⟨Z3352,(R (R Z7792 u54 54) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z695,(R (R Z4910 u76 76) u96 96),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5755,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z7117,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),(R Z5086 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1955,Z6434,Z1955,Z1955⟩,⟨(R u63 Z3025 63),Z7361,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z275,(R Z4342 u106 106),Z275,Z275⟩,⟨(R u90 Z1271 90),(R (R Z5370 u86 86) u96 96),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2210 u47 47),(R (R Z6826 u68 68) u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3224 u118 118),Z7673,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z512,Z4759,Z512,Z512⟩,⟨Z1465,Z5624,Z1465,Z1465⟩,⟨Z2355,Z6977,Z2355,Z2355⟩,⟨Z3432,(R (R Z7844 u54 54) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z715,(R (R Z4950 u76 76) u86 86),Z715,Z715⟩,⟨(R Z1759 u106 106),Z5787,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2645 u116 116),Z7162,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4026,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1048,(R (R Z5141 u96 96) u106 106),Z1048,Z1048⟩,⟨(R u48 (R u40 Z2041 40) 48),(R (R Z6622 u54 54) u118 118),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z3085,Z7429,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z317 15),Z4506,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1326 90),(R (R Z5400 u86 86) u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2241 u111 111),(R Z6851 u68 68),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3254 127),(R (R Z7710 u54 54) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z585,(R Z4831 u106 106),Z585,Z585⟩,⟨Z1500,Z5667,Z1500,Z1500⟩,⟨Z2394,(R (R Z7025 u54 54) u118 118),Z2394,Z2394⟩,Z3493⟩,⟨⟨(R u79 Z743 79),(R (R Z4991 u76 76) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u103 Z1810 103),Z5860,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2750 u118 118),Z7216,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3722⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4100 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5164,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2121,(R Z6726 u68 68),Z2121,Z2121⟩,⟨(R Z3121 u116 116),(R (R Z7484 u54 54) u118 118),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u88 Z382 88),Z4586,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1343,(R Z5454 u96 96),Z1343,Z1343⟩,⟨(R u48 Z2260 48),(R (R (R (R Z6881 u54 54) u68 68) u116 116) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7755,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4866,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5715 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2526 113),Z7058,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3542⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5015 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1835 40),Z6030,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2912,(R (R Z7255 u54 54) u118 118),Z2912,Z2912⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5054 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u103 Z1912 103),Z6166,(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨(R Z2989 u26 26),(R (R Z7330 u54 54) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z247,(R Z4276 u86 86),Z247,Z247⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5352 u86 86) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2148,(R Z6782 u68 68),Z2148,Z2148⟩,⟨Z3196,(R (R Z7641 u54 54) u118 118),Z3196,Z3196⟩⟩,⟨⟨Z459,(R (R Z4740 u76 76) u96 96),Z459,Z459⟩,⟨Z1400,(R Z5602 u96 96),Z1400,Z1400⟩,⟨Z2338,Z6921,Z2338,Z2338⟩,⟨Z3359,(R (R Z7813 u54 54) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z703,(R Z4918 u76 76),Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5760,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2577 113),Z7131,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3903,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,Z5118,Z969,Z969⟩,⟨(R (R Z1971 u104 104) u118 118),Z6454,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z3050 127),(R (R Z7386 u54 54) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z286,Z4422,Z286,Z286⟩,⟨Z1280,(R (R Z5375 u86 86) u106 106),Z1280,Z1280⟩,⟨Z2217,(R Z6833 u68 68),Z2217,Z2217⟩,⟨(R Z3228 u118 118),Z7678,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z531 15),Z4767,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,Z5644,Z1471,Z1471⟩,⟨(R u48 Z2361 48),Z6981,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3454,(R (R Z7848 u54 54) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z719,(R Z4956 u76 76),Z719,Z719⟩,⟨(R Z1763 u106 106),(R Z5799 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2671 u20 20),(R (R Z7168 u54 54) u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1069,(R Z5147 u96 96),Z1069,Z1069⟩,⟨(R u40 Z2046 40),(R Z6690 u116 116),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3094,Z7438,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z340 79),(R Z4520 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1330 90),(R Z5406 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2246,(R (R (R Z6861 u54 54) u68 68) u118 118),Z2246,Z2246⟩,⟨(R u127 Z3261 127),(R (R Z7725 u54 54) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,Z4839,Z618,Z618⟩,⟨Z1508,(R Z5673 u106 106),Z1508,Z1508⟩,⟨(R Z2398 u112 112),(R (R Z7029 u54 54) u118 118),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3500⟩,⟨⟨(R u79 Z748 79),(R Z5000 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1820,(R Z5954 u68 68),Z1820,Z1820⟩,⟨(R u127 Z2837 127),Z7229,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3745⟩⟩,⟨⟨⟨Z194,Z4130,Z194,Z194⟩,⟨Z1142,(R Z5177 u106 106),Z1142,Z1142⟩,⟨(R Z2130 u106 106),(R Z6733 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3127 63),(R (R Z7576 u54 54) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4610,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,Z5471,Z1356,Z1356⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6889,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7759,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z676,Z4873,Z676,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5722 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z7070,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3560⟩,⟨⟨(R u79 Z786 79),(R Z5020 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1846,Z6078,Z1846,Z1846⟩,⟨(R u49 Z2932 49),Z7279,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z906 84),(R Z5076 u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 Z1925 40),(R (R Z6226 u54 54) u118 118),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u90 Z2998 90),Z7343,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z262,(R Z4294 u86 86),Z262,Z262⟩,⟨(R Z1256 u26 26),(R Z5360 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2152,(R (R (R Z6791 u54 54) u68 68) u118 118),Z2152,Z2152⟩,⟨(R Z3203 u54 54),Z7648,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z481,(R Z4745 u76 76),Z481,Z481⟩,⟨(R (R Z1418 u20 20) u26 26),Z5608,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2344 u111 111),Z6941,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3378,(R (R Z7835 u54 54) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z707,(R (R Z4940 u76 76) u86 86),Z707,Z707⟩,⟨Z1734,(R Z5772 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2597 49),(R (R Z7135 u54 54) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3978,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5127 u96 96),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6486 u54 54) u118 118),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z3061 127),(R (R (R Z7395 u54 54) u116 116) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z295,(R Z4470 u96 96),Z295,Z295⟩,⟨(R u90 Z1317 90),(R Z5380 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2224,(R Z6838 u68 68),Z2224,Z2224⟩,⟨(R u63 Z3237 63),Z7684,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4790 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,(R Z5653 u96 96),Z1481,Z1481⟩,⟨Z2365,(R (R Z6990 u54 54) u118 118),Z2365,Z2365⟩,Z3460⟩,⟨⟨Z723,(R Z4979 u76 76),Z723,Z723⟩,⟨Z1789,Z5810,Z1789,Z1789⟩,⟨(R u49 Z2712 49),(R (R Z7172 u54 54) u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4062 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),Z5154,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z6706 u116 116),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3107,(R (R Z7442 u54 54) u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4542 u96 96),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u90 Z1334 90),(R Z5416 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2252,(R (R (R Z6872 u54 54) u68 68) u118 118),Z2252,Z2252⟩,⟨(R u63 Z3266 63),Z7729,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4852 u96 96) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1515,(R Z5691 u106 106),Z1515,Z1515⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z7035 u116 116),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3527⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1827,(R Z5982 u68 68),Z1827,Z1827⟩,⟨(R u127 Z2847 127),(R (R Z7236 u54 54) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4154,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1154 u24 24),Z5190,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,(R Z6743 u68 68),Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R (R Z7595 u54 54) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4662 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1366,(R Z5489 u106 106),Z1366,Z1366⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z6899 u54 54) u118 118),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3320,(R (R Z7764 u54 54) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z683,(R Z4886 u106 106),Z683,Z683⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5735 u96 96) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z7102,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3579⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5026 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1868 u68 68) u116 116),Z6098,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2947 113),(R (R Z7285 u54 54) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3848,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5039 u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1893 u39 39),Z6130,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u113 Z2958 113),(R (R Z7292 u54 54) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4182,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1162 88),(R Z5342 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2141,(R Z6754 u68 68),Z2141,Z2141⟩,⟨(R u127 Z3162 127),(R (R Z7632 u54 54) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4706,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1387,(R Z5587 u96 96),Z1387,Z1387⟩,⟨(R Z2318 u47 47),Z6906,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3327,(R Z7784 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z692,(R (R Z4905 u76 76) u86 86),Z692,Z692⟩,⟨(R Z1631 u24 24),(R Z5751 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2544 49),Z7113,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R Z941 u20 20),(R Z5082 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1937 40),(R Z6338 u116 116),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z3012 u106 106),Z7357,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z269,Z4322,Z269,Z269⟩,⟨(R u90 Z1265 90),(R (R (R Z5366 u86 86) u96 96) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2189,(R Z6818 u68 68),Z2189,Z2189⟩,⟨Z3216,(R (R Z7658 u54 54) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u90 Z491 90),(R Z4752 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1447,(R Z5618 u106 106),Z1447,Z1447⟩,⟨(R u48 Z2350 48),Z6971,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3417,(R Z7841 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z712,(R (R Z4946 u76 76) u86 86),Z712,Z712⟩,⟨Z1751,Z5781,Z1751,Z1751⟩,⟨(R u113 Z2634 113),Z7159,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3637⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4012,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1037,Z5137,Z1037,Z1037⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R Z6561 u54 54) u118 118),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z3073,Z7418,Z3073,Z3073⟩⟩,⟨⟨Z300,Z4490,Z300,Z300⟩,⟨(R u90 Z1322 90),(R Z5388 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2237 u111 111),(R (R (R Z6846 u54 54) u68 68) u118 118),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3250 127),(R Z7694 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,(R Z4806 u106 106),Z579,Z579⟩,⟨Z1496,(R Z5661 u96 96),Z1496,Z1496⟩,⟨Z2382,Z7000,Z2382,Z2382⟩,Z3488⟩,⟨⟨(R u15 Z738 15),(R Z4986 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1800,(R Z5846 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2743 113),Z7197,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3716⟩⟩,⟨⟨⟨Z152,(R Z4086 u76 76),Z152,Z152⟩,⟨Z1093,Z5160,Z1093,Z1093⟩,⟨Z2107,(R Z6719 u68 68),Z2107,Z2107⟩,⟨(R Z3118 u116 116),(R Z7480 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u40 Z368 40),Z4570,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u90 Z1339 90),Z5441,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2257,(R Z6877 u68 68),Z2257,Z2257⟩,⟨(R u63 Z3271 63),(R (R Z7739 u54 54) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4861 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1533 90),(R Z5711 u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2518 49),Z7048,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3538⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z5011 u76 76) u96 96),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1832,(R (R Z6018 u68 68) u116 116),Z1832,Z1832⟩,⟨(R u40 Z2865 40),Z7251,(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5045 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u103 Z1900 103),(R Z6158 u116 116),(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨Z2982,Z7302,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z238 65),(R Z4266 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5349 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2145,(R Z6774 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3166 127),Z7638,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4733 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,(R Z5598 u96 96),Z1392,Z1392⟩,⟨Z2328,(R Z6914 u116 116),Z2328,Z2328⟩,⟨Z3353,(R (R (R Z7794 u54 54) u116 116) u118 118),Z3353,Z3353⟩⟩,⟨⟨Z696,(R Z4911 u76 76),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5756,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),Z7118,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z951 84),(R Z5087 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1957,(R Z6438 u116 116),Z1957,Z1957⟩,⟨(R u63 Z3037 63),(R (R Z7368 u54 54) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z277,Z4350,Z277,Z277⟩,⟨Z1273,(R (R Z5371 u86 86) u96 96),Z1273,Z1273⟩,⟨(R Z2211 u47 47),(R (R (R Z6827 u54 54) u68 68) u118 118),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z3225 u118 118),Z7674,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4761 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1468,(R Z5635 u106 106),Z1468,Z1468⟩,⟨Z2358,Z6978,Z2358,Z2358⟩,⟨Z3434,Z7845,Z3434,Z3434⟩⟩,⟨⟨Z716,(R (R Z4951 u76 76) u86 86),Z716,Z716⟩,⟨(R Z1760 u106 106),Z5788,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2664,Z7163,Z2664,Z2664⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4030,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1063,(R Z5143 u96 96),Z1063,Z1063⟩,⟨(R u40 Z2042 40),(R (R Z6666 u54 54) u118 118),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3086,(R (R Z7432 u54 54) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z328 79),Z4510,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1327 90),(R (R Z5401 u86 86) u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2242,(R Z6852 u68 68),Z2242,Z2242⟩,⟨(R u127 Z3256 127),(R (R Z7721 u54 54) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z586,Z4835,Z586,Z586⟩,⟨Z1502,Z5669,Z1502,Z1502⟩,⟨(R (R Z2395 u106 106) u112 112),Z7026,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3495⟩,⟨⟨(R u79 Z744 79),(R Z4992 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,Z5866,Z1815,Z1815⟩,⟨Z2806,(R (R Z7225 u54 54) u118 118),Z2806,Z2806⟩,Z3733⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4114 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5173 u106 106),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2122,(R (R Z6728 u68 68) u116 116),Z2122,Z2122⟩,⟨(R Z3122 u116 116),(R (R (R Z7486 u54 54) u116 116) u118 118),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4593 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1344,(R (R Z5457 u96 96) u106 106),Z1344,Z1344⟩,⟨(R u48 Z2261 48),(R (R Z6882 u68 68) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3291 127),(R Z7756 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4867,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1553,(R Z5716 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2527 113),Z7062,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3553⟩,⟨⟨(R u15 Z766 15),(R Z5016 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1836 40),Z6050,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2920 49),Z7256,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z889 u26 26),(R Z5055 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u103 Z1913 103),Z6194,(R u103 Z1913 103),(R u103 Z1913 103)⟩,⟨(R Z2990 u26 26),Z7332,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z251,(R Z4278 u86 86),Z251,Z251⟩,⟨Z1235,(R Z5353 u86 86),Z1235,Z1235⟩,⟨Z2149,(R Z6783 u68 68),Z2149,Z2149⟩,⟨(R Z3199 u54 54),Z7642,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z460,(R Z4741 u76 76),Z460,Z460⟩,⟨Z1401,(R Z5603 u96 96),Z1401,Z1401⟩,⟨Z2340,Z6927,Z2340,Z2340⟩,⟨Z3366,(R (R (R Z7815 u54 54) u116 116) u118 118),Z3366,Z3366⟩⟩,⟨⟨Z704,(R Z4919 u76 76),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5768 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2593 u116 116) u118 118),Z7132,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3911 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5124,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z1972 u104 104),Z6470,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3051 127),Z7387,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z288,(R Z4426 u96 96),Z288,Z288⟩,⟨Z1287,(R Z5376 u86 86),Z1287,Z1287⟩,⟨Z2218,(R Z6834 u68 68),Z2218,Z2218⟩,⟨(R Z3229 u118 118),(R (R Z7680 u54 54) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4786 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,Z5646,Z1478,Z1478⟩,⟨(R u48 Z2362 48),Z6987,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3455,(R (R (R Z7849 u54 54) u116 116) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z720,(R Z4957 u76 76),Z720,Z720⟩,⟨Z1765,(R Z5800 u106 106),Z1765,Z1765⟩,⟨(R Z2672 u20 20),Z7169,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4050 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),Z5148,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R (R Z6694 u54 54) u118 118),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z3096,Z7439,Z3096,Z3096⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z4526 u96 96) u106 106),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u90 Z1331 90),(R Z5409 u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u48 Z2247 48),(R Z6869 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7726,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4847,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1509,Z5678,Z1509,Z1509⟩,⟨(R Z2399 u106 106),Z7030,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3505⟩,⟨⟨(R u79 Z749 79),(R Z5001 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,(R Z5958 u68 68),Z1822,Z1822⟩,⟨(R u127 (R u103 Z2840 103) 127),Z7233,(R u127 (R u103 Z2840 103) 127),(R u127 (R u103 Z2840 103) 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4142,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1150 u24 24),Z5184,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2131 u106 106),(R Z6737 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3128 63),Z7584,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4614,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1362,(R Z5474 u106 106),Z1362,Z1362⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6891,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3317,(R Z7760 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z677,Z4874,Z677,Z677⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5723 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z7071,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3572⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z5022 u76 76) u106 106),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6090 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2940 113),(R (R Z7281 u54 54) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5077 u86 86) u96 96),Z917,Z917⟩,⟨(R u40 Z1928 40),Z6230,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3002,Z7348,Z3002,Z3002⟩⟩,⟨⟨Z263,(R Z4302 u86 86),Z263,Z263⟩,⟨(R Z1259 u26 26),(R Z5361 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2153,(R Z6807 u68 68),Z2153,Z2153⟩,⟨Z3209,(R Z7649 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R Z482 u26 26),(R Z4746 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5612,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R Z2345 u111 111),Z6942,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3380,Z7836,Z3380,Z3380⟩⟩,⟨⟨Z708,(R (R (R Z4941 u76 76) u86 86) u96 96),Z708,Z708⟩,⟨Z1735,(R Z5773 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2598 49),Z7136,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3986 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5128,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u103 Z2015 103),Z6490,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u127 Z3062 127),(R Z7396 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4474,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u90 Z1318 90),(R Z5381 u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2229,(R Z6839 u68 68),Z2229,Z2229⟩,⟨(R u63 Z3238 63),(R (R (R Z7685 u54 54) u116 116) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4792 u86 86) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,(R Z5654 u96 96),Z1482,Z1482⟩,⟨Z2366,Z6995,Z2366,Z2366⟩,Z3462⟩,⟨⟨(R u15 Z726 15),(R (R Z4980 u76 76) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u103 Z1796 103),Z5814,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2717 49),Z7177,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4070 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1075,Z5155,Z1075,Z1075⟩,⟨(R u40 (R Z2053 u39 39) 40),(R (R Z6710 u54 54) u118 118),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨Z3109,(R Z7450 u116 116),Z3109,Z3109⟩⟩,⟨⟨Z353,(R Z4546 u96 96),Z353,Z353⟩,⟨(R u90 Z1335 90),(R Z5417 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u48 Z2253 48),(R Z6873 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7730 u54 54) u116 116) u118 118),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4856 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,Z5705,Z1516,Z1516⟩,⟨(R u49 Z2509 49),(R (R Z7036 u54 54) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3528⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5006 u76 76) u96 96),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1828,(R Z5986 u68 68),Z1828,Z1828⟩,⟨(R u127 (R u103 Z2849 103) 127),Z7239,(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4162 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1156 88),Z5191,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2137,(R (R (R Z6746 u54 54) u68 68) u118 118),Z2137,Z2137⟩,⟨(R u127 Z3151 127),(R (R Z7603 u54 54) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4666 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,(R Z5491 u106 106),Z1369,Z1369⟩,⟨Z2295,Z6900,Z2295,Z2295⟩,⟨Z3323,Z7765,Z3323,Z3323⟩⟩,⟨⟨Z688,(R Z4887 u106 106),Z688,Z688⟩,⟨(R Z1627 u24 24),(R (R Z5736 u96 96) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2538 113),(R (R Z7105 u54 54) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3581⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5027 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6102,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2952 113),(R (R Z7288 u54 54) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3849,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5040 u76 76) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1894 u39 39),Z6138,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2961,Z7294,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z227 65),Z4186,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R Z5343 u86 86),Z1167,Z1167⟩,⟨Z2142,(R Z6759 u68 68),Z2142,Z2142⟩,⟨(R u127 Z3163 127),Z7633,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4722,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5588,Z1388,Z1388⟩,⟨(R Z2319 u47 47),Z6907,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3328,(R Z7788 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z693,(R Z4908 u76 76),Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5752 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),Z7114,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R Z5083 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z1939 40),(R (R Z6342 u54 54) u118 118),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z3018,(R Z7359 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z270,(R Z4326 u96 96),Z270,Z270⟩,⟨(R u90 Z1267 90),(R (R Z5367 u86 86) u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2191,(R Z6819 u68 68),Z2191,Z2191⟩,⟨Z3219,(R Z7664 u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u90 Z502 90),(R Z4757 u96 96),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1452,Z5622,Z1452,Z1452⟩,⟨(R u48 Z2351 48),Z6972,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3418,(R (R Z7842 u54 54) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z713,(R (R Z4947 u76 76) u86 86),Z713,Z713⟩,⟨Z1754,Z5782,Z1754,Z1754⟩,⟨(R u113 Z2635 113),(R Z7160 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3639⟩⟩,⟨⟨⟨Z88,Z4014,Z88,Z88⟩,⟨Z1045,(R Z5138 u96 96),Z1045,Z1045⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R Z6562 u54 54) u118 118),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z3080,(R (R Z7421 u54 54) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z308 15),Z4494,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1323 90),(R Z5389 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2238 u111 111),(R Z6847 u68 68),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3252 127),(R (R Z7695 u54 54) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z580,Z4811,Z580,Z580⟩,⟨Z1497,(R Z5662 u96 96),Z1497,Z1497⟩,⟨Z2383,(R (R Z7007 u54 54) u118 118),Z2383,Z2383⟩,Z3489⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4988 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u103 Z1808 103),(R Z5850 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2744 113),Z7198,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3718⟩⟩,⟨⟨⟨Z159,(R (R Z4094 u76 76) u106 106),Z159,Z159⟩,⟨(R Z1097 u24 24),Z5162,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2108,(R Z6720 u68 68),Z2108,Z2108⟩,⟨(R Z3119 u116 116),(R (R Z7481 u54 54) u118 118),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u40 Z371 40),Z4578,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u90 Z1340 90),Z5444,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2258,(R (R Z6878 u68 68) u116 116),Z2258,Z2258⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7746 u54 54) u118 118),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4863,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1536,(R Z5712 u96 96),Z1536,Z1536⟩,⟨(R u49 Z2524 49),(R (R Z7051 u54 54) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3539⟩,⟨⟨(R u15 Z763 15),(R Z5012 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1833,(R (R (R Z6022 u54 54) u68 68) u118 118),Z1833,Z1833⟩,⟨(R (R Z2881 u24 24) u54 54),Z7252,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z5048 u76 76),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u103 Z1901 103),(R (R Z6161 u54 54) u118 118),(R u103 Z1901 103),(R u103 Z1901 103)⟩,⟨Z2986,(R (R Z7305 u54 54) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4270 u86 86) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5350 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2146,(R (R (R Z6777 u54 54) u68 68) u118 118),Z2146,Z2146⟩,⟨Z3177,Z7639,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4735 u76 76) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R Z5599 u96 96),Z1393,Z1393⟩,⟨Z2329,(R (R Z6915 u54 54) u118 118),Z2329,Z2329⟩,⟨Z3355,(R (R Z7796 u54 54) u118 118),Z3355,Z3355⟩⟩,⟨⟨Z697,(R Z4912 u76 76),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5758,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z7123,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),(R Z5095 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1959,(R (R Z6442 u54 54) u118 118),Z1959,Z1959⟩,⟨(R u127 Z3045 127),Z7372,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z282,Z4358,Z282,Z282⟩,⟨Z1274,(R (R Z5372 u86 86) u96 96),Z1274,Z1274⟩,⟨(R Z2212 u47 47),(R Z6829 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3226,(R (R Z7676 u54 54) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z519 15),Z4763,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1469,(R Z5636 u106 106),Z1469,Z1469⟩,⟨(R u48 Z2359 48),(R Z6979 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3437,(R (R (R Z7846 u54 54) u116 116) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z717,(R Z4953 u76 76),Z717,Z717⟩,⟨Z1761,(R Z5796 u106 106),Z1761,Z1761⟩,⟨(R Z2669 u20 20),(R (R Z7165 u54 54) u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4042,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1064,(R Z5145 u96 96),Z1064,Z1064⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6670,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z3087,Z7434,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z331 79),(R Z4514 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1328 90),(R (R Z5402 u86 86) u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u48 Z2243 48),(R (R Z6853 u68 68) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3257 127),Z7723,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z588,Z4836,Z588,Z588⟩,⟨Z1503,Z5670,Z1503,Z1503⟩,⟨(R (R Z2396 u106 106) u112 112),Z7027,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3496⟩,⟨⟨(R u79 Z745 79),(R Z4993 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,Z5868,Z1818,Z1818⟩,⟨(R u63 Z2815 63),Z7227,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3735⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4118 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1129,(R Z5175 u106 106),Z1129,Z1129⟩,⟨Z2125,(R (R (R Z6729 u54 54) u68 68) u118 118),Z2125,Z2125⟩,⟨(R Z3123 u116 116),(R (R Z7488 u54 54) u118 118),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4594 u106 106),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1349,(R Z5462 u96 96),Z1349,Z1349⟩,⟨Z2262,(R (R (R Z6883 u54 54) u68 68) u118 118),Z2262,Z2262⟩,⟨(R u127 Z3292 127),(R (R Z7757 u54 54) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z669,(R Z4869 u106 106),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5718 u96 96) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z7066 u54 54) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3555⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5018 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1837 40),Z6054,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2921 49),(R (R Z7263 u54 54) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z5056 u76 76),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1922,(R Z6222 u116 116),Z1922,Z1922⟩,⟨Z2992,(R Z7340 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z256,(R (R Z4286 u86 86) u106 106),Z256,Z256⟩,⟨Z1247,(R Z5354 u86 86),Z1247,Z1247⟩,⟨Z2150,(R Z6788 u68 68),Z2150,Z2150⟩,⟨Z3200,Z7646,Z3200,Z3200⟩⟩,⟨⟨Z472,(R Z4742 u76 76),Z472,Z472⟩,⟨Z1404,(R Z5605 u96 96),Z1404,Z1404⟩,⟨(R Z2342 u111 111),(R (R Z6930 u54 54) u118 118),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3372,(R (R Z7817 u54 54) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4920 u76 76),Z705,Z705⟩,⟨Z1712,(R Z5769 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2595 49),Z7133,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3927,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),Z5125,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6478,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z3056 127),(R (R Z7390 u54 54) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z291,Z4446,Z291,Z291⟩,⟨(R u90 Z1315 90),(R Z5377 u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2219,(R (R Z6836 u68 68) u116 116),Z2219,Z2219⟩,⟨(R u63 Z3232 63),Z7681,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4788 u86 86) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1479,Z5650,Z1479,Z1479⟩,⟨(R u48 Z2363 48),Z6988,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3456,(R (R (R Z7852 u54 54) u116 116) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z721,(R (R Z4959 u76 76) u106 106),Z721,Z721⟩,⟨Z1774,(R Z5801 u106 106),Z1774,Z1774⟩,⟨(R Z2673 u20 20),(R (R (R Z7170 u54 54) u116 116) u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4058 u76 76) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),(R Z5150 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6698,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z3100,Z7440,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z343 79),(R Z4530 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1332 90),(R Z5411 u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u48 Z2248 48),(R Z6870 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3264,(R Z7727 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),(R Z4849 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z5679,Z1510,Z1510⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z7032 u54 54) u118 118),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3506⟩,⟨⟨(R u79 Z751 79),(R (R Z5002 u76 76) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1824 40),(R Z5962 u68 68),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2841 127),Z7234,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4146 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1151 u24 24),Z5185,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2133 u106 106),(R Z6738 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3137 63),(R (R Z7586 u54 54) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4618,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1363,Z5479,Z1363,Z1363⟩,⟨(R (R Z2292 u76 76) u106 106),Z6895,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3318,(R (R Z7761 u54 54) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z678,Z4875,Z678,Z678⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5724 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z7077,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3575⟩,⟨⟨Z811,(R Z5023 u76 76),Z811,Z811⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z6093 u54 54) u118 118),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2943 113),Z7282,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R Z5078 u86 86),Z934,Z934⟩,⟨Z1929,(R (R Z6286 u54 54) u118 118),Z1929,Z1929⟩,⟨(R u90 Z3004 90),Z7349,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z264,(R Z4306 u86 86),Z264,Z264⟩,⟨(R Z1260 u26 26),(R Z5362 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2154,(R Z6808 u68 68),Z2154,Z2154⟩,⟨Z3210,(R (R Z7650 u54 54) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R Z483 u26 26),(R Z4748 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1424 90),Z5614,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2347 u111 111),(R (R Z6944 u54 54) u118 118),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3397,(R (R Z7838 u54 54) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z709,(R (R Z4942 u76 76) u86 86),Z709,Z709⟩,⟨Z1736,Z5777,Z1736,Z1736⟩,⟨(R u49 Z2610 49),(R (R Z7143 u54 54) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5129,Z1023,Z1023⟩,⟨(R u103 Z2016 103),Z6494,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u127 Z3063 127),(R (R Z7397 u54 54) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4475,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u90 Z1319 90),(R (R Z5383 u86 86) u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2230,(R Z6842 u68 68),Z2230,Z2230⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7687 u54 54) u118 118),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4796 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,(R (R Z5656 u96 96) u106 106),Z1490,Z1490⟩,⟨Z2367,Z6996,Z2367,Z2367⟩,Z3463⟩,⟨⟨(R u15 Z728 15),(R Z4981 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u103 Z1797 103),(R Z5840 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2719 49),Z7183,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3703⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4074 u76 76),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1081,Z5156,Z1081,Z1081⟩,⟨Z2083,(R Z6713 u68 68),Z2083,Z2083⟩,⟨Z3110,(R (R Z7451 u54 54) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u40 Z357 40),(R Z4550 u96 96),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u90 Z1336 90),(R Z5432 u96 96),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u48 Z2254 48),(R Z6874 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3268 63),(R (R Z7732 u54 54) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4857 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1520,Z5706,Z1520,Z1520⟩,⟨(R u49 Z2511 49),Z7041,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3531⟩,⟨⟨(R u15 Z759 15),(R (R Z5007 u76 76) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1829 40),(R Z5990 u68 68),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u127 Z2850 127),Z7243,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩⟩,⟨⟨⟨Z218,Z4166,Z218,Z218⟩,⟨(R u88 Z1158 88),Z5192,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2138,(R Z6747 u68 68),Z2138,Z2138⟩,⟨(R u127 Z3152 127),(R (R Z7621 u54 54) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4670 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z5492 u106 106),Z1381,Z1381⟩,⟨Z2300,Z6901,Z2300,Z2300⟩,⟨Z3324,(R (R (R Z7766 u54 54) u116 116) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z689,Z4896,Z689,Z689⟩,⟨(R Z1628 u24 24),(R (R Z5737 u96 96) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2540 113),Z7107,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3585⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5028 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6110,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2953 113),Z7289,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31261 ok31261)
