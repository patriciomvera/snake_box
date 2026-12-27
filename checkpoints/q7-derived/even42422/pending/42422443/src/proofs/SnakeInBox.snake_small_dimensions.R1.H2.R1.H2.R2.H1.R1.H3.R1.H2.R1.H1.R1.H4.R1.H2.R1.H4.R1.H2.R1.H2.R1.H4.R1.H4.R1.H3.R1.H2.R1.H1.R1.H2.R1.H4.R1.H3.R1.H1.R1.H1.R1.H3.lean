import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s28176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297594512916496) (lf 9002920932959310135346) (lf 57349)) (node (lf 4362346525) (lf 1015836) (lf 4362346525) (lf 4362346525)) (node (lf 8929206032956583854226) (lf 860288693830090772) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 76971182948364) (lf 8121147479) (lf 8121147479))) (node (node (lf 84122371432583) (lf 981897979403911246) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941189349415) (lf 95661807058990) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733439179) (lf 945860936248999974) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 81370840170516) (lf 2056431) (lf 2056431))) (node (node (lf 44533509398541) (lf 9664200720) (lf 44533509398541) (lf 44533509398541)) (node (lf 1515577) (lf 16643981376) (lf 1515577) (lf 1515577)) (node (lf 8929278100447367282850) (lf 891820491177246788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 101162049536036) (lf 3227941) (lf 3227941))) (node (node (lf 14429642899) (lf 100065759117336) (lf 14429642899) (lf 14429642899)) (node (lf 15503777927) (lf 8265123247394833252438) (lf 15503777927) (lf 15503777927)) (node (lf 7584211023) (lf 129749620686943) (lf 7584211023) (lf 7584211023)) (node (lf 3162451) (lf 882798992432857130) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1335431) (lf 83567380529176) (lf 909828285167910968) (lf 1335431)) (node (lf 1368227) (lf 95668786921518) (lf 1368227) (lf 1368227)) (node (lf 7852433477) (lf 1062930883168428052) (lf 7852433477) (lf 7852433477)) (node (lf 8121147509) (lf 7231952416195958210572) (lf 8121147509) (lf 8121147509))) (node (node (lf 1812045835) (lf 8855121781696298680336) (lf 1812045835) (lf 1812045835)) (node (lf 62126769446929) (lf 119858445107246) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332555767837) (lf 1004413778987139114) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657969249) (lf 8707773011286746021908) (lf 8657969249) (lf 8657969249))) (node (node (lf 87970662154376) (lf 8265069165716397735952) (lf 87970662154376) (lf 87970662154376)) (node (lf 1116994424628641944) (lf 136347764326464) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1892455) (lf 1062972120760156228) (lf 1892455) (lf 1892455)) (node (lf 3326257) (lf 120952453726244) (lf 3326257) (lf 3326257))) (node (node (lf 101715094462601) (lf 116558433779736) (lf 101715094462601) (lf 101715094462601)) (node (lf 1053962173398212802) (lf 860278797419986952) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856946257) (lf 8117233999950018412552) (lf 62129856946257) (lf 62129856946257)) (node (lf 3375457) (lf 97863514603568) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 123156577935456) (lf 1062957271447371844) (lf 4630814725)) (node (lf 100616656707719) (lf 131952670539840) (lf 100616656707719) (lf 100616656707719)) (node (lf 134704470204565) (lf 108864469516324) (lf 134704470204565) (lf 134704470204565)) (node (lf 140754200477880) (lf 9003074034455920082956) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 15944059559947) (lf 954855489643642896) (lf 15944059559947) (lf 15944059559947)) (node (lf 1515699) (lf 1116988373421981742) (lf 1515699) (lf 1515699)) (node (lf 1843423) (lf 120959097602096) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 891803990382395428) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 783709901133414424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11806492703664705568800) (lf 131955757547606) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621357445551800420) (lf 1062972120894373958) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375425) (lf 882796790993518630) (lf 3375425) (lf 3375425))) (node (node (lf 15944730714125) (lf 8265123213309972791320) (lf 15944730714125) (lf 15944730714125)) (node (lf 1071978770998050958) (lf 1062954524547579912) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17181843694) (lf 1062924286098276360) (lf 17181843694) (lf 17181843694)) (node (lf 3195245) (lf 107759119401008) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10134560903) (lf 1335360) (lf 120953259130960) (lf 10134560903)) (node (lf 12349415560) (lf 1080980470076670036) (lf 12349415560) (lf 12349415560)) (node (lf 8120885333) (lf 134153237332004) (lf 8120885333) (lf 8120885333)) (node (lf 14020102025499227553884) (lf 747678907372978196) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 9731956871) (lf 819734300911386640) (lf 9731956871) (lf 9731956871)) (node (lf 30239992635415) (lf 524346) (lf 30239992635415) (lf 30239992635415)) (node (lf 942183) (lf 1004423675128807474) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 108856349163556) (lf 3326229) (lf 3326229))) (node (node (lf 14295441557) (lf 981877087944785944) (lf 14295441557) (lf 14295441557)) (node (lf 11953940565910645915652) (lf 8855401038958056620110) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 1004423677276291154) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 909818389563260966) (lf 3260743) (lf 3260743))) (node (node (lf 1319063) (lf 11677319196) (lf 1319063) (lf 1319063)) (node (lf 102157552558725185994768402) (lf 1004411577950584844) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 9003074032256896827400) (lf 2007157) (lf 2007157)) (node (lf 3539321) (lf 129749620490288) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548869) (lf 107212047859728) (lf 990889781536456754) (lf 548869)) (node (lf 6509830169) (lf 1008923970718318620) (lf 6509830169) (lf 6509830169)) (node (lf 5704933445) (lf 1004411578487455764) (lf 5704933445) (lf 5704933445)) (node (lf 7986667575) (lf 1062926485121433612) (lf 7986667575) (lf 7986667575))) (node (node (lf 11342520455) (lf 1117010366271782998) (lf 11342520455) (lf 11342520455)) (node (lf 91277957943850287122169870) (lf 1008901980485533742) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 138003407855819) (lf 105014501376038) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023647) (lf 7231952420594004721684) (lf 2023647) (lf 2023647))) (node (node (lf 82209907356971112272592904) (lf 1008885487811166224) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524816023577) (lf 963886874261880896) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258181) (lf 107764957970500) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 107757508788260) (lf 3162407) (lf 3162407))) (node (node (lf 7896026202252887867526) (lf 83567179153432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1622212) (lf 1008923972597448790) (lf 1622212) (lf 1622212)) (node (lf 16175194347) (lf 134155384815720) (lf 16175194347) (lf 16175194347)) (node (lf 3293523) (lf 909820588586516522) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1335443) (lf 10201096216) (lf 990893079265935416) (lf 1335443)) (node (lf 160535408844834) (lf 1008906383364194358) (lf 160535408844834) (lf 160535408844834)) (node (lf 51132995510293) (lf 105014500835364) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131113) (lf 882782498147827724) (lf 8121131113) (lf 8121131113))) (node (node (lf 5033517067) (lf 783705503086903312) (lf 5033517067) (lf 5033517067)) (node (lf 1369155863667154960) (lf 11677958190) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 123709890978005) (lf 122606955855914) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018081) (lf 1062930883168305172) (lf 17249018081) (lf 17249018081))) (node (node (lf 3422724115) (lf 954842294161932304) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957909034) (lf 123159127523406) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7047274535) (lf 1004413780866187334) (lf 7047274535) (lf 7047274535)) (node (lf 3309875) (lf 990907372917112868) (lf 3309875) (lf 3309875))) (node (node (lf 6789122479188201341064) (lf 131951596797976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8634058124478159274122) (lf 828737104602660872) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695729) (lf 765686706262540296) (lf 62129722695729) (lf 62129722695729)) (node (lf 3514795) (lf 891813885987192880) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 95668450885678) (lf 990899677141106756) (lf 10000375941)) (node (lf 127005875298439) (lf 14228455508) (lf 127005875298439) (lf 127005875298439)) (node (lf 1098995421161226388) (lf 12818448420) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615707) (lf 882786895388770324) (lf 8389615707) (lf 8389615707))) (node (node (lf 1206980094170578948) (lf 1116985076229275664) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2007219) (lf 1080963973643763766) (lf 2007219) (lf 2007219)) (node (lf 1843297) (lf 129755190755376) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 1062940778772611108) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 981868287690506264) (lf 46731190542357) (lf 46731190542357)) (node (lf 581699) (lf 131956025983066) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 122609103142986) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 91266444820518) (lf 3506497) (lf 3506497))) (node (node (lf 10478164982626875818004) (lf 9150593950447406153752) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 53331750412305) (lf 860268902083624972) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 9002812823478508863496) (lf 7852679251) (lf 7852679251)) (node (lf 3285391) (lf 108857020432432) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 131954482479168) (lf 1098993765584797778) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 1117010366607327318) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8120885273) (lf 122606686961702) (lf 8120885273) (lf 8120885273)) (node (lf 1056863) (lf 7305676346494193844244) (lf 1056863) (lf 1056863))) (node (node (lf 13892706443) (lf 7896026197850478526480) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 15033172026) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925349) (lf 1062972119552196658) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 120952453464100) (lf 3375389) (lf 3375389))) (node (node (lf 1677910035) (lf 92369178296344) (lf 1677910035) (lf 1677910035)) (node (lf 1630279) (lf 9150566958536455831630) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 1062964968028889170) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244363) (lf 882798990016774186) (lf 3244363) (lf 3244363))) (node (node (lf 1269911) (lf 1116988373152940060) (lf 1269911) (lf 1269911)) (node (lf 120410953392339) (lf 76972794044428) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936101522781798484) (lf 7305577262904345001996) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3391869) (lf 1098993765584617520) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971122617221136) (lf 882806687403638840) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 95668786380846) (lf 10805780625) (lf 10805780625)) (node (lf 64327672045651) (lf 945837291984273428) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 828739301008605196) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268778629) (lf 6420151563962208682000) (lf 10268778629) (lf 10268778629)) (node (lf 855780147877691534) (lf 954858784151830574) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675162) (lf 1062972118746890278) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445859000902036996286) (lf 8117450179329202356244) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 82209907429036952849055752) (lf 113259361976336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622839) (lf 1008923970718318656) (lf 16711622839) (lf 16711622839)) (node (lf 7315693605) (lf 990899676537126980) (lf 7315693605) (lf 7315693605)) (node (lf 3195179) (lf 1062957271447273508) (lf 3195179) (lf 3195179))) (node (node (lf 3825410071) (lf 927825091357048856) (lf 3825410071) (lf 3825410071)) (node (lf 1605768) (lf 1008926171620704346) (lf 1605768) (lf 1605768)) (node (lf 16040943823) (lf 6272523563778688778248) (lf 16040943823) (lf 16040943823)) (node (lf 3277145) (lf 990885383489945642) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409359877) (lf 548892) (lf 1062950674377801784) (lf 1409359877)) (node (lf 56628540137479) (lf 11274813498) (lf 56628540137479) (lf 56628540137479)) (node (lf 134705007206611) (lf 12818186276) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121032761) (lf 8117477196528920117260) (lf 8121032761) (lf 8121032761))) (node (node (lf 13624254603) (lf 1008885487810871312) (lf 13624254603) (lf 13624254603)) (node (lf 11289668611578869858322) (lf 8265105211006091182126) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15034196186) (lf 107764957872176) (lf 15034196186) (lf 15034196186)) (node (lf 3187075) (lf 990873288862040084) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 963849493416689680) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 117661971955796) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 1004418178912763974) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 120953259130916) (lf 3506487) (lf 3506487))) (node (node (lf 828750302635278472) (lf 927825094444171288) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 100949364644900102929432590) (lf 1004411577682149384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184976) (lf 74773770305544) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3342691) (lf 101162049536048) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1006706695) (lf 11678277678) (lf 9003074065242245660740) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 16107503728) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5839151175) (lf 122609640030244) (lf 5839151175) (lf 5839151175)) (node (lf 16846315739) (lf 945837291111481364) (lf 16846315739) (lf 16846315739))) (node (node (lf 79174300680324) (lf 783705504295010320) (lf 79174300680324) (lf 79174300680324)) (node (lf 16443187349) (lf 123157516910646) (lf 16443187349) (lf 16443187349)) (node (lf 140752589668572) (lf 882810542271004722) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293453) (lf 93463857414180) (lf 3293453) (lf 3293453))) (node (node (lf 10182981044251920580612) (lf 783718704340123672) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1630403) (lf 136354475212896) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 122609103339594) (lf 7449960491) (lf 7449960491)) (node (lf 3195205) (lf 7231952430489609371686) (lf 3195205) (lf 3195205))) (node (node (lf 270363) (lf 95668786282524) (lf 270363) (lf 270363)) (node (lf 1513262256791076880) (lf 76972189581324) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577896691) (lf 990866690986868744) (lf 16577896691) (lf 16577896691)) (node (lf 3539313) (lf 111056043720752) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (node (lf 129204361715851) (lf 123156577615968) (lf 129204361715851) (lf 129204361715851)) (node (lf 8120967193) (lf 1004403883113906214) (lf 8120967193) (lf 8120967193)) (node (lf 974943) (lf 765693307493105684) (lf 974943) (lf 974943))) (node (node (lf 1187857) (lf 819734305340571664) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 1008923970718318650) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 1004410481391730744) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 882803388063301668) (lf 3522845) (lf 3522845))) (node (node (lf 3691175955) (lf 95667712540696) (lf 3691175955) (lf 3691175955)) (node (lf 12027664488512300269574) (lf 9150548947436481200212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441600868458) (lf 120953259155548) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3457359) (lf 93465468076074) (lf 3457359) (lf 3457359))) (node (node (lf 1564823) (lf 136347495432220) (lf 1564823) (lf 1564823)) (node (lf 120410819158163) (lf 860278798225293332) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662549) (lf 666609717644263436) (lf 16443662549) (lf 16443662549)) (node (lf 3383707) (lf 129749620686896) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 783709901133471768) (lf 7453376419664914595896) (lf 1335429)) (node (lf 303139) (lf 963865989043896366) (lf 303139) (lf 303139)) (node (lf 64327135158293) (lf 105013293416468) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 76972793659404) (lf 16577781943) (lf 16577781943))) (node (node (lf 11342651529) (lf 83572547584016) (lf 11342651529) (lf 11342651529)) (node (lf 8781505959233624260750) (lf 95665833639982) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057755) (lf 1004400584847409194) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 7453376399873705295892) (lf 8658067521) (lf 8658067521))) (node (node (lf 720655664502898824) (lf 123154966773776) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416524441) (lf 1117015860944044096) (lf 12416524441) (lf 12416524441)) (node (lf 16443613413) (lf 107759119622212) (lf 16443613413) (lf 16443613413)) (node (lf 3522863) (lf 1098987168514752548) (lf 3522863) (lf 3522863))) (node (node (lf 3825475609) (lf 1080947480969347096) (lf 3825475609) (lf 3825475609)) (node (lf 12175328519691862294538) (lf 12818571300) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040714415) (lf 630578721601978376) (lf 16040714415) (lf 16040714415)) (node (lf 3473755) (lf 891810587452260400) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 1376419) (lf 8707773037675025088580) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 113260972589120) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 134704470319253) (lf 105015708942372) (lf 134704470319253) (lf 134704470319253)) (node (lf 140754200477940) (lf 1062926485121794060) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13624369291) (lf 819747500822282256) (lf 13624369291) (lf 13624369291)) (node (lf 16308953267) (lf 9150593962542034059310) (lf 16308953267) (lf 16308953267)) (node (lf 794719) (lf 5369225264) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 9003074038853966594068) (lf 3285391) (lf 3285391))) (node (node (lf 14161207443) (lf 9150666003643397701648) (lf 14161207443) (lf 14161207443)) (node (lf 1564855) (lf 136353669906516) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 108858631249990) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440955) (lf 1099008059235991588) (lf 3440955) (lf 3440955))) (node (node (lf 3959644179) (lf 9150539907251877609496) (lf 3959644179) (lf 3959644179)) (node (lf 131405532717199) (lf 74773770526728) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541484) (lf 882780298319101960) (lf 140753663541484) (lf 140753663541484)) (node (lf 3260777) (lf 909834881834975280) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2617368583) (lf 1080971124630487086) (lf 1062958370958999622) (lf 2617368583)) (node (lf 12349415590) (lf 1080977171541786702) (lf 12349415590) (lf 12349415590)) (node (lf 1108007568553951382) (lf 6980100132) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889558125) (lf 1098959680723779604) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3154255887) (lf 8264925050528321617936) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 7896134305132256542774) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 1004411580500721714) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 1098971775351734308) (lf 3490065) (lf 3490065))) (node (node (lf 117108257235091) (lf 11275534360) (lf 117108257235091) (lf 117108257235091)) (node (lf 1459221260487139394) (lf 16644014200) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15906726091) (lf 122609640030288) (lf 15906726091) (lf 15906726091)) (node (lf 3342661) (lf 9002893904764476096550) (lf 3342661) (lf 3342661))) (node (node (lf 778267) (lf 123156577386524) (lf 778267) (lf 778267)) (node (lf 1728595) (lf 105012756086796) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 990866691792273416) (lf 16577880275) (lf 16577880275)) (node (lf 3309941) (lf 1098989367538040880) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1188959098322862084) (lf 16107462768) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15906201741) (lf 819750793988456494) (lf 15906201741) (lf 15906201741)) (node (lf 1794139) (lf 909832139229970470) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 882786895388868628) (lf 2105583) (lf 2105583))) (node (node (lf 26939175854089) (lf 963849490866323472) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925158) (lf 14362001472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 105015709335608) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 1098976173398310948) (lf 3490079) (lf 3490079))) (node (node (lf 10268893319) (lf 8855220865286147522584) (lf 10268893319) (lf 10268893319)) (node (lf 15503843527) (lf 981901275321548884) (lf 15503843527) (lf 15503843527)) (node (lf 16175177957) (lf 1062972122370768988) (lf 16175177957) (lf 16175177957)) (node (lf 3211601) (lf 7231952432688632627242) (lf 3211601) (lf 3211601))) (node (node (lf 8191210140627507527822) (lf 14630469660) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605092909203) (lf 105013292957716) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443547861) (lf 76969035464716) (lf 16443547861) (lf 16443547861)) (node (lf 3539327) (lf 9002839868166017318962) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 90117) (lf 819744752043212816) (lf 990889780731052082) (lf 90117)) (node (lf 6509830173) (lf 963883575726948380) (lf 6509830173) (lf 6509830173)) (node (lf 8929206034056095482002) (lf 882810540257738772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 945832893064970252) (lf 8121147447) (lf 8121147447))) (node (node (lf 92918464454791) (lf 1008922871206674467) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189349391) (lf 11677417518) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510733439131) (lf 1004418176765280294) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056415) (lf 1062930883168043028) (lf 2056415) (lf 2056415))) (node (node (lf 44533509398537) (lf 927820693310537744) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558553) (lf 1015872) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876069) (lf 1004411581708681284) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 1062950674377408548) (lf 3260709) (lf 3260709))) (node (node (lf 12282159239) (lf 7822239225953552613400) (lf 12282159239) (lf 12282159239)) (node (lf 127008023109831) (lf 9150566962934502342742) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 129757338239080) (lf 7584210991) (lf 7584210991)) (node (lf 3195219) (lf 8707746001783609655338) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1204363) (lf 107212584779800) (lf 909828286778523704) (lf 1204363)) (node (lf 1400995) (lf 100066832941110) (lf 1400995) (lf 1400995)) (node (lf 5704818709) (lf 1062972117538930708) (lf 5704818709) (lf 5704818709)) (node (lf 66528440393785) (lf 828739302619283468) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 2885787659) (lf 9150269686876188377104) (lf 2885787659) (lf 2885787659)) (node (lf 1369129474381430800) (lf 123156980039726) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 68725987057693) (lf 1004418177033715754) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969217) (lf 9002920916466635718676) (lf 8657969217) (lf 8657969217))) (node (node (lf 1204243) (lf 7896161305839299887120) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 116562057658446) (lf 32439015923739) (lf 32439015923739)) (node (lf 7449944167) (lf 1098986074036666436) (lf 7449944167) (lf 7449944167)) (node (lf 3162419) (lf 6979977252) (lf 3162419) (lf 3162419))) (node (node (lf 88520954912905) (lf 117657945423896) (lf 88520954912905) (lf 88520954912905)) (node (lf 981897982089117834) (lf 1004393985495842824) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856716849) (lf 666607518621007880) (lf 62129856716849) (lf 62129856716849)) (node (lf 3408225) (lf 1062947375842476080) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 131952670957680) (lf 1098986069003206724) (lf 9463472261)) (node (lf 127005875314855) (lf 136350717116480) (lf 127005875314855) (lf 127005875314855)) (node (lf 1098999269653364932) (lf 122608834625572) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140754200461496) (lf 747678904554389524) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 15944059559941) (lf 963862688898400272) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416606357) (lf 12214288438) (lf 12416606357) (lf 12416606357)) (node (lf 1827035) (lf 122610311200816) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 91264834125860) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 83567178907672) (lf 1220629) (lf 1220629)) (node (lf 11806492703664705503264) (lf 136353804124246) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1621361843598311524) (lf 1098987173548294214) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3408193) (lf 909818389160394790) (lf 3408193) (lf 3408193))) (node (node (lf 51129237020685) (lf 9150566928849641881624) (lf 51129237020685) (lf 51129237020685)) (node (lf 1071978770998018190) (lf 1062924286098661384) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17181843692) (lf 1098953083654111240) (lf 17181843692) (lf 17181843692)) (node (lf 3244397) (lf 1062957271447273520) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208302727) (lf 548928) (lf 1098999263142838352) (lf 11208302727)) (node (lf 1400875) (lf 1117009267095699540) (lf 1400875) (lf 1400875)) (node (lf 5839167513) (lf 134148203995172) (lf 5839167513) (lf 5839167513)) (node (lf 14020088513050675347548) (lf 8707610881700160389140) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11745239183) (lf 819734301314039824) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258023) (lf 136347495432250) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 105015306682418) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 111055640854564) (lf 3375385) (lf 3375385))) (node (node (lf 14295408773) (lf 1008898685709058072) (lf 14295408773) (lf 14295408773)) (node (lf 15369674949) (lf 9150548944137946316878) (lf 15369674949) (lf 15369674949)) (node (lf 15772246187) (lf 115461539561554) (lf 15772246187) (lf 15772246187)) (node (lf 3293511) (lf 8707773021182350671910) (lf 3293511) (lf 3293511))) (node (node (lf 1319055) (lf 954858784151683100) (lf 1319055) (lf 1319055)) (node (lf 102158438002440724053245970) (lf 945832893937762316) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 666609713080860684) (lf 68727597867093) (lf 68727597867093)) (node (lf 3187075) (lf 134148203872304) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 90119) (lf 89619861864464) (lf 1062947375842918450) (lf 90119)) (node (lf 4362346513) (lf 1117010363385823260) (lf 4362346513) (lf 4362346513)) (node (lf 7852433491) (lf 1004413777510744084) (lf 7852433491) (lf 7852433491)) (node (lf 16712130803) (lf 1098955282677268492) (lf 16712130803) (lf 16712130803))) (node (node (lf 84122371432581) (lf 1117012567442522202) (lf 84122371432581) (lf 84122371432581)) (node (lf 91277957943850287122137102) (lf 1080959575597203502) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410684874907) (lf 91266445205542) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 9002839851673342902292) (lf 2023615) (lf 2023615))) (node (node (lf 82209907429028706310520840) (lf 1080943082922835984) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1405189058262908952) (lf 1008922871206674496) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 7047258149) (lf 945863686705791044) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 945863679390810148) (lf 3211559) (lf 3211559))) (node (node (lf 1253401) (lf 10201022488) (lf 1253401) (lf 1253401)) (node (lf 13289160840) (lf 9150666042126304673878) (lf 13289160840) (lf 13289160840)) (node (lf 16175194343) (lf 1099008064269221996) (lf 16175194343) (lf 16175194343)) (node (lf 3178841) (lf 8707773023381373927466) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7158066364012550996100) (lf 13087473688) (lf 101162049732664) (lf 7158066364012550996100)) (node (lf 1315106069256880132) (lf 1080963977402253366) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327672045589) (lf 122606686879780) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 882782499758440460) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9597722763) (lf 79169132396560) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 8265069182209072152622) (lf 1466419) (lf 1466419)) (node (lf 123160135155924) (lf 1098983323848310826) (lf 123160135155924) (lf 123160135155924)) (node (lf 17248952545) (lf 1098959680724140052) (lf 17248952545) (lf 17248952545))) (node (node (lf 5570207763) (lf 8265105194513416765456) (lf 5570207763) (lf 5570207763)) (node (lf 11585104751532957909018) (lf 131955220676686) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6912794663) (lf 122608834707526) (lf 6912794663) (lf 6912794663)) (node (lf 3326259) (lf 115455700910116) (lf 3326259) (lf 3326259))) (node (node (lf 720660063086346376) (lf 136349643374616) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1695823) (lf 882810539452432392) (lf 1695823) (lf 1695823)) (node (lf 62129722499121) (lf 74770012209160) (lf 62129722499121) (lf 62129722499121)) (node (lf 3539297) (lf 909828284765110320) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221601413) (lf 95662008434734) (lf 9003002007648207601732) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 14362673238) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9003002017000365523092) (lf 6375997476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615675) (lf 891794094777729044) (lf 8389615675) (lf 8389615675))) (node (node (lf 1206980094371930116) (lf 92368641425424) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16443138197) (lf 1116992771199598646) (lf 16443138197) (lf 16443138197)) (node (lf 6510321745) (lf 129749620613168) (lf 6510321745) (lf 6510321745)) (node (lf 3195149) (lf 93461709930532) (lf 3195149) (lf 3195149))) (node (node (lf 10182728842672787832836) (lf 1008889885857382424) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 614467) (lf 136354072559706) (lf 614467) (lf 614467)) (node (lf 8255283307) (lf 1004418179181199434) (lf 8255283307) (lf 8255283307)) (node (lf 3522881) (lf 1062940778772693030) (lf 3522881) (lf 3522881))) (node (node (lf 10478164982626875817996) (lf 1008889887736987672) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 62127843434513) (lf 666609717040283660) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 7231952413996934955016) (lf 7852679219) (lf 7852679219)) (node (lf 3375473) (lf 108858631045168) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11208417415) (lf 13825761358) (lf 1098999263142936668) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 1080983768611553370) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8120967253) (lf 860285396503117862) (lf 8120967253) (lf 8120967253)) (node (lf 1007735) (lf 7453250299084138692628) (lf 1007735) (lf 1007735))) (node (node (lf 11745222791) (lf 8264961079325340647440) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 16107044922) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 1098983324385181746) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 6979715108) (lf 3391773) (lf 3391773))) (node (node (lf 1677910023) (lf 6715398552731947221016) (lf 1677910023) (lf 1677910023)) (node (lf 56630687948871) (lf 9150593980134220103758) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930661) (lf 1062972121699680338) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260747) (lf 909820588183650346) (lf 3260747) (lf 3260747))) (node (node (lf 1269903) (lf 12214255644) (lf 1269903) (lf 1269903)) (node (lf 133605092925651) (lf 122604942589964) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250566740) (lf 7453151215494289850380) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3416479) (lf 120953259130928) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 89619862355984) (lf 882806689014251576) (lf 1106053)) (node (lf 15100813465) (lf 95668786429998) (lf 15100813465) (lf 15100813465)) (node (lf 51132995624981) (lf 1004418175557320724) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 882782497342357516) (lf 16577880279) (lf 16577880279))) (node (node (lf 11342520453) (lf 6715299469142098378768) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260774) (lf 963865983540789294) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029609626) (lf 1098983323579875366) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 882786897804951572) (lf 8658067577) (lf 8658067577))) (node (node (lf 79724190736521) (lf 116557896908816) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107875993) (lf 1080981565829988416) (lf 101717107875993) (lf 101717107875993)) (node (lf 7852564549) (lf 1004423676336767044) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 1098986069003108388) (lf 3309867) (lf 3309867))) (node (node (lf 31337759285257) (lf 954846689523925016) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663051) (lf 1117012562677792858) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 6789032397843495747592) (lf 16040943791) (lf 16040943791)) (node (lf 3342681) (lf 9003001993354556440618) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483101701) (lf 95668787241006) (lf 9003074058645175894072) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 1376314) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121510330785941) (lf 6375735332) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943288) (lf 909804097522712588) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11476787339) (lf 1080943082922541072) (lf 11476787339) (lf 11476787339)) (node (lf 11289920813158002606098) (lf 8855401021365870575662) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832845012) (lf 107758515421232) (lf 14832845012) (lf 14832845012)) (node (lf 3195139) (lf 9003001981259928535060) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 8855446040869469945872) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 119860995244116) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 990900776048754758) (lf 16577781927) (lf 16577781927)) (node (lf 3277113) (lf 1098999263142838308) (lf 3277113) (lf 3277113))) (node (node (lf 828750302635262088) (lf 7896161310237346398232) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 100949364644899552838074382) (lf 945830694914506760) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 111225898279995991999184944) (lf 765686706665242632) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3178857) (lf 1062950674377408560) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1543577607) (lf 13087653934) (lf 909835981749305414) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 16644374648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 135804116164807) (lf 120952655151140) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 990873288056274964) (lf 16846250203) (lf 16846250203))) (node (node (lf 1171471) (lf 95667175669776) (lf 1171471) (lf 1171471)) (node (lf 2007189) (lf 131953610063926) (lf 2007189) (lf 2007189)) (node (lf 123709958095008) (lf 1004410480989077554) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326221) (lf 990885382684229668) (lf 3326221) (lf 3326221))) (node (node (lf 10182981046450943836164) (lf 819747501359153176) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1663171) (lf 15033401440) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 1062960575552520266) (lf 7181262891) (lf 7181262891)) (node (lf 3227973) (lf 882796791798988838) (lf 3227973) (lf 3227973))) (node (node (lf 270351) (lf 11274813468) (lf 270351) (lf 270351)) (node (lf 1513271052884099088) (lf 122604942032908) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846332147) (lf 74773770665992) (lf 16846332147) (lf 16846332147)) (node (lf 3178869) (lf 990902974870536240) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13745036271623) (lf 14362632278) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053937981793255562) (lf 1117024660258488432) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1549304248956272724) (lf 882810541465698342) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 115457138689183988937637950) (lf 8707628896098669903892) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9346855575561) (lf 79169132642320) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 1117024657037197370) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990887) (lf 1004411580903374904) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 945853783786012708) (lf 3359007) (lf 3359007))) (node (node (lf 3691175943) (lf 7600842268271616311320) (lf 3691175943) (lf 3691175943)) (node (lf 12027736546106338197510) (lf 963886876812034132) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441399517284) (lf 122610311299164) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3490127) (lf 1062942977795948586) (lf 3490127) (lf 3490127))) (node (node (lf 1826967) (lf 13825064988) (lf 1826967) (lf 1826967)) (node (lf 133604958691475) (lf 1004393986301149204) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641205973) (lf 8707529812508821061644) (lf 136905641205973) (lf 136905641205973)) (node (lf 3408255) (lf 134148204068912) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 783709902542848024) (lf 891813886658396216) (lf 1597573)) (node (lf 319523) (lf 1008901985317683246) (lf 319523) (lf 319523)) (node (lf 6241820741) (lf 81370840555540) (lf 6241820741) (lf 6241820741)) (node (lf 16577650871) (lf 1062926485121531916) (lf 16577650871) (lf 16577650871))) (node (node (lf 6198790635083801870468) (lf 7822104113566684741648) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 35737416622097) (lf 113261375242286) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332555816989) (lf 882810541734133802) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034801) (lf 8707754996888236507156) (lf 8658034801) (lf 8658034801))) (node (node (lf 79724123619464) (lf 131951059927056) (lf 79724123619464) (lf 79724123619464)) (node (lf 16711622825) (lf 123153624596544) (lf 16711622825) (lf 16711622825)) (node (lf 15906676933) (lf 122608700686404) (lf 15906676933) (lf 15906676933)) (node (lf 3211569) (lf 111057654333476) (lf 3211569) (lf 3211569))) (node (node (lf 3825410057) (lf 1116976278525181976) (lf 3825410057) (lf 3825410057)) (node (lf 129207314800843) (lf 107764958093380) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 666607514057605128) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490139) (lf 909824986230177840) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 1376323) (lf 945863679390908484) (lf 4630618117)) (node (lf 100617059377319) (lf 116559507521600) (lf 100617059377319) (lf 100617059377319)) (node (lf 134705007206597) (lf 107764957872164) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284664) (lf 990868890815528972) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13624500363) (lf 92368640884752) (lf 13624500363) (lf 13624500363)) (node (lf 16308920467) (lf 1008901982364893230) (lf 16308920467) (lf 16308920467)) (node (lf 778331) (lf 12818448432) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 91262686642212) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 1080943083728535568) (lf 12013756563) (lf 12013756563)) (node (lf 1564847) (lf 14228095060) (lf 1564847) (lf 1564847)) (node (lf 66528037642341) (lf 122608834904134) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506491) (lf 765703199339659302) (lf 3506491) (lf 3506491))) (node (node (lf 14698111123) (lf 8265105198911463276568) (lf 14698111123) (lf 14698111123)) (node (lf 131405532684431) (lf 105012488110088) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541484) (lf 74772159791112) (lf 140753663541484) (lf 140753663541484)) (node (lf 3309929) (lf 107757508788272) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764852231) (lf 12215148598) (lf 9003074066341757288518) (lf 4764852231)) (node (lf 11342758024) (lf 1117005968560816206) (lf 11342758024) (lf 11342758024)) (node (lf 1108007568553853078) (lf 14966128676) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366109) (lf 747678905225494548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5301739535) (lf 8855220860888101011472) (lf 5301739535) (lf 5301739535)) (node (lf 65424767508531) (lf 9150512902146787754038) (lf 65424767508531) (lf 65424767508531)) (node (lf 876645) (lf 1004413779524010034) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 97859890708516) (lf 3178773) (lf 3178773))) (node (node (lf 14295408787) (lf 927833892416241688) (lf 14295408787) (lf 14295408787)) (node (lf 1459212463387459588) (lf 7896161339924160348238) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15906726059) (lf 120959097602128) (lf 15906726059) (lf 15906726059)) (node (lf 3162439) (lf 7453376409769309945894) (lf 3162439) (lf 3162439))) (node (node (lf 516111) (lf 131952670539804) (lf 516111) (lf 516111)) (node (lf 63228026216531) (lf 882810539720867852) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 9003001974662858768392) (lf 16846315731) (lf 16846315731)) (node (lf 3342709) (lf 115454224498736) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1188963496369373188) (lf 16644333688) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1941645) (lf 100067235512366) (lf 1941645) (lf 1941645)) (node (lf 51133398278219) (lf 1004413778718703654) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 909808493555744788) (lf 2105567) (lf 2105567))) (node (node (lf 26939175837705) (lf 1008885487811117072) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651925142) (lf 14630469696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925283) (lf 101162049855544) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 882806686598234148) (lf 3522847) (lf 3522847))) (node (node (lf 12282175639) (lf 9150368770466037219352) (lf 12282175639) (lf 12282175639)) (node (lf 13893165191) (lf 8855446078252865290324) (lf 13893165191) (lf 13893165191)) (node (lf 131957302051044) (lf 1098999268176199772) (lf 131957302051044) (lf 131957302051044)) (node (lf 3244369) (lf 7453313361573549899818) (lf 3244369) (lf 3244369))) (node (node (lf 1318945) (lf 15033171996) (lf 1318945) (lf 1318945)) (node (lf 8929206034056162730178) (lf 122605479002132) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1117027414004498644) (lf 828739301008506892) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 1335363) (lf 882803390479368242) (lf 1335363) (lf 1335363)))))) (node (node (node (node (node (lf 155653) (lf 878301992559493136) (lf 97863514849330) (lf 155653)) (node (lf 2214797329) (lf 1117005965339246620) (lf 2214797329) (lf 2214797329)) (node (lf 1744981) (lf 1004410478975811604) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 990868890009763852) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731907719) (lf 1008922875703066708) (lf 9731907719) (lf 9731907719)) (node (lf 26941189316623) (lf 954858784151781422) (lf 26941189316623) (lf 26941189316623)) (node (lf 138003542139083) (lf 990896932522786854) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056383) (lf 1098959680723877908) (lf 2056383) (lf 2056383))) (node (node (lf 44533509529617) (lf 954842291477413904) (lf 44533509529617) (lf 44533509529617)) (node (lf 66524816023607) (lf 963883575726948416) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315726437) (lf 909834889686761540) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 1098979471933243428) (lf 3309861) (lf 3309861))) (node (node (lf 14429642887) (lf 8855256894083166552088) (lf 14429642887) (lf 14429642887)) (node (lf 8486466157489704943750) (lf 8855446079352376918102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927727) (lf 134153237332072) (lf 7449927727) (lf 7449927727)) (node (lf 3227987) (lf 7453376411968333201450) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1335435) (lf 10200834072) (lf 8707773031077955321912) (lf 1335435)) (node (lf 1466531) (lf 12215189558) (lf 1466531) (lf 1466531)) (node (lf 7852433429) (lf 1098983322371915796) (lf 7852433429) (lf 7852433429)) (node (lf 8121147497) (lf 8117396131735627300876) (lf 8121147497) (lf 8121147497))) (node (node (lf 5033271307) (lf 684626316519211024) (lf 5033271307) (lf 5033271307)) (node (lf 1369155863667154990) (lf 131953073193006) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 68725718556701) (lf 990896932791222314) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657838145) (lf 990873288056635412) (lf 8657838145) (lf 8657838145))) (node (node (lf 1543675923) (lf 8855391997673941401616) (lf 1543675923) (lf 1543675923)) (node (lf 67623924949035) (lf 117661569302606) (lf 67623924949035) (lf 67623924949035)) (node (lf 7986815079) (lf 1098986069003329604) (lf 7986815079) (lf 7986815079)) (node (lf 3195187) (lf 129749620490276) (lf 3195187) (lf 3195187))) (node (node (lf 101715094446217) (lf 119856968712216) (lf 101715094446217) (lf 101715094446217)) (node (lf 1053955576127045770) (lf 860280996443275272) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926084186217) (lf 8707529810309797806088) (lf 70926084186217) (lf 70926084186217)) (node (lf 3473761) (lf 1098976173398310960) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000343173) (lf 136350717468792) (lf 945863680867319876) (lf 10000343173)) (node (lf 100617059360903) (lf 11275305024) (lf 100617059360903) (lf 100617059360903)) (node (lf 990909030104334484) (lf 111063492804644) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615731) (lf 765693303332306964) (lf 8389615731) (lf 8389615731))) (node (node (lf 1206973497100812292) (lf 1008898685172187152) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16443187379) (lf 12214337590) (lf 16443187379) (lf 16443187379)) (node (lf 1827031) (lf 12818645040) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 945847186716147748) (lf 3293449) (lf 3293449))) (node (node (lf 15944596496403) (lf 10200776728) (lf 15944596496403) (lf 15944596496403)) (node (lf 96718788228421268019740704) (lf 14362312790) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1621361844068098150) (lf 1098987168514957382) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3440961) (lf 91264834207782) (lf 3440961) (lf 3440961))) (node (node (lf 10477894764999764770828) (lf 981868289972715544) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8781650092016033906830) (lf 1098983321566609416) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 801715507442368520) (lf 1990771) (lf 1990771)) (node (lf 3260781) (lf 1098986069003108400) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13355786375) (lf 1597504) (lf 134148204068944) (lf 13355786375)) (node (lf 32438747488267) (lf 1008923975550238806) (lf 32438747488267) (lf 32438747488267)) (node (lf 8120967255) (lf 860280998456541222) (lf 8120967255) (lf 8120967255)) (node (lf 14020102025498824900700) (lf 9002758786880050085908) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 13892722831) (lf 100065222246416) (lf 13892722831) (lf 13892722831)) (node (lf 65424633159703) (lf 14227767354) (lf 65424633159703) (lf 65424633159703)) (node (lf 106994141370981130044981282) (lf 122607492726834) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 5369102372) (lf 3424537) (lf 3424537))) (node (node (lf 954846693886673028) (lf 1080956279747117080) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14295801989) (lf 963883578277150798) (lf 14295801989) (lf 14295801989)) (node (lf 9224444023324234301610) (lf 115455701016658) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162443) (lf 1062940778772955174) (lf 3162443) (lf 3162443))) (node (node (lf 1564833) (lf 1008901980485435420) (lf 1564833) (lf 1564833)) (node (lf 102158438020455122562727954) (lf 1004418175020449804) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389332) (lf 666609713886167052) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3219847) (lf 990907372917112880) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 107212047908880) (lf 1098976173398753330) (lf 155655)) (node (lf 6509830161) (lf 1117024657037197340) (lf 6509830161) (lf 6509830161)) (node (lf 5704933397) (lf 122605479264276) (lf 5704933397) (lf 5704933397)) (node (lf 16712130791) (lf 747674507178983436) (lf 16712130791) (lf 16712130791))) (node (node (lf 92918464454789) (lf 684626310076760080) (lf 92918464454789) (lf 92918464454789)) (node (lf 96218744414351) (lf 11677466670) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675210) (lf 122606687420454) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 882786896194338836) (lf 1958111) (lf 1958111))) (node (node (lf 82209907429036952849072140) (lf 1116971880478670864) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 1080980466318344256) (lf 12416639145) (lf 12416639145)) (node (lf 7852630117) (lf 945863680263340100) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 990899676335603748) (lf 3309863) (lf 3309863))) (node (node (lf 13745439023113) (lf 1080947480969297944) (lf 13745439023113) (lf 13745439023113)) (node (lf 13289160840) (lf 1117010363654537302) (lf 13289160840) (lf 13289160840)) (node (lf 16175194319) (lf 5460866824533992112136) (lf 16175194319) (lf 16175194319)) (node (lf 3211609) (lf 990885382684540970) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1089541) (lf 286748) (lf 1062950674377605176) (lf 1089541)) (node (lf 1315106069256880132) (lf 1116992774421282870) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327135043605) (lf 105014769303588) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131065) (lf 8707745985290935238668) (lf 8121131065) (lf 8121131065))) (node (node (lf 10403029131) (lf 9663905808) (lf 10403029131) (lf 10403029131)) (node (lf 32439284424723) (lf 8855392014166615818286) (lf 32439284424723) (lf 32439284424723)) (node (lf 123160135155924) (lf 105015306240048) (lf 123160135155924) (lf 123160135155924)) (node (lf 141303889133792) (lf 945837292588253204) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 5570453523) (lf 8855401004873196158992) (lf 5570453523) (lf 5570453523)) (node (lf 11585104751532957843482) (lf 136353267253326) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040911047) (lf 945864786217418822) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 1062964968028782628) (lf 3359031) (lf 3359031))) (node (node (lf 828750302635278484) (lf 10201563160) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 44535523139655) (lf 1004410478170505224) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084153393) (lf 828737101985251336) (lf 70926084153393) (lf 70926084153393)) (node (lf 3162467) (lf 101160438923312) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221666949) (lf 107214061174830) (lf 1062957271447568452) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 14631108698) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1098999269653250196) (lf 115461539381284) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8255332443) (lf 909808493555646484) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731940491) (lf 6715398548333900709904) (lf 9731940491) (lf 9731940491)) (node (lf 1515669) (lf 116560447045686) (lf 1515669) (lf 1515669)) (node (lf 106390194929471084095471648) (lf 134153237332016) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3244301) (lf 828755793682972708) (lf 3244301) (lf 3244301))) (node (node (lf 83418980732527781374738436) (lf 1080947480969052184) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 680003) (lf 14630748250) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 1004423676739420234) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 1098969576328527910) (lf 3547567) (lf 3547567))) (node (node (lf 10478164980977407000588) (lf 9150666008041444212760) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 62128917192721) (lf 1004384090159480844) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255332403) (lf 828737103596027912) (lf 8255332403) (lf 8255332403)) (node (lf 3457393) (lf 1062958370958917680) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355901063) (lf 14227767331) (lf 1099008059235991656) (lf 13355901063)) (node (lf 11745452171) (lf 1080987067146436704) (lf 11745452171) (lf 11745452171)) (node (lf 6510256153) (lf 1004400584578973734) (lf 6510256153) (lf 6510256153)) (node (lf 1007711) (lf 765693305882492948) (lf 1007711) (lf 1007711))) (node (node (lf 13892706439) (lf 8855256889685120040976) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 16643981370) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876163) (lf 1099000916571226162) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 129749620228132) (lf 3440925) (lf 3440925))) (node (node (lf 3691192343) (lf 783709901938868248) (lf 3691192343) (lf 3691192343)) (node (lf 47834057990151) (lf 8043744303011894837332) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408036) (lf 1098993770618060882) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342667) (lf 93463857463338) (lf 3342667) (lf 3342667))) (node (node (lf 1564827) (lf 524316) (lf 1564827) (lf 1564827)) (node (lf 118211795902611) (lf 105013292859412) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641320661) (lf 666609716033650700) (lf 136905641320661) (lf 136905641320661)) (node (lf 3539325) (lf 1062970465587003440) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 107212048400400) (lf 8707746009480191049784) (lf 1138821)) (node (lf 15100813457) (lf 11678318638) (lf 15100813457) (lf 15100813457)) (node (lf 64327135158341) (lf 990873288258060308) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 76971183046668) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268844169) (lf 684626312090026000) (lf 10268844169) (lf 10268844169)) (node (lf 1071961176664260750) (lf 1008901980485582894) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956382669815962) (lf 1099000915765919782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 8707745989688981749780) (lf 8658067569) (lf 8658067569))) (node (node (lf 88520417976457) (lf 117657408552976) (lf 88520417976457) (lf 88520417976457)) (node (lf 136901614297257) (lf 1117010363385823296) (lf 136901614297257) (lf 136901614297257)) (node (lf 7852564517) (lf 107759119401023) (lf 7852564517) (lf 7852564517)) (node (lf 3326251) (lf 108858631045156) (lf 3326251) (lf 3326251))) (node (node (lf 1677893641) (lf 963853888912883736) (lf 1677893641) (lf 1677893641)) (node (lf 58829979639883) (lf 9150666047623862812768) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 7453115184498247565320) (lf 16040911055) (lf 16040911055)) (node (lf 3359067) (lf 828760191729549360) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 11275624512) (lf 8707755023276515573828) (lf 4630585349)) (node (lf 10847144912193109418018) (lf 123156577386554) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 134704470319301) (lf 105015306240036) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554745) (lf 9002920912068589207564) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13624270987) (lf 1116971880478375952) (lf 13624270987) (lf 13624270987)) (node (lf 11289920815357025861650) (lf 9150548926545760272430) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15034196180) (lf 108864469516336) (lf 15034196180) (lf 15034196180)) (node (lf 3219847) (lf 1062930883168501780) (lf 3219847) (lf 3219847))) (node (node (lf 14161191059) (lf 9150593946049359642640) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 123159530176596) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 1004423676470984774) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 129749620686884) (lf 3359035) (lf 3359035))) (node (node (lf 3959660571) (lf 8265096191712208519192) (lf 3959660571) (lf 3959660571)) (node (lf 131405532717255) (lf 990866691188293640) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991998988336) (lf 801715503818473480) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3211625) (lf 1098979471933243440) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617319431) (lf 1080959575597105187) (lf 8707773038774536716358) (lf 2617319431)) (node (lf 101716168335497) (lf 1376380) (lf 101716168335497) (lf 101716168335497)) (node (lf 1108007568553951430) (lf 122610311200804) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732084845) (lf 81370840072212) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1140973579) (lf 7822203192758487072784) (lf 1140973579) (lf 1140973579)) (node (lf 134152768077972) (lf 136351656640566) (lf 134152768077972) (lf 134152768077972)) (node (lf 1153045214564941984) (lf 891817741525762098) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375377) (lf 93465468026916) (lf 3375377) (lf 3375377))) (node (node (lf 10182981046451145187332) (lf 92369177755672) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1728707) (lf 136355548954736) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1062972121162809418) (lf 16040960235) (lf 16040960235)) (node (lf 3260741) (lf 882796793409601574) (lf 3260741) (lf 3260741))) (node (node (lf 778273) (lf 1376284) (lf 778273) (lf 778273)) (node (lf 12396716473473078771728) (lf 860278797688422412) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16443662547) (lf 1062924286098538504) (lf 16443662547) (lf 16443662547)) (node (lf 3195253) (lf 111057654333488) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13745036271621) (lf 14631067738) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400973) (lf 131952670638192) (lf 1400973) (lf 1400973)) (node (lf 1549291054145634328) (lf 1004410480183771174) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2105595) (lf 9002776801278559600660) (lf 2105595) (lf 2105595))) (node (node (lf 26939175854093) (lf 9664151568) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968418983) (lf 13825065024) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 945860937456959544) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 97863514603556) (lf 3408159) (lf 3408159))) (node (node (lf 5838921751) (lf 7895990173451506008088) (lf 5838921751) (lf 5838921751)) (node (lf 12027736550504384708614) (lf 8265123246295321624660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639378441600868452) (lf 1062970471157170268) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3539279) (lf 1098971775351783466) (lf 3539279) (lf 3539279))) (node (node (lf 1564815) (lf 14227767324) (lf 1564815) (lf 1564815)) (node (lf 133605361377491) (lf 860280997248581652) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 9002677717688710758412) (lf 16712114405) (lf 16712114405)) (node (lf 3473791) (lf 1099008059235991600) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138823) (lf 878297595049787416) (lf 891813888269008952) (lf 1138823)) (node (lf 352291) (lf 1080959579355742254) (lf 352291) (lf 352291)) (node (lf 7852499029) (lf 122605479460884) (lf 7852499029) (lf 7852499029)) (node (lf 2039929) (lf 1098955282677366796) (lf 2039929) (lf 2039929))) (node (node (lf 1138699) (lf 7895891089861657165840) (lf 1138699) (lf 1138699)) (node (lf 62126769446959) (lf 116559910174766) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725718605853) (lf 1004410480452206634) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034785) (lf 9002902902068126203924) (lf 8658034785) (lf 8658034785))) (node (node (lf 87970662170764) (lf 136349106503696) (lf 87970662170764) (lf 87970662170764)) (node (lf 16711622809) (lf 1117024657037197376) (lf 16711622809) (lf 16711622809)) (node (lf 16443547845) (lf 1062957277017636932) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 1098989367538040868) (lf 3244337) (lf 3244337))) (node (node (lf 84626873552489231146975240) (lf 83571205734424) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 120410416439435) (lf 630578720997998600) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 6272559592575707807752) (lf 1974385) (lf 1974385)) (node (lf 3293533) (lf 97861903990832) (lf 3293533) (lf 3293533)))) (node (node (node (lf 2483200005) (lf 116559508168788) (lf 990899676335702084) (lf 2483200005)) (node (lf 96218610196615) (lf 117659019165760) (lf 96218610196615) (lf 96218610196615)) (node (lf 121510330671253) (lf 107758515421220) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315284664) (lf 9003001976861882023948) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7453250302387237781643) (lf 92368640933904) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 9150666020136072118318) (lf 133602945163411) (lf 133602945163411)) (node (lf 778327) (lf 6375997488) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 828753594659684388) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 1116971880747565072) (lf 14161240211) (lf 14161240211)) (node (lf 70922862534705) (lf 119861129461846) (lf 70922862534705) (lf 70922862534705)) (node (lf 13282196226605860044900) (lf 1062958376529264710) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522875) (lf 801731996492890150) (lf 3522875) (lf 3522875))) (node (node (lf 14698111115) (lf 8855401009271242670104) (lf 14698111115) (lf 14698111115)) (node (lf 1071978770998051014) (lf 74773770788872) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175186156) (lf 990866690986606600) (lf 16175186156) (lf 16175186156)) (node (lf 3342697) (lf 945863679390810160) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4765048839) (lf 1335354) (lf 990902974870585418) (lf 4765048839)) (node (lf 101166412513416) (lf 963886879764824148) (lf 101166412513416) (lf 101166412513416)) (node (lf 9076798001593970114710) (lf 129755190755364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619436) (lf 7231871355800711905300) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5301985295) (lf 9150368766067990708240) (lf 5301985295) (lf 5301985295)) (node (lf 31339772698647) (lf 9150566945342316298294) (lf 31339772698647) (lf 31339772698647)) (node (lf 942181) (lf 945860937054306354) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 101158828245028) (lf 3277077) (lf 3277077))) (node (node (lf 10268876933) (lf 954855490180513816) (lf 10268876933) (lf 10268876933)) (node (lf 1459221259480481796) (lf 8265096221399022469198) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 122610311200848) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 891803991053746214) (lf 3211591) (lf 3211591))) (node (node (lf 86441664369572614215221262) (lf 136350717116444) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033618214931) (lf 1004410478438940684) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 1062924286098735112) (lf 16309182643) (lf 16309182643)) (node (lf 3252619) (lf 120952453726256) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188963496839159814) (lf 16643981379) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15839084684) (lf 8264961095818015064110) (lf 15839084684) (lf 15839084684)) (node (lf 104576584825608357357961242) (lf 105014501179430) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 81369229557780) (lf 2105535) (lf 2105535))) (node (node (lf 44531361882121) (lf 1080943082922786832) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 15033172032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990851) (lf 1098983324787834936) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 101160438923300) (lf 3178789) (lf 3178789))) (node (node (lf 14429659287) (lf 783709906368053272) (lf 14429659287) (lf 14429659287)) (node (lf 15503909063) (lf 9150593983432754987092) (lf 15503909063) (lf 15503909063)) (node (lf 1957999) (lf 1099000919389798492) (lf 1957999) (lf 1957999)) (node (lf 3293521) (lf 9002839863767970807850) (lf 3293521) (lf 3293521))) (node (node (lf 2214830105) (lf 16107044892) (lf 2214830105) (lf 2214830105)) (node (lf 8043744303020015894674) (lf 860285395295158292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 882782497342259212) (lf 2023543) (lf 2023543)) (node (lf 92369916657680) (lf 9002893911361545863218) (lf 92369916657680) (lf 92369916657680)))))) (node (node (node (node (node (lf 286725) (lf 89619861815312) (lf 1098976173398556722) (lf 286725)) (node (lf 4362346521) (lf 981901273039798300) (lf 4362346521) (lf 4362346521)) (node (lf 6241820755) (lf 891794096455729172) (lf 6241820755) (lf 6241820755)) (node (lf 7986798647) (lf 76972793561100) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268778631) (lf 1008923975214694486) (lf 10268778631) (lf 10268778631)) (node (lf 61026184060967) (lf 963865983540740142) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510733373595) (lf 1004423674323501094) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 801722104512135188) (lf 2023663) (lf 2023663))) (node (node (lf 82208726765350394861289480) (lf 963849490866372624) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 66524279136281) (lf 1117005965339246656) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852597349) (lf 1004413780731969604) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 909834881834975268) (lf 3326245) (lf 3326245))) (node (node (lf 14429905047) (lf 9150404799263056248856) (lf 14429905047) (lf 14429905047)) (node (lf 13356277897) (lf 9150593984532266614870) (lf 13356277897) (lf 13356277897)) (node (lf 7449731119) (lf 134148204068959) (lf 7449731119) (lf 7449731119)) (node (lf 3277139) (lf 891806190077001770) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1597579) (lf 10939990040) (lf 945857082321141816) (lf 1597579)) (node (lf 160531180961796) (lf 927841590071377974) (lf 160531180961796) (lf 160531180961796)) (node (lf 64327672045637) (lf 1099000914557960212) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295481) (lf 9002839847275296391180) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2885804043) (lf 92368640638992) (lf 2885804043) (lf 2885804043)) (node (lf 1369155862660497424) (lf 136351119769646) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12839492374438441861204) (lf 1004423674591936554) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249018097) (lf 81370840432660) (lf 17249018097) (lf 17249018097))) (node (node (lf 1812111379) (lf 9150539902853831098384) (lf 1812111379) (lf 1812111379)) (node (lf 11584834533905444192282) (lf 119860592590926) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7047274567) (lf 1099000917779185732) (lf 7047274567) (lf 7047274567)) (node (lf 3277107) (lf 134148203872292) (lf 3277107) (lf 3277107))) (node (node (lf 101715631349897) (lf 123155503644696) (lf 101715631349897) (lf 101715631349897)) (node (lf 1053962173196812426) (lf 860285394489851912) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695761) (lf 9002677715489687502856) (lf 62129722695761) (lf 62129722695761)) (node (lf 3490145) (lf 882806686598234160) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 95661806960675) (lf 9002956971651933814852) (lf 13221568645)) (node (lf 127005875364007) (lf 13825802318) (lf 127005875364007) (lf 127005875364007)) (node (lf 1098999269653364884) (lf 122609103093796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615723) (lf 81367081975828) (lf 8389615723) (lf 8389615723))) (node (node (lf 1206980094371930122) (lf 1080956279210246160) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1466517) (lf 927841584031465526) (lf 1466517) (lf 1466517)) (node (lf 1827023) (lf 6980100144) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 990883183660941348) (lf 3326217) (lf 3326217))) (node (node (lf 15944596496389) (lf 927825091356753944) (lf 15944596496389) (lf 15944596496389)) (node (lf 565315) (lf 123159932829786) (lf 565315) (lf 565315)) (node (lf 1621361844068098148) (lf 1099000917913403462) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3473729) (lf 945847186716229670) (lf 3473729) (lf 3473729))) (node (node (lf 85837127537679366701088780) (lf 8855446045267516456984) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 62128917192783) (lf 1098953083654496264) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986913395) (lf 8707664918298619166728) (lf 7986913395) (lf 7986913395)) (node (lf 3342701) (lf 909835981346619440) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11208351879) (lf 113260637044800) (lf 1099008059235991632) (lf 11208351879)) (node (lf 10994736881380318601250) (lf 1080981569588297814) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6510272537) (lf 105014500917286) (lf 6510272537) (lf 6510272537)) (node (lf 1056891) (lf 765693303735009300) (lf 1056891) (lf 1056891))) (node (node (lf 11745222795) (lf 7822239221555506102288) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 14362001466) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 1062954527366152242) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 115454224236580) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 1116985076766146584) (lf 1237015) (lf 1237015)) (node (lf 1026937276495052932) (lf 8265123242996786741326) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 122609640210514) (lf 1941613) (lf 1941613)) (node (lf 3195211) (lf 828755793683021866) (lf 3195211) (lf 3195211))) (node (node (lf 1826977) (lf 1080959575597105180) (lf 1826977) (lf 1826977)) (node (lf 102158438020456222074355730) (lf 105012756545548) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724918087124272316500) (lf 6567707499954620760076) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3375485) (lf 115455700910128) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 10939924496) (lf 9003074055346641010738) (lf 155659)) (node (lf 6510092321) (lf 819750800967778350) (lf 6510092321) (lf 6510092321)) (node (lf 51132995625029) (lf 945860935041040404) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 801717702841729036) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731907717) (lf 756688309945827344) (lf 9731907717) (lf 9731907717)) (node (lf 131403384971431) (lf 927837185984954414) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191345281055680184474) (lf 1062954526560845862) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958079) (lf 7748515297854340235284) (lf 1958079) (lf 1958079))) (node (node (lf 82209907429036952849072136) (lf 79173159223312) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639129) (lf 1117009263874179136) (lf 12416639129) (lf 12416639129)) (node (lf 7315693637) (lf 1004418178778546244) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 107759119400996) (lf 3162411) (lf 3162411))) (node (node (lf 1677910037) (lf 10201071640) (lf 1677910037) (lf 1677910037)) (node (lf 1622152) (lf 9150593986731289870426) (lf 1622152) (lf 1622152)) (node (lf 16175194287) (lf 630578717038575624) (lf 16175194287) (lf 16175194287)) (node (lf 3227993) (lf 1062942977796210730) (lf 3227993) (lf 3227993)))) (node (node (node (lf 872488965) (lf 1335324) (lf 1098979471933440056) (lf 872488965)) (node (lf 1368103) (lf 100066833432630) (lf 1368103) (lf 1368103)) (node (lf 121510330785989) (lf 4228251684) (lf 121510330785989) (lf 121510330785989)) (node (lf 8658034793) (lf 8707754992490189996044) (lf 8658034793) (lf 8658034793))) (node (node (lf 11476770955) (lf 963849490866077712) (lf 11476770955) (lf 11476770955)) (node (lf 63225878437907) (lf 954858786836348974) (lf 63225878437907) (lf 63225878437907)) (node (lf 123160135155924) (lf 105015708942384) (lf 123160135155924) (lf 123160135155924)) (node (lf 3162371) (lf 9002956945263654748180) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 9150548910053085855760) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 13825441870) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 945864779774967878) (lf 16040911015) (lf 16040911015)) (node (lf 3424567) (lf 1098993765584617508) (lf 3424567) (lf 3424567))) (node (node (lf 828746454143238280) (lf 7896134288639582126104) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 100949364644900102929465358) (lf 891817738707189768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129454063665) (lf 990866690986508296) (lf 62129454063665) (lf 62129454063665)) (node (lf 3195235) (lf 945857082320945200) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1105927) (lf 11677319203) (lf 1098986069003403332) (lf 1105927)) (node (lf 8486285992611741450374) (lf 15033761888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1761367) (lf 115455096930340) (lf 1761367) (lf 1761367)) (node (lf 8255332411) (lf 81369229459476) (lf 8255332411) (lf 8255332411))) (node (node (lf 9731940485) (lf 783705503892357136) (lf 9731940485) (lf 9731940485)) (node (lf 2007225) (lf 117659958689846) (lf 2007225) (lf 2007225)) (node (lf 141302345474209) (lf 134148203995184) (lf 141302345474209) (lf 141302345474209)) (node (lf 3260685) (lf 882798990016725028) (lf 3260685) (lf 3260685))) (node (node (lf 10182981046451145187346) (lf 83571205439512) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1614019) (lf 131956428636256) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 111057654505546) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 9002812839971183280166) (lf 3178821) (lf 3178821))) (node (node (lf 10478164982626875768844) (lf 1080947481775046680) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1513271053890756686) (lf 105012755988492) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7718199347) (lf 909801898499457032) (lf 7718199347) (lf 7718199347)) (node (lf 3482023) (lf 1098987168514752560) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 14228414548) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 1117015864165466208) (lf 15772016811) (lf 15772016811)) (node (lf 8120868889) (lf 860288695038050342) (lf 8120868889) (lf 8120868889)) (node (lf 974959) (lf 8117333085738890510356) (lf 974959) (lf 974959))) (node (node (lf 13892968591) (lf 9150404794865009737744) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 1117005965339246650) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876131) (lf 882810542673657912) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 134148203610148) (lf 3490077) (lf 3490077))) (node (node (lf 5838675991) (lf 783709902341521432) (lf 5838675991) (lf 5838675991)) (node (lf 12027736550504854511682) (lf 8265105231896812109908) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639371844329750628) (lf 1099000918718709842) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359055) (lf 990885382684278826) (lf 3359055) (lf 3359055))) (node (node (lf 1237135) (lf 123151745286172) (lf 1237135) (lf 1237135)) (node (lf 133605361361107) (lf 122605478903828) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712114419) (lf 8117234002149041668108) (lf 16712114419) (lf 16712114419)) (node (lf 3359103) (lf 1098999263142838320) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 92369916723224) (lf 9002893914660080746552) (lf 1204357)) (node (lf 123156108083344) (lf 954858789789138990) (lf 123156108083344) (lf 123156108083344)) (node (lf 46734814781461) (lf 1004423673115541524) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 990868890009862156) (lf 16577781975) (lf 16577781975))) (node (node (lf 11342585993) (lf 684626312492679184) (lf 11342585993) (lf 11342585993)) (node (lf 1071961176664227982) (lf 1116988373153087534) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 860285396771553322) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 9002893894868871446548) (lf 8658067553) (lf 8658067553))) (node (node (lf 720655664502898824) (lf 119856431841296) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136901614297241) (lf 1080987063388209216) (lf 136901614297241) (lf 136901614297241)) (node (lf 6778560549) (lf 107764958167108) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 1062958370958917668) (lf 3359023) (lf 3359023))) (node (node (lf 3825410069) (lf 1008889885857677336) (lf 3825410069) (lf 3825410069)) (node (lf 12175328513094792527882) (lf 1117024657305698416) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 8117197971152999383048) (lf 16040911023) (lf 16040911023)) (node (lf 3391835) (lf 882803388063301680) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 1376291) (lf 909834883848290372) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1376320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117112149942421) (lf 122607492284452) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956283577) (lf 990868890010124300) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11476885643) (lf 783718703803252752) (lf 11476885643) (lf 11476885643)) (node (lf 12282388627) (lf 8855446057362144362542) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 122608834625584) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 1098959680724336660) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 1008885489690476560) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 131955623329876) (lf 516143) (lf 516143)) (node (lf 1108016365720617126) (lf 108864469794886) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391803) (lf 134148204068900) (lf 3391803) (lf 3391803))) (node (node (lf 6107144219) (lf 8855392002071987912728) (lf 6107144219) (lf 6107144219)) (node (lf 113813078204559) (lf 1004423672310235144) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991730552880) (lf 828737101985349640) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3228009) (lf 891820483057057840) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4764803079) (lf 1080959575597277230) (lf 990900775847329862) (lf 4764803079)) (node (lf 101166412513416) (lf 954876381975183438) (lf 101166412513416) (lf 101166412513416)) (node (lf 999917328870719638) (lf 12818645028) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727732019293) (lf 1062930883167944724) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1140973575) (lf 7895990169053459496976) (lf 1140973575) (lf 1140973575)) (node (lf 1499191) (lf 12214829110) (lf 1499191) (lf 1499191)) (node (lf 140752589668512) (lf 891810589130145842) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457297) (lf 1062942977795899428) (lf 3457297) (lf 3457297))) (node (node (lf 10268876947) (lf 92369177804824) (lf 10268876947) (lf 10268876947)) (node (lf 1613893) (lf 16107143280) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 1099000918181838922) (lf 16846266603) (lf 16846266603)) (node (lf 3293509) (lf 8707745999584586399782) (lf 3293509) (lf 3293509))) (node (node (lf 221199) (lf 117659019165724) (lf 221199) (lf 221199)) (node (lf 1513271053890756624) (lf 1004393985764278284) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16443662515) (lf 945830695518486536) (lf 16443662515) (lf 16443662515)) (node (lf 3277173) (lf 1062960569982206000) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9739988966106397196292) (lf 15033720928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1941675) (lf 136350717149304) (lf 1941675) (lf 1941675)) (node (lf 1549304248956256280) (lf 1004411579695415334) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2105591) (lf 828743699055116308) (lf 2105591) (lf 2105591))) (node (node (lf 44531361898509) (lf 954842291477364752) (lf 44531361898509) (lf 44531361898509)) (node (lf 7010591510958326464662) (lf 14227767360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 990896933730746424) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 1062947375842476068) (lf 3440927) (lf 3440927))) (node (node (lf 10268893331) (lf 8264925054926368129048) (lf 10268893331) (lf 10268893331)) (node (lf 14430101703) (lf 9150566961834990714964) (lf 14430101703) (lf 14430101703)) (node (lf 16175177963) (lf 1062970465587028060) (lf 16175177963) (lf 16175177963)) (node (lf 3178833) (lf 8117369126630537445418) (lf 3178833) (lf 3178833))) (node (node (lf 1826959) (lf 14362001436) (lf 1826959) (lf 1826959)) (node (lf 120410953375891) (lf 1004396185324437524) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114389) (lf 747674506507878412) (lf 16712114389) (lf 16712114389)) (node (lf 3506559) (lf 7231952437086679138354) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204359) (lf 83567178965016) (lf 8707755016679445807160) (lf 1204359)) (node (lf 417827) (lf 1116988376374771758) (lf 417827) (lf 417827)) (node (lf 6241820693) (lf 1062954525352886292) (lf 6241820693) (lf 6241820693)) (node (lf 66528440393833) (lf 9002812825677532119052) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1006739467) (lf 8264825971336519286800) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688721) (lf 117659421818926) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725987057749) (lf 1004411579963850794) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034753) (lf 8117477200926966628372) (lf 8658034753) (lf 8658034753))) (node (node (lf 87970662170760) (lf 9664692240) (lf 87970662170760) (lf 87970662170760)) (node (lf 136901614182553) (lf 131949717749824) (lf 136901614182553) (lf 136901614182553)) (node (lf 134156258156740) (lf 1062957271447494724) (lf 134156258156740) (lf 134156258156740)) (node (lf 3309873) (lf 115454224498724) (lf 3309873) (lf 3309873))) (node (node (lf 84122774184073) (lf 113259898847256) (lf 84122774184073) (lf 84122774184073)) (node (lf 129206509461643) (lf 105012487553032) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129856946281) (lf 666607514862911496) (lf 62129856946281) (lf 62129856946281)) (node (lf 3318163) (lf 990889780730806320) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 117659019796566) (lf 107759119499332) (lf 4630683653)) (node (lf 127005338443943) (lf 123156577386560) (lf 127005338443943) (lf 127005338443943)) (node (lf 134705007206549) (lf 122608700391460) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905708437688) (lf 1098955282677825548) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1155085) (lf 11275468816) (lf 1155085) (lf 1155085)) (node (lf 1089971177395601554) (lf 1080959576402952238) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778319) (lf 115461539381296) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 882796790993436708) (lf 3326211) (lf 3326211))) (node (node (lf 14161436819) (lf 92369177509912) (lf 14161436819) (lf 14161436819)) (node (lf 11806492703664705568816) (lf 123159664394326) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 13282196226605860044900) (lf 1062958370959122502) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 828753594659766310) (lf 3350935) (lf 3350935))) (node (node (lf 119857170497674) (lf 9150548914451132366872) (lf 119857170497674) (lf 119857170497674)) (node (lf 999912930287337614) (lf 122604674154504) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541484) (lf 74773770403848) (lf 140753663541484) (lf 140753663541484)) (node (lf 3178861) (lf 990899676335603760) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9597689991) (lf 524323) (lf 1098989367538286666) (lf 9597689991)) (node (lf 101166412513416) (lf 1008922876038611028) (lf 101166412513416) (lf 101166412513416)) (node (lf 6510272597) (lf 129749620613156) (lf 6510272597) (lf 6510272597)) (node (lf 14020102025499227619420) (lf 7453232284685629177876) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9731956875) (lf 783705508321542160) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508519) (lf 9150666024534118629430) (lf 65424767508519) (lf 65424767508519)) (node (lf 876647) (lf 990896933328093234) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 107756703318052) (lf 3293461) (lf 3293461))) (node (node (lf 117108257235077) (lf 963862689435271192) (lf 117108257235077) (lf 117108257235077)) (node (lf 11953940565910645915652) (lf 8265105228598277226574) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 14966128720) (lf 16040943787) (lf 16040943787)) (node (lf 3227975) (lf 8707755006783841157158) (lf 3227975) (lf 3227975))) (node (node (lf 1319067) (lf 95661806960668) (lf 1319067) (lf 1319067)) (node (lf 102158438020456222141603906) (lf 891789698409218060) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 1098953083654569992) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3449251) (lf 6979977264) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188963496839159812) (lf 1335420) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1433647) (lf 8855256906177794457646) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 122606687223846) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 990873288056373268) (lf 2056439) (lf 2056439))) (node (node (lf 26940249612301) (lf 1116971880478621712) (lf 26940249612301) (lf 26940249612301)) (node (lf 9076653868811560468630) (lf 16107044928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 1099000916973879352) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 945857082320945188) (lf 3195173) (lf 3195173))) (node (node (lf 12282159251) (lf 819738699360550936) (lf 12282159251) (lf 12282159251)) (node (lf 14430036103) (lf 9150666041026793046100) (lf 14430036103) (lf 14430036103)) (node (lf 7584211047) (lf 129755190755432) (lf 7584211047) (lf 7584211047)) (node (lf 3342673) (lf 7453367404769078444074) (lf 3342673) (lf 3342673))) (node (node (lf 2214830097) (lf 16643981340) (lf 2214830097) (lf 2214830097)) (node (lf 8929188018558074372242) (lf 1004400583371014164) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147507) (lf 909804095509135372) (lf 8121147507) (lf 8121147507)) (node (lf 783715955024183312) (lf 9002902918560800620594) (lf 783715955024183312) (lf 783715955024183312)))))))
set_option maxRecDepth 524288 in
private def p28176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ea839c34f20e544862629120a28b088c8a2514186aa450287cc53521f14436106910ca1af1a9486b50f586a643d2880c5dd220143861a990e0a16f0d1c85b51638a2208b2873c35321cd434e1a490d2a1bb130c86e46bd86761af2149c33b05250a6619d8298878b131c1e2448d898612321b3c34f06cd0ea61a983a887470d4c1d143a186a60e821dfc4c7077d0ef626383bc8787131c1e142f986720be217ec33905f90bfe19c82fe84a30884128424d84420932129c22104a5100e1aa840287fb0d541fe424b8442092a22ec4c508b9116e262845a88b3131422c42f786720bda17dc33905f50afe11282be84e7088c139438586a20e121d2c35307490e9e1a983a688030d542004455898a115222bc4c508ad125626184948923130c248448f8986123a249c4c30925134e26084d289a3130426844d5898213528afc35122c50c5e18b915e87f70d541fd50b3898a42ca85ec339217942160269084a2f3163c2e047df8fa6179a372c7df0dc90a5612582510a5e0a5237ac6f503b945de88a835e8e5f1f7c397509ba1360aca8bac211023d45ce2f3917186be45be3ab87d8a2db04a48a5516b8dbe1f628b4c06722c2093a8b3c51b06cd4596031806f0719458e03785350709458607580e700550d7e1a3835ea2bf0ce4308817b05f53a3e205842508423a3a8aec33b01c61af28adc20122b306d40e4515784061eac0e486f18e9a1bc24ddc46f08d611844dd51558b1616242805153867205ec17b5151a2a2255c1828952a2a30c241838a22a29f018c022809aa29b04843a750479d2e1034823514b868e00fc0a8911506bd28b65168966a293131430b837d08b5451e10981aca28b0d4c2b18500a287153c05184e504d21ec438ac73f0e2928b652183031459450609a8400a27f007c04d513d880e106c785513b80c609421fdc4c3098a0fea89cc5330a5e1a42159c21f05652a5e14f8a9687ff0d5409a83fea26f0d541ff51358a4e015c2a1807b22671eec362c79f0d891f2e7e78fd9075a3f8a38bc7cb0e2d44c606c828a852f0cec14b512f8a12150a81cc54f0aa640e2896c2932257165c2c9850086b70d1c1ad44d78d56135a894c50906bd364e6c98db701fa38426c9c1010206364a893ce77032a36da892c67f0cea1902891c6950cbd44860be8458a23f00ec1b0511d83be07a40d543618a1e0d823abc79f0ead446e095803d083242d488cd0af02a11b7e3cf86dea22f0d1c0e190b721aa44563ac86e18e7e1b8283bc53520ed444e2c18337053e0364144511181c60472887c6990681443625c86a1079a1332885c3470a1e0d72884c70f0df9441e1a884c7098a0e12874c21521d144160ca842502a11c8e054826882431f8c391411b8242078c08d41b381ca04620d7c1af03c206ca881c1610899440609f840285cf0cd41734077806a0d7403b90ff8d861d4287ec45f08ce268286bc33121ad43ee01a835c80d30d4403480ef0709437e1a884c721be31fa87cc2eb20ed43de015907b057a0bea87ac0b1074543ce1e683c7122143c63a090ef8fe21c5a876c1e503ea04620e3c4b9099a071c3d186eb8fd61baa875c17d03611dbe3e5876ea1d3038c08f424f8442093a873c0b1074941de1109076a1cb075c08650e3836e11fa853c4c701de429a870c0b1074d0f061a882970782437e0378384a1bb19441f78490a1b7038c08d50d98e921e9e3d487a6a1af083c1a250d5885a04a40a950d38a5601741ba50d1842206c2867c22b219b01e4865c6ff0d871f9436150c98b1e16fa321c3d9088518fe32186770c7d431e3e18700a18b196c21585e8845b086401c822ca18715342b750c18a9e15ba85fc7530f871f743e146b98d721f5c2f450bd8c36061c17d47658eca1f8c3a750bb8eca1f8c37e50b98346067c0fc50b78a2600fc2168360a16b145411650b38c36061c22c50b182a642be38186dd8f921b72856c1c3019542ae0f181e1052e1a1c17e46bd8b1e0a5a2e1c4c109ad15d61a986bc8ae315d426d85708b7b16f433c85c2a15315342b946bd8ac602ec1d246b58a0e1b0c36286b50d7a1f543dd85e709c2150a850c4df0a81001e0038005214104be098812f03f1426e39187e30fa51c2684d8708a14f16641e050a58676166414b50a386760a52846c4c70b320f12004c00900064232850c5cb0565427e26383c08ec71e7c3b147cb8fe21f2a3adc7e30ec91ac6358875aa13b001c0008529046d426e3f187b2a10b0d3c842470f8fc61c3a84cc75d0ecd425e00380030a9e09a27bfc54f0a9a3dfa3c3c6b90f0d425600480012127149c1b950918a861ed635a87b48e4f1ae4393475d8d6a1d72847c6291c3942362a68396a11718a42a1470b8e161f9439250898d2a16da843c7e50e15421628e844106cd0a4619d8290a1071c2c3f28710a1031f8c384507f8a52150a36bc7cf0dad41f60c08185005541ee0c1817f005505e60bc8177005541e606c829b021d41de0378250a0eb1cd43f887e686870cc41a1408381060234015486988da11ac22f89be90b316bc2d59030909b26ac5a88467168508ae10c822a90232044434880d053e2132408d07510b20a6c4085075853a0a8440048dd853a0a8446e507380960d9a838c34708460d6a6c6d0711b1a00bc0198de29b1b41c46cd80391b1941c60188037007a363a837c20f0681) (ReplayFast.packedGroup 6 0xadc17d5261a0fa116a819c30702da180c1745031a06640c4316906ca06718a43189032a4bf11a42378b6ea433192490c525d830e07e292dc3330c9616043d6494f8932253a92cc471109904e609e813903f1495e1f48454a4ab26b42518944a4a7056c0155251a38a05ec16381aca49f295451991e513a905be0b6816f159d49365a889a708de2cd2925c3c7165949262cc80ef0785491e1c3825aa48b0e1c1305243865a490639b8742a47f025c08f5191841e464291ec91d16a20f345aa523b8416444c35190ef0e820d12872c1ff0db21bbc872523981d6091414b415982b2057c01546ed87d2116207cc1b5066607fc07c81c501ea03ec37986e5033903e637686e90dca1afc07c819ca457166491552378c92198291ac29f0b69488691081c8a4672d4425189fea46305fc17b47a58ee21e92917c18708b548b62be919ca45703bc14b522982ea18248985227837607e2912c6750cf2124c911c1eb213d4886377873aa37706d432591bb0395487e378865ea43b09b4851521b86661cd435f832b02ce0aac17d5219836e11f290bc1eb092548563da84e4a42708ec14982910d0e07bc17e521187d242ca365c75d0d9506e60dc832aa2ff03bc8bf520f8d761c4a906c7b50ea1482e1af8edea413012c8b35207808a450c015520583d6047a901c21509ad480637581caa31b083c8c651ff81be04728fec377071147ee1a181cb23f31bbc3a446b7a3aa0d7a0b5c1e30b8505a60b5816905661c9c35b51f782fa116a8fac6130d210ebe2c383ae8513161c14451f38a8647c63da86fea3df06d40e551ed8d320d0a8f5c1ff0b0a479a8f4c0d9053604328f3c4a30d2e13328f2c1b50c960cb28f1c69923c30d0c8efc66123bb1f5c3a151db84760bf40f786bca3b303242a187b50d95467606981d72339475e3da87c0a3ab1c1c3ac51d3a1de1b52046c08d019e046a8e8d07b05f9473e04b811aa39b08bc17451cb8af214028e4c0cf019a00aa2c2c64b036a0ccc2518697040612e43d087a30e6a1bac3eb832d065607240e586610cbe4354051854f0b9604a42b787bf0e1e048437d82690566181c2c287aca38f0f34150918ca38b05ec17d457f82421bec15986070afe1eb28c4c5812311470e02480d0a3830d0c8ca810ca37f038408f51bd8b060a748cc87d10b6946ee33086f18de21fb28dcc0e5023d46de131827ca36b078c0f781aaa36705ec17e51b186f214028d7c063049d439687281caa35b16041d751ab836e127423fc64908fd46a62889163234f431c2b951a586ee0efa8d1c149039146861bb83c3233f1a1c22d519d865a098c851519b840613328ccc201232f1a8c1a151958db21d228c9c0e3214546463528342a31f038c8c0518d8d4a0d0c86cd0d90999462e0bd81aca313036c1d751878f9a16da3e8c74b0fa1461610985c2a30708542e151818b1e428a8bfc599214545f62c3828aa2d3192423e515183de06c28a1c05f00c207e2898c1dd0f5d44b62c683c2a253007404d511b8a2645ca88bc37708b51fa632487e8a21f036c08751058b1a170287dcedf0a263bba87bc03f22e5438e2c782928e7b1cf43d550df84c60cb286ac65f0a1a19821e0c33b0781433e10e9142a18b0ce487b429584420a5285ac33b2259071e10181c680ef0d1c03b50ad8066433a855c22122d1411e7479046a12700c48825079806e42b2838c50d218941be01a9128945b0cdc89847f9a2a228b23fbc331221d1fd610c911a86c30d1c1b047f3898a437a3f8c34721f51fae01f91168e47154c39147e98976438a3f2c1e521551f8e1a490928fbb00f485a47cf807e43523d4c50b04550ac610f82b0844f0864113434586620d12144c3370511099e10e826684d708741354269843a09a23cfc20b20f1133625c84cc86df0d241b7437586920dd2174c33505d108e610d8238846b086c11a4237843608da119c21b04650a2e19b828a872f0d2c1cb432986660ca2114c21904510ad610f82b48f370cc4837434186620d0219fc331067d0d761a3835c8e9b00fc8384359868e0d621f1c34d07c50dc61a4837086e70d241b943df869a0f7a1f3c34d07cd0f861a683e088ff12ec23f43af897e0eba37bc74d0ded1d2e3a6874a8e7b1d3439e47198e9a1c620eec7a903b91bbe3d486ee8ee71ea43b9473f8f521e6a36cc7a90db11b9e3d486e680231cfc00847218e7e1c82383c73f0e0d1b4e39f86d28d8f1cfc363472b8e7e1caa35dc79f0d751e763cf879c8efb1e7c3be46d18f3e1b423c4c79f0f111f363e787cc8ee31f3c3b847d78fd61fa23cbc7eb0f2d1cde3f587368f5b1fc43d646bf8fe21afa3cac7f10f291cd63f887348e5b1fc439647c98f921f5a3c8c7c90f211cce3e487328ef71f743bd47698fba1da238ec7dd0e391b363ee86cc8f1b1f943c647798fca1de238dc7e50e351bee3f186fa8d5f1f8c35747818fc61e02339c7f50ce51fbe3fc86728f631fcc33947af8fee19ca3d6c7ef0ce513963d784e48df71eb427246f98f6213920eec6f903b91bde37d81dc8de71bdc0ee46bf8de60772008c6bf00211aee35d80108d6f1adc00846b38d660042357c6af002145ee026843d06cd0c9e199832686570ccc195432d86660cb223ec4bb08f90ece25f83b2876312fc1d8439986960e621f2c34d07c9459e1a7916689af130426b513b8442)) (q (ReplayFast.packedGroup 6 0x2e962d48540909b08ac37e87050dfe1ac436287b506ea01ec23485428fc716e4639833906762134273850309d213ac28e851b04a6013c00e801f00c609cc15f8ba506c61f8c6a18d8519d631846c58cab0692149c10f80330a9e08ac37e86b10df60dd42e7844f226e35b23f1c339057e0cec13987e319aa30d46718c9719ce0d2429382190066153c11586fd0d621bec1ba85c918f11f8e19c82bf03e21a2c10f85cb08b644dc5e287e32612102c69647e38c520cec1398527265e150c61687e30f652f162e58d3718ae358c0198451081604b41158c8507c51f8e29383490fc52f0695890708fc71ac437d87e30aa6153c1d583a51aa52e9e37e8228974b2f145e08baf17762e7c5d28ba70a9e0d2429386290432172c90a8542a66347c42a0532f8a4e150c3de870726194c2669b8c4119aa350c01985cb0c52179c95887a8909b16e419c833b265e092c4268099261121362dc833906764cbc125868b18e607c422d867d03ca213430e85c3265b4c6459f9259134521363458c7303e2116c33e81e5265a095432085c310994cbe2dc8063265b31cc1c7532ba632268c994c471167d4c9e080891aa64b154c1cb532385420a7c546532193564c5e98b8ad4a63f005c1b3531d832a324a98dc90111a60a7448d5319889e21342328469134d4c5e181830716014c5627982bea61307c40f281ab009a4c241b3516b8252323c8b59092991f141c647531382520542988c37507c64c3e3c38760a3e7142c8f987a8a61b00cc3d4530b88ce2e3a984c1f103ca05840d553078a16150c979d2f30f794c162348471125524d649788a308ce24d2870c67d06721a2c87052c58a0e18a489a489391260c1444b50e1864217dc31c4cdd832a01ea649c1292589323e2e592fc990b1e243824c7d8b9e1bea63cc44f226e337235dc6bb0e0931ce19c833b185314d4037825297e32fc4318862d1b092fc667c862919f92e862ac90e08b732e845f88c2918e6421433e81e518f2135463e804d190a07c434585b906ce058421b845909962cfc4d38469191318e442645b9985231cc63e868f0cfa146c64485b9191e169c5ab8c79190a2e845f8865b19254c0e00e80d0985331e46428ba117e230a42138c92985330a4980c0410a2e4a5a63ccc2918f231cc97fc51725f7010411587050eae0d7263ccc7d17422fc421e804d22ce323c64485a718f245ec2818c2925ef15bc3e392f38e0e08a2977c6fd0e0a1c043ad86d10f860e5c06283cb0add4bae8fc81c8a5bf066c03d4c9385a6324a967c50b259b0104204929698df149c1b74ba1974231bc9804c8189024382637cba1080a19f43458423081a31cc640851d0baa0b3c32085fa97434bac614803d259a1bf4382870302421b7c3e4815302a24b3c5d092ef192531ae38286df17a92e865d0820125be17a42f3869906120d04637874505821cbc635903305654b3e614850b19114b369438c28a5971c141154c678eae0d7a632c4cb167d2f560cb8150974330a4644850b25e600f411587030f924bfc5d08c890d1e19f4167827b191e16ec63382590b5229025d0d2f718e631945d0843b25f6324a5d0d2cd25ee31cc5ea8c291912142c979803d04561c143629167008e2e840ca92ca98cb4b345ea8c291912142c979803d04561c143688c85038609dc9678c64a603109464952cd991e30a4644850b25e600f411587030f924b3497fcc9325be4bf631484250bcd4bee96f8c291912142c979803d04561c0c3e4840525f318a42f352cd9852322428592f3007a08ac37f87b5059e31bc31892cca5ef30a4644850b25e600f411587050eae42dc64982cf04b228da97ac42d06bd4bb628e92eca5e72fc416682d3191231bc33e868b192618ec315825914854bc62ea85faa5df0b3c0cb8c6ea5db10ec83952df8b964b7c63552eb825604a464092e518d54ba62f392e788d20f8a972c33925c704fc2ee82bea5c315642bd52df867217142e482bf027e32028dbc0bf236d31e62a78c7918c915b63e1856ca5bb089c366c6cd01894b6e24084b2a5b32c741838ac88e331c643f752d7860a0c0c96ac15122d6179a969c50525a316a42b752cf8146032263cc33b0a92153413980bb18f11b363668700a59b151c2d38c7ca59701fc07e8c7ca593146c95652c78dfe1ed438087c30a1616a496152c582a242bc3d452c38ade137c29f52c18a4e015c1ba41b1813206c295fc03d257b054495dd0af04554ae633e868b0c814ade293912ea56b173c09683e28c7b19f4345863ca56708ac2f392b18f921c0a957c51d255b011c1b352ab8b96179a954c5d522814a9e33e868b0c714a9619c833b2547018c12552358b0648d2950c3330c961eb294fc72d0e814a76351820b0542470294dc74b0fdd4a66020929786b24a568ea822aa527088c1108292a5230fe422e528f8d4e16ea946c64b0cc14a2e15d81412513175416a521d8056458490e5287807a089a942d0a3052e09bc11f8500a50719dc22d52818b8649fe0f1909ea4fb07a424a43af81ba0eba93dc17d035549e633b86870b7549de03d90cba19608aa93ac6a90c7949ce06f80e10055022e0458081005546568ca8344865706d4325832aa4e3186417f526f8d2e1264266526d8c1205d4174526b8946072a934c72f0e71499e33b92628df31c1c37c52658a2e0d7a931d07b0056) (ReplayFast.packedGroup 6 0x1a7c1a24059832630ec1198c39186a1ca416682cf17da31842e58513007e0d1c5e78b99003a09ec13a8c5d185a30c42a78281109a41c402c875906bd0166094801d065e1b8438a872b00b2054c0a88267056606d40fe816d014d213601f9170814f1afc37481ca80b3086c053805900211ca616682cf17da10b4630471f8566319c394423384662f3a162c23509c20aca119cc31189230d400e82d90d1e19f419c827b18ba16fc2d58ad283270b140c982c918c1064e16292e517562f3c61d8193252e2fb419c82bf0246313420a85c90466179c01f871f0eaa0d7a38fc03f0dba1e1c151d2e702a108ce01f841522e1064e0c9827b18b906a635786da8327064c42681a88327064c0d4c2c717d9064e0a184f919ce30b415d84fd25ca3134112801d045e07c40f2833b058230e46188281054608cc0218b9f0352095c0c989508547339c616854f013a09a462b8712846700746738c2d050200fc20a85c90056013c0688c5701e21c3438f823325ae0a8a62bc757216d2fc6840823697570b1461d850918ad0b169728bf10a2e14546858d23058a0b2c6778c03007a2eac94387050dbe33d62068bd499c7005c01180d098d70d7c85f856e9833065495e4c0f801608ca5f8d333058e2fc497292cd181d2fc65f89333008208ac382875725ea108c5d5804118d608aa5d5c12317552fc699982c717e2306402092e51ac6338c67a4d6380824b941628d631b0a4ae4115533397e2345a95cc5c9083204ac37e87050e061e0436f87c907c6054423485e699cf0cec6734d09884210246b64bf19a12010495c82cb05861ea437f87b5003a14a45f853318c56179a95ccd0925ca4ae460784090d6f010435b87a8a5734ae46845309858a096295cc0410f52475e3828757225f108c1af4d0984521bfc3da801d0a52150465885af1a1142a664d9099850232c26a1c47b073134de863856e9a5b149c680c5a70a8133e6064849d215133ae2938cab8b5e1502622c5270a812f9e28285270b4e15048eb856e977742641cb4baf853e0a844b74bab82560ce497282bf0bae35b2426c129025630d49728c4c8fc7028c0528c9b18f2341203cc03506be43fc03c47178d8a354a00ec7e3003a16e62dc850b0a1230ea2dccd170a2e315a00ec7e30b7231cc426801d0e2e345c69b8041175634f45dd805704561c143628079198a16e469e8bbb01f609ec5f34bab99f201046398d370cfa1a2c11587050d8a2eac5dd805700f6350c0c58c19175e0b4c31d4baf99f20ce413087f89757010411587050eae0ce419d806304a6139c27992b906be101421085fb1b091c5e2dc87e3003a213433e868b17561874680863b0a321c5c19c833b008208ac69686ff0f6a2ebc0388ceb0a4209841264baf98e60ce419d8cab175e14fc031859d188934062dc87e3261133ae020822b0dfe1ed48974bab8b721f8c00e8bab1a02010411587050eae1fc46754bf197e244ba675c84d003a010411586ff0f6a0ce419d8cab2662018c12984e709e233aa998cc73175e18a46964d0184521bfc3da85b918e61f8c680852721154c563da853e975716e43f1801d109a4c5420292990fc6348c28c87178b7231cc3f18d010a4e08642b38339067608a437e87050dfe1c3c35886c50f6a150c2a0859d0d3615ec27885590ab6094c6828c9b009e018c39183731756160c1d680330e2e01e298ac5b90fc6007497985b90fc631cc98a8d010a4e15042dc87e3109a348c2ce932f8a3217ec27c857aa62b16e43f192fb00394a5e19c8133057d1c5e14f92350e2e28b290ac2a1053e2a42622c253188313c42bd401d909a30ec00e8c57188a48546398c410a4e4a5c63085190bf613e46755297a52e2fb44268c3b003a315c622842d256f18a459c5297909a30ec00e8c57188a48546398c41261230e494b92b718c14c266398d3d07194ade31592b6a42b1eec3ab921517da4c2463092978a324a5a984c42106b14a5e19c833b05a217ec279824d04a6018c1305215807e0d7c20b842d189a31842ea8d8b8a3217ea622cc7318820ce419d8405188a2e7c031825309ce13c46c587bb0eae0d626c5c52719d7150464bc59d0af531162938057080a0d1c837874f0d620dd43a887b50eb21b1c01a8c97256d00766398c4118ae0ce419d861d257234f418d8b9f049609346758035003a007c27884f3186a311420285f706be318463ec7550b961f242f34c45867609cc616821f00ae149c1a387f10e9e1ac41b983750756113c1d29137188a31342a98c7c9aff10b48b64d2d808234b41154d5380ae01ea6a1c03d032649da69ec255254934b637f87b5256d33ae19c833b0496093400f931499c7105c94b484d909a345c6718c5699cf02bc1394ce3808235fc11587050eae442a642c0a3018921364268c8519564bec68e8cb10b5233569988228996b4cc41154cab98e60ce419d85210a4e094c0318bae990b31cc6208c5d0a4e30c42d485410f6e1f0c64290c31889321663c90c118592136639884d1a02310469e804118e608ac38286ff0d8a1d5c3da835f190a16a465a4c8586720cec2a085470a42094c027846f00f521364268c3b006a149c02b8c850f76150c1ae874f0eb21ac43638375192f11a403d4c85806a149c02b87630d8a1d5c1ba807b08c60d7a426c52700ae00cc4264c7986762f162b180bb04e5))) (q (q (ReplayFast.packedGroup 6 0x4bd46a884c31ae6104423d865b16f10dae0048d671b06362421592f51aa2046433d84c10d12130c31c836b087a35cc23d865b172611945c8436ba68200262158d831b1214341a792f51aa215341a58949023207cc26281e70986440499d8ce5183a087c2e5812907f610142178d73035641c41c387d30fb234ec3ad86fb0dbe0dac004815087f7130c26283fd07f613ac98f4d839b06359c8b6c4352131360e4a4811903e6079c2288d3b070e42140d5442b929204640f981e7085645b46c193051a35360e8b6842b080a360c4a4811903e613140f384c3267a30740d5803f269a0d548808ce502524d229a6c5190d1a19ec6b384511a76019488384f10b8215ea99ed343085545b6215894902c245b235cc6b90ea945b66c4933d1ae64d3468d85130856101426284c3183a4d441aa910122da33929a8d33d1ae64d34224842aa69b10ac6c19345085e4d069a08d66a67b4bd46a8894903e613040f384c7269a346c99e81ab070e357c69d934f89960eb4594533da67a4d3624b842b12920d5c0b08d1b1b12101426284c3183a112c01f90b706aa44043ac8ce50dc24c4a215c4c509864d346b38d8507fa0fec84c8c1d002e048c2758d89267235cc21583671a36144c8a5534da5ea354426084c3267235cc23d840716ea132c6af5305886a11049828d66a69710ec255534982a21b743aa835aa68f1304261843f09554d1628d917aa68705844a45341929204640f981e7260b4c140d5533da67a346a99fc1611b094cf697a8d5102324cec6b3847b0cf6130434484c30c722d1c261846516954cee21b8d848fc347543f052f5a5ea359c26284c3098e0e8c1d0802309f2100a197c32f0eb14bd626184c725ea43d45f5407781e201da94bc4c5098e0a1494b52f5a5ea316a99cc4c1098612aa99bc43d09594cd633d86890c814bd601c8d431b0614449998ca925ea4b2e36892caa667130c26380bb0ac60ea297ac0391a86360c64292f51a364ccc5df80fd1abd4cce08c930588a20e1c69d52f5869a130426192f5080a103c97ec4af1ae54bd601c8511252a447a3a6c6dd0eaa1d324a4c94925df130426184b0a5d30f1c4d445e58f921792973c58101b644c2906c2a124194b5e8ee865c929335cc26084c312914aee95d814aa57b13142618d62a5730bec17e82b91397090c28049c5893226b24a4c9491396270425189c49397126c24e89caa52f114469d428981ba0a22932d115029947863c6875082330464346867b0b8124ae1d08d50838f131448a84c5098e071c1e48b24838f13042628b3e8233130426284c724ca04646af90f316be0f2c49541198232130c2628b3c823313042628b3f24ca13142638119078e2c9208cd1e103e6079c04a81ab24ca1a842628119038e126c4fb41c7817e050c26289f7036e071a08cc11923c149962628b40823307dc0f38118a41b1a8c2c0820b0796461c1a24119812a04628fdc6a3067d461e8c38746a3c313144d151d7a3ba197a865c02f01f6432c03f50b1850208da854c1350805361626284c31b0942662ea83fa9b0b04d41fe4d6386aa44025f0c2d705652f5e5f0915f17ad350e26184c71a1715641d040078a261f4c3ec81210eae001c1af4ce78d3219248f04c6b8a9a143c63545cd8b9a192c15a494f844209624a4c949129e252a633c6a70c8131861ac8c5da41a150262bc6310a8524d698289348f13141c97e42a38dbe1e241514c4d80ba08da624c0a51a8530e6052854d25dd1b3e36e86ce986b42c48b14c2d8f021b6a60fc3d9092e307a612c62908e5307e246847b1665300610c84190b9204ac3fa8c010fb9303e2ac83a498031bf438187810f924ba25fec9a108e22cd25fac6290a792fb610c87dc979f13c41274bc98ac60e9a557c5051a5a2a468f8822a93c7029406249838a9a169c2b7484d814a15341cb47298e061f2497e470b85d60942374c5270a8519668f2869924820d022bfc2c104c10cbe3708150850b0e140328390846b0104932423380b20a14385840500b2064c00e8cd117b6300c11a82d905c20b8c677898304f63474394803d032633440948bdb04ea326c11587050dbe054c0a881fd0e021c7438187c90dfa04842a78b9b003a086c197833b0b960ad42f4907106460c9432c884d039632c4119884b0dd215fc15249838a2a1ca61678d22846b00f4094801d13c608d2385c0590e52260a26ec5150b9608ac162c2b302421bf211ac2c50dfa08ac26e84d905661c2c11a42c5a102048416249e384ea42a24c1cbdb04ea326c0c98cd1180604a400e821b06762f3c5e4898317da2a441678d2304f61f7468e89e3155e1bf4100865b024221325f6c2751936426400e4bc984ea326c601801d03e2079419c833b084a2f225e7c2751936300c00e81f103ca0ce419d85cb1793348c1678cef035a32c416c8197050225aa4c1cc03003a07c40f2833919de06b416c89828e530164142c193050a1ca24c1c19713052eae8f68b998d7e1d02142d301050a4c045cc8423175610846124bab8a2e010400e82cf04f608ac6008c1f17f21bf416c854f05021c3c8408c0f04d12e7e10091fa973309d42118bf4909b0acc15a82d90646072c8fc87f68e5704b439547e1808208aa395c5cf07c91ca65e487158082145c8eb822a850b108c5fe42678e961f82119c01d065e0a141439130814f) (ReplayFast.packedGroup 6 0x1bec3ef43e383e61304262868909862ddc5c18b8f1116110c23391010826270c27981a501320bec89d43db8012349c20e86890cf618e426284c7175a00bc1ed8c7522be0e321edcd270c52141c29480550a861eec3dc86c50f9201ec1b983db08850e5634480110cf618e41b68009072a18a42f283e2872b00241ca85290a4e10a21cac0090076142420d835f0e9e1d6c6ab83fd0d620d1c344867b0c721a3426284c307c618c467f8643026a104c279868306aa440427f836919da087c37d8395192a45941c6804504aa48748d7439586d2130426190d302be11942348395138206941c64683898a131c1428d468c87130426284c3088635bc23d8b7508ca2db22f2c03b0a12130426184e10a52149c2148643084e110c1af8b7716fa1d5424c85e48c8700ec6c2840522e510a626284c7192a457c6a343e3807614241a384c509860f8c6ab841b06be1d3c3ad83fd08520d548808ced043e1bec5a5842b8982131c1ca8b6b09362812214c4c3088635bc23d8b768827131426190a887fb131426184e30b8a31248548d6e87c700ec28484c10986109c1af87550f920f8c2218b7716fa12642f543e3884e14241edc4c5098604d420185c50bcd0db60088009098a130c6a68d7d014a141c1b6840507b60f8c68983fd1ac20d548808ce10b9618a48b943fd9a9a0044052836d001235f41ed864307c700246be85070cf61a2499d8d610c7218a4027834b0982131426184c707c6114469a915f070e321c5db821b00aa150c3d987bb0d5e1b141ee930b00f50f8e2628b4287b710140278001000a00ec0178d13176e4cec1c38d611a6a17242289310872f01348b3436d9b0a35846be80090cf61a2431c840b256d013e26284c70a52149c643915f1a6900460088397210a0ff41f18d130076002428490991ac202941a584c50986131c2148b3116662c8c436835f07b60f741ca874f0d5e1bec027836d082510a684c84091ac10f8e1fe842908360f8a214d0990d0613042618d0f08f6307c5a3849f16990ff684c8d4b1a9a341c20783e38982130c5998b3509322cea1cbd0990986305c6058c1308f60e5c2038a06872f302c60b9099182611ec3418c1f0982130c2508b46802300240088c17181610141f1878117de142c01c822d0e0a1d5c1af8c05086a0b24609839717fd0f8e37e8bef045b142c116439788f61caa1add2d117f500460048405088210e41ad8397014608741fe8d611a9a344c1a685530a1200ec1af874f0eb21e041658ce1025a173c1f180110df6114402784138a42441c69a43fd80121014220843906b60e5c1fe8d070a1200ec1af874f0f02104c1658cda882710e46a5840509821cac6a484cb13f612745a943fd8aa6104c687847b07f9104e2a9850900760d7c3a787590eb61c1c62487a918a10e5e64e8ca11946329c284803b08f60d7c3a787810e560b2c64c435b887211042028277072e0d6c6878d071a2611ec2a683fd98921dac3c3872b0596334a1adc00907fa31541a3835b223d0ff61a3911f0ea61f0c3ac86d30e9e1d6c01d80090a0a0ff494c8c4687fb02942a68399014a33e21cbc0091aaa35e46b58d2108f6142401d835f0e9e1e0439582cb19d10dae23d874f0f021cac1658c3686b7142c3f040778986131c87a40098012346c03b87590e0e316c02080091a36046628b822a80ef002468d8119080a0dac1ad4009823201dc21a8d670012110460e8195177e0e1c69d8451087635cc26084c518ca357a1b9c373098213145b8846716f90dce26084c5065f11c492f4119a67235cc03b81191a360cbc8428c1c865f01dc08c8d1b2132359c00484c1098a104c0ca8bbf070e34ec2288d5f09962dba08cc0772132359c204832f02320dae0208c5a865f145c62d415f80ba14ac1b9411986be1d3c1ab80772132359c1a684c1098a130c263811916ea2dbc5ae888307b64a5c27885210df60e5449541198012130426284c308ce2db45b9849925f901de08c80090982131403b41198012062c33d84c1098a1a24644407788d24ca2004d2f51aa210ac2a680091a3601dc6b981191ace11ec207832f02be36242e483e5001e00141cc876506c1057e08c8d6700ee35cc97a8d5108f6002468d840f08560cbc3958ce502be0b2c60e432f8a9a1e143c387690eaa0e64001836082bf002468d80771ae604646b3840f085600fc095815e823301dc6b9842b0012346c26284c306aa44046728119183a00fc214812902bf0cbc1b04119a67e252203bd33900ee359c2198b79183901de97a8d5106d602a46548223014a2fac04e800b267210ac0048d1b0a1e252408c8397183a057c2288d3b06a205640328bbf00ee03421cbc36b001e000c1cb87590dc24ce4202815086d70e5c3a7875b2672101421592f51aa215341cc83fd183a2de41b58d6696f3002468d803f072e1d643709339080a1314261835522024c4c672436b86d6357a1fed34326710fee0329106872f4ce4202842b0012346c287835886d710ac0048d1b0a1e04641ee83db06d62efc1cb874f06b10e5e21580091a36143c97a8d510a9a0d2c26284c70eb60e5c1d68d3b22be019464691070436148437d436b8856002468d850f25ea35442a6834b098a131c01a87f10e9e1d6c1cb83ad1a76457c646821b00aa1aba004c4c109860dac255836b0012359c6c18d890856)) (q (ReplayFast.packedGroup 6 0x10845b58c2a87fb131426185c90b962b7488083e287f7310c10c8c7700c610a428381f309ee13d427984f1009e0fec1fe801106b61f7c022841307522b74694834d0df6154c64f80af005604cc38583e287fb310c214803d0a0e1ca411543fb8f66141c027908a83e70fec62181f307c6142c10c92bd15ba0d341fd804f0fa6327c1fe87df00ee34a42a9872b06b60b2c21485c90df62e9a1fec1f307c60ff4495850b257a2b7400880390d111f4e0f983e30a164af456e83fb18ee018c110872b00220d6c3ef8045026602bc015834f259a340a395c1f307c64af456e83fd125600f4285868984561c1436f8683825633d22f2c4190bcd07ce1fd8c7700c6013c34681f703e61a2410f82ab0bca24ac17d82531886428c28593331a520d2c34184290e5604a401e822b0dfa1c1436f87d315ba173c37d854d04ee3502385c21f0e151f4e84c840517a91cae621850b043e013c008835b0fbe10ac56e85cf0e174ccc694834b04521bf437d854d04f23502341c5e105aa050c00882750fbd17961fd8c43111600f40278d2b196e101e2858a9112910ff61fd870a87c713142638b5c86e710a484c8adc809f149c29484070e5610a402783e316da1a0a027c3730a4e14a439584290c521a2433d8639080e0ff42f2835b009e0c640b08a62809f26e421e804e8bcb0dcc29385290e5610a431486890cf618e420383fd0a42050c2f287d3009e10bc4dc404f8986270c26089c9138a013a3e9c1f303ce06ac18c830f070e44ec63b45e586e6149c294872b085218a420384d909c2179c3ec86df15ba1a0c0958a0686e71a2433d872b0c72101c1fe85270a5214841b98b330bca050c0ca87d3089227041c3870b98ee0954031870a8bcb14a429386890cf61cac31c840706e610a4314835b0d062db41f1843d0bca013a5b6c62909b213845b54b338a4e14a439584290c52101c26c84e1098a130c1aa91010fa60d6c341933b16d60f8a3e9c5270a521cac2148629080e136427085e70fa604841fe8521032a270459983e3070e31dc66c872702522f82599c62909b2138487b4a07807a0542395c2cf07f9101e2938529080a1cac2149099080e2b7420483e28e57149c294840b083a109456e804f0e560d6a203c4050a4e14a484c8add081a101c008804f25da1f7a1fec5270a522ccc00887df16da2b741fe84070812102c02783e325da10a21fec5290a4e2db456e892b16661a0c1ad80110fbe18c4344867b0c82136427084c109861adc1f1807707fa2dcc2148a070fa61f6c3c08707045600141f2847b266e013a5b9c1f303ce11041b989b90362298a5b6cb330d060d6c2948527125618c426c84e108564cec6c2842907c610145b5c04122e52d7666c915f18d92cce0f981e7028606b429385291256065c344867b0c8218c426084c5263226fa56ec4c5098e320c8af8d30940f13642709330938313142638bb122be2e8a495c4c5098e33cc8af8c7091170b341ad47df898a131c5eb472784aa44ea341c4c5098e1a0a1b5c35b00220024261842b0e4e31445e98ba1210a4d1c6238c3f18aa1424207836b06b11c9e393835b05a24cd2393c88b0fbe0d6c00490850a1610ac1f18d0f18ea0b4467882cb19a6173c09682d905661c9439390870e0608e4000822a90db015493b47df86b610ac44587df210a343a3efc4c7098a457c445886d06b600443ef908519e2421468184c31742341c00493471a2611ec26284c30c6211445c1488b91060022436c2d106b510ae21c8d8486b700440048bcd17de0d6c611842b0a1621b497d8c0490db14642618ba11816012c976892b182d10ae613886d098600445e6835b18462e84605834b00122fbc28582190856303444584e50f6a2fec4a4c50b1955222e2618011179a0d6c6118ba11816154c13c8bf686b700445e684c3098e222c5f7821906b600242858c0d129210ac613886d069613943da85a717e924ae1b384351256304a1adc94906b50ea626184c701620ea24a4c54d0a9e302c9998bf686b700245f789491826426421a8405180a142c1ac87530f860d6a4a4cbef00222f340048883180a4bb460b8077181624ae23d84c109862d1c2658c0c911743d460548838a164bea436c4c5098617242e58c131ac62ffa3f0c6b121a51f7e8428bdc8f0f015485647858eb21b4c64240118022350c00893330ed702fc13e415f875a057a3b2d3150ea11cae2198d848d0714a429386439856457c62143958982130c9a54011a5de00421b6c2cf0c810046008836d072a305a215c4c5098e14a42938bf322be30221cacc27001219ec26086890c7218a4215436d80220db41ca867b0d1218e42f2c4c1085710ac5a8849b13fd10ae2618b4a872b0db4008839508564cec00486290982130c6b7847b168e13142618465167910ae0048d570bca18a421545e58cf61a2431c442b898235242658b5087fb131426385290a4e31ec8af8d2887c7131426385290a4e0f6e63a915f1a050e561b68011001219ec3448639072a341c693841d0c520f6c1f18c7507fa31d40f984c1098a1a242618b7717062e3c445844308ce44044e18cd305fe069456e82d919e10ff6294821b0c521074283834b08f6343c209842b0b8a0ff21f1cd270c521074283834b098a130c263915f1a06149c1f1847b1a1e0d54880841319a610ac2e2821f07fb) (ReplayFast.packedGroup 6 0x340e0b081ae9a03457c1c74cff86aa0d4422a4cf9844a0d542ee850099eb07848cf4cf3861e4712678c2b905f533b615c91c499d3088c1108be099cb0aac2ef4ce187d6448266dc3eb08a9336628083eb2165335610984d699a7178c32f4cb7863232ae04c82609953080c4554ca7812a046a643c45b190e1152651c49503d21172378c6f103910ca632583289943146431c4c9f88e2294a64ec7d7246d07360a481cc993311c444c4c958c064a82649c18705fd3246264870a98e302546384c8da2ae1332626c23b04b129a62338a688e1b1c346264c8983be124256fc30906062b7a643c1810801321611d8c83861a0962173c16d05cd1ace36186b298ff11c44ab479b8d4a43643cd4c7b8a322faa63bc52723e531d61b185f90a3d31c6072917498db0ddc2cd4c69827607e2632c6550f592fbe5f7822a98b700cc9868057219931460c382fc97e32fc437e47c78a9e1f1c2b7456d8ada1c023e3c7bf0f8e1c3c383909704552fbe5f786fc989b14ac6264c4983c2170a38dc71b0dfe08aa3cbc2010fed07463cb8742818f00e496580c6839f42ec1cc41cd839a07440e74c47836a192c6024c438252424a61fc42d260130de8af8069052130d65ca89cd1717119c5c54c2b8cf21a1c615485990b240b42d4902a985717d431d4c2780d60942611c96514820c0c5154c1fa29a01da60ec96514e611a45334c1992ca29842368a6c936f26dc4e68b7f08da2e52609c99b163211b45874bff80de093a5fbc06b17fd1c26384854096f71a7c1038bf6936f2dec4e3846b136d2dee238846f16f524a6452846f125130362d490409817302c2d785ab1d69302e75485a91d4d302633c86870c813016301816d22611d8e031806105fd08de84182368e1b1c343b190d297ff0bbc1284bfb97fe16ac5fd4bff9e6a16bc7924bfb8b523c8a5fbd033253e0d025fac62d1e6d2fce3a786b106e91c7e2e581290e3d1936326839897df1c3c391411783de045a5f5c6790d0e18e25f2c23b05f9032e36889e2818f032c00180c68fe343fc3f84be181c60a425eec03f085a2f5e2e5911a97ab137c9694bd38a5215043d987bb21021d5c84e835c979b172c09482b4977f31741ae4bb1801e03225d6c12900ed0f0603483c0974f144497b4ba5807230d25d1d29324392e4e89592849723132492c4b8f841647025c3c4fd218913d630984f49707141c9984b7980722aba35bc5090d6d2dde2828d0096e700ec1ae4b6d8a0a2e925b5c03d19252d76101926a96670c3c9284add8d4646f2209c9bb0825295e01e822a9393141469649838a0a260a4e2c2a12475270e10591e8938308348e347d98a2e1f62120c183048124ae3099290911708048f648698406479a3efc21321d50d1e1a3911e8fbb0d1c8374723843a1c8a3cdc6a50f3510e621c92a88fb301041ae47d383be07ac08e472b8a4e14a47ae401b8032006c8aa47298a121fc2385ca470792293a344c0a30cf7153c13446438a260d7a2c8c481074d13d627f84fd20fa00ac1bf845a89e3186c91742e78c060b9a263c0af0156428a256c4cd0f4a0ec223dc6870d02177c8aa424184820bf21d9c0dd0b0e0eca220c529046d10ae100820b040e2232214c61d2655104e43489c910d2118c5c343db8b2214021cac0db079616041d843738986489a0fbc215023907ce2fb863e83cf0c740d641c7840247ba03bc5cb056500461ed916d002201dc1ca8d6080ef00440f9807707b611441ca81f703ce357408e81c6802307cc26084c5002211441b98b3f098a130c24d8b3c86e713144fb401180ee0f6c8b68be50022070c26083731ab101de1ed916d03e61304263807725da104c2148d4b269e3562214d16d25da104c03b84c5098611442148d4908f62cf2214c4c1098a3192209c0771ac2353422884c5098e35741d68b2487c7114495a43db83e60da41c443a994ae297c1e38a6086e7132c4fd436b8252172c84d8c8e86b708643ee91090e450d363b1870483e707cc26284c70c8507ce0f989c10066142c115834d0852142c02786ff0f6a422a1a6c3a907c62b741a681f3138200cc1b9835b08260dac22083db20de1d6438387a8875313142638cb722be31a21b5c37303e60d6c209836b098a131c1d4915f210a0e321d4c68d0cf616ec12d8c910b5229821b9c37303e627041d480330a1630621f1c1f3138200cc26284c306aa44041f184ad085242642158405263a0d6a256c4c509860d5488083e303e6270498687030f92323c0f989c1098a130c1aa910107c64c3438187c90b96142c20992f887b7131426383da88270d6c26084c50986131c2028d8515ba104c8af84f11a06103c2568d3489e30d6c2028d8515ba4214278441386b610146c28add082613c6205842888270d6c2028d8515ba00443ef84c10986104c63a840f095a321a209c4050a3a41ca1d4c12b02520ea456e85dd07c50ff68578a0686e71014212840d06e507ce0f98d2b03e6310c0f98cb70b5e013c2858cd487f700f420343a9898a130c091812b08062b720f9c4c7098a457c61584c7098a457c1c38c7503e60d6c2118509007e0d7c3a887b518fe013c4a48c6883e7131c262915f18fe0e1c63a83fb03e613c40a1842b00220dac56e87df1856324420483a90082169c6358c7a87f707cc27a84c5098e10a428383fd07f6457c1c38c750c52)))) (q (q (q (ReplayFast.packedGroup 6 0x233c184846f0fee455432588d50e821eb439a86010656350c46b40cb81961c122c2c58d12210a0e141858512ee0a0c2c2881101f2163458b868715fa0814586833106120a6c4f28a89155606d432584bf0fee1d243a081dd02da29f434ec30d2435161607c8b17050616342ce869d2132208c58f8585053626444a189891042207c1e491ea8b0b250440c881b12da25cc251858507921332411c471162d204658d829b15751966411898e85072c5c07c858d06fe15f43438c991212227c46c8937116223ec490842b061223ac0da864b097e03743fb830d156903e61bf8891050619641bf8897004e4c8c55f80f915fd17e625291a281f30c3410288110d0e0c2414d89e7151611bc55687f70e821cd419585f90556050c85e82fb1266059c25e80f885070dfc448865912760dfc455889715660c344cc890b1166236c47e83090fee49040da864b066615f4343832b23ca0aac14190bd05f624cc0b384bd1a1f1804898499986fe25ea2fcc687061a34b419591e50556098c17c82d504fa090c2fc85f10aaa140232cc9990cb124b6396873520660a048f2465986fe2244455889711da0c1c013893b125a09f4131897b121622cc32c88fc952f35bc8f2492d88d224b485d8ea70a3647f2476ca9711d9009e65b8026963f25f414d899c91d72c7c4848921126e23ac47d8207097e340630192a10e82166a5d7c06f071d2c7e34f8d00961b036c06c8aaa915f010c0684895892e1342013c027219a2ebc44a90970cf2081445785bd161a13442b380bf092e27b45818ae10d2646ea586c67909a20a6c2b380bf13c2125c34f829b040a2aa48dd8a82915f2bf414d8aa2912b2c7c013cb0d219a0dfc84190372116010c06885bd004e02b46b39155123a159c2c4858d21ce02fc26b81fb03c219e42688497123e1a4c457888d23762252457c68108de11a445784b31a1e248a457c4970d0e247c3498d4111f246ec4574b0d975e0dfc48c4925a42a249458648ab840e07f445550cd9332433255fca9905362afa492c29b155924164928904a19b0dfc98d50c5a05618a48174925924a0a7446a50bb8aaa15ea84bc9710536263a5d7cbaf20e309ec2de4c99962e0dfc64c4baf975e0dfc04c9070927724ec4874ab784c209640318b94952f2adc1508a96975f0dfc58b847111212c5e58b8b1f954e0a6c5804b1786fe2472564c37709e12ade55b8ac89627050c16a4abd93324c6a54ccb1f053e2a6254acc4919e125ae44b889108e22282486c3cd15fd23b64718a9511d923be14d896a912723bc4498309060e238a477c90d11460c0c4774ab7853e29e2256c6970959208e105859a903b208c14d881c95671a7c34d890a952f0a6c53f4a95853a233249dc8df053a24ea4ccd32315fe0a6c552497b920225e614e88d2926725e4496c92d11ad2286450893292f325ec14f829b1625228645082a112f125ee54982a1156524ce85d8932925b241c14e892c92ef265c14d897691bb266c14d897a91432c5c14d8ab6912f225c4508b1d05362af2450c8dd152d225e84b8938912322845d78897053a22424bcc29f152922864cc88a1053625e285dc8d9053a242284bc8dd12191656343859507b524d60c58934a107006401280d0a0e3422c81bc0132605328e340868719453d760668d469acf15e42de4d018d262c6a1bfc09706fd33fe28c857a986b0854072811c97171a8c1a04b8585f6095417f4ab9816e425a55ad21b0e81166e34f834086ff0dfc2cd8579023602346a480cd04b62ad4110868719fe11648aa83f909e92ad612d858d1a012ac69198b588b370dfc2aa8f5d0b36359c10a8d49206e1a1c88b8974938f04d40b2437f823635240468679230616f481b868712ea33fc8a4845b08b20ddc1bf8ea70b3613ec8e483ed06ce0e424decc35156226f44e34ab188e211a45c2497592ea2ad45589071137b11944de4ab592ea2ae45c5908292eb2ad4558907108ca265414e8974956311c42348ab0956b2ae48418467156942b62968384a1530a745534dd5a15212526e9cdd30b5e16a46ea4dd39ba616ac6ee50a989260fc425a4985930a0c144cc4adf95be4b6284dc3ed08b1426610782030412250a120c24124c5425e2af8272822f078408b5083a1062732753c4e71d4d422e12d8261061a2e52841c99b053a25ea83ac29d12e141c64e38997053a25da837ccff24c10af61128501057a47226a4c1e11a9127be4cb81fd13dd3626111827c956b2ad414e8b14956336245585037863235f27aec52f04b53a9e274859a9b0703742564b958d1e1a0434686791b0515762ae83a495732e5458c829d157136265c2829d1621361605680ab03f1324664888be9b0744e41294d7da2ea07bc86849b388ca26ca6bcc1df240935ce1aa834f08852c2e2388b0a9a8f07846a34d6fa0ea4a326b5c16705fd359e072923e961711bc5854d63897e4a826afc4651479356614283889aaf1dcc3a44d3b813234ea6aac22104ad33b61878cec9aa30fd42ef4d4d87d6078422c4d4b85f60be40c1824e9a9307bc08f4d4783de04726a1c2ab1a0d35061f584589a770c646814d31812e097a696c221044a0be2695d2a10c961f9c32f4d29865606d4910459586ee336a1edc59507b5349e71590e7206d348604b90e89a37026418c87de9a1f0fd424a4d078d021a1c1f585f10bbd) (ReplayFast.packedGroup 6 0x3ac12845db8aea31441d245d98bb617643484c6d981e15d4628c0e721451c6e38d82a48ba707f40ff88988ba3174c2e88690988f03748be4c138c1a182c2804c05863609822dac581079616d25b8c20b16e12ffe307863897af183c5bec377222e07bc1e14b71a32a043a58fc2a111292c6e35585c096330ddc1c74b17873a0f1203fc60f08b501f603f800100f92c4607181f6961b1aa42684a1d96162874463829b148124967f7841b1f892416492890496172c2c150829d116d2c2e509829f11792b1e949802b22c2018c14b4abf948623241508a729577082c1a14719897e0cdc2c3871905152ae68ca810c956f00f495d4ab587964a7220bcfe71f82105c7404ab39f7e3f9420b8e7e802300440044aad8426055635485c2829f1a9c2e0400582aa00140a74aab8432015435dc6bb044d28c651886a30542232c94688ba946329145188695251927464e889db053a274a296c3510a592a661478992952b287c14e8a42952700c489748f18a2e23c2455c20511552a3e3098d409517185467842e7860e0b9a544c61319b52a1e3549182950b18546764a818c26338253ec61b18a129e629a8bfe9257060449542a382560a8a0b4c16d02d129a601f8c6a94570a7450a452d8a5a1402512c9ef16a91f667d98fa71c223b7428787d923aa458a3ecc35d0fb200ec6fd4a23a17e0d624f7cb4f08e226a24f2c62d0c623fca40ec81d16f92386470842108463a124e5ce831fe23e8c1b58ff4937729bc532846912c526e677293011f7526d6278932c9367411c747842308123aba4ccc41d0836410a4cbcfeb1fde3e7c1b58e7e9327018c47549918d021a1c22e898983d212424bfd11111d517ae289803f085a45c42f549778fa22942424c7790f8215c2297c201109106ce10a81b2849b14bc12645b38b662252433c8671631235e46b8a3e92e725944ab829d12a125b65118a0f053a28aa4a5c94b12ce11944af494b88e229a2424c849112924ee2338a66926f118c53249318a9a153c7bd492d92b228dc1818a249253294c51b830514491f4652783c7148d16ce3e885b29243465c424c7d11091243e054932492131a3c3468139226d241e78e87231db1240e525846712b123f64ac8a53061228da47dc211035523e60958417229523de28a8ff491e7142c83648f18a1e142479a48ef8a16144428b904c91d714bc12748e980822f5a473d0fb0a2a145c7e248e38b9617a2470cfc5084a39e246ec0490866271a46cc5c90bd1235e536829d1435235619082c11925234601f842d2235233e05192dc91631444115480b901622c2466c309134d1e96351918723310ebe3d283ae91670c1c563482198262c2c41048b1a13227ba44ac6a30689219e5888469132d2086410899690a70c14184898090931a8c2da482382660592410c46b1325207e01c91f2838b1bbc0e245b38d4616ca40ecb7108ce26e240dc52923e520663e89196902b271c2ef432f865e26ec4d989b490270c3469692b890230c34696818718a233c44e5480d84da033413e480ba132081c100894a8de3192c0da86f0900b19240db849d08f91bc6378866090070a3c12b473d90d21cf48f248018dda12c23ffc1bb1ba91a76266865da4962d520e3d1f9038d19661f784b48c4714b4636458583d207bc05e81788abf1a3c346855f04e62ae405981f886ff2afc1508a988507026412b4167845e0962013ccb7004d03e62328932804f0a0c01380f90b1a162c2c4857d0d0e359c58f88dd0d26161425f80db0ffe07fc2de8567103a0dfc199864b036a1a741868d2d243614043f3865919e21974311816722611a7658f86930afa1a723ffc9430536250234ecab706021964950860311de25fa32cc7410cb116164b9829b13210dfe4c4829b12d90a0e013837f1131009e013828313da0a6c4f0428386fe009c45641db9c4603ec6e6402783b62c5c14180f9004e1a742c287ff10ca20023ffc58d0afa0884433884901b60cdc64187fe9003009c07c8283162e076c6b3869d0b0a162c2c48501100603e42c6880101b20cdc33c857d0d0e20443ffc4bf0d2607f43ff480381f2163457a48018d2607f42be868715022a3c19981b50c9612fc06d8c0514f20c3415c90bd05f62a4c0b38d0e8fff2b846238ac48b0b07f4184829b08de1fdc3a087430fae214c42887350d26359c33c858523ca098c13e8567112a4a322c2c58b0b1214043438a850b0a11a4543469d96060a6c55445859a9a135a0edcb1703fa03e42c6858b0b120dfc2be86871ace201434981db10162344481880d066e037425f850111e606d43258c0511c60c3440141db86fe03e458b8d67100a07f4141858b0b1219e434383090fee1d042c284bf03b61ffc34e8501100220461868a94900307f418487f70e821cd4237869306fe15f4408881310022382409c1fd06121fdc3a2872f0e8211bc49682e708d223dc1558d0711f1204634988cf192a2332404c351069e0e22403c1df0b85201607c8d67162e07f42c5858906fe204c40a8501100a0c3415c90bd08d224c2402c90f0612166c3a2872f11e20b9c23489290556341c498480399e2059c0c381dd120e18043d74801a5420cac47386010556341c47447ff84421ffc403892d1906200a34ec1fd100220240da864b125a1a7440241db897e1a4c0fe857d03b6037446888010ffe)) (q (ReplayFast.packedGroup 6 0xfbc1b2842f07b61d841e1839d07a10f861fa83e9110a2d9a1efcb6906e204c44248bcb0eee0f7c1f04473967a2cfa1f0c34f097a12e41c78bbd1aca0f841bb837b06f2306c4438b6f0bba10f4026848d09220e740dd43df897e12f425c8387249234e46b283df0f061d743c6836f21a611cc2908c8b0c5a46bc12a8cfa97971ddc1b88131173a2eca5dac3bd077e1a1c0f791170ef52ece2128c1a973b10145ce4ba1880a0d9c026841d17d21204212840b18212e760268366837706ec0154b81884210742058d11090234325b4c4b9097e2ca25b3c3db077a0f0c1cd81ef193214025afd27d08b10ede0f583b709292cf622b845503de1a1c1e14b19a3be0d0243ac4bf10e922268fc834090932124440c4bb097a2cf2424c4bf0f2621241bb887589762c9a424c4bf097621242e186770cf221d422d4849897e12ec0f081e308b61a1c424487583de21261e18b268f2712e425d8b468f1f0ef41df86870f1707bc22e477b897a12e459f4761877a0efc3409216891b1234247868124451ad661c91628ca72d0c5a285e31661194665183bc8bbb194432985008ab342a45aa450381ca0f0a276c0b9074d129e59785e316590f5602580b101a106ce27085e682631ddc09885a70a0e12fc25c8629079e1de43be87c10f764b0a098c7770a0e0dc442483d5036604c41b39209072e00b40238bd117962e743148425032a1ad403d800d257d04c63bb84050262125c21784a70a060e1c3c984ec82631ddc202813106e20e1c023834f097e12ec31485030f161e34358878f0faa31bc21b8bdf180e323c66b8225027e17742ac8b670f3915661ed83bd078602c41e8c0ed005504c6202834f06e21ddc31485030f161e041ef8761088e2f8c3c7804d0ef6156443a837b06ee0de41e885010ca243742468131017200aa43ac79d21ce1234247867f03d211623b0c777080a140c3c586b118de18a41a78371086e1d845c08bde8ec30d3c025838f0ec21dec1f883ef07d21e741bd83db199e00aa3cec4bf097a12e45b18b0d16bd1dee25f84bb17421e7426886790d5233b45b44761897e12ec1e8837707d222021e8c4bd0972221c5868888836721241ea81b3069e0dc43bb804706ce0e1c20287610ef60f4421784a7894e1e3e358878118de0f7c69743d187a234ca3bdc371097e12ec25e84b9092e111c3bd8875164e2cf45a3859519b6134a3bdc4bf097a12e41f783e910e62cfc59284d307b6336a3b0c371008e0d9c20283870eee45ec21b8dcd0ab2325c1ef8d2f07a331bc3b08502836721241ea83710eee12fc25c81b322f60e5c20284371b9a156464b83df176603f428183d10ef61e3a2acc5570ab212320d9c84907aa0e3c3bb8b190366101427685030f2710143c587930f021c1c1ef8bb5085e4c346294bb5a61a313a276c405176a140c217878b1d4e2eca0d9c84907aa0e3c58c80bf0eee19b425f81d5097a12e42768b3f164a06cc48a8af90202478c5a244ed897e12e41bb8b2916462cbc2f184ed16592fa62128c1496330d3c1b88777097e12f424b8b81083a2cc458c8b22970312fc25d84bd0972111c5c08873167e2c9459e84d106f20fbc9128bc38ab214025c0c4bf09760ddc5b3c3e9164d0f561ea8d7710921ddc25e84b90c521074239878b0d6231bc69f8b67070e2f0a5b3c777097a12e41ea8d77083a18a423987930e0e4c3462f43d590920dc43bb84bd097245ec6108629084a11cc3c587930f021c1c1ea8367005a1ea462f484990921ddc2838e8e90931ddc2838c3d196616bc757479d897e12ec25e84b917020ddc5b347678ef21d9a276c6a917fd0dc61b8877709da350a281c4bd09723092276c51b09da169c2d78cca89db140c25f84b9079e1df43dd8d44894f12f425c878b18490f56202842f07be35a21b8cd430eee0f545f483711ae2146c62c8d810cb612ec25c91630e0a1e7420e84a686e3146c62c8d8122c6316401c851b1b02140c25f84b90dfa1c1461c86b10f021df46a783d101fa2ef425f84bb097a0d8c1c38d3906de0dc4270800d07ce4b6c6b243998eb60e621eacd430096316428d8d8109de13b43bb8cc70b7a16ac7bd80d1198e12fc25c85ab01e20f543bf870717da306c7bd84bd10922d04595865b18e241f41bb8d7111ba115a7bdc4bf097a02c40558b41234a2caa757c2290dfe1ed46a2c6290a8d350e6a28c3d0a06346425f84b9196616bc1e78d430451212625f84b90b5621241e74ea78f020f7a6a2c7771a8a140c747c4bd09721084314835923c211ca6c3c0650711353621991409a8b4bfc62c43df897612f42e483de9a4b02c40154475815e00aa1f0c4bd09720654206847507c21e043c547618f221d82667c0ab0162427a3bbc777199d318e25f84bd148e2f1e1bb8a4a8eef361c3bb8bc70efe1c1c9868c628eef361c66787770d6235346928c6f070e3512637c4bf097a31ba667cccf1b0d0f8625d84bd02560f82667c4bf09720f3c2d78cce9bab04d40154dcd897e12ec25e84b9168e2c9c59e84d306ee078422b4d6f8d56134264bc4bf09721e0c3bc8c97079d353697f8c629a871dec3804d418b9e0aca1ccc54d0731343e25189c08f37083c3cd4d07867218443484cf18aee472a5e4c0bb179133b693f84d299c3084c2694cdb83c60f0a64cc61708b532561aa83ed22c1314628a92b281d7) (ReplayFast.packedGroup 6 0x1c4438790870dfa30ec84e87a881ff1f8c05f8cb1003a345c2948b9b03ea079419c833b18f2326c2538a11141e30ec2dc80390f521bf437f870f0f6a09a42a8811d142622dc58580ff0a7e2884182869f1a01129e00e82811935121e2a7857288bb27d459d84a31669114e1ac916f17050dd629482d90a861ecc84081210472003415940098012315210ec21d01461aba027c6cf02a10026004850b009e35742d78cc2809f4bfc689804f0a821ecc3de86b10e0e08ac9868001007a2edc60b8387267634d46b0845106e90f861e58b2887bf146c97043d18096034211bc23704d10ede387826886a72fc4115434f8c1e1152133c5f30bda14020ded1550b8104c61a9813107be114c0de81d98a3a134c26881df0d520f440eac5d5086a17ea0dec35308a604c41ef851d069e19b425f81d903aa19a425e84a907c22c145018267076e084c0de43e182620f7c28e835308a612a41b38015069e0f842e181bd0cee19d427c85d5074a2d7a1f0c13106a6114c254834f0bc219b425f81d903aa19a410983e087bf0f7c229c34f10e90f7e1a9834f0262178433684bf03b20754334845d08a6077c109848707a2099c1f483de890f0d4c1a781310bc219b425f81d903aa19a425483de88a711740988353069e178433684bf03b2075433484d30952114c1ef445d869e12fc4f9426786a60d3c09885e10cda12fc0ec81d50cd212f45828b65135e110c5ad84a909a21e74355830904ce2d821dbcb6516b617842528443135e2ab45b18a85076e0c1456c43e193e60f7e597899f08862c8a1e8c4910cea13420dec4d302aa12a42fd41bb837a06ea1dcc0431a490d4e5b4834f86a60e2c3bd83d106a61aac354834f026212f41dc83df16822be45a283e1095217ec598851d0912114e1c483910132318a1f0c1310bc219b40ea8669097a33844d1830904cf099c96b859a87bf0ee41a986a9097a2d0a1e8c3b91101099e09885e10ce2075433485a70b56099a1dcc38b06a50d5610a84d2869f0d3c1aa8880876f197c8ee859a869f0edc1a98675026217541a7849103d219dc25e84b908b22cfa1dbc3530cea04c42ea834f0922077c269434f826217c41aa834f0ef50e0e8ee8342869f0d541a984970cf212f4355834f24920f0c0728933168a2d0409885e10cda075433484bd15f20d0c8ee9122869f13e4275835302621aac2bd86a9099e0d542ea84ff09fa19f433c8675096e12f41db909f090e0e740fc83b902f2057404881af06320e445338383097a0d3c52e4383826212f42d3838316610ee609885e10cda07640ea8669097a0f4430984a6870717548428c1b081a35921a7c34f1ad242142068c2086ab0d4c09885d50cf219dc1bb878b07850d4e098878d06a617541aa83770f1d0d4e3c6813106a614748fe435588ba0ee4329878c86a71e3422e83530f060f8425b84b9070622141f483de86a70d541a983510ca10e0e1ed838316ce1774280839b213e07d4229869088bb0ee43c6878307c204c425d84b90eee2dd21dcc7830f261e341dc83770ec10ee63c6878307c212e444381eb0772117433f88710921221e3c6878307c212e41bb83c3132221c61f48b3490df1774280839b09252126943803d025244623c6c77b0f0713443c1878d095222023c6c78307c20f423c1c5c303c2078c8d0477788620f7a329c48107bd18ce0f285c28c2712f4244c46f13450f86244877b230a122425e83e113461224098866d03b2075433484bd13ee178422144a7937e282c2218b8c891b183c88b4489880a04c41bb848909170e24956838e891314741c44267868a099c31944538cfe114c1db445d83ea07bc25b869106ee117424483bc8887129490f85f887bf0ddc59e437186a614645e1434f9a3e102420d8d69090235da098c77706e221241a781310886170c0f1848b091a0f7c8d2448d89160d3c22185c303ca078c0f0884909a212a40988371096e21c44378383091a1a1c1ed83f587ea1162246c5dd0d22427c309839b0a01122e1a788490886134425484bf1646110c0988777097e2ffc253444390920d3c098867708e6110c25f8b23069e110c3548777097e129a239c4a90dda0784269444382620e2e33c867716f90e0e27984f707062d9a098c34f097a0e2c09886a9168504c625f84bd164a0d3c42484d1095212f4598834f0b86084c0f1884909a2460c09883710eee12f41f084431702429c84f858d126607640ea84bd15f227dc4d1888b23f217e2221d17b17650e2e3bb838b0bc60f8625e8b4487bf2e845c0438b897e12f4592838b069e21241b884bd07a212a46b984d109a648940ef81e3073643741e1887323610f4625e8b30871718741a788490eee12f433c84d10952194a1a7c4bd09722da41e88b690eee21241a7838b17022ed21c5c34f16d221241b884bd09720e2c1ef835106ee0dec1bc888716de17742218449076e125c0a18b8914120f841ce816324a50f8625e84b9110e075484f8af10d0e0f6c6728d2887bf0e2c5b484b9097a11ca1c5c34f16d221241b884b7097a12e41aa83df07160f844438b6f07e20fbc1ed83bd07860e74245848103c607d4903844c87bf2da425e84b907a30ddc59f434f96d221241b884bd09720d3c5e583df07a20ddc1bd888716de0fc41f7836500560f6c1ce80e9213d0f461a784bd09720f844438b6f07e2))) (q (q (ReplayFast.packedGroup 6 0x28740bb86790b322964385918514d91c2e23583c926023bf20bbc3511746055c0bb9147035a29b40f18465052e299c83b82b7217902c6082843f0036025404c80b125fe3c02058c5bd0af23354314861d01623bf481786b7259e10149789026816322fc527870b08ca2f1a00dc0b100360f844f743f99a1602f2120c35106fa060422c83f90a0102c655a861d15e22c1404b874d0162131c06840b18b8219dc12c8535129e16f403283511852090405880ab213e0e1438d90bc960b2bc455a85bd003610fc082806501362c2c8ae8279160a3af4766828112a211c450d4b0b86a2088453c90770b1e45e42639266960b010428b822b0e0a1d5c585835e95e32ad421f810507c201945828af101352c2e237846b12c52bc66a385bd06a22bc4110853514f241dc2c791931516156c280851925fe1fa2582c5bd003610fc0828097129e096429a85771ace0d4428092ff1bf63bf43f481010be22464235891295e34bfc6fd8f011d7a2b6601d85090a522efa55ac01b012629a253fc8c508e2223a534ca4f08e22562239c37d2659006e30e806508e616f490184d70d5607842e086870aaa162c504874d0af2116404d8cf9008a4a2400d447387c229fc1f08105087e11cc97f8f010a120d64364827b1e051fa678086291e0911ce53f8b3713fa26a457f8b5703fa11a434f8b410fd2125c24e84d1169219dc23947e996ae2bfc3cb87430fae1d2439f86ef156a12a45a481b7246e1fa453481c8956b134c7129029042a4c9a53fc46f135110fe21f92ff020925ee2ea83708e9b163c013471b8a6a0d4467882b905762e8c614443f8c6210fa364c7510ea61a0e3da87c309b72f542a0443f887e18b41648f36887f3bd4082843f1caa00fc0948423032e4d2221fc62d054b0b4c79b42a38cee1a1c2e04105870e04147878105070e404c316904f07c20b241698ffb1d2604a40cb803d0c5a413c30e92870dfa1c1438081210dbe1c743418151208a10142ea8d8b209a0a8c15984e3174d0a8e16c82a51ea904161c386310c52405c1648104838f063c0928a06829710341514105887e08bc1c386311fee18a480b901107c23bec32882d31d1200f409487a9080e1bf4270812105660ad416b8c2904fe00f43d487010e3a1c1436f81290c5e1c6c1538b7b020a04045b5814b0682107c0e3443f870e18c48088f510a523bec3288429a5e625221cfc39f213d0a9616b8305185209fc15243e1870e0f84214903f0c624042214c3e10b3a187421f85a90c5218c4816902f1dfa10a435b443f87c24bfc79143e1870e16bc1f08f0125fe404a214c405265d0f861c385af09b63c3c2d5904d0c5a413c2ce861d087e412426583870b5e18b4827861d06a21b245278099012e10a448c837707c11b262d785ab0d92413221fd32f086210fc8228e93007a1a0c85792868d9314642ce8ce109a613bc2bd88fd03c6085427c897a89b718b42d7859d0c3a0d4426d86c926023cdc28c874d1e6213bc2bd84f914fe338426988fd03c608544bdcb93264625ea53fc62d1e6e132c13d82d313f6381c0e18e548e9b4c049978431087e3cac72a86d3807e1d3434146c9880a4cbc97f8f3689b74bfc5fd40c58076028c06286c90da61c3c3ac826909b60d72515ca7920ee45fc85e915e82b305640d64a118c523f8a507ca87155a026a505c4d70d5607840de85c1151e28262c690ac94071aa44dfc60f0c8126be7f184211f75264607182968f2b183c22c454b8f2a075c23e44cf8d4e45e219ec17b184d0b7e2e58374800b45dc00242dd8c36324a143c26f2169027e8b187010e3a1c1436886fd2102144401c81010b56031c06282a70552133c005809f01420a1c100833d09be152c11c82dd05be44c2490c52918ad1abe02a92de8b7316e48af456188621aba1d1c3a707462f3a242c561090a0e9a1d1cbc922fe0e8a45bc47917911f1e38b87048d5f1754189c481080106c6109817b062606c2118c8cb0542291210dc511050216ac3e340778242086c2e581290df61abc1188076898b13148fa488789d615ea303c2a107962482302c7350946192c0da91e525424a3486a8b5d0c0a181c86748858b9204ac96a4881887621d628e836683a72b7c4e64111808a3752085c10b03a60442438c33502da1bda432c8cb114e1294460482b883e107474247e3934e1e76974899e8f271a640db849d173d1e3e06d8ab48f1b185415c82fe8f1746640da924280f3015428480788f0749a4174477b8c2219022fdc5110bf51dde432886100551d864158827005504b60968d408d9f142c11446b58d0e264c17e4669946e28ac528465389de3622328c5170a16404a309c6291e3517ee01c86b4891317b42448b4308c626aa244c461091117b64d08b3108d22ce2277c4fb09de15ea2dcd0b320ed154619d86ab0b1e1a4229fc33902fe31a430882fa89fb0adc17b44a7813206ba07fc53f0326334465884fd094e03fc68e801d0d1e19f419c833b1a2e16ec2d48a7f05b233bc16682328a7f13f407f876a89fb30ec658827517b60cec5e28d0501fe34742a684cf0b52345a267c5111a6e458a25bc5290a8103fe00e822f1a2e03fc12c827b17b61f8c6588277094e326c61d822d059e1bf43818d230e1e1f2413484e3059a1e2460140ff81fe09ec5ed40ff9962007468b8277094e326c07f8d050e46) (ReplayFast.packedGroup 6 0x341c3548a790a6a12dc032835101220cf418b85d7174604cc09f81ad0b72078c84f917f088a17cc8a2415980ca000c12c8017141e000c00b8259070e23bc2de80651522078c0f781590d92026c071868311ae23c44b946c98d92000a0acc1ef03c60d4425b80030046005c12c806514d605642de809b01c6235c52c8398952312dc0018259181216f4222829711ae287404a897308ce0e64540c3ed0ac512de11080290005111605c8445150214d425b4a81981202e41c388ef0b7a01940018297143a005c46b809512e61a0c478c46d17f64a643c0456383021e5225bcc090c7e0d4453c90a30ac623c2222d125181202e454084450aca12dc1378a78896f16f425b4a818b7a0df429a8297143a235c1cc809514b3119c4b944459812427c2de8445096f0a5c334444580ca0e1431f90770b7242f42fa8cf8854b01941a880150046000c5d18a7881733024892863f06a2026404b894f04b2085c1178c730a6a00441528267088a0e7c8af84b714b2428c2b28c290172497252ccc73016e09c452c81f8896f02cc05a8564888b096429a863f129e0d4415282670132025c049838700ca00ac31f822f002231cc10b8c09224a12dc097853f027230a422290a30ac610fa25bc1ef096e457c535c60f213512de2de837701de12da152c099070e23bc152439f81d20e7a478c5ef0bea1402477c8ef11e23c442828f0e94b3061c61448b78782428c2fa9144854b16f415288b717f50a9659b82a5135126ee5fd894b91de22de97d87818f0216bc6064781a07e16ac82646c982ae06b22b0c897112211bc48244b7914210e64488467126510c60f181ac881348ac2ba43e7852e4294343912121590f961508a3a87af42cc1ec820708de1fdc5308749089a484439f8497243229aa1d9ca8708ce235a1ccca6714320a7451e4239929626ea09aca4f193e2562082d01102023882063ce97083a3a4204fc0030b7a0e1c0638105026a027c1cc8b72826b10242118f1f026a393a04fc105013e0d7401f83b30472395c20481351e5908e601f80010812108411c81351c86378c29485410f6e1f0c96989830a92320472642399d8a394479785290266150477987b3210208e416c82d11dfd0ece204841b1e5204d4729410582463c447848ebf0a5215043d987bb0f6e1c3c84087810efa1f0c1548ecf020a37f41d98f0d083e44f409a8e488767101409192d31306138c2a48f07179232048738a5108f23c2c1d5809907ce43f41e74105880a04041eb92d313061324265845f09c63c1c78684af08f212041f38f0a818f0e1c0638104873329643a88ec90f6a12da082cf091d860d642948c5c818f000c2de8387013e0d647888ebf0a5215043d987bb0f6e1c3c840877d0f860aa476780c71e1a132c1e783ab130615d478340c78a821edc3e187b90f921ecc3c083870246041409a80c6820b0e1c59b81231c9204147898449191e04fc7784105870e10c4063cf0b25a6260c2718f07116e0f9204fc7510f6a150429486c91d91000e04f80c70a120ecc2d78a810d920d6404f80c707662a0452c850925f616bc20d80031c0a3b1c0828bd305023b4a001c0c70842108c20483b31502027c28485af25f62964364910b00062a446fb8e0b1c06378c2948561087215046ff847907321eca548c0c70842108c20483b31502027c28492fb0b5e0414548854f25a61efc3e0870f21021ed415485471d8a390c31888dd034a3af2548ce4505a63b62540c09f076616bc063850915023b2429485410f761d5c5b98e09020a3b5c1408bd29503027c44180c68767027c063850915023c947b280410a522a442a08c5710b24a5428483b306be010c20284231d5206940b24a919e4a01042848a90950314242d488831d8614a42a087b30f761c3c840875705523b440828b731c0129662d485090d922dca341c09b150e306223ac5310c1e0e121d9c50916e638e2063c09f070e031c7ab90410a520ecc7c181051c5a3c444a491f104590ece04f8387018e3d5c294904105023c44477894904371ecc3de90810e0e42741154105844601941a8804308e9031e063809f0b5214141c381050a5215043dd87b70efa1f0c1d982231e12086c4c18f068767027c2d480c7020a141429485410f661c3c84082a9070e3b3a154c2810a9e1104005826884370e1c784806506a20ee46fe90c102023b3c1e983ab0ae904161c38ebe818f027c2d48505018e02ec11540c7813e16a42828387007a08a437f87b50a8e150408285291cba18a41688f5881771c0434186fe813f0e1c1b480bb11de086c97d903f1eaa345468c904d1c5604042d5809f0072458c06387050e0230e43be871d0f860f4c15382a90ae20ecc6ab879684370e1c05d806506a2010c52c802b0446086a52cc0af0437296481f8f55209a086c7c04a5991de4bea4f7caa512360a6c57f42a588da2d3a05dc0bb070e3c3c2118421054a395205dc5bd070e01941a88f0f17f63cd447883590ea61f0c2b790c10176153476a808f13de3c6a05dcf2300ca0d442b790c10a9a3b5478d822301760ee40158e070126040446349ef844602ec015471b86a20a4c8bf8291050e1a1c856824122c11c2e35381bc887f1ffc25843e18a2635fa143c4f9050d05de1a8837d19b102c61a8837d1502140200dc3e1020a10fc00d8091012a026403280b1118e)) (q (ReplayFast.packedGroup 6 0xc5c4b18351047211bc1be813f14bd0c5e52982f524060af46a3809500060d4411c801106fa04fa17aca5300ca0bd400c80030176006c0488a510af20cf418b8a4f06d60a6c63f436b86a211c411c801112a20df435e8cf103de2a3a19ec3511416135c35581e10b8213440de868714120fd4259431780ca0d444478471118a282c23788c085eb006c52880650136000c52982f519aa23143fe831708ca230a17ac00300ca026c17a833d0b1e4a4c18b846514950cf6001833d06d60a6c6af43a3946e0a6c50a436b88ca286219ec839062f15dc2bc80b108d6292217accd5149d0af613d80028437139c620401b82b202ec00d800304ee2f8200dc59d017601941a88a1d152a02540478973003611a41cc833d05ba089493991c9023a085423888d68037167450e8095152a0c8400d41bf906a0a843fe4159946e0a8445f4143a45601941a8808f19d22f84071826d052e00ac3438241215904ce1a884f70a620bf47ae91d081cf0be417e82bd1a8d02ee0739077044201941a880bb01220c3c09982f524c504fe5478cf0817702ec53c858f0b821aac35381348177000c13b80bb229e41dc53c8003070e45fc8af813f003642f455f82c90c7d04fe53c917f22be41dc1808311059e2afc2b3813f02b2050c43282a1146d05664b2846f14c104fe2b3844d092e04fc0a1c2a5146222ac3f6874b171628da09fc96514ea29041eb89da8267039c83b80bb044201941a88091061e0c5c00d926305462afa073c0650a6a41dc53c80bb0442000c1a8801501ce026c542830f018a006c28c863f04422a146788abe818b44ac280855b2145004623580108177019429a822100060e1c1a880f1012a023c04b8a7901c602ec3e98d47023a085409f802b174609b434386790b1e166405e85b922be25ec31c814302ca26dc2dc8133044214d44bd8a7904fe03140ac87d1037e26640cb895c837f40f438a8f20818b16e483b82d714f209fc0998159037e0314814906320c243e41b59002818b16bc7c88e3b018a41220dfc41f08b905660ac8ded1d1a031473641598b5e37c473880c51d25050e3768d0a827f000c04b8a79027e09dc8c9413f8046025c53c80e30176047410a81fb06a201941108003017202542b383870d0e15f433c858f051e16642dc915f022204fc1f683f7048228ac2578519060218e441089b70d462e2c4bb87490e8e1e9c3e685b1028618a45a88ab10d39050e75590431e4e418c20f93008177025c83b8a79044201941a891c902fe02ea099c481095d02e62aa855b2325027e4b18a6f08de297a008c95d08e2298a001c06506a212dc0a18003011e04cc0a1800301c6025c04a8011096e0e1c032809f24562f8414b90ad04de1a1c19e8241064217d428f409f802214d4393831100ca441c001809717ee43e40a1809f01c60cec25b85bd070e0d4405d87d3023a02e413e8141042a09bc167851f0d5a176428040bb80ca14d4883802301c6025c19d811506e604e41d190a70b7102e6147827c813f0b34008400382b2004416680110b7a000c12a8a508007000c0a1827f070e23bc91580b9013e23bc79a8e551e1e108c01f910b18d61d643a98f1b0e421f0c153856f020215248738e06817348ac13f92fb01723a4c826803d04561c0438e87c3054e15bc08085490a9a349a05cd2fb017202ec1158001007a39742948709088102e67ab81bf1d29000e0088387000609544dd80b8837f14a401e8cb48173050c13f838711de02e497d8f53207e14a410d854081730e1c477809f1e45000e008838700ca000c00b809b034a02e2001c3c10286004425b838700ca0d44001822f0a6a43e439387f3088a026c00a81bf062207ec13e8263060216f455f8a370d3e0d043a084838e6a493a0dfc72705e22fdc19d827d04de0a3454c81f90b7a0c4416781bf0a3e177428086910bbe1ab424184d2888b050c25b806506a20244015826d04f90f0600880650086026c0d28387017302e42de8a5084e309c42c991928287050c0accbfb070e252a0a1c5bd0286026404a8a1c828700440ac8003002e16f403283c10286026c2228a6d150e0c82222c5bd0286259449d801102b216f40a183c100ca000c00b8181064229ac34141438b7a025c44885bd012e11140088159000624cc0a188a1030211c423688f1112d050e00881590006025c2de844512660f04476816d0d920c041c38071100e06740a188b691e329ac48248b7863615841f682cf0891201e00881590006025c2de8445126606041e088ed0dc61cb445b88970ac20b9c1f6815b055611640a08677100d22de18d8010888b004418d80970b7a1112364c207040a242a1e0c01102b2000c2de833d0782025c18a85d19266111644b846911210f06008815900060cf42de896514ce0c442348a72867b0b7409f90b282b3095453c4011870e26ec00885bd00362d52099c80d005502e65fd87810e2a302a008c63f0266056411780110a6a31cc60491250172055435481e30c821744683860f116e30a2099c63f02b208bc00885351812449425b835114f241dc68386a90266010c13e828d04de099c22242a5911e255c15089648267056453c8c0900ca04cc04d919301c618fc1178011224a41dc68386a90c2214d425b8351054a11140158b8720f617cc5359145078104ce31f8159045e0044604912520ee) (ReplayFast.packedGroup 6 0x1ed462247fb832a0f823e8c03323e5104e019886c8013104c97780088f1742443ea47778d8e18ba370c03300aa01ea35cc89f113a1194451460b8dc21db22fec1972295114622885fd261e4ad2002c03f000917f622890d289f700e462844c38a2a238a260c05309ed126e01e91f2893343f44d1846d1661104e26084c306c30d845a98b47093a27ea1b0c361140212644fc43618936128c5a642e58d8a18ba156c60d0c161a1c505928e813f17d42f785008023027c0088a6308da259a132ca7909e101de28984270cb61ae41b04029886e0e5a010c87f00421c84209880e8043203c0108838804b1d1c3e686950b060f34687923509f616da010c07704ca16340a782210b82096c355809900520084012801910ee21ec238876084cb1c8406c822500520084012822100321fec43c85830d2a20bc3bb885d03fe466432581b50f1609943a487410e961b648778735145a0cac17284bd026220d4439879f0fa20b74156885a85cb192c3908337044a088495081dd0bfa0b943f7481d8c92127419f47ed841a043232bc49d14351896354928080ef20bc43f8839101e01dc0988721005200840128221003221ac2c3877705361a64445874110ba06d49508c830fda216a2fec5fd1ad6216a27dc56b053e160c10680d90d4212e419b87490e821e9c36c90ef099a043c08691130516195c01780a30a521eb431291d880ef203c03b872108270a6c0148021004a00643bb40779072009427d83a52106089411082231c2a3d147b68f9d1dca3f440518039044e0d2c2a986fd129e0b341678fdf1cfa3f8c2858076865f0cbc209881c947b1a848cd4a3181da00aa510c30f2315286e0db916903a21e5a065c0fb0066032c8b148098a2a2e0c95882288d770004006815087ff10cc1ff421984321aea2a3c4a909aa078437645458b5e040c03e86c70f7a13662a384d90a8918be0188cdc8b5b16b431785468e17202438540c5901203120bcc80902f10a1e40482868223202408842679012099a1dcc809077121be404886e8bbb20242ee41bb901206ea0dec809037928664048ac6942720246094a0f90124742505c80919e116164048584902720244094811901220422cac8090b290f6e40483da88f7202423d49db90122e8a4e8c80924e526ee4048b9293332024931497b901244aa4b9c809239125b640490aa929720248aa493b901242d2485c80920f523c6404907c81072024041402b901200aa280c8090a01198e3cb91dd0cc5235e01e88cf8b963142162c1290b960b12461c22504420c441cf48b7844a0884187915290cb183c63348018d0217021ebc58307ad0466020811889ff13fc40048518a16295a421c20b163d1546260855089fb05fc27e4841826232f241ac131189520ce404827f0e42458210fc203191905a610f8168904300e446745f983fa17e2403c18b1721200630a8b868ffb0c0c5bd47f5a2fe30da3f9c0e5213d1fc68c890f105151fb63a090ef0e920cdc06c820b145a0b9617281dc8fa300cc555432589ae12c2171c17d00fd0b8619282e105c644c23adc0db16e11d4e05f8b8e8e4f128c8c6436d86da18e2220c20b08811c86428865399d2088411190e32106194a333c19516d5199632591e2842312741d9408b85ce49a41954081901208443328081011647248ff46659012046c8ba80e12391198e33286670cc5197632e8b508e37232446184651189001e2e580070bcd1c2621d91668d6b163c35a46f9881a3b9a28bc5170a123baa34ec03f0d391b264158e7e8d673f6c7f18e7d0fea3b9234ed26506bd0cfe34c91d7067d0f9653083e511811a3618d8683812e0982323c6a70c7119163ad890e8c0f1e7c8e98a2c8b630cc40db8baa867b184417e4035806a0cf2296c6470c8a139227bc6b300f512de1848207163d0ca613182ab065112be1178c46888b0c243cb44418b02181a1facedd25fe3e9a1f3c31f094d0f5e351829d0b6d0f069758aba839308040db81c88767192434c865e8747184493a439f8c220be21ccc2190a22153437c822a86d700cc1a8c5111a6e08aa19ec7f100f50c5e178825085eb38f46ed80fb1fdd0af60be8456854b16341de423181de42320f3d077245505660ac8a50837f200425a41798a3203120a1c5f50c7d04f61d188be8267286c14d8a3e81771aa4320401b908620cc14e88348007000c00d80bb0d4e170441c82bc81cf08c453a40bb8176006c073814302f2000c03282f5054a024409e922b08ea0a4c099871a82f306fc421413d8176006c073814305ea0a94048806506a2088c1368179005604f40ab81e6827b0cec03283e7052e04f43468c09034e07e20f3c1e303cd0bd6032801b0176039c0a180030316026c00c82bd04ee0a4a15ec6870cf2155431c85190bde14b20a1c00301c602e414b8c7b028504ce33c8ca081cf006c0018a1d012a25cc07385550c460ecc1cc40e78036287454388d7057a1a5c04a897304120da44e884a301ce29045098583076628f41bb8a39078e360a073c0bb143a02544b9808f0036000c032835105ea0c04181863f12da146430882fd14fa04cc0738d2d20f60e7c1c242f5943a2a1c46b84a30f36119c1cc837712ed0af65108a75053a291209fc5550aae1a4200dc01b14a204fc17a9203012a21144208471102d04fe17a9203057a351c04a800314a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b7c6178edb1dc2391c02d8eee90b74bfc7db8fc11c26149c40f41c18ca60702012c2a1004912ee10084ba818b194c06242678b16099a274c03710b5121e2888486850f13a414348118c3620424ccc653137524ee329893a92c30f2c8c44481890210bc27483a7004613ac20045b18126022404b80210055144e25e9228878307fc1e0444383fa110a229c51308a512ee25d85b0910b106444246078536181a4a5cd2d13311c2e4808a8f15f9191e6488a4e8b73020450b88af0b7114de2bc80810042282c4a585368b7316f42bc8577010200842dc870b142617bc32345b98b7a15dc04080210af216e41908935059a0b0416787630136011c4b083890006238499681770fd5258626b81e11556264c58d45b9810216e41c3804701360184151845b13c62b622dcc9e30b7a15e42bb859d11fa29b41c4896100ca29e429a825122be288c2dc4a6d93c6163458d85c114770e2c9964a23a17a091c67c4a17802a44a245bc41b116d031e53680c6929f3b847718ebb1dca02a476548b788422c1a218c21d08611dfe81b809a8baf175c51d47519f8a3e5c76f88d71cf1175e460829b142d128654c8a4e88e7175c5114081a406128404086a716890e0617d8d2d12150bb624a8493085e12d2040c2ed070215e42bb84a1010222dc49a8cf287030bb4250808124f233ca176c081129e128417681ab26590bb68c782770b7909263bf87790e0e1d44115920a810316f404084a1044a15e42bb8935056e0ae44b98a0b129609241c08536810312841768225056e0202176c2250aee0bb44e8822509420ae450582ed0af215dc49a8d4705fa14d44da84a085db128418884a105d60bb42bc82250aee24d43c68a0b129611cc29b494f89420c344a74a2f889a11724a7c5bd04f616f4250894f1906090c5058d471515283e6968a0e894328bc250868296c30ab4633413b827607e254cca9914a918ee353863a945f41c4517496195262582517cb61194e04d24b4ca2f12d12d8625089e29633080434c8b188fef1a6496b87f696bf17742ef44a18b7a2d842508279231e2d7c1c78c2904b52d8e478845896c3046c5afc0970943128404a87679a921d9a24fc4c9093d12865af8320893f117424f84a114012d7e15182cf0c8d1316262869094bb095452e4a238baa050208ecd47023a0bfc06f8225056e00aa116c0a30459143e100834482bb05740ab802a8733143c511856e845b00e411642c5858a08aa132c34b073106ae13282dc80db0e3c03681aa96bb2ffc21a879496b707a405e890a969b0ce4485802b03f204ec17f4b478e120e22276c1bb09d91c66349860101ba1c62514ce5b1e8223447a649638d4e0a8c38585190c7521ce4b18a3f060628a20c4c873031113d60c084f49523185c5484ad994a625642348a4a9327163c4c949619c223ec47d38ad91e7d1c567728fbb0e2a39f231cc639059e302247dc93f12d2255c3c9896080db01b40be83848fe3142c3c347eb97fa2ce23b3c2cd11f5161e2c387f08153154c05483ad1776057a02dc7eb00b50f4e1d6884d0ece0f4a5a2c6110622190224dc529093500fe01f8e4691ef144447b4b439dca4a647dd4b3da6421984429898e8cc3198498b4b1f832e066c6cf492b926a4712218c1ef086113d61f68456848313d4120892a8cb319642584b0b810a46fa51aca350c9629c2583ca6d1d652c1616082cd02810446088823302712bc634581f108b52b6e167844c958f04e420145899426191a133c58904cd2ade8b282528bb3176489b48018cea2002035c06b04952ad62858ab69563126459a4aab85fa0b0417f4a95952a223a54cc9d50e7a28ca54ac303117128be1818a2e9527000c1c44203840607fc46244c5898a185c280481585a62052548c37d0a6d2a3e1e48af4950b247444c89010ffa239253ac5dd1aa119863308307158929b62118425083e412a49ac6190c2a140235cc9350d7129ae0dd84928b2f09fc39085970b26099e1338bea94cf0b4c31f4a638c5206544d5453383ca07d408f42df8c560b7a18bc533062d1dde6af8a428d3b108c0ca8a930d3a1d64006877694c3247448985e3123d06260c481f894bf1e341904a5d94360e3a52cc1a7034221ea50dc30d1851278e3538c090b812746633863f0a32284a4c2c1eb03de05021fec3fd250d259e0dd849092bf1a042ef897a83a72b7c4c281d292bb2c1c1818ada926f23c422b41cf8a9a073a471c5dd092520d60528834809f00dc02789e28fa704743e9814113a11f3e26984d103c24a0a330c30306122b521d7d011032e3a321a4c3af10d10ad60bf8140843b055c0ae88328383146c062406b80d6019c0fc405b8a2600ec2e58349025210b485b83e10f9e1d3c3aa81fd2236070409087c9175a0ad42f4816d0c961a4c3308a970fae087402d86f4913f141c83f42df8a0e0b7a3e7c42d0f9e445432141798be205e2444c0b703f121fe18d863e827f14441144009801204fa29fc0090a7d21ee0048d848bb300242ec4877801242e209cc009027121ce0049142825f0024097469180121a420fcc00903f121b63498cd290d70804444915a90bb21744358a5f08ce2972435c46d126d21764ae895f08be258a3c5c5070f15216e09381c102a51b36596891d07922d42116c6cd0459191632286fc906b458c01c86cc8f171e2c2f3480f8dfe) (ReplayFast.packedGroup 6 0xb3c16681bf000e0b141428beb0b72011c201800300362a1c03f840510b90b1600381bf062200ec14282c100062fac13e85b9008e100c078861d058a140c1ac8bfb000613bc1af8f191c163c9c1e985751e3913be7038f231e2a0f4c2ba8f1a86bf1434001835f0a7a1484294852722763b021afc50d0f721edc3e487c30bce138c969435986b200e401e8de71bd237c46fa85cb0a4e1e2a1acc51104564b1c078850306b238fc41a857520bd0d66288822b0e021f0c9638c51119e138c80285ab0add0b1600182c51e2e3bdc79c8e571e6a149c2838c8f0faa1ed45fd853c858b0b141ac8039007a37ca1acd1f318ee138482d84fb1c5d0b1675a906d11ae402a142ca93037d09ce48c8b2907962d3a124c75126020d7c7778c7d1db506fe003861d00760b0416782cd050a0d1c1c38beb04fa011c0df8503150e16e44bb41bf942e278c04d8a1900c62f1413982490a9206fc16285a7068f39f47728fe31f3a109446b42c58a0a15bc3e287c10f921ed43c285290a790a1647382c1059a23843a893011bf23bb47778edb18fa0d1a124cff11d063bb424d8f4a80ff183c03f906f1a8e285a08ec99713f901862d3805b9dda4bfc7e1400780b616e4334800700b60b34160803b00c2362419081ab1a8e011c996821506aa1f4c217848880c3001c023809b00c601844f1838700b60b3416082cf007616e41908aab05ae06ac3c68677139609f45e281bf265a134408e842f226d047608e8c1c837f3bac7ef8e190bf63f5208ec5a71cfa3f8c2128450800f016c2dc866906420b5c16682c1059e29b40df88e711c2061c9808eef1db618a4003405b823a000c02d832101c6092208ec05b0642038c08e8387049313c4277411d80b60c8416b808f010a194c16682c1059e00ec473880d14da00ac09181bf25fe0474777842d1c8d06fe4738fc51dbe3e5c1628e7880b7016c16083210492011c0df424993c6285c04d8a190d0e1d8a0dfc38906420b5c16682c1059e00ec0328387013623bc470802d0e3e06fc5398358837f0b34167838711c200ec47782c106420b5c032809b005a1c7c4e5851f0ca614d40df84c904fa2a3c124826f0b4e0f3c1d5828502ee292228bc95b144e0c0c51c4375932219a2111c8231029017e28485cf06e900ee02f803b0446000c40f851b0a2d207e54982228037194c00d422380be00ec111851b0fe70e1c28bc1f30915088e1c48b6f00be207c01d85b9181217dc54380f1151e24943f982230a2e0b4c5b3885b07511fce2f783710fe625da5b7c03b00be16e440f85190f760e2435480651812190423a92e10c491eee2dc87ba96d32cd448983cd166d24961be885c903f00ec31f805e845b2da4492403b859e00ec02f822d0b7219a42dc804717d6100c28d80b90af5100e50b89e314322872116ca930075016e2dc815880770b3401d838700be016c188861d0b7203c413b817f07be100c4a7881f1c1a08b479d403b80b603c413b803a96d3108420e8fbe80b716e410d805a93771be472348e99cb610347a3485ba5fe108c723405b84ee016a3ddca2f151d016e02f83112276016a364c82b0d9210947f744519e8a3f247ce84511fb5016e02f861d0ace16e44dd82cf05820b3402d83df0806253c40f8e5b1e9a10943dd481f8a52126c8f980391bc91eee72d8f4d0a87235c79e435991d2216c2a187bb0eae0d64709881f1dbd1e1672d8f4d191e3cf201dc03b0a2f384c76f88211ed100ee28b92ff1bf23b2c01d878516e52d9e1c4837710b923a67758fc11fe623a47d049bb80ca0e1c04d802d008a0b3c1608b4311c21d4497f89bb22352d9623889fa968b27947d886291f692d0e77792ff1f892c1e1ed83c2953325ec14b4a6d94da384c01b8e7894db4bfc5364a8f9dca4bfc7dd4a7391c21ada536c03b1bf11ade3148fc50d6e3bba517ca51117e0f34527497f93fa27cc1e389fa922b0c2453941f7a472276a08ed2ff06b23bbc60f8eda81bf3f0497f8eea80bf017c08e8047070e20e45298959026a11a48c181f7149619dc06f906e89df07dc9964295a30607dc33b80df129505fe95280632546038c14a411d82fe04743fc838900060fd2123c2470a01047647e805f02fe0fd400184f1023a4cb202fc4ef008e026c02f806102fe16e448a87f902b229445298959117e3eb423483cb149646845234915808e026c0318a7d15b113be0bf85b911fa05641fa411d842a02148c1867703ee038c047838914f20472201cfcb1e9224547ef41879f824c04775417f826a0c842dc82cf05820b3413b84ef089a061c10a817f0a36011c1b38d4706aa10bc3e9417f871230d410a806512fe0e14201915f0a6205fc555497f85ba06ac4bf9192830f0c840c38387145313c456c4a239f963d2448acf7101523f52443c899123a11a448a418793c616e422682cd059e04d4190818709e2100a226c4f9110d061e16782cd0b72056447088e713c60c8409a844d0af613e40c349e3802e44fa226c4eb0b72056447088e70642019404d8017030f100c30d8187222e294445f8a4707962d0a201c489089a11242548402932f2d5c57f8657169106fe16682c1059e0c8416b932d09e2186c0c38003070e06fc4cb88e1145d1c7e7f98fc11d021c7c7d049b5870e26d24ddc5cb1db5216e270852914511d96284876506bd016e42d8df91866)) (q (ReplayFast.packedGroup 6 0x46d2447cda101f637ba3e2c11d26461f14456437f86fe247a444ceeb187e3f02439caf713421ff4566485d972e2c84150893c90b711bc3f94845924e2c3c1508b7e907f0a8457b483d99ea170a208cfbd1f8a10447df47e18fc230a240fc4710fc5205e50d8a78902b2a8c14e8b4e81db0efc1de80ed11d520366fc93011c251fce4d888a5133a11044e747eb9066428a322cee925fe3efa05ac0b5181d0f16322822a80cf29e4125824d00ce0f123f0c17722bd1f6674693011c9d1f4e0748a308f8b246c4808add11a51eee26284588f7302f447847b784364b843b1479589f6275451b852f14a10d4e29483528f1b2c9c5a483cb122d1e164ea84a514a91dee2208b228edf0c7400344c58cfe1a1c34584c48533492483b82988adf0c3c003435d86ba15ba3b1c5dd0929170633e85c08ea324d48d940b38166222238fc54d2351176600b85d88d5b020409e4639923a240418488988c6f2a5445e4635a5fe37e230cca7f11910d7685f835c8beb07bc5ad45e795fa23345a845cf8fd64934236846b135515b65808afd08e2263a2b1c8bd0f36231229fc87b01a113fe27f888e83ef163c0fb44ff92ae0a6c4a844f994860a6c50f44998b1e48e44a5802313b5112e2b6822a878f26a444c83cb133d0ea646488c108de223a1ccc1e322a1076e6c981db1f590e062d384d885331664077829886eb2c7c893436d8b6a1dbc1ca4359840e225214ac3db077909962588ac70895031e45b80c6844b248c44d8469124d06fe2858529196905fe0bf9069081a3ada0bfc40b084a3ab20b2c90107962bd209dd03d25fe3c82097c12f15f104e609c813b08c211a44d0413b9336118c5874139962a26542378b08825f263c2348b00822b18a424d4113965a2c94234899e811f023c558411189be0e62047c499167e118c4d340858bce2c8c48983cb166d01862cc90ac80131ab4004405f932a11944cd401b84e632ea003c01b037e018400380030102023c5f58374800f006c02f8387000e023c31f4007859a017c1c3801b037e2a1c0038113022a021430e808f17d6140c9538081022204bc4b94111844a0442097c081027604464bb834680bf001c0df8113022a006c30e8043022207cc02f81bf0036044403081f3150e02040bf838882230b340df801b150e02140038113022a04bc08886370c6a0db2088c007017e0334089811511c220f44b981110ac62ac2097c5f721c2112409c883912e5017e0b28823138e04bc65f801d01fe3314656805f195d05fe38a885d14fa0ddc1d485b910e6308c1e385168137169c741408f8bea023a030c0070086018c04d8115022608844b9801b00c214fc0bf4061800e010c031809b00c205fe13a817e811f17dc24540618622006e00381bf02260454042808100c20e1c021808f003609944b9829506b202041b9c33b0cd10d66003811502260c5c3fc8081019a006c1c38043027209ec42c893718390c5e19c813b24610a56040801b019a0c842788b4d0cee1a1c8c1899112e909960df808f010a099414a835925450a56003811502264a94040801b12e604ec066804307021a1c30c91af04f309d48c94265800e01841c381bf02260204047801b010a25cc08a92a506420bbc1b9812f027204ec27880430102006c4b9832105de03341328355110212cc1b18275062e19a2132c295065d023e00381bf010201841c380430c72023c13c87f91f623eb47d48f3f04f609947d94279819a13c45078677230608e2132c5a7139230743d9844f0fc1023e31c84f9000e06fc0898115010a08844b9812f027204ec04787f9254605fc89d8e771f5e3e540f382790aea14842e78edd1f663eac01e8264811f001c0df8115022608840428973027603340308387008613c427f83810cee1a1c30c9183235e464c0478363065d18e6030838714520c822c8cfdf14220d1a14ac2cf0c72111a0dfc00700861dfa030c1bf00c22a4c14a4061859a2a4c0304359800e09d438f431786b2464c18b895e827704dc09d4061837e018414ac007010209ec14a406186420ce40df8007022604540428081059e0b0413d84ef0b2225cc09c90b30bf6018406f459184420b74422881708d220fa27cc3390ff232ba14ac3f5151e037c02d85a7052906fe0038043037d0c4e2c884f906251c7e0bf8be08c730ce44858373096117ee4d48b4108d22d522f3c913166e2bdc59186a30eb516e67d384231ced09ce1e482728abf0fdc3ca451f808e22021e4d0f312360f2459544fb948e29441e588be89df3eec7728fe3187e39f2201c3bf077a49240f181ef0abd0f4e4818a4e8493239c124435f8d0e19e431c435994be2a62142c2c104e31d449808e471db62f7477741e783ce4922123c9691489023e137824680ff18444a5403b8c3246ba003c08f000e0e1c01d863f0bee302413880470b72006c201807f150e217201dc5b904e2001c01d8159050a1fe442c866916222892138c08f000e09c40a187f2852b259448a8a40850b02140478047000e0a544da4271811e0e1c003803b11fa3ecc7088fad1f623ea45bc8edc811f2a4c1ac8285010a023c003803b0b72362402d87d9151e2a1c6a380df07120d7c2d38c230c220cf44a5827114f10d7e0f9863f0712249404f4359800e0a141fa87bb125a0b16354877a850b00ec00388fd0fb106fe6c3809a800f) (ReplayFast.packedGroup 6 0x1bc671093011bf51b6e11d8a7c8c2b13cc30a8d4a8cc720cc309c97b214516162fa88128ab73c9c97f90428aaf3c1497f90168a870244043802a898b19dc2624455800e0e421fec3fd218910062f18abe87fb18b43189064874f0834654424996c623c4124437d926a204a1a6c5f505ed0d1e0d783911a060e5a177d147035e02442c2416586fa1152075cb5707962cba062c16515fd02a648f8b0305422d5a036c0a900120c4418d82cd0042009c28d856706022fac1ef806d058218741a38a2f02aa078c84f87948153002418d815880db15ec10d844d050e03ac0624009804e01b4177838704ee002416680210a360c3c2bd844d04360b041ef913b052a0a1c50e80a90b2101b613b82ef00120b34013851b043642ec16083df236a428c50e909f0b2228bc109806c815302a4596891d07962d5217fc02302820fc41d340a9944618a405442f1a0c618a4830423193b2277423289d680cf41dc118806685df0c6400440eda14e29e4076417f869a057a091c913166e1dec57b402d9cfa3f8c6dd8ee51e8a14540ca84128013048c01382cd005a0c8400482c103562b62004c3650a3615ec2ad821b21760ce414990a305d60bc417781eb03c625b40048141085e134a089c8870bf604bc2208112822b39f47f18ee51fbe04547a24123804e146c2bd855b02fe096c1c383df024600b420282cd05820bfc1f085d10b22288c054862907fa14a444f878b0f66172c3588f9902be3e6a054cf751e9a3f3c0548fd887fb3d3472d85431d750f861f0842f0f9d0f8622a84570cee312217fc3bb12d616420bfc30d02fd0026004857a82ff09540918c29071d048e013851b0042048c143857a82a7054c01b803d1c01054e72780391bd9048e11e823f04aa09ec01682cd0042009c28d8277089a15ec85d83df018a15240f781eb05823634202836513b6048c582842f192a1fd40bf82ff07c20ff438987110e1e1b7c3da86fd044e10040ca81530386363a200ce591caa392c31485070dd10ff613f82690e46028c7198e351bd6298c6ca43e19b1a0f8472281951b510f8611387050dbe0f840ca8153038636421f0ce691cea39c43148c7685ff363413f89ab05fe0f841fe81510db61c3c48387230c250ff672c8d9b1caa4b1472543e1844e0ff437e870f04d21c8c0518dea85ff0bfc7228ed91daa298c6d442ff844e0ff43828e690e2e36720bfcd8d04fe05fc11386fd0e061c3c3e482ff1f263ddc7378c8f1f210bfe1348723014638c20bfce531b5e3cc45318f32805b0bfc18782ff0de2009c28d8367008e00b400b8013059a00841ef857b043611342ab8251050e292450e818b223a05fc200913705da084c93d417f9376089c38288e902fe1b1440d86e107c10bfe37880270a360d9c00b8013059a0084190821b089a0b043318a1d049e0b7452491370f0a1d8c25a84b30f6e077c0f482ff0cee170a331c6f1004e0b34180851b0af6156c8bf85670fe6198c52447f38a3615ec2ad917f0ace188c1f246f186321bc23e2d05d1e423e34831835b1d491eee6de80fd1c2d1bc6013851b06ce011c12d822f00260b342b38301061a15ec10d855b04a645fc378866310e62ce2331c82b0cc51d8e7f28e7f08323fba378c51b0af6156c8bf85670c4621cc42246238c461d8c25286f08cc71d8c33187f308de2d62378c6230ec6198e33189ab115605243b7864b0de22c6434a8b1c8edf2bbc5718af3088223fa331c46f0bc6198c4c747638b8a11bc4a1888d128e11044a6462390b621722e2c8b513e228342208a048b670a844f64555a11e3862147c23d051d13be5808b5508822cb21f0cdc30c5236fa1ddc021089a4b8414a8272857f4bfc6184265a602391a0d2c31b0edd02163e983c2804f009c1c440659c8e4bfc73c40278722025c1c880850cf2009c0d291850132000c03283770aaa33fc13984ee80cb0e440138099000602440428679230a069c0d081a5031600843478065215a0eec0fc81bb04c90a4648a930111f23b9a132c5550d1e113467f8265121223845b486b280c306ec3b140278722001c0498255004202142aa86790d0e33fc5f580270c4607ec0118b6307da01820fdc0930b6209b44674061800e09542e785c309a207840f184b308b20a441fb8924804f0c042b380850afa19e41c880070aaa33fc5f5806500c2009c9968b43091217ec2e184d1095204bc0fd84970b66225435186290e862d6464e8b4a810b0e4404b8084849319dc3dd4085859e02141c88099000606940c5830f20ee047647088e7119a04749808eef1c8e3bac31488d107c2452c2e28edb02460afa042c391000e0c6c167827b010904767e08fc51dbe045473c4085859a0e44003825500e20c0413b82c105260214202811d14da2d0c48a82490c52222208ec44907b2159c448889708d224cc1bb83e90f8a0474991897902c902162b088e1010a0ddc24449278c52206a1dcc7d307720efa492c26d0b61248e0108ce30771246621080fe812f025c48bc095000d205640a8afc922b391c9808e78921712fc92d489d88c22272201cbc5080522964528296920703fc980805881f3228407c8896881310245e248eb9142225c235890491af12fc97348cf90660a42147c28f13b5223e4478e7e919b3aec9808f40916f3f7471b80fb1ba11e5650e879514a2160c50a48a5843a))) (q (q (ReplayFast.packedGroup 6 0x2bb2042c3090d3e189c4d68d2b131501ae5818af915ea2b845808a8d0c961c62030c011005a09842bc8029013209642bb848b185220441974029802200b4130808904b200840308b1b037a135c0148b9480c300440168261013202d40358011005a098404982590aee15e413d827700420214008802d04b215dc2bc80210fc2098404c8217054608bc00e8093011209ec13b8253017a13b41d0925700c102f60108795265901ae008802d04c2026410b88010546096404980890aee15e40108325037601ac05aca3b220901ae3f08389168e495c9a282ed00d60b52042c37d048616140f48a0b21ba0e82035c22f003a02d40fc8061816a0e940118188805b00442bc827b04ee0084186831905820b3c1518801005a163c871918122fe1544636823f045e09540f58a0b0cb2238c1b08713150900b616782c1002215e413d82770042297412d8093005a2c6c26b8d6f0b1a162c23d82411ab210bc964402d80220c642e7801114ba200415182cf05820c64010802d1416177c1f5932c805b162c3cd402983c22a2a008c011005201840038aad145e00b40f9881300d500a60308007010a461433b8213166619e4008802d04f609dc010844d043644ec149802905a60dc4177408580c2001c008802d04ee11340428a2f00d6146c1c388131276101450e8029086a0b24228408b9372021e16989ae810b004410d844d00c2001c043802d04ee093c8bf8431038209cc035c38900062a3a014ca1d00510186030802d068d0186016801104f609dc2b3806b0bc20b24169838f07220da451583df010a01841af839f0526308c1238637143a1a541ba836d12ae255449f895112a6145c2158d0f036a192c2c180d90a2618941bb8a64810b076c042406187be00b413d827700424cbc0308365069a1fe2042c8a7119622ec45e820100db192c3fb406b805a09ec31f88fd00c3076c45f4029968a294a008c5770af200b413b802100520b24169801119aa24ac40081af010e024426292a300c217c42ea84b51026122c4b3800306c22acc524406185460084505853706f20e1c00186470e29004601482c90aee15e4016827b0042001c151880100c200440de85510be218543fc81db075101862f787b8805315e40148cd500c205841cb84b50722122c001822d149101860148cd5004200b431d85770af209ec13b82d5054606bc0438091098a01840bd875116660adc4a586b514f2077c0f180bd010a0e4c32383fd14b627745378a1f069229da030c277005a15e4010863b00520b5466a81af098a024404382a303164b8c95191210e3601ac1c383670a6e111c15d84b1005601b42798061073a191a036c6b307fa13e2035c44900d500a6010802d0c7615dc2bc827b000e01b416382a3100200441c881bd0052177a036c02d000e008431d85770af209ec16a82ab0546200400881bd1636154415c824d0ff21fc40ed84ff114e232c45d88c9011622e2008c007004218640ed80110ff101ae25a89b308ba175c47382911f7d00b6167806d059e09dc0bb857710023354166806b005a09fc2c7918122fe176c0f5849306c2191c3e2402d80d605dc016809103420b0418782cd0af200842c48cd503160c04951811d02660d9c063413381220a8c010858919aa440c22383870a6e0fcc1f7836102661f4c896413384721b3208ec2a30af21644001848b08b614dc223813307de0d82035c177005a024404381a1034e0b0418782cd04ee15dc010880119aa12c425a81bb016204744c98d3d0fd601aa08ec17705820c3c16688010546062c09e83890006047209ec387085e1dda099c1330b2102c625a82ff087d00b60bb830f059a09dc13d85790aee00842c48801054633541c78391223a46d483b9181040602c438983610f0a117486e8a0b0e2e191c09e802c816300843dd80b10e35080e13b9181058200840bb858919aa15dc2bc83010ace125c25a842f0162177c118871b14161c5c101864707f108e632382f0818f4a8c063811c8267158c179813282ef05dc167806c82ef00840bb82cf0b1105de0bb8d6f026905de22a80210a3615dc190893504720d9c25a8013037a2c6c279858f049e001c46a817684730c8422a842f216610ec28d8021058211ec58d8238837b1aac2bc81bc85f7184417d4845847e09623f8c0070ff23b7479f8fb11b6e076c3f84833931e26a4150889882130814084482b86ea25623cdca9126591dde2ef8536820f082c8ca8106898b10c48c040c7818e175a0bbcb1b14120e3a008c239002205dc27843f985e628fc5388a350266478a179c79b0eed09062bc8577098a077c0f081e32292445c5058a7507f209020fcc2f303f11eee46088c508d6232232cc4b10cb22d7a389c8b70e261eea20acfe5082a3fba2c4c5790aee162231dc5790aee284c31d46e1832a1b82409c51b072e0d9c04881ae8e2f0de458344578e2e115a3f9c6c5001a01ea3bdc77b12b9185e81b892280ff0c4403f41658c2e05922afc1810abd0a1e32982868adf0c342b747cf8042020443c46058d2e1812170c33305c1090627582408f73258c2de41798ca605e22fec4230bf9144e19a85128f6f0c0481847958e2e45222c2c9350b091dee18488b286f70dec04247639c524bfc700471783d207bc3dc4713820604046cb45f59dfa4bfc80842fb8bea0bea388c90d1201) (ReplayFast.packedGroup 6 0x1e61268dad1e023bec03c8ebc849b19449808dcb0f0e3d4201cc0391035091e15c8614848717242f242418d460cc418286032536210a058c0b1085e176211fc19b0c621512118c255000d088e37492c108d2354a0afcef904623d3c803900d0a52057c6e480330481057e1118ef9048600e470f80411ffa08fc1188f4f201a14a428590070b4e15043d986b1070e3ffc0af83d52001090e1188f4f201a14a477c8241200d08fe04b823e8483101c7d2423f81e208c47a7900d1df2142c3c38dc884633be47d2900d0a1608c47ff900725e633aa118c23f04623e948038103070e372211fc23f1df108c677c8fa5201a08c41208dc904c24c3462d87011ffe1c7480385af054e09fc40b4241846207e48068fa5012e09548038ff90c7e16bc3188938846307e47d2900d0482372404b8231118d090677c8fa5201a4c3462d87011ffe1c7453c900704fe16bc15342238446403a11fd2ff1ff908f607880088473142c4078a56846f046c00442318b5e401a116ca59142d088e04b80088437144422540278822009c20a421784b2001a07bc1d701ee072a101c7e90c622fd20dec5a706b905ae0de816a83f3020404241eb85d208bc91541e9801216ea0edc18b000d070624b8b0c82d70ddc1c5816b078506f61bb8679107906ee04a91cf000e046a0d5c095000e047a0d3c81f0cb906862a7826a83330a7440c83d6827714ac09d419189520fa42a384d50cfe32220c4c081001105e60bc8dbe816b07ac05a4179832a3a020bbc5591601056e166802a82a70fdc259414f842a46e20a0c0950b9d00ae160825b00562972058c42f06cd00ae08d8275019a09ec12d82211a9235e4046831b04fe43a411f823d0282464c8bf802b0b26157405887ff06c21f140a78fef1cfe3ba47b7835b1fa5053e8748081012a1f8c8c9868704420e3c3fa806d136e374c0ca8c0a82831a0413c413d8b520a9a09dc28100ba08da099c50d0a0a3fca01dc2f70076471204ac0950ece35f2098c2dd24e20e12033cbc900cd048e5668b39060a2bda037c22100de00aa08ec1ab0709044e1b08d5a820b23dc77685051dd504062cf8c64818f2fec9808780817b3f0c9808eec816b07bc0a087d2810b00242de406d80460fb45b14065847648aa016c6351c2500a61d583ce804f109c2078fe8803f36e407e8e128023004c00f837a8013004413d802100121874013802d04c2491404480930c7e44946048709029e2c341ef8a6b0e12146c84283bb02a60d84790906118ee415a013c011001209dc014851900ca009c10d90bb04c2024c1c4806d22fe1fd43f58a030abe2a0413984ab06c204ea036c0290012019428c8011004e0964130809325c2086c13d827700422adc16482fa80d710ac4a14065801200842bb89d1005b004418d80088053002401480270c7d00a600480210b1100260088029005a01b4016801100120194922802907be146413d82770ace008499780b506ca10d422b811280cb00b4169806b001200a413d8567265e1014032880d07ea065c31c898f135a25144c581ff03861992035c01100d600b4014806d9a764cba035c02d05920b4c008800900d6491401483df04f609dc010844d04364cbc1b2843508ae174428c8179130a198a035c02d00524cbc035802d0bc20024014827b0ace101406380a90de2040444c88f5120222ac036406b805a1464004802905a617d403592f1010a4bfc74683af207610344d040859c9e3c243698f1e80d700442fa82d3080a1f640cb8b3d189a2242016c0090052004413d80bd07be49140358105005a02640d78399268a0efc6708272805b01ac0088009017a491401483df04f609dc0428e1d0f963dd47ec8eef121e00e4016876c810b09dc13d8011005202f41ef8009248a01ac082851b023a18b42b38021016a021208ece111ece3ea476e8fab0a2a00e41d683c4820b3b9470a8fe31f5a3f2428a80390c5a08ac37f87b50dd23f7a035c009017a01ac0088d3b102501ae0048029018e004400480bd248a09ec13b810500d63df4782811d1c4d01ae13b827b0022002405e9245020a00a4035917f0a36159c08983bb0c460f84091406b80d625aa08ec1011041041677e8e23203600e41fe8c77205501ae03585d107c2241205ec009002232ac00480bd07ea2d0c3168841005209dc2b3808522fe26ac48e8b5916022bb44ff8aa703320644198888b036a03645cc40bd802232dc0048029017a031c2ab40bd8052002405e80c780222cf431c8c4d264627ba05ec00904f609dc05e84211df6388408288211ef102f600480bd005209ec3788101026202a448e889911ea240448d86930c4222ac199864b1716168c94d40bd801200a4008827b04ee159c2fa87630ab618b442e889722fe31344d585c50ede074c449877b1156064419981b50c960a8434a80f5097e16040ee8acb22621cec16d832a816b11349708294810b13bc31c406b86fe178c44b400980520022030d0bd065d00261678008805b1c1c1134029802209dc010802d04c2026404982a3100200a42c79181108a1fac0f581ef14164a2c0ad82228053004440082a3005a096411782610126026404485770af2159c010802906ce018458d86ab037a15f42c6874d172a0ae45458223108220440f082d509aa17842ea849707ea18e42f6841700d6082c0428b590cca)) (q (ReplayFast.packedGroup 6 0xa7c0b6833502a62b840da81590de6034c8ce82970cd647320acc153097e19b40ac8af4853f166457a84bf01b61bcc14dc1b515c10a564fe85b311590a4e048826101320242119cae913f647945a941e9966e20fc4894159a1be45fa09ac469128902460488135012a056209ac2330c3a04d4048800702a643a40ac4091852607a40a9858f0466187433b8a4f14d202442328a4b23ee000c83b829b07321af2048c1530b1e48e433b8653061e0a54048801502ba06ba14dc00320ee0bc214ac49902a502460a9858f2472001c048829303ee19dc011894a8527020400490c902a507a604081530d5607a2119ca5304662a1c119809512b2293c14a829308da292214aca5502a6275452784a30102294434a919304c628cc25085ab152d0a4e2cb8152846705640a986a703d3163c0f4415383f22af404a823302a609962b6829302a707e455e8097023609941aa839125da056c130406d80da054c22c429383f2205455e8095046605dc2389075144908ce132829304ca08cc43082ac846708cc14d8265053a1f3c18d829516c24c6a14ac68d04c908ce132823305271a3455e42658d5a19a2119c721055907c618d8a0283cb079474041ed8b7a09ca0f2c2650055072e3879081055104ae150888a809f127432481b704021d24377873f0392072c23f847d0256013a0d6cfdf0a4e3f220c4c5110a163fc20a5c875072103fe14f80d90fd900e68789196803b11845b5400f83ca03fc0a5800f003a08bc347867d067607b40d6818904b6025c450803912d5079600e822f04b206b2035c5d3115601aa07fc2a70296003c07f801d045e07c4345833b035a096c923809708b622444828463126506b61538373001d052e04a800f0d1e19f419d8293003a08bc04c825a807303fc0f8867d06762d7418f8438801f06b4657800f059e3332007ccc51862003c5fc8515007a1ea4381814b0f9232fc64792e51959003e01c800f199900e60d68294801f30c40078cc500722f620d6ccc5035a32b416481ad195a0b1c5fc92e5197e00742948ccd0c56172420c878a835b079416981ac83cb007416f8ccc835b007416c8bf9060207c433e81e506721a2c32081ad0c62065c4c34039803a18a401c40ff84660afc07f423384660c4c04b800906761a3c33e85bb15790c4e00e822f067643b4153825b143908ce05f800f04650bfe351850e85f7386c07e8fe085ef015431786292266227a0a6cbb10299040e07d81031c710bce3c191e485e3229419040b98a0a02e2145c58305150bbe188833c85db36dc7d38fa91f621ca402b852717e5099617682651cf10bb628d8e830a3a00ac3148e7d0b4e16f45aa887f14a109961ab85e111c20992073c3e50802039a00bc481085e0d9c00a801706250b8601e8bed257e1fcc38242d58a223002128c40b11b1090e3838bec82971c0c3e48705007a17240a5824280db005c03640e981d22c5a125c25109e6088427386130495083e10784c9101602541d342d18972181215dc32305c10ae602183b8856f194c33142918cfe0a42157c60d0c810ab615682918636319a11fc3350d26180c339423d8376002211bc0e3133106a62f9863e824f049c0d484e883eb169c1b541ab83561a8c34c8b5683572bfc34a8b0283274494604856482bf4b8c16a402b9d6e00ac74b88831cb1046686e886e80573adc0158da71cb2142c1c380971d3a3aac0048eb901723a8c08c8e750a9e2f9a08cc5270aea3a141d58949155e044e3d986b1212902e62d383ad1306044c3e04077924244cc357402b9d0a3adc08c8df500563ae403b8eab1cb24c3438087c313060f5475140779d563adc038802b1d7216a40fc823f1d16056c528402b80e207e428d823d03263a74755823f1d160024015857b0172396453c807682333adc08c8eb9017e057a0c9cc5b1cb1057e0388236823316a407d80bf00e207e408d891a8227149c3ae87b50ef20dbc29e8465079d01de0198eab1cca14a42038e8480b3196c243401ba2be0be2007c0bf0036016400780bf0036064c07f82a705a6007433e81e506720cec26a80771a12108446e8ccd02be025416688ed05b233f2007c11305a6003c166863c801f003c15381f10d160cec07c845911ba10cc04a88ea81f325d404a80f882270b4c66681190036246203bc01b0225003e05f801b032603fc16980590082003c6668cad1982172c03b827b1991003e05f801b00b2064c07f82a705a6007419c833b0092003c1668119080a109c207815f19fa35b416c89c7012a23b208cc0bf0036240a089d30101fd003e13a801d003603fc08c86fd0e1e010405f819305a635ec66f8ca5050209ec6ba82cd0a9e33dc13482d9001e137200dc113003607d40f281aa803707b4153833b0226287434791c3199e006a0f6c67d0c65044e157867d03ca044c04c83870b862bc4996411385220c6408981e50cfa170c157801d045e07c4345832f248e116a089c1e50cfa170c153868503da10dc21e84910a661a3c0fa83d5213e09cc08942af85a64a9a148c2d30c7a19f40f285c305220abc04c81f10d160cbc1c3845a855f0a440f8867d03ca1a2c21b843d08b2135404c932c854f1a3c2e04189831216fa14ac2d1195d0a4e0f48a1c85230074117825c84f3142c21441b98c9e0abc0dc427781c606aa127c6ab22f10936211841b1cfd) (ReplayFast.packedGroup 6 0x52a064c30513aa06c44f540758c3a2d94036c9ff06121a5417882e9040e008c44a87490ee61b642ce882f089e05ac4f9806d115a02c41ca80db12c204343ad80a500ea4b0436580c885e30c24417846913ee05ac4f9920d115a01b604b9183042a0d54585811b1a9219dc036897285d311a44fb42e385e227b417489ff03f20b8a174c9ed012a22b4011817d05d227ec1798301060a27544f58a7d0c362f94564822f13c227cc06c858685e71a7c04a88ad0416008c1a287490ee60e3c1b4837703f227cc1ca89fc85d30ba43ef82f181322752174c31913a90b8e4fe82e182fa025445682e306d20b8424689f285c31a8c01183950eea1d2c55d42df99aa27ea16ec50705c10b6e314803d17da47cc38184e10f921e2207dc0fb20f109161a785d5190d01fe122807e83270c740c9809e85b3093420f8e7885a3008c3224293832a2122081c10305f5017e433805f08ce11c458a423f852608fa120c29304810406149810085770a4c15d42bf852621c2156c2931a550aa614992a0854f0a4c37a41dd8526077214fc2930d7d0a7614986f685370a4c339429985261fba020c2930f5900fe020803f1dbd0106020803d1cf10a5e0a98006852b012404a89c68323064433b867501c50a4e0118840850f023c43285ce8493196c20e84c284671a04242909e845b082c55c414b97920a620a0ca49153a34843468140811b02340a5815a8433025c8744209853a0a2c87882fe840314448d3822a83d71f0c4c141e9a61a00cc3e341c584b6205c13040b1915a27cc1e589fc801f003c05840b3801e02ca0b7c00f0a7d059e007887a82a7003c43b4109801e1a42071c6ed07d2262206ac08112ed02a6007822d115d024610481fd13f5020e28583528047038c06a80a9004602040d581530212059c19981c503fa06d40418ac515ae2b540b78acf0c96111425e86010e921d040ee92a10e6a48b2041c0d500460204054810902ce07140fe81ab0122054c032823b132215f40f487350e6e1d040f58b0106820c043f2808283d70ccc0f58b0315ea2be432584bf0c021ec20f5c3090b3507a60118153012208ec4c8868717c2098c0b380810152035408481c5036a0c9c155830d05f107160d5809102a627f44f68a0113d627fc4fb820700ca0c242cd84bd0c0227cc92d874082cf042406a8aed08d22b9a084c0a9021202440a98167158504260f580d5021202a40118081035602440a981c513da081c1a089eb0e8208ec16e873506522f820e2c1eb01aa04240548023038a07a20f5c0a90122054c0b38ad683d302a4048815302ce2b120e2c09102a61e5c3a0873523ca098c5f0823b15aa11c46908ad0821302440a983010db6198206ac0a9004602040d580950122054c4a289a9131e26044d6833100ca08ec084899f17c226ac25f858104c6262c32591e50e6a1cdc3a087b10f2e180418086db134502a60118095015225140ac89ad131e02040d580911316035434689aa81ab020404a89a905ae180c42980d50e822e2a06ac735012a054c8f2826322fe464c4cf857d1ac502a601180d50152038e011868d0121035604880230d1a0c0c1038023010206ac0a983410e821cd406a8be104c6038c048815308e2348411940e393fe2d648f28aec81ab0c0c011816d010206ac10383410e8a1cbc3a187d70e921bbc3a0822f0ffa0ba44ff8b590cde21f40a9809104fe2bb41688d2116a102a60488153160211c46908afc804707ac04281ab01520a5406a809102a60c6418d88330046239448e8901088a1ff43a0822f24560802011c0850122035418c883300d60c6c0f5829502a6194c0e2821915fe2d54071846f045e17ec0f4828704b6024c0fd800918ea008c1f682488433024406a8319106605b419a831b035602a4180815305422c043018ae1036a192c46b8af522fe48ac131822f05e5080647288f5123a246c4888603121507ae04280d5061a02420b3c30d0db505660ff8201131e025448041098122054c18a823b0c221f948ed808301a9038e56987fd16a9020e0718653242608ec18b826d1322020c40140d58122054c642829501aa23d40da891b12021a8c149883300d6239418183410e921bbc08480910526059c54240d5852620cc0ac8aff03d6071418180d483d70244642815282b302440a98c4d052a0a8457081b5052620cc0e280d502b219843778108838b2b141508ad282b30a540da8333052620cc39d80d502a60c0c57f8159035602a432591e50656098c16d917f0f5e160457a40d5852a035457f8ad3038a1d243cb8b56838b0a4c4198aff052a02443778aeb036a04245aa81670ff90426149883303e602a42fc81e881ab0a541498833040a02441508ac501aa01c407d8257045e30145808ae1206606d4398819503890356149883302da0cd41508863052a04246d68ba903d61cc414d80d483d7024412b822f052620cc1509033180a2c0206ac2050dce07740ce80d501ae051c0a2821882130a4c419816d066a218c14a820502a60a5c0ce8147028a2b840da810904c609b4457829f054e1ce439d872f03d60772153d1e516050a7e07a80d501ae08646fd41eb82a612fc33881eb15e904260da820502a645fc0628af5097e036c35f86d50fce042405f81c304fa159c0d5928d01510a5e149883302da0cd414a820502a61b8c372872d0e6a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c47c783fb1ce5007e7b283fb1cc500660018019070e025c4578009015e41548128f8b04aa3f5c7b182cd00ba0a04750803d010500661c38043003202bc04b80d08033025c00188af013a00648108f8920a609542a7815f02763d8200cc8af013a142c00185a700320954166801f14ae08e437e8f5b1f8e072c7c2401f9cd63a6472f81151cf500664988be72031000e48b88af0c2e02a4055800900060e1c1df8019007a007c01d802d204a40645579020805b0e1c024902d005a407a024c0231f5a02e47d4403ba056408c80e802d875a291a00fc9170c2e22bc0558a1700060e1c00f8019122e185c45780af00060e1c0a6803d10a218c437e8c7723e61c3c7c390530a421cac391827f235d007e1df813519aa13ea00cc917115e000c0568a170156010c0548153001200641108363080a02441c38617077e02bc67185bd003e00ac28f84350be206b424782bd056e07b41b080f91fb9007e3168087157e3a0200cc87520e600ac31f85bd01ce0792001d2ff122e185c05488af015a285c05581530032062c00480af013a40dc80a8f831d2a40e47e18003250e40d437e870302761c3c3998f5704d2092c13f82d702f600ec18582c90f6d006648b80a9115e007c50b80ab015a054c00c401f80da008c2888917115e002450b80ab015a054c05780a90c2e008403880bf25fe3dfc00f803d04560d4438087c30ae63f042d388bf02161b5c3a3812b146d007e97f8e930c62294c983863f0a42064a00cc0230b7207d200ac163059a0134011801f096a011400c801500260574163802d180a293c24f82d0805b0fd40308b3c803f01240118045009a006400a8013003a046c0ae82cd05a60fd414a8c05168600b4530801f01fa4bfc6d5429591fa0e8c4964221834a07ca0edc20b0542076a0f4c40510ea1b220edc69907060eca0e7c31b017506b604b8ce10efd05f6011801c822b153c09d408790121384983401d803a04541648fe2803b3b940af8fdf022a3f8c547851d010e39f465c8f9d025200747a28221035a36ec0be8195261a2ad420681e90dfa1c147ed8fc90e1e048436285d50a6a29e483b862f00fa140413f82d70016014c02881ff0a9209a415882b30c9e03220d6cf9d035a04547f192af151d06b60438e7d1dca04a40af8a8f022a3f8c20284351fb605f41c380071f92062c1f18c2d140d05f67728fdf010e39f43338dba803b3e740438e7d1fbe00f43d487050d8a00743708dba803b021c73e8fdf093600f43d486fd0d62057c5478387000e3f240c5801d21a5057e7ef8a8f010e39f40af8f451dca096c01e83871f9205f47ce87a909361bf435890d308d200720bec1151fc64c240afcee502be021c73e803d1fbe2a3c1c38255035a3eb40b7c63123e5057e08a8fe3059e098208ac0871cfa3b9401e81151f5a065c28a862d110a3f6c2f08bed0e061ccc18582d702bd045608a817d1b750456043816f0bc2095408a416f82de0b047ce417d810e39f4772808b1fbd05be77280871cfa04a40b786dd0e062fb20b7c0871cfa3b942129093140e076c6dd408b832a109416e40878116021c7728fdf0a1605bc7f18629058e3e7495587db0faa1c1c3da930d0dd236ec1c38fc882df42140454087810e1014026816f1fba107443a8fe282df0a947ed804d080a3b949a28017173a13ac6a683ff08f2073c46e829502fa05bc10984b4839f3f447f08e1522c602940e742a5881642147f142918cee07845c2426785de060c27e811792e6045a120c02307e907d69808fa68387263c4d488990f1e267a0d4c023131e26b440e89a48323263c4d6865713490596254819082c32f045f6414d80463f7a0a5c2eb056904d632382a5145d03ae011806d018a1e343c980eb123d017e02f89bd05421ae2077d2490805038e36886df03860532064c1b503ba1cec196400da57e1c1400682e48163154c09d4091804639da042c55303e9006e85e83850a62006a03ad201054d01b6048806d13ee04d403a806d13ee024423282de80eb01b44fb809113fa11a42328461128a27ec4fa8a0113da338424b84a900ea19244fc406d812201b44fd82e308e22512036c0b100da0212058c02313da01b4171842b01221a7c4a28309068a1d1c3e687490ee622b40b589f301b6113c416883113fa02c40b085810b6a46b49068395045a153429c853b06d24b0405284f10ebe1d744f5876909ca1934120406d812a25140488b65012a251404089fd01221874500806d13d902464ff814b13da03244a2826713fa03bc011829113d60c0c1ac87490f4e132404886a113fe20bc233846d13ee27d430781a901c613344bf859517ad038e24b836101c60fa40b285dc852303bc26480c9128a024413389fd08ce11b44fb89f509e242cc9088ac906d20f644fc89f312fe28041b086490b0249bc256854b0f4103264ff826713fa03bc4f682e113ee117c064426793aa27fc4178b6113fe1a9c077882f063e2514233846d13ee27d43078267052204220b0c8ad13fa1a8c01189f301621d6a077c9ff13f603bc0a5c31b13a903be4ff8aad128a1aa44df89f708c603260f989f480eb01d44a28095115a03244e089fa8193008c03a8945012a22b410582e313ee1804198869b0426032444a87410e8601043eb857d0b0616044f089f301de427c670886d13ea058469d84a91442) (ReplayFast.packedGroup 6 0x2cdc44a87490ee61d143978077153a3ecc04c8db70a0a097c001822f04763e9c566803524da015c59882ed072a0ddc59140778046010c003809512262924004807700c22cdc2c18af7041622543a090ef145a08bc1414061804616740018fb11f663e9c088806080ef010c0038af7011e1d243a087470db243bc3e681f915ee03a459a86a5012a244c06c8023166e2da42c1808705161e7c91a85b700da030c282807681d329240d8821302aa048a047c0951226082c0119191232e2cd466a8b3680872bdc011820700862cd435280e9011e43bc3a0834281d30504021818b00460a1c07c408f95ee010c0c58a490046041c1178c471646023c2e7863f0c1e0ddc604800f091a09141c6818101d216c2083caf7020e2b340c5804314fa023a083c043166a008c18190d700862cd40c58a49050e2cdc59d80251a62244a021c207004607e459b86a300862b3418183450e8a1d243a0872f01ba003c1fa40dda1de1dcc0fc8b3703162ce4244846905ce40cc0b58b230b0203740a0870d072a244a06ec02301ba0a2415d8ae48087081c0c58a4900460b1459c84890612029c0b586db14fa1d045918043153904062f0887e81ff0f2c88740fd9a1e01b207ccb69003903de2d08655053103ae12682d91f7d039e2d784d8801b14440ca800d116103461e6801c81773ce405d92ff20a102ee1c3905b20da419c29382791fe902e628888f2816b0b3c0ad40b1862a0b12057c1b500e902a60b28a4a814304ac0e891aa813f18442fb831124e9021e1e680fe8107245c054406783fa0562032c0a1024d01862848c6080bb14240de404f8b4a0402026c1ff01ed01268bf8067245500e62c186068027222c8fc85f8800f001c4ac4011812e03948d08181030a045a003c98f0022269c4d681f9135201b46878899004649548c680970f3a03946028d49000d004601189ad00da263c44587430fae00e4008830103f226a434a8049052a1784009865e8093008c4d6806d131e222c3a187d70e921dcc36c80490ba6226401c801103f226a434a8825105201344cf83c703861604220910f072a1e94061856b1aa6149c89a86c30c5614b432f404d935a263c02488990072004418081f91352209c026863f017630242f0860d0c4a076c04f839b134901360b589a3004626b4036898f11161d0400881f913521a544d58b3d0c0201944b885830552262a024c0970092053c4cf404980da2a1c04b8011060226b4011898f11fa222c690874112e2095c021d0ef095d00e60e08023135a01b425289a1131e222c3a0849d134a05944d1801103f226a434a89ab11fa2cf4300898b055216042c1899f00ca25c2008c06d135a004430e8a87113200e44d2849d008500e600880391342011e2548b0c8087008c4d6898f11161d0c3eb87490dde07e44d48695134a06440d486490f26072486a80c3110900e64d6806d094a008c4c781f913521a544c5864b10d6109419f401180da00444d689ab0bc61294011898f067e004e325898a802326ac03689ad104e008c4d0898f11161d2439f80390026267c02184d109a619d433c81df03c6004484f83c307260de48d589a509220e7408c83f106c61d841c8809312b1010e03689a10072004c4cf816b1346226401189ad131e222c3a4873f0dde056424b84a9134a06443c981b708fe339c0e483dd018621343058150807301b44d689a1131e008c44580f106aa013c25489a480270eac4c789ad03f226a44128829004622641e380db0b021a54198888b0eb64834297822d0e921d0429d85390ad2030c3b983b11aa61b0436186fb0a5a17fc0204007a3424cb2001c00f0012008c00e85bd0086000c003923d168a42142538a2e800f000c011800f19c2004c28f8b450132294a001c04300260e1c01080090b7a008c00e800f042e018c003804700062d145aa891d079600e45964003817e4bb426881d9000619e41de80ea808f018c010801d04e600e667182b8800f010c0098387008e008400485bd004600740078039000e09cc91e8b450a3a421443a84350be22c1c16480b480733b747d98fb11c222de47d440078086004c10b822f000e00242de800f00462cf46268049168a2d544d58b01154e160c48e8205007228b2024c0471102134c26882c90521010e04b8013801e008c009908500772d14016c26114a5004e0d7802304c220aa007c1f3005a2c3454380bb0d52280c0aa863f224a30240a1848b09660084509800f03be21d424a8013073611d2016c17d03e6002431f8c090286122c842928f20e60e1c0d7811b181209cc00fcbd7011d00661ed8502801309ec11e40018002000e04b86168003000c00080970012008c97f8fc0801322bc1c380af029a006412a80088033008c7d840098046288a000c0030002008c0af40018046025c000850b07ea0024166803f25fe08ac7dc8fc303d61c02000c0970032007c2b38071017e22bc05583870b7a0efc00085a71306008c48d8b2b0f82036c06287b5020e1a7c26c4001870e22bc057850b000600b412a815f0e560b345b687b30f7a4204383822b14ae000473690b11cc100b61c38048803f0e1c04b80190a16002400f901f0a4e3ecc816840719d60eb4089401f915e02bc04e80090a16000c12a82cd003e3a0c7f08f4b1f9a05fc52b401f803e41647af8e9b0a520fea00fc527003e)) (q (ReplayFast.packedGroup 6 0x134398806b15ea16041ca8771160606ac02f406b815602c456286a9005e2be42688599245608cc117810924da03941808142809b2b8405586a90042008c37784d1230a125c00e806d00d6013403740a387120c6c001406788c600d2017c02f0156019c00381b1146d019e051803500ce02ea051c02f015642cc1ec84f106d205ac57a806d0042059457d8b03100a1e643b88395014500be01780a383f22bfa017c0ab0b3a00bc0b580c4805f01b451b80ab03e200ba033c60f146e073c055402f946e02ac5808067158a180c2ce81ab160602bc5468583066a02ac324823f05321b5c01780b280cf2bec0b2803508de02da017c02101b60cd442f88630046019c0db80ff021a0a7415f802f018205cc05140af8156093c05780c502f902ee2378b00816f346c00340b382d62bd2057c16b01572bf4055817c80cb05240c68065053d028e0b884f680f7153c051802f00f613dc360870f0df606e40d040ab83f204c202cc4a3221a1e8c3eb86eb0f421cd43d583cd0d2e0ccc946832b036a47bc325873d0182197c2e5816900b20a7c06b80b2813b14740ea409b8176378201bc03701c5019601b8064810b002409a4005885a0012041c65d06121f8a028cc0b00a23a0203bc5a70039017e325829a80b30cdc06c829c80a74c348f880d080a3026c00e404b851a2662005c02300160b3413a82c1059e012c47081870d6e09c2025c009020a02dc076813700b2027402981c501f2017c0258eeb1b563b6c8b58eee809708a4028803d0e0a1b140ca804b1aa63f2a025c03d0dfe1ed438286c50dfa1ac4025808b04463f3c7cc92ed03d20a4a02fc0ed1c8e399c73d8e811b3e021400e405981da0c040008255070e253a029c00904fe014c02c805f1c8e367c7338e8101924c3202fc05f1d963bac771867b0e1e1efc4c1801c80bf062401e822b0dfa1c0438787c30cf63dac7b889831ed901667b98e831dda3f5c0c4803d17dd014e12a81fa8017008c00582cd00a6020c0048189007e08ac3828757059e23840c382351b7239e40458fc480a7002c02c8083059a09d405b80cf026e012c44080ab00a6017c03b8d9f0056396c7408033124d01de0048051003a07e45288189032a03e420985a71e91017e1258a7922fe07dc08b801c80a7020c1c740519b860b6c6df400b810636ac1668e47006209d47658059017e3bac005804b11023bbc0ca82f722d64b1475d8edb21f23b82005cdab1dbe108c76f80091dda3bac282854f185e125c3ee87590d8e1d3c38781950d3a18bc03e800b00a2014c0ff80af04d5016601182cd00b203ac56d8a4880b3008c04182cd04ea002402f82cf00b236ac0a08e4680b323dc02c8dc31b8236cc6cf865b007a01da02cc8f7006608ac38087c302823a0c01580591ccd05060ca8007003a132c6708a4e80bf0b34011804b03d2020c73f8ee91b7a0a4c1608f9e803300642a140118022017a09dc0110ac104de00883d0826b00440f6406b802201aa098c0110e21047e00885d0818b0044062411d80221b32047c011011d045e00884fa822700441e44111802228ba078c0110e1503b600883d481cb006450940e1802223b206ac0111125033e0089036819b004444840b78022338a05ac011117d025e00888a8812b004446f408d8022234a040c0111145018e00888da804300444804019804200460408097003200440dd815b00c60e42040c019012e0234008407780ee121a008c081016a05f404a8977107200441e940b586aa006404a8a87012e02d419082c1042a0e3c0668391085e42cc05b40cd812e03341c740b7816e047a066c1bb003202545438097016a0c841608215072241cc10c84e7029e2c2c08e40b783de0394070915f026101fe0ca80068033006403cc0030481006604b80b70d1a01e406a88c3019a099c00c80ed076a29e486d84c7019e01fa06ac68d012a24b200cc0191856140a03cc68d00f203540be40cd848e2a2c0f08276816f025c03c80cd1aaa025405b85e6819b025447e40b7812a001c0be8081100e00440d340798d0601e2048c111006901e603c821504ee29e40894079950e01e46988a53012a033203cc0791a622a1c04a87f9230619dc696809080f306ec040809704ba294405b8035017e02540788355095201e447d843d06e9024604b82f905fa060c09b811680df0ccc037408f844a023c048889a824f07e45284063a10a147421a806282371e8451e4119894a073208acff11fe6196c7f54113812e0e3a05bc00910b102b605680b704f9033623780068173145405c406f836a0772031c0971af2352406680cf071e096c03780630a6a11cc0a5823704a50446003814900d9042e6ee8d991b9e20d46d84107883e107401540f99dda3fd4074cff105b63a0a06ecdc1032a3a0a068c5052142086a031c063175d032637e854f076d02ce051920f0d11029e28581b30fa1024644e88a2811f118c237892e810f06540484077a18e08aa03ac167016609f2030c1b5019246dc03a4043801209f201acaf7006a0c0401180430416292418d8b39014e1d1439787410e921a7c1868acd0632001c06e85ce8087244c01a8a49012e02d201aca4900ee2a7401a8043166e0a8c26791db0245010e0218007006a03a459a80951226015e01180d0806b008c7d8802315ee010c00380951226082c524800900c2) (ReplayFast.packedGroup 6 0x1c1400d877d005100060038001063206940c5856f004a079c071817c8003001c00f83010001007e00f8387000e004c12a81a5001209f416780b901de10241148023070e004c12a8009003a01ac017808501ba00d41f080e0806b007437f87b50e021f0c382877d001202e401783cf006a15c486187cb1faa3d0c2f1889e805f007400480b900a2028c01e80ab18723f5200fc013000e002401192ff01e24bfc12a803f01be06fc7a040078006007c03c80070426129c51080691251001e03c8023000e4bfc0cb8e78803f007c04c8046803f00140098093003e21d40f98010803f0e2400f8079005e0ddc041402f80260044197401f83e630240be801f0109004e52a81270092001c020804d016a011c036801301c6429c924839306ee2c340508a4b149a12a403340138092001c1038023016a01b441d8837024e465c3a486ef0e820134198804f21ca004c03980f300ca456451940138092001c1038041004602d409391970e921b64023810f01fe075c5238013161a00d4254802e809f01040e08046809b29540368041008e002401080b5024e012400382070046465c3a486ef01b21aa402684d1092e12a452681c9031e12ea026c023024e02d40108049000e081c8cb874121de444c13187490dde00d43b58118808302d452a80070092011c529806d024e12dc3a387cd05421a8c2378035009a038c5238581018e0104526846901510136023816b15b101063a187d70e820cc4324804104210096011800900b6294c0248021004a02d452a820b024e0134036883710760152026c20b024e0134027806c809b338452680e3095205ac0268034804b008c0108a4f016a049c02486a31576009452a405581b21a8c0cc8abb0c62141429c89c504122dc402a807a808f036c0be4021808e008450a404780ae011c553806302062a8a02bc059000e015c07c8a9d142a11840318319042602648758a9e80c7001c02ccaa9008e062c0678aa3040e02bc3518331011a0a8402c806d025612740db80a10f261d243a083c10696029406186d900ae213c062846901fe033202ccaa100b2059402b8469153d016654e804708de2a9a02bcaa7008f285405786a3008e2a7402b8095020221fc169809715060f9c0da864b0886001a02bc0af0d460a8455d87450dca082c0238a1500ae02c453d8aad000e0244181816d033a0c6c43f82d3010d011e02c80af142a2aa40468aa300da011c550849d0202076a02ccaa901ee2a0c02c8063016602dc05d4059841e2a0c3258a15011a0f3407e88471096277c02c84a310d225bc3d087a3063e1cd437587d701d6178489140f7820a03da05dc0bb021247aa07bc0f71581033e0678aa682130f34057410581ee11c44be8103942a11ac69d8a9c81ef023407b89e908d62a74238894101f334ec50a40f7815e28546878020819f11c400340cd953e05ac54d4057815e023402b8aa2818f16048444083810605f2043c19b010d0316079829f031a04942604059836a1a541e684a300b1017e16782cd05823cdc72a87fb1de901760fe80068083187c020405980b2051410f4059a21a1e8c375820d00b2051c8ac404f8542222c3a586a306621274673805f03b5004604c821700f2013c02e84050126026400480c704ca00441c3836309ea2a2414782b680bb035c11d80c5019d013e20280790132000c004805b003a0e240c385a70c6203341bb811c800b01e4004802313ca016c082800311c200149808fc51f820b6c73c4005807e391c6178eeb1dde3b7c0cb88d10c8617ac00284e309c2171c3aa865b00ba1d943c8804f023611da067c0bd019e313406040f182fa1e047e080a38b5e028a076c65b007a05842718200818b032423880c48107020c07840eb865645641558b1280f71d0439a87490db21e7c4e1807b15b900de08a803680d3295455680db01d601a44e940eb804603ac393804881d72ab451f8069955a008c06d8069149d020e0fc8082802307e400840e983f204ea072c1f9023d038e0fc811681c307e42fd40dd83f2044a06dc1f90221035e0fc81d281a307e407040cf83f22b7a066c1f9137903260fc80cc818b07e440a40c183f205da05fc1f9131902f60fc89cc80c707e403140bb83f2279a05bc1f910ad02ce0fc8854815f07e455240ab9c32002402d85051c3a15542128df90582383c95582430fb500de7758037015638647f980030012016c0999163015e1c0c3e482511fce005c1618feb04923e8201bc0ab0012016c7758e191fe63a040bc82d517da10940578fe70e0a00dc00b8fea815f1c7c7ea40ab8016000a051c5a700b5027e447813c80df069431f405b80b601bc03ec2cd000501be741806f0063027c0358eed1fe23a0c6e080310f521c1436f86c501463fd4317807d0d76107c7f692ed0205028e0748eec813f0374035ce8300d601be7e18423017901ae1c380f91d063fc47768fcd0a4e01ac1678fb280d700f40b740698e4e01b202fc62101ed009e0138034809b11845254049804228da017c09f009100860268021160200bc57c846100690136010802f1a7604ba010c0ab0d52008418d82ae804302ac0108a8d03f22bfc2c1802f15f202c45628609160606ac43f80ab0d52134424b85e1055a2b82010c0ab049e2bfc0178af901622b143048175066a008405183690fea01a4136826f15c2))) (q (q (ReplayFast.packedGroup 5 0x11c00d802f004e31d4009803f000a035406b85f10b4a169c0cb8631006200844cd80d30ea609f2023c023002232dc017863114a500ae09485fd0051006e12c8012800f001c01540118046004400d401f804e00a400b842d0c520a12008c011008e0b3404880268023006c166802f080a011c013801f046200442948049059e005a024c6290f16172c1608024803f011c03f801e808f01e400ec3190012008c02d802f003a169c0934045805e009c012801722d6007a010c04b004100060008202808709fc0724041843a008201fcc85004100f600086f8807709fc068403784fe032201ac27f018100ce0008bfa80632664010402f80023baa015c0011e1d00a60008ede804f0004723402580023b6a00fc0011b55006e0008edc802f0004777401180023aea006c0011ca9002e0008ee6800f000402f8db08003002400582d30002001c00d400b8046001c31f801e800f008c0008049024e0c0400591fb04fa1d0413184828003001c0008391059a000400680090022377436787030f920b3c0174011801a00040128da3001604fc38187c90e0a1b7c37e8121063200046cc80111b8a04a46df8bb90a2200241678ddf04920b5421285cb179a37646eb81c70bd22e9400b85cd00ba042c07a8060804b04fc37f87b50e021f0c38187c90a22003416780250b52136a012c0110002367c6da8c8f1b8500360058033044e1c1436f800900220034167802520163ad4621906c804b142c004800d006200cc11386ff0f6a0b3c012802b0c52039c7544025811606548658e40801b0b3c006802300223a047d080291fe500360128497059e144401982270dfe1ed438187c90632003401385a916da16b402984d90a4614942f1846f055a02fa013c033044e1bfc3da8027003900961678033044e1c1436f8011004a00d4804906b18863ac201ac00100120b3c01280370066089c38187c90e0a1b4400880351d0e0924015403581f603b471f4025859e00cc11387010e3a1c0c3e4831906360004012800d080a041c36480e9006a09fc53182f5027900d673f8def01963a7a012c2cf0066089c380871d0e061f240008043178a09fc00681070d9200d409e808b05e90036019800d004a00aa01ac09f1cfd00be0088001013637746d28c8f1b8d00a62128292804f169c5bb84df174d0046013800105820b1c0084027800215fa012c629014d007e000803a80370004008c1af0025001e13080018002001c0d18157033e002403a8018800f000403e8001059a0004004801305a618fc163807901120044264800680230b4c31f80450022271c01184b5004d001e97f817d11de0e24078822901ae) (ReplayFast.packedGroup 3 0x984038800900b6005400189c71046002c012801705ae42f4096808f02721c943da84d9070200e200bc0090032016a001c011060200340178405000600a416982c7002e00942e58452801b004400280470602004c004826100e2008401b8035032e18c400640218602006c117805b005e009c3188197133602f404085830b4e181a002c011001200140108011000a002402d802f002600fc00cc07701ad0016011800500220c040048cb70082055c0178631005a0a5c0568018800b00440048047000a0086009803f0066035a002c0110602011c0138021002600fc0028123007a108c04e80288043002402d80110602)) (q (ReplayFast.packedGroup 2 0x4c602806f0592008c013802b0049001e0028001034a0b3c011801f000d0016000800500170b3453340058002003c0d282cf0582008c02240038002007431f82d300020f9c034400180220c04002800d008e000c01b8035060e000401d82cb217a010a001c011005e00343188005008e0c0400d822f0026) (ReplayFast.packedGroup 0 0x2002c000800700060014004807911de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28176 : (runProg 6 (evenMask 217) (s28176,get4 s28176 0) p28176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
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
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h82 h86 h88 h90 h94 h100 h102 h104 h108 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3992,Z7611,(R u1 Z3 1)⟩,⟨(R u15 Z761 15),(R (R (R (R Z5164 u38 38) u78 78) u102 102) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2134,Z6122,Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z172,Z4630,Z172,Z172⟩,⟨Z1130,(R (R Z5443 u93 93) u96 96),Z1130,Z1130⟩,⟨Z2326,Z6270,Z2326,Z2326⟩,⟨(R u127 Z3254 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z369,(R (R (R Z4850 u38 38) u96 96) u102 102),Z369,Z369⟩,⟨Z1394,(R (R (R Z5723 u38 38) u96 96) u102 102),Z1394,Z1394⟩,⟨(R u113 Z2540 113),Z6534,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R (R Z7235 u82 82) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4982 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1801 100),Z5853,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u63 Z2814 63),(R Z6703 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3697,(R Z7450 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4079 u96 96),(R Z7660 u104 104),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5221 u20 20) u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z2150 44),Z6163,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3074 44),Z6972,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u1 Z199 1),Z4748,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1202,(R (R Z5476 u38 38) u102 102),Z1202,Z1202⟩,⟨Z2361,Z6320,Z2361,Z2361⟩,⟨(R u63 Z3272 63),Z7150,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4879,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1445 u96 96),(R (R Z5752 u96 96) u126 126),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2594,Z6564,Z2594,Z2594⟩,⟨Z3551,(R (R Z7274 u82 82) u104 104),Z3551,Z3551⟩⟩,⟨⟨Z599,(R (R Z5022 u38 38) u102 102),Z599,Z599⟩,⟨(R Z1918 u102 102),Z5966,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2862,Z6744,Z2862,Z2862⟩,⟨Z3758,(R (R Z7498 u88 88) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4238 u20 20),(R Z7752 u104 104),(R u1 Z45 1)⟩,⟨Z951,(R (R Z5265 u20 20) u96 96),Z951,Z951⟩,⟨Z2182,(R Z6198 u82 82),Z2182,Z2182⟩,⟨(R (R Z3122 u108 108) u116 116),Z7036,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z249,(R Z4777 u20 20),Z249,Z249⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5508 u126 126),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6386 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3351,(R Z7179 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z455,(R Z4906 u78 78),Z455,Z455⟩,⟨(R Z1629 u30 30),(R (R Z5804 u38 38) u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6596,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3614,(R Z7310 u88 88),Z3614,Z3614⟩⟩,⟨⟨Z676,Z5047,Z676,Z676⟩,⟨(R Z2027 u104 104),Z6022,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6804 u88 88),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3811,(R (R Z7528 u88 88) u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4518 u38 38) u96 96) u102 102),(R (R Z7827 u104 104) u116 116),(R u65 Z116 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5295 u20 20),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u44 Z2245 44),(R Z6230 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3201 u30 30),(R Z7061 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4826 u93 93),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1355,(R (R (R (R Z5654 u38 38) u93 93) u96 96) u102 102),Z1355,Z1355⟩,⟨(R u49 Z2515 49),Z6436,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,(R (R Z7206 u82 82) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u90 Z501 90),(R Z4932 u20 20),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1737 u38 38),Z5825,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2743 113),Z6660,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,(R Z7370 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5093 u38 38) u78 78) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2105,Z6068,Z2105,Z2105⟩,⟨Z2965,Z6883,Z2965,Z2965⟩,⟨Z3864,(R (R Z7550 u88 88) u104 104),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4004 u93 93),(R Z7627 u116 116),(R u1 Z7 1)⟩,⟨(R u15 Z765 15),(R Z5179 u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 Z2138 44),Z6136,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3037 63),(R Z6915 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u100 Z177 100),Z4686,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1153,(R Z5450 u93 93),Z1153,Z1153⟩,⟨Z2338,(R Z6282 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3258 127),Z7108,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z375,(R Z4855 u96 96),Z375,Z375⟩,⟨Z1413,(R Z5732 u96 96),Z1413,Z1413⟩,⟨(R u49 Z2544 49),(R Z6542 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3498,(R (R Z7250 u82 82) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z562,(R (R Z4991 u93 93) u96 96),Z562,Z562⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R Z5859 u126 126),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2834 127),(R Z6708 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3704,(R Z7461 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4087 u38 38) u102 102),(R Z7669 u104 104),(R u65 Z31 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5243 u20 20),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2154,(R Z6170 u82 82),Z2154,Z2154⟩,⟨(R u44 Z3085 44),(R Z6994 u104 104),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4753 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R (R Z5480 u38 38) u102 102) u126 126),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2375,(R Z6340 u116 116),Z2375,Z2375⟩,⟨(R u127 Z3296 127),(R Z7156 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4888 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1469 u30 30),(R (R Z5792 u38 38) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2598 49),Z6572,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3560,(R Z7279 u82 82),Z3560,Z3560⟩⟩,⟨⟨Z612,(R (R Z5026 u38 38) u102 102),Z612,Z612⟩,⟨Z1923,Z5983,Z1923,Z1923⟩,⟨Z2872,(R Z6749 u82 82),Z2872,Z2872⟩,⟨Z3763,(R Z7503 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4326 u96 96),(R Z7763 u116 116),(R u65 Z66 65)⟩,⟨Z963,(R (R (R Z5278 u20 20) u38 38) u102 102),Z963,Z963⟩,⟨(R Z2186 u108 108),(R (R Z6206 u82 82) u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7043 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4782 u20 20),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5605 u96 96),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2454,(R Z6394 u88 88),Z2454,Z2454⟩,⟨Z3372,(R Z7186 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z472,(R Z4916 u78 78),Z472,Z472⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5808 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R Z6604 u104 104),Z2700,Z2700⟩,⟨Z3618,(R (R Z7317 u88 88) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R Z694 u30 30),Z5052,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2039,Z6030,Z2039,Z2039⟩,⟨(R u49 Z2920 49),Z6817,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3823,(R (R Z7532 u88 88) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4544 u96 96),(R Z7841 u116 116),(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R Z5301 u20 20),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2252 44),(R Z6240 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3235 63),Z7073,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4832,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,(R (R (R Z5676 u38 38) u93 93) u102 102),Z1366,Z1366⟩,⟨(R u113 Z2526 113),Z6444,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R (R Z7211 u82 82) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4936 u20 20) u126 126),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1765,Z5830,Z1765,Z1765⟩,⟨Z2755,Z6667,Z2755,Z2755⟩,⟨Z3665,(R Z7401 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z747 79),(R Z5100 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2110,(R Z6091 u116 116),Z2110,Z2110⟩,⟨(R Z2990 u26 26),Z6892,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3874,(R Z7556 u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4040,(R Z7645 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z789 79),(R (R Z5210 u20 20) u93 93),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2142,Z6147,Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R Z6947 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u100 Z182 100),Z4736,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1176 u88 88),(R Z5457 u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2344,Z6288,Z2344,Z2344⟩,⟨(R u127 Z3263 127),Z7133,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z379,(R (R Z4868 u38 38) u102 102),Z379,Z379⟩,⟨(R u90 Z1424 90),(R Z5739 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2548 49),Z6555,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3519,(R Z7255 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u44 Z575 44),(R Z5004 u96 96),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z5865 u126 126),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2846 127),Z6716,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3729,(R Z7483 u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4155 u38 38) u78 78) u102 102),(R Z7685 u116 116),(R u1 Z37 1)⟩,⟨Z937,(R (R (R Z5247 u20 20) u93 93) u96 96),Z937,Z937⟩,⟨Z2168,(R (R Z6178 u82 82) u88 88),Z2168,Z2168⟩,⟨(R u44 Z3091 44),Z7012,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4764 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1256 u26 26),Z5495,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z6362 u88 88),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3318,(R Z7167 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z437 65),(R Z4893 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5796 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6580,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,(R (R Z7287 u82 82) u116 116),Z3578,Z3578⟩⟩,⟨⟨(R Z616 u108 108),(R Z5035 u126 126),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z2002,Z5996,Z2002,Z2002⟩,⟨Z2880,(R (R Z6761 u82 82) u116 116),Z2880,Z2880⟩,⟨Z3774,(R (R Z7509 u88 88) u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4334 u38 38) u102 102),Z7768,(R u1 Z89 1)⟩,⟨Z967,(R (R (R Z5282 u20 20) u38 38) u102 102),Z967,Z967⟩,⟨(R u44 Z2191 44),(R Z6212 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3162 127),(R Z7047 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4802 u96 96),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u90 Z1330 90),(R (R Z5621 u38 38) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6410,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3378,(R (R Z7195 u82 82) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z483 u26 26),(R Z4922 u20 20),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5812 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2713 49),(R Z6620 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3633,Z7333,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5058 u20 20) u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6035 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),(R Z6865 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3832,(R (R Z7539 u88 88) u104 104),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4596 u38 38) u102 102),Z141,Z141⟩,⟨Z1065,(R (R Z5309 u20 20) u126 126),Z1065,Z1065⟩,⟨(R u44 Z2261 44),Z6248,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3242 63),(R Z7079 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z353,(R Z4837 u126 126),Z353,Z353⟩,⟨Z1376,(R Z5694 u93 93),Z1376,Z1376⟩,⟨(R u113 Z2530 113),Z6456,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z7217 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4957 u38 38) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1787 u36 36),Z5841,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6691 u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3684,(R (R Z7408 u88 88) u116 116),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5146 u78 78) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2116,Z6106,Z2116,Z2116⟩,⟨(R u90 Z3001 90),(R Z6898 u116 116),(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3881,(R (R Z7564 u88 88) u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4061,Z7652,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5216 u20 20),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2146,(R Z6158 u116 116),Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z4742 u38 38) u102 102),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1181,(R (R Z5463 u96 96) u126 126),Z1181,Z1181⟩,⟨Z2351,Z6300,Z2351,Z2351⟩,⟨(R u63 Z3268 63),Z7137,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4872 u38 38) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1434 90),(R Z5748 u96 96),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2572 113),(R Z6559 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3543,(R Z7264 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u44 Z584 44),(R Z5009 u96 96),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1896 u38 38),(R Z5887 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6728 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3738,(R Z7492 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4218 u20 20) u38 38) u102 102),Z7746,(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R (R Z5260 u20 20) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2172,(R Z6186 u82 82),Z2172,Z2172⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7020 u104 104),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4771 u20 20),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1265 90),Z5504,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6373 u88 88) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,Z7172,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z447 65),Z4901,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5800 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2652,(R Z6591 u116 116),Z2652,Z2652⟩,⟨Z3593,(R Z7292 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z630 15),Z5040,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2019,(R Z6017 u116 116),Z2019,Z2019⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6796 u88 88),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3797,(R Z7523 u88 88),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4360,(R Z7780 u104 104),(R u1 Z100 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5289 u20 20),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z2238 u108 108),(R (R Z6223 u82 82) u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3188,(R Z7052 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z308 15),Z4809,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,Z5626,Z1343,Z1343⟩,⟨(R u49 Z2509 49),Z6416,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R Z7201 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z489,(R (R (R Z4928 u20 20) u38 38) u102 102),Z489,Z489⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5816 u38 38) u102 102) u126 126),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2732 113),(R Z6632 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3641,Z7361,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5069 u20 20) u78 78),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2083,(R Z6046 u88 88),Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R Z6878 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3848,(R Z7545 u88 88),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4610 u38 38) u102 102),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1112 86),(R Z5432 u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2295,Z6262,Z2295,Z2295⟩,⟨(R u127 Z3250 127),(R Z7085 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z359,(R Z4843 u93 93),Z359,Z359⟩,⟨Z1389,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1389,Z1389⟩,⟨(R u113 Z2534 113),(R Z6482 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R Z7226 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z543 79),Z4963,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u100 Z1797 100),(R Z5846 u126 126),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u86 Z2792 86),Z6696,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3690,Z7424,Z3690,Z3690⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5160 u38 38) u78 78) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2125,(R Z6114 u88 88),Z2125,Z2125⟩,⟨(R u90 Z3011 90),(R (R Z6903 u82 82) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩,⟨Z3886,Z7577,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3998,(R Z7614 u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R Z5166 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2135,Z6130,Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z6911 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z173,Z4657,Z173,Z173⟩,⟨Z1132,(R (R (R Z5445 u38 38) u93 93) u102 102),Z1132,Z1132⟩,⟨Z2328,Z6272,Z2328,Z2328⟩,⟨(R u127 Z3255 127),(R Z7093 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z372,(R Z4851 u96 96),Z372,Z372⟩,⟨Z1400,(R (R (R (R Z5724 u38 38) u96 96) u102 102) u126 126),Z1400,Z1400⟩,⟨Z2541,Z6536,Z2541,Z2541⟩,⟨Z3493,(R Z7236 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z555 79),Z4984,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1808,Z5855,Z1808,Z1808⟩,⟨(R u63 Z2815 63),(R Z6704 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3699,Z7451,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4080 u96 96),(R Z7664 u116 116),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5236 u20 20) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2151 44),Z6164,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3075,(R Z6975 u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z200 1),Z4749,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5477 u38 38) u102 102),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2364,Z6328,Z2364,Z2364⟩,⟨(R u63 Z3273 63),Z7151,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z406,Z4883,Z406,Z406⟩,⟨Z1464,(R (R Z5789 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2595 49),Z6566,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3553,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3553,Z3553⟩⟩,⟨⟨Z602,(R (R Z5023 u38 38) u102 102),Z602,Z602⟩,⟨(R Z1919 u102 102),Z5968,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2869,(R Z6745 u116 116),Z2869,Z2869⟩,⟨Z3759,(R Z7499 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4242 u20 20),(R Z7753 u104 104),(R u65 Z62 65)⟩,⟨Z952,(R (R Z5266 u20 20) u96 96),Z952,Z952⟩,⟨(R Z2183 u108 108),(R Z6200 u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7037 u82 82),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z258,(R Z4778 u20 20),Z258,Z258⟩,⟨(R u90 Z1317 90),(R (R (R Z5589 u38 38) u93 93) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6388 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,(R (R Z7181 u82 82) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z459,(R (R Z4910 u78 78) u96 96),Z459,Z459⟩,⟨(R Z1630 u30 30),(R (R Z5805 u38 38) u102 102),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6598,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3615,(R Z7312 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z689,Z5049,Z689,Z689⟩,⟨(R Z2028 u104 104),Z6023,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6805 u88 88),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨Z3813,(R Z7529 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4519 u38 38) u96 96) u102 102),(R Z7829 u104 104),(R u65 Z117 65)⟩,⟨Z1023,(R Z5296 u20 20),Z1023,Z1023⟩,⟨(R u44 Z2246 44),(R Z6231 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3202 u30 30),Z7066,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4827 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1356,(R (R Z5661 u93 93) u96 96),Z1356,Z1356⟩,⟨(R u49 Z2518 49),(R Z6438 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3432,(R (R Z7207 u82 82) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u90 Z505 90),(R Z4933 u20 20),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u100 Z1752 100),Z5826,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2745 113),(R Z6662 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3649,Z7375,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z744 79),(R Z5095 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2107,Z6079,Z2107,Z2107⟩,⟨Z2977,(R Z6884 u82 82),Z2977,Z2977⟩,⟨Z3866,(R (R Z7551 u88 88) u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4006 u96 96),(R Z7630 u116 116),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),(R Z5181 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z2139 44),Z6140,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3045 127),(R Z6916 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z178,Z4704,Z178,Z178⟩,⟨Z1154,(R Z5451 u93 93),Z1154,Z1154⟩,⟨Z2339,(R Z6283 u116 116),Z2339,Z2339⟩,⟨(R u127 Z3259 127),Z7117,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z376,(R Z4856 u96 96),Z376,Z376⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5734 u96 96),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2545 49),Z6546,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3500,(R Z7251 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z565,(R (R (R Z4993 u38 38) u93 93) u102 102),Z565,Z565⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5860,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u127 Z2837 127),Z6710,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3725,Z7466,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4088 u38 38) u102 102),(R (R Z7670 u104 104) u116 116),(R u65 Z34 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5244 u20 20),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2155,(R Z6172 u82 82),Z2155,Z2155⟩,⟨Z3086,(R Z6998 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4757 u78 78) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,Z5484,Z1235,Z1235⟩,⟨(R (R Z2395 u102 102) u126 126),Z6346,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3298 127),(R Z7157 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4890,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1470 u30 30),(R (R Z5793 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2610 49),(R Z6576 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3561,(R (R Z7280 u82 82) u116 116),Z3561,Z3561⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z5027 u38 38) u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1977,Z5990,Z1977,Z1977⟩,⟨Z2875,(R (R Z6750 u82 82) u88 88),Z2875,Z2875⟩,⟨Z3764,(R Z7504 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4327 u96 96),Z7765,(R u65 Z68 65)⟩,⟨Z964,(R (R (R Z5279 u20 20) u38 38) u102 102),Z964,Z964⟩,⟨Z2187,(R (R Z6207 u82 82) u104 104),Z2187,Z2187⟩,⟨(R u63 Z3128 63),(R Z7044 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4783 u20 20) u126 126),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1324 90),(R Z5606 u96 96),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2465 44),(R Z6395 u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3373,(R (R Z7188 u82 82) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z480 u26 26),(R Z4917 u78 78),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5809 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2705 49),Z6608,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3619,(R Z7318 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R Z695 u30 30),(R Z5053 u126 126),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2040,Z6031,Z2040,Z2040⟩,⟨(R u49 Z2921 49),Z6819,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3826,(R (R Z7536 u88 88) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4590 u38 38) u102 102),(R Z7850 u116 116),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R Z5304 u20 20),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2254 44),Z6242,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3237 63),Z7074,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4834,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,(R (R (R Z5677 u38 38) u93 93) u102 102),Z1369,Z1369⟩,⟨(R u113 Z2527 113),Z6446,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z517 15),Z4953,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1782,Z5833,Z1782,Z1782⟩,⟨Z2764,Z6668,Z2764,Z2764⟩,⟨Z3666,(R Z7403 u88 88),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5118 u38 38) u78 78) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2112,(R Z6092 u116 116),Z2112,Z2112⟩,⟨(R Z2991 u26 26),Z6893,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3875,(R (R Z7561 u88 88) u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4046 u126 126),(R Z7649 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z791 79),(R (R Z5211 u20 20) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2143,Z6148,Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z6949 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u100 Z183 100),Z4738,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1177 u88 88),(R Z5458 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2345,Z6290,Z2345,Z2345⟩,⟨(R u63 Z3265 63),(R Z7134 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z380,(R (R Z4869 u38 38) u102 102),Z380,Z380⟩,⟨Z1428,(R Z5740 u96 96),Z1428,Z1428⟩,⟨(R u49 Z2549 49),Z6556,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,(R Z7256 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z579,(R Z5005 u96 96),Z579,Z579⟩,⟨Z1871,(R Z5868 u126 126),Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6719,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3732,Z7485,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4194 u20 20),Z7687,(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R (R (R (R Z5249 u20 20) u38 38) u93 93) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2169,(R (R Z6179 u82 82) u88 88),Z2169,Z2169⟩,⟨Z3093,(R Z7013 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z232 65),(R Z4765 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1259 u26 26),Z5496,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z6363 u88 88),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3319,Z7169,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z440 65),Z4898,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5797 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6587,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3585,(R Z7289 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R Z617 u108 108),Z5036,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z2003,Z6007,Z2003,Z2003⟩,⟨Z2881,(R Z6779 u88 88),Z2881,Z2881⟩,⟨Z3793,(R Z7510 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4336 u38 38) u102 102),(R Z7769 u104 104),(R u1 Z90 1)⟩,⟨Z969,(R (R (R Z5283 u20 20) u38 38) u102 102),Z969,Z969⟩,⟨Z2229,(R Z6219 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R Z7049 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z300,(R (R Z4804 u38 38) u102 102),Z300,Z300⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z5622 u38 38) u102 102),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6412,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3380,(R Z7198 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R Z484 u26 26),(R Z4924 u20 20),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5813 u38 38) u102 102) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6622,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3635,(R Z7355 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5062 u20 20) u78 78) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6036 u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z6866 u104 104) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3842,(R Z7542 u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4598 u38 38) u102 102),Z146,Z146⟩,⟨(R Z1075 u93 93),(R Z5310 u20 20),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6254,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3247 63),Z7080,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z354,(R (R Z4838 u93 93) u96 96),Z354,Z354⟩,⟨Z1381,(R Z5705 u93 93),Z1381,Z1381⟩,⟨(R u113 Z2531 113),Z6460,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z7221 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z529 15),Z4958,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1788 u36 36),(R Z5842 u126 126),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6692 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3686,(R Z7409 u88 88),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2119,Z6108,Z2119,Z2119⟩,⟨Z3005,Z6899,Z3005,Z3005⟩,⟨Z3882,(R (R Z7565 u88 88) u116 116),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4063,(R Z7653 u104 104),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5218 u20 20),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z2147 44),(R Z6159 u116 116),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3063 127),(R Z6957 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z188,Z4744,Z188,Z188⟩,⟨Z1190,(R (R Z5473 u38 38) u102 102),Z1190,Z1190⟩,⟨Z2352,Z6310,Z2352,Z2352⟩,⟨(R u63 Z3269 63),Z7143,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4873 u38 38) u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1435 90),(R (R Z5749 u96 96) u126 126),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2573 113),(R Z6560 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3546,(R (R Z7269 u82 82) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u44 Z585 44),(R Z5010 u96 96),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1911,Z5915,Z1911,Z1911⟩,⟨Z2855,(R Z6731 u82 82),Z2855,Z2855⟩,⟨Z3739,(R Z7493 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4219 u20 20) u38 38) u102 102),(R Z7748 u104 104),(R u1 Z42 1)⟩,⟨Z948,(R (R Z5261 u20 20) u96 96),Z948,Z948⟩,⟨Z2179,(R Z6194 u82 82),Z2179,Z2179⟩,⟨(R Z3119 u116 116),(R Z7031 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4772 u20 20) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1271 90),(R Z5505 u126 126),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6374 u88 88) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,(R (R Z7174 u82 82) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z449 65),(R Z4902 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5801 u38 38) u102 102) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2658,(R Z6592 u116 116),Z2658,Z2658⟩,⟨Z3595,(R Z7293 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z657 79),Z5043,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2022,(R Z6018 u116 116),Z2022,Z2022⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6799 u88 88) u104 104),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3799,(R (R Z7524 u88 88) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4434 u38 38) u102 102),Z7796,(R u1 Z101 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z5290 u20 20),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z2240 u108 108),(R (R Z6224 u82 82) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3194,(R Z7054 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z309 15),Z4810,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1345,Z5630,Z1345,Z1345⟩,⟨(R u49 Z2510 49),Z6420,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,(R (R Z7202 u82 82) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u90 Z495 90),(R Z4929 u20 20),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5817,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),(R Z6638 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3642,Z7362,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5070 u20 20) u78 78),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2095,Z6062,Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z6880,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3849,(R (R Z7546 u88 88) u104 104),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4614 u38 38) u102 102),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5434 u38 38) u102 102),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2300,Z6264,Z2300,Z2300⟩,⟨(R u127 Z3251 127),(R Z7087 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z365,(R Z4845 u93 93),Z365,Z365⟩,⟨Z1390,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1390,Z1390⟩,⟨(R u113 Z2536 113),(R Z6483 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,(R Z7228 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z544 79),Z4964,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u100 Z1798 100),Z5847,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2800 u102 102) u126 126),Z6698,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3691,Z7426,Z3691,Z3691⟩⟩,⟨⟨Z758,(R (R (R Z5161 u38 38) u78 78) u102 102),Z758,Z758⟩,⟨Z2130,(R Z6116 u88 88),Z2130,Z2130⟩,⟨(R Z3012 u126 126),(R Z6905 u82 82),(R Z3012 u126 126),(R Z3012 u126 126)⟩,⟨(R (R Z3939 u38 38) u102 102),(R Z7594 u116 116),(R (R Z3939 u38 38) u102 102),(R (R Z3939 u38 38) u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R (R Z7615 u104 104) u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R Z5170 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2136,Z6132,Z2136,Z2136⟩,⟨(R u63 Z3031 63),(R Z6913 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u100 Z174 100),Z4658,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1135,(R Z5447 u93 93),Z1135,Z1135⟩,⟨Z2329,Z6278,Z2329,Z2329⟩,⟨(R u127 Z3256 127),(R Z7094 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z373,(R Z4852 u96 96),Z373,Z373⟩,⟨Z1401,(R Z5726 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2542 49),Z6538,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,(R Z7237 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z556 79),Z4988,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1817,Z5857,Z1817,Z1817⟩,⟨(R u63 Z2824 63),(R Z6706 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3701,Z7453,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4085 u38 38) u102 102),Z7665,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5238 u20 20) u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z2152 44),Z6166,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3079 44),Z6978,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4750 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z5478 u38 38) u102 102),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2367,Z6334,Z2367,Z2367⟩,⟨(R u63 Z3274 63),(R Z7154 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4886,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1465,(R (R Z5790 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2596 49),Z6567,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3555,(R (R Z7276 u82 82) u104 104),Z3555,Z3555⟩⟩,⟨⟨Z605,(R (R Z5024 u38 38) u102 102),Z605,Z605⟩,⟨(R Z1920 u102 102),Z5970,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2870,Z6746,Z2870,Z2870⟩,⟨Z3761,(R Z7500 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4246 u20 20),(R Z7756 u116 116),(R u65 Z63 65)⟩,⟨Z960,(R (R (R Z5267 u20 20) u96 96) u126 126),Z960,Z960⟩,⟨(R Z2184 u108 108),(R Z6202 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3125 63),(R Z7038 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4780 u20 20),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1318 90),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6390 u88 88) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,(R Z7182 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z460,(R (R (R Z4912 u38 38) u78 78) u102 102),Z460,Z460⟩,⟨Z1631,(R (R (R Z5806 u38 38) u102 102) u126 126),Z1631,Z1631⟩,⟨(R (R Z2672 u20 20) u36 36),Z6599,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3616,(R (R Z7313 u88 88) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R Z692 u30 30),(R Z5050 u126 126),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2029,Z6026,Z2029,Z2029⟩,⟨Z2912,(R Z6815 u116 116),Z2912,Z2912⟩,⟨Z3814,(R Z7530 u88 88),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4520 u38 38) u96 96) u102 102),(R (R Z7831 u104 104) u116 116),(R u65 Z118 65)⟩,⟨Z1037,(R Z5299 u20 20),Z1037,Z1037⟩,⟨(R u44 Z2248 44),Z6234,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3203 u30 30),Z7067,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4829 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1361,(R (R (R Z5673 u38 38) u93 93) u102 102),Z1361,Z1361⟩,⟨(R u49 Z2524 49),(R Z6440 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z507 u78 78),(R Z4934 u20 20),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u100 Z1753 100),(R Z5827 u126 126),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2750,(R Z6663 u116 116),Z2750,Z2750⟩,⟨Z3661,(R Z7381 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z745 79),(R Z5098 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2108,Z6080,Z2108,Z2108⟩,⟨Z2986,(R Z6887 u88 88),Z2986,Z2986⟩,⟨Z3868,(R Z7553 u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4008 u96 96),(R Z7631 u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R Z5190 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 Z2140 44),(R Z6144 u104 104),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3049 127),(R Z6918 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z179,(R Z4733 u78 78),Z179,Z179⟩,⟨Z1167,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1167,Z1167⟩,⟨Z2342,(R Z6284 u116 116),Z2342,Z2342⟩,⟨(R u127 Z3260 127),(R Z7130 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z377,(R Z4857 u96 96),Z377,Z377⟩,⟨(R u90 Z1422 90),(R Z5735 u96 96),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2546 49),Z6547,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3505,(R Z7253 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z567,(R Z4999 u93 93),Z567,Z567⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5862 u126 126),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u127 Z2840 127),Z6713,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3726,(R Z7470 u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4153 u38 38) u78 78) u102 102),(R Z7671 u104 104),Z35⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5245 u20 20),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2156,(R Z6174 u82 82),Z2156,Z2156⟩,⟨(R u44 Z3087 44),Z6999,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4759 u38 38) u78 78) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1247,Z5491,Z1247,Z1247⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6350 u88 88),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7160 u116 116),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u1 Z426 1),Z4891,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1471 u30 30),(R (R Z5794 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2632 113),Z6578,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,(R Z7281 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R Z614 u108 108),(R (R (R Z5028 u38 38) u102 102) u126 126),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1978,Z5992,Z1978,Z1978⟩,⟨Z2877,(R Z6752 u82 82),Z2877,Z2877⟩,⟨Z3765,(R (R Z7505 u88 88) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4328 u96 96),(R Z7766 u116 116),(R u65 Z70 65)⟩,⟨Z965,(R (R (R Z5280 u20 20) u38 38) u102 102),Z965,Z965⟩,⟨(R Z2188 u108 108),(R Z6210 u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3136 63),(R Z7045 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4800,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5618 u38 38) u102 102),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2478,(R Z6398 u88 88),Z2478,Z2478⟩,⟨Z3375,(R Z7190 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z481,(R Z4918 u78 78),Z481,Z481⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5810 u38 38) u102 102) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6616,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,(R Z7319 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R Z696 u30 30),Z5054,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2050,Z6032,Z2050,Z2050⟩,⟨(R u49 Z2930 49),(R Z6822 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3829,(R Z7537 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4593 u38 38) u102 102),(R Z7852 u116 116),(R u65 Z129 65)⟩,⟨(R u86 Z1052 86),(R Z5307 u20 20),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2255 44),Z6244,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3239 63),(R Z7075 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4835,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,(R (R (R Z5678 u38 38) u93 93) u102 102),Z1370,Z1370⟩,⟨(R u113 Z2528 113),Z6448,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3454,(R (R Z7213 u82 82) u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z518 15),(R Z4954 u93 93),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1783,Z5838,Z1783,Z1783⟩,⟨(R Z2775 u22 22),Z6670,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3670,(R (R Z7404 u88 88) u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5139 u38 38) u78 78) u96 96) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2113,(R Z6102 u82 82),Z2113,Z2113⟩,⟨Z2994,(R Z6894 u104 104),Z2994,Z2994⟩,⟨Z3879,(R Z7562 u88 88),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4048 u126 126),Z7650,(R u65 Z20 65)⟩,⟨(R u79 Z793 79),(R (R (R Z5213 u20 20) u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2144,Z6155,Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4739 u93 93),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1179 u88 88),(R Z5460 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,⟨(R u63 Z3266 63),Z7135,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z390,(R (R Z4870 u38 38) u102 102),Z390,Z390⟩,⟨Z1429,(R Z5741 u96 96),Z1429,Z1429⟩,⟨(R u49 Z2550 49),(R Z6557 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3525,(R (R Z7262 u82 82) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u44 Z580 44),(R Z5006 u96 96),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1885,Z5869,Z1885,Z1885⟩,⟨(R u127 Z2849 127),Z6723,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3733,(R Z7489 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4210 u20 20) u96 96),Z7739,(R u1 Z39 1)⟩,⟨(R Z939 u20 20),(R (R Z5254 u20 20) u93 93),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2170,(R Z6182 u82 82),Z2170,Z2170⟩,⟨Z3101,Z7015,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z233 65),(R Z4766 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1260 u26 26),Z5497,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z6366 u88 88),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3320,(R Z7170 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z441 65),Z4899,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5798 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6588,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3589,(R (R Z7290 u82 82) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z621 15),Z5038,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2015,Z6015,Z2015,Z2015⟩,⟨Z2883,(R Z6793 u88 88),Z2883,Z2883⟩,⟨Z3794,(R Z7511 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4357,Z7774,(R u1 Z91 1)⟩,⟨Z1004,(R (R (R (R Z5284 u20 20) u38 38) u102 102) u126 126),Z1004,Z1004⟩,⟨(R Z2236 u108 108),(R Z6220 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3182,(R (R Z7050 u82 82) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z302 15),Z4806,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5623 u38 38) u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2504 u104 104),Z6414,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3392,(R (R Z7199 u82 82) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4925 u20 20) u93 93),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5814 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6624,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3637,(R Z7359 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z5064 u20 20) u38 38) u78 78) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2055 u36 36),Z6038,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2946 113),(R Z6867 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3843,(R (R Z7543 u88 88) u116 116),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4602 u38 38) u102 102),Z152,Z152⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z5311 u20 20) u126 126),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6256,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3248 127),Z7081,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z356,(R (R (R Z4840 u38 38) u93 93) u102 102),Z356,Z356⟩,⟨Z1382,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1382,Z1382⟩,⟨(R u113 Z2532 113),Z6470,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,(R (R Z7224 u82 82) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z531 15),Z4960,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1789 u36 36),Z5843,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6694,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3688,(R Z7410 u88 88),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5158 u38 38) u78 78) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2121,Z6110,Z2121,Z2121⟩,⟨(R u90 Z3006 90),Z6900,(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3884,(R Z7566 u88 88),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4064,(R Z7657 u116 116),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5219 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z2148 44),(R Z6160 u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3071,(R Z6958 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z194,Z4745,Z194,Z194⟩,⟨Z1191,(R (R Z5474 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2358,Z6312,Z2358,Z2358⟩,⟨(R u63 Z3270 63),Z7144,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4874 u38 38) u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1436 90),(R Z5750 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2575 113),Z6562,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3547,(R Z7271 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z586,(R (R Z5011 u96 96) u126 126),Z586,Z586⟩,⟨Z1912,Z5955,Z1912,Z1912⟩,⟨Z2859,Z6733,Z2859,Z2859⟩,⟨Z3747,(R (R Z7494 u88 88) u104 104),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4226 u20 20),(R Z7750 u104 104),(R u1 Z43 1)⟩,⟨Z949,(R (R Z5262 u20 20) u96 96),Z949,Z949⟩,⟨Z2180,(R Z6195 u82 82),Z2180,Z2180⟩,⟨(R Z3120 u108 108),Z7033,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z244,(R (R Z4773 u20 20) u96 96),Z244,Z244⟩,⟨Z1277,Z5506,Z1277,Z1277⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6375 u88 88) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,(R Z7176 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z450 65),(R Z4903 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1624,(R (R Z5802 u38 38) u102 102),Z1624,Z1624⟩,⟨(R Z2668 u36 36),Z6594,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3596,(R Z7307 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z659 79),Z5044,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2024 u104 104),(R Z6019 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6802 u88 88),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3800,(R Z7525 u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4478 u38 38) u93 93) u102 102),(R Z7799 u104 104),(R u1 Z104 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z5292 u20 20),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2241,(R Z6226 u82 82),Z2241,Z2241⟩,⟨(R Z3199 u30 30),Z7058,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z320 15),Z4811,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1349,Z5645,Z1349,Z1349⟩,⟨(R u49 Z2511 49),Z6426,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3417,(R (R Z7203 u82 82) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u90 Z499 90),(R Z4930 u20 20),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5819,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R Z6640 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,(R Z7363 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5071 u20 20) u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2096,Z6064,Z2096,Z2096⟩,⟨(R u113 Z2958 113),(R Z6881 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3854,(R (R Z7548 u88 88) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4615 u38 38) u102 102),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5439,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2318,(R Z6266 u104 104),Z2318,Z2318⟩,⟨(R u127 Z3252 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z366,(R Z4846 u93 93),Z366,Z366⟩,⟨Z1392,(R (R (R Z5721 u38 38) u96 96) u102 102),Z1392,Z1392⟩,⟨(R u113 Z2537 113),Z6490,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R (R Z7231 u82 82) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z545 79),(R Z4965 u126 126),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u100 Z1799 100),Z5848,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2806,Z6700,Z2806,Z2806⟩,⟨Z3694,Z7433,Z3694,Z3694⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5162 u38 38) u78 78) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2131,Z6118,Z2131,Z2131⟩,⟨Z3018,(R Z6907 u82 82),Z3018,Z3018⟩,⟨(R Z3982 u20 20),Z7596,(R Z3982 u20 20),(R Z3982 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4002 u93 93),(R Z7617 u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z764 15),(R Z5173 u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 Z2137 44),Z6135,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3036 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u100 Z176 100),Z4678,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1136,(R Z5448 u93 93),Z1136,Z1136⟩,⟨Z2330,Z6280,Z2330,Z2330⟩,⟨(R u127 Z3257 127),(R Z7104 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z374,(R Z4853 u96 96),Z374,Z374⟩,⟨Z1404,(R Z5730 u96 96),Z1404,Z1404⟩,⟨(R u49 Z2543 49),Z6540,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3496,(R Z7249 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z557 79),Z4989,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1848 100),Z5858,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2826 63),(R Z6707 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3703,(R Z7454 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4086 u38 38) u102 102),(R Z7667 u104 104),(R u65 Z30 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5239 u20 20),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2153,Z6168,Z2153,Z2153⟩,⟨Z3080,Z6981,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4751 u20 20) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5479 u38 38) u102 102),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R Z2369 u38 38),Z6336,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3295 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4887,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1468 u30 30),(R (R Z5791 u38 38) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2597 49),Z6568,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3559,(R (R Z7277 u82 82) u104 104),Z3559,Z3559⟩⟩,⟨⟨Z608,(R (R Z5025 u38 38) u102 102),Z608,Z608⟩,⟨(R Z1922 u102 102),Z5978,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2871,Z6747,Z2871,Z2871⟩,⟨Z3762,(R Z7502 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4325 u96 96),Z7758,(R u65 Z65 65)⟩,⟨Z961,(R (R (R Z5277 u20 20) u38 38) u102 102),Z961,Z961⟩,⟨(R Z2185 u108 108),(R Z6204 u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3126 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4781 u20 20),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5600 u96 96),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6391 u88 88) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,(R Z7184 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z470,(R Z4913 u78 78),Z470,Z470⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5807 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6600,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3617,(R Z7314 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z693,Z5051,Z693,Z693⟩,⟨Z2038,Z6027,Z2038,Z2038⟩,⟨(R u49 Z2914 49),Z6816,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3817,(R Z7531 u88 88),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4522 u96 96),(R Z7832 u104 104),(R u65 Z126 65)⟩,⟨(R Z1045 u22 22),(R Z5300 u20 20),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 Z2249 44),(R Z6238 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3232 63),(R Z7068 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4831,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,(R (R (R Z5674 u38 38) u93 93) u102 102),Z1364,Z1364⟩,⟨(R u113 Z2525 113),Z6442,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,(R (R Z7209 u82 82) u88 88),Z3437,Z3437⟩⟩,⟨⟨Z512,(R Z4935 u20 20),Z512,Z512⟩,⟨(R Z1763 u102 102),Z5828,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2753,(R Z6664 u116 116),Z2753,Z2753⟩,⟨Z3663,(R Z7399 u88 88),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z746 79),(R Z5099 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2109,(R Z6090 u116 116),Z2109,Z2109⟩,⟨(R Z2989 u26 26),Z6888,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3873,(R (R Z7554 u88 88) u116 116),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4014 u38 38) u102 102),Z7632,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),(R Z5209 u20 20),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2141,Z6146,Z2141,Z2141⟩,⟨(R u127 Z3050 127),(R Z6946 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4734 u20 20),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1168,(R Z5456 u96 96),Z1168,Z1168⟩,⟨Z2343,Z6286,Z2343,Z2343⟩,⟨(R u127 Z3261 127),Z7131,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z378,(R (R Z4858 u96 96) u126 126),Z378,Z378⟩,⟨(R u90 Z1423 90),(R Z5736 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2547 49),Z6548,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3517,(R (R Z7254 u82 82) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u44 Z569 44),(R (R (R Z5003 u38 38) u96 96) u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5864,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2841 127),(R Z6714 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3727,(R Z7472 u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4154 u38 38) u78 78) u102 102),(R Z7672 u104 104),(R u1 Z36 1)⟩,⟨Z917,(R (R Z5246 u20 20) u126 126),Z917,Z917⟩,⟨Z2167,(R (R Z6177 u82 82) u88 88),Z2167,Z2167⟩,⟨(R u44 Z3088 44),Z7007,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4762 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R Z5493 u126 126),Z1254,Z1254⟩,⟨(R (R Z2397 u78 78) u126 126),(R Z6354 u88 88),(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨Z3317,Z7162,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z434 65),Z4892,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,(R (R (R Z5795 u38 38) u102 102) u126 126),Z1553,Z1553⟩,⟨(R u113 Z2633 113),Z6579,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3575,(R Z7282 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R Z615 u108 108),Z5030,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z2001,Z5994,Z2001,Z2001⟩,⟨Z2878,(R Z6760 u82 82),Z2878,Z2878⟩,⟨Z3767,(R Z7506 u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4333 u38 38) u102 102),(R Z7767 u116 116),Z88⟩,⟨Z966,(R (R (R Z5281 u20 20) u38 38) u102 102),Z966,Z966⟩,⟨Z2189,(R Z6211 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3137 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4801 u93 93),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5619 u38 38) u102 102),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2496,(R Z6399 u88 88),Z2496,Z2496⟩,⟨Z3376,(R Z7192 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4920 u78 78) u126 126),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5811 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6619 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,Z7331,Z3632,Z3632⟩⟩,⟨⟨(R Z697 u30 30),(R Z5055 u126 126),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6034 u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2932 49),(R Z6860 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3830,(R Z7538 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4594 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1053 86),(R Z5308 u20 20),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2258 44),Z6246,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3241 63),Z7078,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4836,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,(R Z5685 u93 93),Z1375,Z1375⟩,⟨(R u113 Z2529 113),Z6454,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R (R Z7214 u82 82) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z519 15),(R Z4955 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1786 u36 36),Z5839,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6672,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3680,(R Z7407 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5144 u78 78) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2115,(R Z6104 u82 82),Z2115,Z2115⟩,⟨(R u90 Z2995 90),Z6897,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3880,(R Z7563 u88 88),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4054 u20 20),Z7651,(R u65 Z21 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z5215 u20 20),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2145,Z6156,Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z6955 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4740 u96 96),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1180 u88 88),(R Z5462 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2348,Z6298,Z2348,Z2348⟩,⟨(R u63 Z3267 63),Z7136,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4871 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1430,(R Z5747 u96 96),Z1430,Z1430⟩,⟨(R u49 Z2551 49),(R Z6558 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3536,(R Z7263 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u44 Z581 44),(R Z5008 u96 96),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1894 u38 38),(R Z5872 u126 126),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),Z6727,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3735,(R Z7491 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4217 u20 20) u38 38) u102 102),(R Z7745 u116 116),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R (R (R (R Z5259 u20 20) u38 38) u96 96) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2171,(R Z6184 u82 82),Z2171,Z2171⟩,⟨Z3110,(R Z7018 u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z237 65),(R Z4769 u20 20),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1264 90),Z5503,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2401,(R Z6368 u88 88),Z2401,Z2401⟩,⟨Z3323,(R Z7171 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z446 65),(R Z4900 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5799 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2645 u116 116),(R Z6590 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3591,(R (R Z7291 u82 82) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z622 15),Z5039,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2016,Z6016,Z2016,Z2016⟩,⟨Z2884,(R Z6794 u88 88),Z2884,Z2884⟩,⟨Z3795,(R Z7522 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4359,(R Z7778 u104 104),(R u1 Z92 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5285 u20 20),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2237 u108 108),(R (R Z6222 u82 82) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3185,(R Z7051 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z305 15),Z4807,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1341,(R (R (R Z5624 u38 38) u102 102) u126 126),Z1341,Z1341⟩,⟨(R (R Z2505 u104 104) u108 108),Z6415,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3395,(R Z7200 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4926 u20 20) u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1712,(R (R (R Z5815 u38 38) u102 102) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z6628,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3639,Z7360,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5067 u20 20) u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6040,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),(R Z6871 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3847,(R Z7544 u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4606 u38 38) u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z5312 u20 20) u126 126),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6260,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u127 Z3249 127),(R Z7083 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z357,(R Z4842 u93 93),Z357,Z357⟩,⟨Z1388,(R (R (R Z5718 u38 38) u96 96) u102 102),Z1388,Z1388⟩,⟨(R u113 Z2533 113),Z6478,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3463,(R Z7225 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z539 79),Z4962,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u100 Z1796 100),Z5845,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u86 Z2783 86),Z6695,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3689,Z7419,Z3689,Z3689⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5159 u38 38) u78 78) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2122,Z6112,Z2122,Z2122⟩,⟨(R u90 Z3007 90),(R Z6901 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩,⟨Z3885,Z7568,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4077 u96 96),Z7658,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5220 u20 20),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z2149 44),Z6162,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3073,Z6970,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z195 1),Z4747,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1192,(R (R Z5475 u38 38) u102 102),Z1192,Z1192⟩,⟨Z2360,Z6316,Z2360,Z2360⟩,⟨(R u63 Z3271 63),Z7148,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z4875 u38 38) u102 102) u126 126),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1440,(R (R Z5751 u96 96) u126 126),Z1440,Z1440⟩,⟨(R (R Z2593 u82 82) u116 116),Z6563,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3550,(R (R Z7272 u82 82) u104 104),Z3550,Z3550⟩⟩,⟨⟨Z593,(R (R Z5021 u38 38) u102 102),Z593,Z593⟩,⟨Z1913,(R Z5962 u82 82),Z1913,Z1913⟩,⟨Z2860,(R Z6734 u88 88),Z2860,Z2860⟩,⟨Z3756,(R Z7497 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4230 u20 20),(R (R Z7751 u104 104) u116 116),(R u1 Z44 1)⟩,⟨Z950,(R (R Z5264 u20 20) u96 96),Z950,Z950⟩,⟨Z2181,(R Z6196 u82 82),Z2181,Z2181⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7035 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z247,(R (R (R Z4775 u20 20) u38 38) u102 102),Z247,Z247⟩,⟨(R Z1287 u93 93),(R Z5507 u126 126),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6378 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,(R Z7178 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4904 u20 20) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1628 u30 30),(R (R Z5803 u38 38) u102 102),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2669 u20 20),Z6595,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3613,(R Z7308 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z5045,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z2025 u104 104),(R Z6020 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6803 u88 88) u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3810,(R Z7527 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4517 u38 38) u96 96) u102 102),(R Z7816 u116 116),(R u65 Z115 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5294 u20 20),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u44 Z2243 44),(R Z6227 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3200 u30 30),Z7060,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4812 u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1350,Z5650,Z1350,Z1350⟩,⟨(R u49 Z2514 49),Z6434,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,(R (R Z7205 u82 82) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z500,(R Z4931 u20 20),Z500,Z500⟩,⟨(R Z1736 u36 36),Z5824,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2739 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3645,Z7368,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5091 u78 78) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2104,Z6067,Z2104,Z2104⟩,⟨Z2961,(R Z6882 u116 116),Z2961,Z2961⟩,⟨Z3861,(R (R (R Z7549 u88 88) u104 104) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R (R Z4618 u38 38) u102 102) u126 126),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1129,Z5440,Z1129,Z1129⟩,⟨Z2319,(R Z6268 u104 104),Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R Z7091 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z367,(R Z4847 u93 93),Z367,Z367⟩,⟨Z1393,(R (R (R Z5722 u38 38) u96 96) u102 102),Z1393,Z1393⟩,⟨(R u113 Z2538 113),Z6492,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,(R Z7232 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z550 79),(R Z4980 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u100 Z1800 100),Z5850,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2811 63),(R Z6702 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3696,Z7445,Z3696,Z3696⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5163 u38 38) u78 78) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2133,Z6120,Z2133,Z2133⟩,⟨(R u63 Z3019 63),(R Z6909 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3990,Z7604,Z3990,Z3990⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28176 ok28176)
