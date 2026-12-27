import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s24201 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117660629778496) (lf 90117) (lf 90117)) (node (lf 133053390676114) (lf 13556596756) (lf 133053390676114) (lf 133053390676114)) (node (lf 1108007568553853078) (lf 103361341489212) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 115457138689183988937637950)) (node (node (lf 385039) (lf 14966161428) (lf 385039) (lf 385039)) (node (lf 106115557187741) (lf 909828284765110308) (lf 106115557187741) (lf 106115557187741)) (lf 7852564549) (lf 3359035)) (node (node (lf 121506572230797) (lf 1004418178778546244) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333745221) (lf 115460130095146) (lf 57730333745221) (lf 57730333745221)) (lf 68727060930605) (lf 100066027552796)) (node (node (lf 12416524455) (lf 114358605185036) (lf 12416524455) (lf 12416524455)) (node (lf 663625) (lf 120960238452816) (lf 663625) (lf 663625)) (lf 16712130775) (lf 113261241024556))) (node (node (node (lf 4630683653) (lf 131955623329876) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651826838) (lf 1044942872669356052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 945863679793578052) (lf 121510733439131) (lf 121510733439131)) (lf 8658067577)) (node (node (lf 5570207763) (lf 1099000915765919782) (lf 5570207763) (lf 5570207763)) (node (lf 516151) (lf 107758045659172) (lf 516151) (lf 516151)) (lf 16040911047) (lf 3342661)) (node (node (lf 1319067) (lf 122609103208522) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 114361155321906) (lf 120410416439435) (lf 120410416439435)) (lf 1974385) (lf 6420241649148895789096)) (node (node (lf 102815948431499) (lf 7674692288364302270476) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361361107) (lf 15570141288) (lf 133605361361107) (lf 133605361361107)) (lf 136905775456441) (lf 138550143057966))) (node (node (node (lf 1384583) (lf 860285394758287372) (lf 1384583) (lf 1384583)) (node (lf 16711622825) (lf 1098993765584617492) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766869) (lf 936859780415881290) (lf 139103053766869) (lf 139103053766869)) (lf 3293443)) (node (node (lf 1237127) (lf 14966931530) (lf 1237127) (lf 1237127)) (node (lf 1153027620231151776) (lf 134148203937828) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 136905372803303) (lf 3514795)) (node (node (lf 532513) (lf 122610311200856) (lf 532513) (lf 532513)) (node (lf 7315480589) (lf 134152767569976) (lf 7315480589) (lf 7315480589)) (lf 16577896691) (lf 105564391079976)) (node (node (lf 59926403964941) (lf 8560199054298754662412) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995624981) (lf 7748542339243313807416) (lf 51132995624981) (lf 51132995624981)) (lf 16980599019) (lf 109964048269376))) (node (node (node (lf 11476885643) (lf 105014769303572) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150620029082) (lf 11945787428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1594336947366314084) (lf 9003002015344788996178) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3309861)) (node (node (lf 12550643867) (lf 1004411580500721714) (lf 12550643867) (lf 12550643867)) (node (lf 113812943986823) (lf 134151559610406) (lf 113812943986823) (lf 113812943986823)) (lf 8855486620552901755048) (lf 3342709)) (node (node (lf 96218610196615) (lf 891789696731217932) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967751) (lf 120959433146436) (lf 131405666967751) (lf 131405666967751)) (lf 139104933028083) (lf 113261241024556)) (node (node (lf 131403384938639) (lf 294932) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319301) (lf 8560172059089269456956) (lf 134704470319301) (lf 134704470319301)) (lf 139105067245757) (lf 138552693194836)))) (node (node (node (node (lf 1161938600137375748) (lf 116561655005256) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 65424633258023) (lf 14764703764) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882121) (lf 1044938474891575356) (lf 66526426882121) (lf 66526426882121)) (lf 2105567)) (node (node (lf 11745222791) (lf 1564708) (lf 11745222791) (lf 11745222791)) (node (lf 139100906021021) (lf 990893079265738788) (lf 139100906021021) (lf 139100906021021)) (lf 15638241477) (lf 3350935)) (node (node (lf 121508719763613) (lf 122608700719172) (lf 121508719763613) (lf 121508719763613)) (node (lf 13490512069) (lf 11409391658) (lf 13490512069) (lf 13490512069)) (lf 7584211023) (lf 116558702215196)) (node (node (lf 127555698237606) (lf 127552744914956) (lf 127555698237606) (lf 127555698237606)) (node (lf 14027440328) (lf 14093582418) (lf 14027440328) (lf 14027440328)) (lf 16577781975) (lf 9298122878036193493036))) (node (node (node (lf 13221601413) (lf 131955757547606) (lf 13221601413) (lf 13221601413)) (node (lf 66524816023607) (lf 1044943972181000212) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407790235) (lf 990899676335767620) (lf 138003407790235) (lf 138003407790235)) (lf 8658034753)) (node (node (lf 12013756563) (lf 1004410480452206634) (lf 12013756563) (lf 12013756563)) (node (lf 1564855) (lf 1098986069003108388) (lf 1564855) (lf 1564855)) (lf 15503777959) (lf 3293511)) (node (node (lf 1826977) (lf 1004418179583852624) (lf 1826977) (lf 1826977)) (node (lf 128656686538890) (lf 127555295051826) (lf 128656686538890) (lf 128656686538890)) (lf 132507192074449) (lf 95668786282536)) (node (node (lf 129204361715851) (lf 846753703007846412) (lf 129204361715851) (lf 129204361715851)) (node (lf 1089990970954121427) (lf 8560280139982768406578) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 141303956185273) (lf 102266795671606))) (node (node (node (lf 1646761) (lf 909832137485139980) (lf 1646761) (lf 1646761)) (node (lf 94905178124558541550600218) (lf 1044956066809085972) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297944788) (lf 1098989367538155594) (lf 138553297944788) (lf 138553297944788)) (lf 3490065)) (node (node (lf 14429642899) (lf 1564760) (lf 14429642899) (lf 14429642899)) (node (lf 125908377215173) (lf 93469628776486) (lf 125908377215173) (lf 125908377215173)) (lf 136904835915945) (lf 3342691)) (node (node (lf 1315106069726691365) (lf 1044956072647655516) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 7315628113) (lf 114361826410556) (lf 7315628113) (lf 7315628113)) (lf 16577880275) (lf 113260972589096)) (node (node (lf 59927477723149) (lf 8117504218126684389388) (lf 59927477723149) (lf 59927477723149)) (node (lf 51133264076869) (lf 8560235107285029503032) (lf 51133264076869) (lf 51133264076869)) (lf 16846315707) (lf 138551351017536))) (node (node (node (lf 3020136461) (lf 105015708942356) (lf 3020136461) (lf 3020136461)) (node (lf 35738222026797) (lf 13288128548) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925351) (lf 1098999263142838360) (lf 1925351) (lf 1925351)) (lf 3162411)) (node (node (lf 12550627467) (lf 945860937054306354) (lf 12550627467) (lf 12550627467)) (node (lf 1035941177416278150) (lf 828753598149492774) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1925227) (lf 3187075)) (node (node (lf 127005338427527) (lf 6789149493632830849036) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405532717199) (lf 114362497499206) (lf 131405532717199) (lf 131405532717199)) (lf 139104933028053) (lf 131952938975276)) (node (node (lf 1071961176664227982) (lf 115454224138260) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134154714497220) (lf 8560181066288524214332) (lf 134154714497220) (lf 134154714497220)) (lf 141304224522429) (lf 1966192)))) (node (node (node (node (lf 1138823) (lf 138551887888456) (lf 1138823) (lf 1138823)) (node (lf 135802102669491) (lf 1044936275599491092) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691900403601495457864) (lf 7674755369545411149892) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2056383)) (node (node (lf 149535728975884) (lf 122609505796132) (lf 149535728975884) (lf 149535728975884)) (node (lf 139100905906333) (lf 882808885621522468) (lf 139100905906333) (lf 139100905906333)) (lf 7449944167) (lf 3473729)) (node (node (lf 990895282853224602) (lf 1004418178912763974) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 128107132035269) (lf 909820589123387434) (lf 128107132035269) (lf 128107132035269)) (lf 16175194319) (lf 109961632350236)) (node (node (lf 58827831877675) (lf 7453313345080875483148) (lf 58827831877675) (lf 58827831877675)) (node (lf 16107839688) (lf 134154512400466) (lf 16107839688) (lf 16107839688)) (lf 2039929) (lf 138550008840236))) (node (node (node (lf 1237127) (lf 138553095848026) (lf 1237127) (lf 1237127)) (node (lf 1405189058262908968) (lf 990902974870536212) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1810525) (lf 9003002007648207601732) (lf 1810525) (lf 1810525)) (lf 17249050817)) (node (node (lf 1243008891726479364) (lf 12819251250) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11806492703664705601592) (lf 990902974870536228) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 66528037642281) (lf 3342675)) (node (node (lf 1826971) (lf 1099000918584492112) (lf 1826971) (lf 1826971)) (node (lf 6241787979) (lf 108863999754296) (lf 6241787979) (lf 6241787979)) (lf 132507124957392) (lf 105564391079976)) (node (node (lf 1053944578930204810) (lf 882782498684698636) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1089990970954113170) (lf 9002857885863061717048) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 1121531563521933496) (lf 117659958689846))) (node (node (node (lf 5033271307) (lf 1004418175020449804) (lf 5033271307) (lf 5033271307)) (node (lf 103916399583387) (lf 11140382756) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 114356457766992) (lf 778331) (lf 778331)) (lf 3277077)) (node (node (lf 1515671) (lf 15571083368) (lf 1515671) (lf 1515671)) (node (lf 125357748953220) (lf 107763280150566) (lf 125357748953220) (lf 125357748953220)) (lf 136904835899593) (lf 3309929)) (node (node (lf 1368103) (lf 9395404812) (lf 1368103) (lf 1368103)) (node (lf 6241689613) (lf 127555966140476) (lf 6241689613) (lf 6241689613)) (lf 16309182643) (lf 131952670539816)) (node (node (lf 12617883788) (lf 990868890010189836) (lf 12617883788) (lf 12617883788)) (node (lf 48933972254741) (lf 990893080339775544) (lf 48933972254741) (lf 48933972254741)) (lf 9298289549712696230074) (lf 138551887888456))) (node (node (node (lf 95118293049477) (lf 122608834625556) (lf 95118293049477) (lf 95118293049477)) (node (lf 68723570860077) (lf 720932) (lf 68723570860077) (lf 68723570860077)) (lf 1876069) (lf 3457327)) (node (node (lf 1286173) (lf 1044940128856637490) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 936839987864404006) (lf 44535120453701) (lf 44535120453701)) (lf 16040943819) (lf 3539325)) (node (node (lf 1035927981128999046) (lf 7674611223571009454092) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8781650092566125297806) (lf 13288439878) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1135043461982863572) (lf 7822257251347178405932)) (node (node (lf 1378164162030886930) (lf 1044926379994693652) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 48934106587207) (lf 936852082492309564) (lf 48934106587207) (lf 48934106587207)) (lf 9445872513900345000124) (lf 7822257256844736544822)))) (node (node (node (node (lf 1409392645) (lf 119860592590926) (lf 1409392645) (lf 1409392645)) (node (lf 135801968320663) (lf 909834881834975252) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 936856480538820676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1958111)) (node (node (lf 149538950348814) (lf 1004410480183771174) (lf 149538950348814) (lf 149538950348814)) (node (lf 1135011022429847708) (lf 103361341259812) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16040927463) (lf 3178821)) (node (node (lf 270351) (lf 1099000917913403462) (lf 270351) (lf 270351)) (node (lf 1044949476249747652) (lf 990885383758381098) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16040911055) (lf 119857237147676)) (node (node (lf 10994736881380184383498) (lf 8560117989505461846028) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12470512451469814947858) (lf 16375513176) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 66527500640313) (lf 105564793733166))) (node (node (node (lf 13355835527) (lf 9298276037806919712880) (lf 13355835527) (lf 13355835527)) (node (lf 136901614297257) (lf 115454627168276) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605853) (lf 909835982286176326) (lf 68725718605853) (lf 68725718605853)) (lf 3162371)) (node (node (lf 10182981046450943836164) (lf 14966882372) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 141300197728441) (lf 114356457701412) (lf 141300197728441) (lf 141300197728441)) (lf 108807456308923179341512744) (lf 3293529)) (node (node (lf 1564815) (lf 1044950575089516626) (lf 1564815) (lf 1564815)) (node (lf 7315480645) (lf 12348751928) (lf 7315480645) (lf 7315480645)) (lf 1990771) (lf 131952670539816)) (node (node (lf 24741897609229) (lf 9002893890470824935436) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327403610195) (lf 8560172056890246201400) (lf 64327403610195) (lf 64327403610195)) (lf 8389615707) (lf 116560715481146))) (node (node (node (lf 11476770955) (lf 105012756578316) (lf 11476770955) (lf 11476770955)) (node (lf 138001260109979) (lf 882798990016725028) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 1044949470007853136) (lf 1827023) (lf 1827023)) (lf 3473695)) (node (node (lf 6107144219) (lf 860290894866645042) (lf 6107144219) (lf 6107144219)) (node (lf 47834057990151) (lf 11140792358) (lf 47834057990151) (lf 47834057990151)) (lf 132506789159081) (lf 3178869)) (node (node (lf 30239724199943) (lf 9395535884) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535523139655) (lf 111063828348996) (lf 44535523139655) (lf 44535523139655)) (lf 13724936103172250681428) (lf 100067101294636)) (node (node (lf 11142328850567594819598) (lf 990868891083964428) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 7305793462074738245692) (lf 64327672045589) (lf 64327672045589)) (lf 68726792364093) (lf 117661971955796))) (node (node (node (lf 94568470126730) (lf 12818513940) (lf 94568470126730) (lf 94568470126730)) (node (lf 68723839311901) (lf 16375513124) (lf 68723839311901) (lf 68723839311901)) (lf 7047258149) (lf 3424567)) (node (node (lf 51131384569877) (lf 1098983325056270396) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729796874311) (lf 103365502009386) (lf 57729796874311) (lf 57729796874311)) (lf 15772246187) (lf 94568469331996)) (node (node (lf 57727112241189) (lf 103363488743436) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965263) (lf 127556905664586) (lf 7583965263) (lf 7583965263)) (lf 8121147479) (lf 109962706092076)) (node (node (lf 133603213598867) (lf 12348489748) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116066455) (lf 945859281747066940) (lf 135804116066455) (lf 135804116066455)) (lf 1056879) (lf 105565599039546))))) (node (node (node (node (node (lf 155653) (lf 136352327729216) (lf 155653) (lf 155653)) (node (lf 1089973376620322962) (lf 13959299092) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798001593970114710) (lf 1098981670956761148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105595)) (node (node (lf 647183) (lf 134153237331988) (lf 647183) (lf 647183)) (node (lf 139101174472891) (lf 936849882931986468) (lf 139101174472891) (lf 139101174472891)) (lf 7852564517) (lf 3391803)) (node (node (lf 121508719730843) (lf 122608700555332) (lf 121508719730843) (lf 121508719730843)) (node (lf 57730333810761) (lf 11409227818) (lf 57730333810761) (lf 57730333810761)) (lf 7584194605) (lf 102265050841116)) (node (node (lf 128105521160359) (lf 115458116829196) (lf 128105521160359) (lf 128105521160359)) (node (lf 925777) (lf 127557308317776) (lf 925777) (lf 925777)) (lf 16712130743) (lf 116559775957036))) (node (node (node (lf 4630814725) (lf 136353669906516) (lf 4630814725) (lf 4630814725)) (node (lf 9076653868811560468630) (lf 107759387836436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 8117513256112264724548) (lf 138003542139083) (lf 138003542139083)) (lf 8658067569)) (node (node (lf 5570453523) (lf 12819185706) (lf 5570453523) (lf 5570453523)) (node (lf 516143) (lf 990899676335603748) (lf 516143) (lf 516143)) (lf 16040911015) (lf 3162439)) (node (node (lf 1319063) (lf 1004423676739420234) (lf 1319063) (lf 1319063)) (node (lf 129206509461643) (lf 115460666966066) (lf 129206509461643) (lf 129206509461643)) (lf 62129722695761) (lf 94569274638376)) (node (node (lf 129205167038635) (lf 846753701665669132) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410819158163) (lf 134155988795496) (lf 120410819158163) (lf 120410819158163)) (lf 141303956283625) (lf 7822239238048180518958))) (node (node (node (lf 1646727) (lf 860288693293219852) (lf 1646727) (lf 1646727)) (node (lf 1116998273120780456) (lf 120952453791764) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 121510733455517) (lf 945866978328461386) (lf 121510733455517) (lf 121510733455517)) (lf 3350935)) (node (node (lf 1499287) (lf 13960208464) (lf 1499287) (lf 1499287)) (node (lf 1153027620231119008) (lf 120953527566372) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 132506789404873) (lf 3162467)) (node (node (lf 1319069) (lf 12818677848) (lf 1319069) (lf 1319069)) (node (lf 6241787973) (lf 107764756545596) (lf 6241787973) (lf 6241787973)) (lf 16846332147) (lf 7600959370658021179432)) (node (node (lf 33538124849165) (lf 909804097791148044) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135158341) (lf 909828287046959160) (lf 64327135158341) (lf 64327135158341)) (lf 16980599003) (lf 116561118134336))) (node (node (node (lf 13624369291) (lf 1564692) (lf 13624369291) (lf 13624369291)) (node (lf 9224227824150619963546) (lf 12348489764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 9003056058540317540434) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 14698127515) (lf 909832140035276850) (lf 14698127515) (lf 14698127515)) (node (lf 127008023109831) (lf 6936804525309719674918) (lf 127008023109831) (lf 127008023109831)) (lf 9150634525732254580904) (lf 3252619)) (node (node (lf 127005338443943) (lf 936825693676011532) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858267791) (lf 127556503011396) (lf 114912858267791) (lf 114912858267791)) (lf 136905641320661) (lf 116559775957036)) (node (node (lf 855780147877691534) (lf 101158828146708) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206597) (lf 882808888305942588) (lf 134705007206597) (lf 134705007206597)) (lf 139105067049149) (lf 119861129461846)))) (node (node (node (node (lf 1106053) (lf 117661166649416) (lf 1106053) (lf 1106053)) (node (lf 93696104730989123407757334) (lf 15570108436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426865737) (lf 9003056046445689634876) (lf 66526426865737) (lf 66526426865737)) (lf 2105535)) (node (node (lf 13892706439) (lf 107764957872164) (lf 13892706439) (lf 13892706439)) (node (lf 106115557073053) (lf 1044936275599491108) (lf 106115557073053) (lf 106115557073053)) (lf 16443547845) (lf 3375425)) (node (node (lf 121508719730829) (lf 1098986074036666436) (lf 121508719730829) (lf 121508719730829)) (node (lf 128107132035271) (lf 134151828045866) (lf 128107132035271) (lf 128107132035271)) (lf 7584210991) (lf 1277980)) (node (node (lf 1400875) (lf 9396125708) (lf 1400875) (lf 1400875)) (node (lf 131955422773448) (lf 120960372670546) (lf 131955422773448) (lf 131955422773448)) (lf 16577781943) (lf 119858310889516))) (node (node (node (lf 1105927) (lf 136353804124246) (lf 1105927) (lf 1105927)) (node (lf 66524279136297) (lf 936859778536783892) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675162) (lf 107759388000324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8657969217)) (node (node (lf 14161240211) (lf 945860936517435434) (lf 14161240211) (lf 14161240211)) (node (lf 1564847) (lf 108857557303332) (lf 1564847) (lf 1564847)) (lf 1908841) (lf 3162451)) (node (node (lf 1269911) (lf 122609505861712) (lf 1269911) (lf 1269911)) (node (lf 128657491845258) (lf 11946262578) (lf 128657491845258) (lf 128657491845258)) (lf 141303419314385) (lf 7822203205952626606120)) (node (node (lf 837765199746654346) (lf 9002857861673805905932) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981902380739747986) (lf 7674692312553558081592) (lf 981902380739747986) (lf 981902380739747986)) (lf 1153058410315284712) (lf 105565330604086))) (node (node (node (lf 109962438164612) (lf 1004413776973873164) (lf 109962438164612) (lf 109962438164612)) (node (lf 103916399648939) (lf 120953527566356) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510666338460) (lf 1098989367538319434) (lf 121510666338460) (lf 121510666338460)) (lf 3522833)) (node (node (lf 12282159239) (lf 14765514844) (lf 12282159239) (lf 12282159239)) (node (lf 125907571875973) (lf 97867675353126) (lf 125907571875973) (lf 125907571875973)) (lf 136905372803301) (lf 3178857)) (node (node (lf 10773348923201055662084) (lf 1099005865245966440) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 6241787917) (lf 115461338054716) (lf 6241787917) (lf 6241787917)) (lf 16577880243) (lf 116559507521576)) (node (node (lf 103915460059277) (lf 8560226075896518934540) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327672078421) (lf 945857084065988664) (lf 64327672078421) (lf 64327672078421)) (lf 16846250203) (lf 116561655005256))) (node (node (node (lf 237581) (lf 107764957872148) (lf 237581) (lf 237581)) (node (lf 35738222026781) (lf 13556596772) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 134148204101720) (lf 1990887) (lf 1990887)) (lf 3244331)) (node (node (lf 14698111115) (lf 105015306551346) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575462789254) (lf 7231970444888118886438) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7315742795) (lf 3219847)) (node (node (lf 819750800968704134) (lf 93467883945996) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131405532684431) (lf 115462009143366) (lf 131405532684431) (lf 131405532684431)) (lf 136905641205973) (lf 138550008840236)) (node (node (lf 1466419) (lf 5905874964) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 909830486070214716) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139104664395965) (lf 2031736)))) (node (node (node (node (lf 1204359) (lf 9298239987019668127816) (lf 1204359) (lf 1204359)) (node (lf 101717107859607) (lf 103359999082516) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248486494280) (lf 909834882774548548) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 2023663)) (node (node (lf 1225023081257484300) (lf 127556167467044) (lf 1225023081257484300) (lf 1225023081257484300)) (node (lf 864795044787617948) (lf 936852081955274788) (lf 864795044787617948) (lf 864795044787617948)) (lf 7047274567) (lf 3506497)) (node (node (lf 990895282651873420) (lf 122608834773062) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14027399365) (lf 936842188229836842) (lf 14027399365) (lf 14027399365)) (lf 16175194287) (lf 113260167282716)) (node (node (lf 32438747488267) (lf 7674674273965792755724) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 14764703832) (lf 1728595) (lf 1728595)) (lf 66528306077785) (lf 9150666019036560490540))) (node (node (node (lf 1368199) (lf 136355548954736) (lf 1368199) (lf 1368199)) (node (lf 12953526455) (lf 111057922768916) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605909) (lf 1044942872938086468) (lf 68725718605909) (lf 68725718605909)) (lf 17249018097)) (node (node (lf 10182981046450943836164) (lf 12819300408) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 96718788228421268288241696) (lf 111057922768932) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 62129453998121) (lf 3178841)) (node (node (lf 1237135) (lf 115461539430482) (lf 1237135) (lf 1237135)) (node (lf 7315529803) (lf 111063023042616) (lf 7315529803) (lf 7315529803)) (lf 140753663541456) (lf 109962437656616)) (node (node (lf 1053944579064422538) (lf 8117450174931155845132) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1744981) (lf 7453367412465659838520) (lf 1744981) (lf 1744981)) (lf 1153058410315186360) (lf 1490998))) (node (node (node (lf 5033517067) (lf 105012756414476) (lf 5033517067) (lf 5033517067)) (node (lf 138001394393259) (lf 846767993437601828) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 1098992666073038928) (lf 778327) (lf 778327)) (lf 3293461)) (node (node (lf 1515681) (lf 1564780) (lf 1515681) (lf 1515681)) (node (lf 125358554259588) (lf 108862791794726) (lf 125358554259588) (lf 125358554259588)) (lf 136904835899561) (lf 3285391)) (node (node (lf 30239724216359) (lf 882782497342128140) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315431437) (lf 12617351228) (lf 7315431437) (lf 7315431437)) (lf 9224480056519836713138) (lf 136350717116456)) (node (node (lf 1433647) (lf 1044912086343942156) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 9003002001051137835064) (lf 64327403610133) (lf 64327403610133)) (lf 2072701) (lf 116562057658446))) (node (node (node (lf 774704907278172292) (lf 111063492804628) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 68723570860061) (lf 14764703780) (lf 68723570860061) (lf 68723570860061)) (lf 7315726437) (lf 3162419)) (node (node (lf 33537319477269) (lf 105015306715186) (lf 33537319477269) (lf 33537319477269)) (node (lf 48933166964805) (lf 8560226090190170095654) (lf 48933166964805) (lf 48933166964805)) (lf 16040943787) (lf 3383707)) (node (node (lf 1035927981531652230) (lf 8117333081340843999244) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092566125265038) (lf 114362765934666) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1117027414004498644) (lf 7896071249239915102252)) (node (node (lf 102816619585683) (lf 11408850964) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 8560226102284798001212) (lf 135804116164807) (lf 135804116164807)) (lf 1153060609606779068) (lf 105565330604086)))) (node (node (node (node (lf 2483134469) (lf 136353267253326) (lf 2483134469) (lf 2483134469)) (node (lf 7010591510958326464662) (lf 945863679390810132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 8117504248913009967172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1958079)) (node (node (lf 149538950348812) (lf 1004411579695415334) (lf 149538950348812) (lf 149538950348812)) (node (lf 1135012671898615964) (lf 891820483057057828) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 16577798375) (lf 3195205)) (node (node (lf 221199) (lf 1004417079669555274) (lf 221199) (lf 221199)) (node (lf 6107553867) (lf 101167015591986) (lf 6107553867) (lf 6107553867)) (lf 16040911023) (lf 131951865233436)) (node (node (lf 102816082665643) (lf 828739304498331660) (lf 102816082665643) (lf 102816082665643)) (node (lf 12470512453668838203410) (lf 127558113624156) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 113643749955258445950812216) (lf 109962840309806))) (node (node (node (lf 11208417415) (lf 105012755857420) (lf 11208417415) (lf 11208417415)) (node (lf 16711622839) (lf 990907372917112852) (lf 16711622839) (lf 16711622839)) (node (lf 8389369941) (lf 936859779073704010) (lf 8389369941) (lf 8389369941)) (lf 3187075)) (node (node (lf 1243039678521843716) (lf 13289119814) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 869299194305118368) (lf 115454627168292) (lf 869299194305118368) (lf 869299194305118368)) (lf 108807751456828358694338600) (lf 3391835)) (node (node (lf 8191210140627507527822) (lf 122609640243282) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5033730061) (lf 120958627840056) (lf 5033730061) (lf 5033730061)) (lf 7852679251) (lf 100066832859176)) (node (node (lf 59926403964965) (lf 891789699281633292) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972369429) (lf 882806689282687032) (lf 48933972369429) (lf 48933972369429)) (lf 8389615675) (lf 1523770))) (node (node (node (lf 13624254603) (lf 122604942622732) (lf 13624254603) (lf 13624254603)) (node (lf 138001260044443) (lf 891806189405683748) (lf 138001260044443) (lf 138001260044443)) (node (lf 843877) (lf 990907372917162066) (lf 843877) (lf 843877)) (lf 3178789)) (node (node (lf 6107389979) (lf 882810542271004722) (lf 6107389979) (lf 6107389979)) (node (lf 12027736546106405347334) (lf 120957419880486) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 136904835670185) (lf 3195253)) (node (node (lf 56628540203047) (lf 828739301008506892) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300615) (lf 114362363281476) (lf 114912858300615) (lf 114912858300615)) (lf 13724918087124272316500) (lf 102266124582956)) (node (node (lf 96218744414351) (lf 1044912086612508684) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 7453367414664683094076) (lf 64327135043605) (lf 64327135043605)) (lf 114852675792889672658288700) (lf 119860995244116))) (node (node (node (lf 774704907278172292) (lf 14965997588) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 68723570745373) (lf 846777889042399268) (lf 68723570745373) (lf 68723570745373)) (lf 7852630117) (lf 3211577)) (node (node (lf 51131384569869) (lf 1004411581708681284) (lf 51131384569869) (lf 51131384569869)) (node (lf 57730333745223) (lf 107763548586026) (lf 57730333745223) (lf 57730333745223)) (lf 1126030764498567338) (lf 7379472334386467536924)) (node (node (lf 57728185999399) (lf 107761535320076) (lf 57728185999399) (lf 57728185999399)) (node (lf 663631) (lf 13556875338) (lf 663631) (lf 663631)) (lf 8121147447) (lf 8855337969871575646252)) (node (node (lf 102266796662930) (lf 12616957972) (lf 102266796662930) (lf 102266796662930)) (node (lf 1108007568553951430) (lf 8560235109484052758588) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1007735) (lf 109963645616186))))) (node (node (node (node (node (lf 155655) (lf 138551351017536) (lf 155655) (lf 155655)) (node (lf 1499191) (lf 14093533204) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 8560280145480326545468) (lf 48934106603593) (lf 48934106603593)) (lf 2105591)) (node (node (lf 11745222795) (lf 134155384815636) (lf 11745222795) (lf 11745222795)) (node (lf 103916399599773) (lf 945857082320945188) (lf 103916399599773) (lf 103916399599773)) (lf 6778560549) (lf 3178813)) (node (node (lf 103914654638221) (lf 1044942878508122180) (lf 103914654638221) (lf 103914654638221)) (node (lf 114912455614661) (lf 120957688315946) (lf 114912455614661) (lf 114912455614661)) (lf 8389500973) (lf 105563585773596)) (node (node (lf 15637749927) (lf 9395961868) (lf 15637749927) (lf 15637749927)) (node (lf 7583965257) (lf 13959528528) (lf 7583965257) (lf 7583965257)) (lf 16577880279) (lf 117659287601196))) (node (node (node (lf 1155205) (lf 138552693194836) (lf 1155205) (lf 1155205)) (node (lf 1515577) (lf 1098986069003108372) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 945863681135755332) (lf 121510733373595) (lf 121510733373595)) (lf 8658067521)) (node (node (lf 12013723795) (lf 860285396771553322) (lf 12013723795) (lf 12013723795)) (node (lf 1581247) (lf 1044942872669356068) (lf 1581247) (lf 1581247)) (lf 16577781959) (lf 3211591)) (node (node (lf 1319055) (lf 122609103372362) (lf 1319055) (lf 1319055)) (node (lf 128657491869899) (lf 11946098738) (lf 128657491869899) (lf 128657491869899)) (lf 13577380161132323242064) (lf 7084324435803647606824)) (node (node (lf 102816082649227) (lf 8117414146134136815628) (lf 102816082649227) (lf 102816082649227)) (node (lf 133604958691475) (lf 16375513196) (lf 133604958691475) (lf 133604958691475)) (lf 141303956283577) (lf 7822257252446690033710))) (node (node (node (lf 1384581) (lf 860290892316508172) (lf 1384581) (lf 1384581)) (node (lf 1531963) (lf 127550328864788) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 990902974870650954) (lf 139103053766813) (lf 139103053766813)) (lf 3375377)) (node (node (lf 1761431) (lf 14094426194) (lf 1761431) (lf 1761431)) (node (lf 1613893) (lf 127550597431332) (lf 1613893) (lf 1613893)) (lf 132506789404841) (lf 3195235)) (node (node (lf 12953329821) (lf 14966161496) (lf 12953329821) (lf 12953329821)) (node (lf 7315529797) (lf 108864268189756) (lf 7315529797) (lf 7315529797)) (lf 16443662547) (lf 109962437656616)) (node (node (lf 59927477723173) (lf 9002920912068589207564) (lf 59927477723173) (lf 59927477723173)) (node (lf 46734814781461) (lf 8560226100085774745656) (lf 46734814781461) (lf 46734814781461)) (lf 16980598971) (lf 1572928))) (node (node (node (lf 13624500363) (lf 1826836) (lf 13624500363) (lf 13624500363)) (node (lf 9224227823600260169882) (lf 12616957988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1044956066809086040) (lf 1925349) (lf 1925349)) (lf 3309863)) (node (node (lf 12550627475) (lf 936853737799548978) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575865450695) (lf 7231952430489609371686) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 9150666052579047833768) (lf 3449251)) (node (node (lf 100617059360903) (lf 990868890009763852) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967695) (lf 13154222148) (lf 131405666967695) (lf 131405666967695)) (lf 139104664576213) (lf 119858310889516)) (node (node (lf 1071961176664260774) (lf 103358119837716) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120960574963908) (lf 7674737350748855124028) (lf 120960574963908) (lf 120960574963908)) (lf 141304224719069) (lf 1753174)))) (node (node (node (node (lf 1138821) (lf 131954818023496) (lf 1138821) (lf 1138821)) (node (lf 101717107957927) (lf 884756) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549287205854937160) (lf 1098981670956924988) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 2056439)) (node (node (lf 13892968591) (lf 122608700391460) (lf 13892968591) (lf 13892968591)) (node (lf 139101174472877) (lf 101162317971492) (lf 139101174472877) (lf 139101174472877)) (lf 134155989721284) (lf 3408193)) (node (node (lf 846764701413228684) (lf 1099000917779185732) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14027399367) (lf 882798992701292586) (lf 14027399367) (lf 14027399367)) (lf 16175194347) (lf 131951865233436)) (node (node (lf 32438747504683) (lf 134149814779916) (lf 32438747504683) (lf 32438747504683)) (node (lf 16107839694) (lf 127557442535506) (lf 16107839694) (lf 16107839694)) (lf 16577650871) (lf 131952938975276))) (node (node (node (lf 4765048839) (lf 138552827412566) (lf 4765048839) (lf 4765048839)) (node (lf 66524816023593) (lf 945866977925742612) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 8560280149878373056580) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249050873)) (node (node (lf 14161436819) (lf 105014769680426) (lf 14161436819) (lf 14161436819)) (node (lf 1581121) (lf 1044943972181000228) (lf 1581121) (lf 1581121)) (lf 66527500738601) (lf 3195219)) (node (node (lf 1269903) (lf 1004423677142073424) (lf 1269903) (lf 1269903)) (node (lf 1053962173398212746) (lf 103366441533496) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1153054011731804368) (lf 100066832859176)) (node (node (lf 1053944579064430763) (lf 7453367388276404027404) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1089988771796639890) (lf 846777890921480248) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9445854497302812360888) (lf 109963377180726))) (node (node (node (lf 1138699) (lf 1004417075508805644) (lf 1138699) (lf 1138699)) (node (lf 103916399648923) (lf 1098999263142838292) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297944732) (lf 945870276863344720) (lf 138553297944732) (lf 138553297944732)) (lf 3178773)) (node (node (lf 14429642887) (lf 14967079004) (lf 14429642887) (lf 14429642887)) (node (lf 125358554284229) (lf 101166210285606) (lf 125358554284229) (lf 125358554284229)) (lf 132506789388489) (lf 3211625)) (node (node (lf 1315106069458231300) (lf 134153237332076) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 7315529741) (lf 12617187388) (lf 7315529741) (lf 7315529741)) (lf 16846315731) (lf 8855392010868080934952)) (node (node (lf 12617883818) (lf 936825695555420172) (lf 12617883818) (lf 12617883818)) (node (lf 51133264076821) (lf 990893079266000952) (lf 51133264076821) (lf 51133264076821)) (lf 16846250171) (lf 1638472))) (node (node (node (lf 368653) (lf 122608700391444) (lf 368653) (lf 368653)) (node (lf 68723839311931) (lf 13959299108) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 1044956067077619804) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 14698373275) (lf 122607492595762) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575865442438) (lf 8560136018197622521894) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7315742763) (lf 3391869)) (node (node (lf 1035927981531660455) (lf 7231889365801174908940) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092566125297862) (lf 13288276038) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104664461525) (lf 7822239236948668891180)) (node (node (lf 63225878470707) (lf 11140382740) (lf 63225878470707) (lf 63225878470707)) (node (lf 134155184283844) (lf 9002920938456868274236) (lf 134155184283844) (lf 134155184283844)) (lf 1153060609606975708) (lf 2064508)))) (node (node (node (node (lf 1204363) (lf 116562057658446) (lf 1204363) (lf 1204363)) (node (lf 135802102669479) (lf 1044938474622779412) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 909834884116725828) (lf 1794139) (lf 1794139)) (lf 2023647)) (node (node (lf 149538950201356) (lf 12819152934) (lf 149538950201356) (lf 149538950201356)) (node (lf 1135012671898730668) (lf 103359999082532) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 7047274535) (lf 3522881)) (node (node (lf 990895282853224588) (lf 108864469827654) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 15638012101) (lf 8560235099588448108586) (lf 15638012101) (lf 15638012101)) (lf 16040943823) (lf 116558702215196)) (node (node (lf 58827831894059) (lf 7748461250260765179916) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618231379) (lf 15570108504) (lf 50033618231379) (lf 50033618231379)) (lf 66528306077753) (lf 9298276000423524368428))) (node (node (node (lf 1630343) (lf 138554572243056) (lf 1630343) (lf 1630343)) (node (lf 136902151184567) (lf 114355115524116) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369947) (lf 9003056050843736145988) (lf 8389369947) (lf 8389369947)) (lf 17249018049)) (node (node (lf 1243039678521843730) (lf 12819333180) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 11806492703664705601568) (lf 114355115524132) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 66527500509225) (lf 3211609)) (node (node (lf 1564823) (lf 122609640079442) (lf 1564823) (lf 1564823)) (node (lf 5436432397) (lf 114361557975096) (lf 5436432397) (lf 5436432397)) (lf 1153054011731804368) (lf 116559507521576)) (node (node (lf 1417261) (lf 8560172032700990390284) (lf 1417261) (lf 1417261)) (node (lf 51133264076883) (lf 7674728341350577111096) (lf 51133264076883) (lf 51133264076883)) (lf 1153058410180968632) (lf 138550679928886))) (node (node (node (lf 9597722763) (lf 122604942458892) (lf 9597722763) (lf 9597722763)) (node (lf 102816351084699) (lf 936839987327189028) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 8560280156475442823248) (lf 1827035) (lf 1827035)) (lf 3326229)) (node (node (lf 12349341846) (lf 16376127604) (lf 12349341846) (lf 12349341846)) (node (lf 47834058006599) (lf 114360350015526) (lf 47834058006599) (lf 47834058006599)) (lf 136905372803273) (lf 3482023)) (node (node (lf 30239321546759) (lf 76971719688204) (lf 30239321546759) (lf 30239321546759)) (node (lf 7315628045) (lf 134153036005436) (lf 7315628045) (lf 7315628045)) (lf 2007157) (lf 7379481350381815316524)) (node (node (lf 11142112669538808283150) (lf 76973062422540) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327672045637) (lf 1044936275868319800) (lf 64327672045637) (lf 64327672045637)) (lf 68727329366109) (lf 117661569302606))) (node (node (node (lf 85771370446980) (lf 114362027737108) (lf 85771370446980) (lf 85771370446980)) (node (lf 35738221912093) (lf 15570108452) (lf 35738221912093) (lf 35738221912093)) (lf 7852597349) (lf 3227955)) (node (node (lf 33537050976269) (lf 1098983324385181746) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259987013) (lf 9003056034351061729318) (lf 57729259987013) (lf 57729259987013)) (lf 16846250187) (lf 3473791)) (node (node (lf 1384489) (lf 97865930522636) (lf 1384489) (lf 1384489)) (node (lf 8781650092016033906830) (lf 13556711498) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135041812513980628) (lf 105564659515436)) (node (node (lf 133603213631667) (lf 93465736462356) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 936852083834486844) (lf 118211661586583) (lf 118211661586583)) (lf 1139548161054572732) (lf 109963377180726)))) (node (node (node (node (lf 4630618117) (lf 138552290541646) (lf 4630618117) (lf 4630618117)) (node (lf 9076653869361651925158) (lf 107758045659156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 8560226106682844512324) (lf 121510733439179) (lf 121510733439179)) (lf 9445859000902036996286)) (node (node (lf 1204243) (lf 1004418176765280294) (lf 1204243) (lf 1204243)) (node (lf 532543) (lf 909834881834975268) (lf 532543) (lf 532543)) (lf 15638257863) (lf 3260741)) (node (node (lf 188431) (lf 1004418179181199434) (lf 188431) (lf 188431)) (node (lf 50033081278475) (lf 103366038880306) (lf 50033081278475) (lf 50033081278475)) (lf 16040714415) (lf 136349911810076)) (node (node (lf 96218878664843) (lf 7231970430594467725324) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410953392339) (lf 14764834908) (lf 120410953392339) (lf 120410953392339)) (lf 136905775554793) (lf 116559910174766))) (node (node (node (lf 13355901063) (lf 860280996711710732) (lf 13355901063) (lf 13355901063)) (node (lf 12953526441) (lf 1044950569250865172) (lf 12953526441) (lf 12953526441)) (node (lf 6241820701) (lf 8117504252211544850506) (lf 6241820701) (lf 6241820701)) (lf 3219847)) (node (node (lf 5838921751) (lf 14966898758) (lf 5838921751) (lf 5838921751)) (node (lf 1153027620231151800) (lf 127550328864804) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 108807751488355205487591464) (lf 3490139)) (node (node (lf 270365) (lf 1098993770618060882) (lf 270365) (lf 270365)) (node (lf 7315628107) (lf 127555697705016) (lf 7315628107) (lf 7315628107)) (lf 7852679219) (lf 7379562412976084877352)) (node (node (lf 33538124898317) (lf 7674755338759085572108) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995625029) (lf 7748524324844804292664) (lf 51132995625029) (lf 51132995625029)) (lf 8255135803) (lf 131953878499386))) (node (node (node (lf 11476787339) (lf 1098983321835044876) (lf 11476787339) (lf 11476787339)) (node (lf 7010609527555859234970) (lf 936842186350477348) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 115455969394770) (lf 942181) (lf 942181)) (lf 3195173)) (node (node (lf 10537361555) (lf 1004410480989077554) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504451858438) (lf 127554489745446) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 9150666052579048063176) (lf 3277173)) (node (node (lf 10847144912192706764806) (lf 846753699786424332) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 131405666967755) (lf 115461874925636) (lf 131405666967755) (lf 131405666967755)) (lf 13724936101522781798484) (lf 105564659515436)) (node (node (lf 131403384971431) (lf 9003056020057410568204) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330785989) (lf 7748515319844572790844) (lf 121510330785989) (lf 121510330785989)) (lf 114852675792889672121417788) (lf 1736788))) (node (node (node (lf 94568470126724) (lf 120959097602068) (lf 94568470126724) (lf 94568470126724)) (node (lf 11658900734477227884572) (lf 882806686598234148) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 7315693637) (lf 3277113)) (node (node (lf 85837127663781805736280076) (lf 1004413780731969604) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933703852101) (lf 108863060230186) (lf 48933703852101) (lf 48933703852101)) (lf 68727060930667) (lf 94568469331996)) (node (node (lf 57728185999397) (lf 108861046964236) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583965263) (lf 115462680232016) (lf 7583965263) (lf 7583965263)) (lf 16712130803) (lf 9150485875051465343020)) (node (node (lf 133053390700723) (lf 13153894420) (lf 133053390700723) (lf 133053390700723)) (node (lf 999917328870719638) (lf 990895278289256508) (lf 999917328870719638) (lf 999917328870719638)) (lf 909407) (lf 109964048269376))))) (node (node (node (node (node (lf 155659) (lf 113263120072776) (lf 155659) (lf 155659)) (node (lf 31339772796967) (lf 720916) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 990895279363031100) (lf 66526426882133) (lf 66526426882133)) (lf 2105583)) (node (node (lf 13892706443) (lf 122606686879780) (lf 13892706443) (lf 13892706443)) (node (lf 139100906021037) (lf 101160975794212) (lf 139100906021037) (lf 139100906021037)) (lf 16443580645) (lf 3277117)) (node (node (lf 121506840682637) (lf 107764958199876) (lf 121506840682637) (lf 121506840682637)) (node (lf 128106595147973) (lf 127554758180906) (lf 128106595147973) (lf 128106595147973)) (lf 1957999) (lf 109961632350236)) (node (node (lf 15637881001) (lf 120955675049996) (lf 15637881001) (lf 15637881001)) (node (lf 132505178595529) (lf 134154378182736) (lf 132505178595529) (lf 132505178595529)) (lf 16577880247) (lf 8855401020266358947884))) (node (node (node (lf 1613957) (lf 119861129461846) (lf 1613957) (lf 1613957)) (node (lf 35737953558569) (lf 108857557303316) (lf 35737953558569) (lf 35737953558569)) (node (lf 120410684874907) (lf 9002956971651933814852) (lf 120410684874907) (lf 120410684874907)) (lf 8658034801)) (node (node (lf 14161207443) (lf 882810541734133802) (lf 14161207443) (lf 14161207443)) (node (lf 1564859) (lf 107759387836452) (lf 1564859) (lf 1564859)) (lf 16577781927) (lf 3260743)) (node (node (lf 1564833) (lf 1099000918181838922) (lf 1564833) (lf 1564833)) (node (lf 119860593516682) (lf 120958225186866) (lf 119860593516682) (lf 119860593516682)) (lf 13577380161132323209296) (lf 94569274638376)) (node (node (lf 129205167055019) (lf 8560136003903971360780) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361344659) (lf 8560235103986494619698) (lf 133605361344659) (lf 133605361344659)) (lf 136905641238713) (lf 109962840309806))) (node (node (node (lf 1646725) (lf 1004410478438940684) (lf 1646725) (lf 1646725)) (node (lf 33539064487979) (lf 7248478228) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053717661) (lf 111057922883658) (lf 139103053717661) (lf 139103053717661)) (lf 3457297)) (node (node (lf 12282159251) (lf 14966997074) (lf 12282159251) (lf 12282159251)) (node (lf 11953940565910847266820) (lf 1099005860212703268) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 136904835915977) (lf 3309923)) (node (node (lf 1581217) (lf 134155384815704) (lf 1581217) (lf 1581217)) (node (lf 5436383245) (lf 111063291478076) (lf 5436383245) (lf 5436383245)) (lf 16443662515) (lf 8855337967672552390696)) (node (node (lf 59926403915789) (lf 936825694213242892) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158293) (lf 936849884811231288) (lf 64327135158293) (lf 64327135158293)) (lf 16846315739) (lf 131954281152576))) (node (node (node (lf 1155085) (lf 105015306240020) (lf 1155085) (lf 1155085)) (node (lf 1548349) (lf 13153894436) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 120953527566424) (lf 1990885) (lf 1990885)) (lf 3424553)) (node (node (lf 14698111123) (lf 1004417078058942514) (lf 14698111123) (lf 14698111123)) (node (lf 963883583378350214) (lf 7674674288259443916838) (lf 963883583378350214) (lf 963883583378350214)) (lf 9150666052578913616040) (lf 3539321)) (node (node (lf 127005875364007) (lf 91268860657676) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 134153572876356) (lf 113813078204559) (lf 113813078204559)) (lf 139104933028069) (lf 1409068)) (node (node (lf 1071961176664260750) (lf 107756703219732) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134155184283858) (lf 891816086218522684) (lf 134155184283858) (lf 134155184283858)) (lf 141304224719037) (lf 1785946)))) (node (node (node (node (lf 1204357) (lf 136352864600136) (lf 1204357) (lf 1204357)) (node (lf 101717107957911) (lf 16375513108) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248486510676) (lf 8117459212916736180292) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 2056431)) (node (node (lf 927837190347636870) (lf 122608834625572) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 139101174472861) (lf 1098979471933243428) (lf 139101174472861) (lf 139101174472861)) (lf 1892455) (lf 3440961)) (node (node (lf 990879889489084556) (lf 1004417079401119814) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15638012103) (lf 891806191956049962) (lf 15638012103) (lf 15638012103)) (lf 16175194343) (lf 105563585773596)) (node (node (lf 32438613270539) (lf 7231952416195958210572) (lf 32438613270539) (lf 32438613270539)) (node (lf 131955422773448) (lf 14093746258) (lf 131955422773448) (lf 131955422773448)) (lf 9150697582724241866934) (lf 136350985551916))) (node (node (node (lf 1171591) (lf 131956025983066) (lf 1171591) (lf 1171591)) (node (lf 1405189058732695606) (lf 111056580591636) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956382669815962) (lf 990899677409542212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050865)) (node (node (lf 945853788618670227) (lf 1098983323848310826) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11806208975238779568160) (lf 108858899480612) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 66528037642313) (lf 3277139)) (node (node (lf 1564827) (lf 122609506025552) (lf 1564827) (lf 1564827)) (node (lf 5436432453) (lf 107764488110136) (lf 5436432453) (lf 5436432453)) (lf 140753663541480) (lf 102265856147496)) (node (node (lf 1053937981860438154) (lf 7674728317161321299980) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1089990970819895442) (lf 8560136028093227171896) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 1153058410315284664) (lf 116560447045686))) (node (node (node (lf 2885787659) (lf 945860934504169484) (lf 2885787659) (lf 2885787659)) (node (lf 138001394393267) (lf 134148204101652) (lf 138001394393267) (lf 138001394393267)) (node (lf 138553297895580) (lf 1044949469739286608) (lf 138553297895580) (lf 138553297895580)) (lf 3195157)) (node (node (lf 14429905047) (lf 15570821224) (lf 14429905047) (lf 14429905047)) (node (lf 116561655931012) (lf 103365233573926) (lf 116561655931012) (lf 116561655931012)) (lf 132506789388457) (lf 3260777)) (node (node (lf 1315106069726666756) (lf 134155384815724) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 7315628101) (lf 120958896275516) (lf 7315628101) (lf 7315628101)) (lf 16846315699) (lf 117659019165736)) (node (node (lf 11611226252) (lf 8560235083095773691916) (lf 11611226252) (lf 11611226252)) (node (lf 64327403610181) (lf 8560280143281303289912) (lf 64327403610181) (lf 64327403610181)) (lf 16846119099) (lf 131954818023496))) (node (node (node (lf 95118293049483) (lf 108864469516308) (lf 95118293049483) (lf 95118293049483)) (node (lf 33539064438813) (lf 14093533220) (lf 33539064438813) (lf 33539064438813)) (node (lf 133056612319460) (lf 9003056064037875679324) (lf 133056612319460) (lf 133056612319460)) (lf 3408175)) (node (node (lf 8043618171440365453450) (lf 990896933328093234) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1646665) (lf 909818390100131878) (lf 1646665) (lf 1646665)) (lf 7181262891) (lf 3416479)) (node (node (lf 1035923583082487942) (lf 7305676342096147333132) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8191291231262545068174) (lf 127556637229126) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1135043461982863588) (lf 100067101294636)) (node (node (lf 1378164161762451474) (lf 909818389160312852) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1761367) (lf 7748569363040101335100) (lf 1761367) (lf 1761367)) (lf 1153060609606975676) (lf 138554572243056)))) (node (node (node (node (lf 80273610948740) (lf 117661569302606) (lf 80273610948740) (lf 80273610948740)) (node (lf 135801968418983) (lf 891820483057057812) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 9002920942854914785348) (lf 51133398278219) (lf 51133398278219)) (lf 2023615)) (node (node (lf 1225023081257484300) (lf 14966636582) (lf 1225023081257484300) (lf 1225023081257484300)) (node (lf 1135012671898730652) (lf 1044938474622779428) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 6912794663) (lf 3547567)) (node (node (lf 270363) (lf 122608834936902) (lf 270363) (lf 270363)) (node (lf 15638077641) (lf 8560280135584721895466) (lf 15638077641) (lf 15638077641)) (lf 16040943791) (lf 117658213859356)) (node (node (lf 10994736874783114616842) (lf 8117396131735627300876) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12470404365078758055954) (lf 884824) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 66528305946681) (lf 102266258800686))) (node (node (node (lf 11208351879) (lf 138555109113976) (lf 11208351879) (lf 11208351879)) (node (lf 12416639145) (lf 114356457701396) (lf 12416639145) (lf 12416639145)) (node (lf 6241869853) (lf 1098986069003436100) (lf 6241869853) (lf 6241869853)) (lf 17248952513)) (node (node (lf 1243039678052057092) (lf 13154902084) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11806492703664705568800) (lf 1044949469739221028) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 108807751488355205487820872) (lf 3277145)) (node (node (lf 1826967) (lf 1004423677276291154) (lf 1826967) (lf 1826967)) (node (lf 6241738821) (lf 115461069619256) (lf 6241738821) (lf 6241738821)) (lf 140753663492304) (lf 1376296)) (node (node (lf 33538124898341) (lf 882782500026875916) (lf 33538124898341) (lf 33538124898341)) (node (lf 48933972369477) (lf 8117450199120411656248) (lf 48933972369477) (lf 48933972369477)) (lf 2056315) (lf 105565599039546))) (node (node (node (lf 10403029131) (lf 990896930777956364) (lf 10403029131) (lf 10403029131)) (node (lf 138001260109995) (lf 11408850980) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 990906274479308880) (lf 1827031) (lf 1827031)) (lf 3522845)) (node (node (lf 3959660571) (lf 860288695843356722) (lf 3959660571) (lf 3959660571)) (node (lf 56630687948871) (lf 115459861659686) (lf 56630687948871) (lf 56630687948871)) (lf 136905372803241) (lf 3539313)) (node (node (lf 56628540153895) (lf 1044912086343385100) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 108864805060676) (lf 1695823) (lf 1695823)) (lf 112434676557187077582389332) (lf 95669054717996)) (node (node (lf 11142328850567594852366) (lf 8560280119092047478796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 9003056044246666379320) (lf 51132995510293) (lf 51132995510293)) (lf 68727329366077) (lf 1687630))) (node (node (node (lf 94567463469188) (lf 122609505796116) (lf 94567463469188) (lf 94567463469188)) (node (lf 68723839311917) (lf 884772) (lf 68723839311917) (lf 68723839311917)) (lf 7047258181) (lf 3309875)) (node (node (lf 51129237020685) (lf 105015709368376) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933703852103) (lf 101166478721066) (lf 48933703852103) (lf 48933703852103)) (lf 16846250155) (lf 9297915703657241051164)) (node (node (lf 31338833174565) (lf 101164465455116) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712209) (lf 120959835799626) (lf 1712209) (lf 1712209)) (lf 1135043461982748884) (lf 7822320301741961707564)) (node (node (lf 133602945163411) (lf 11945787412) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164759) (lf 9002947960054632546364) (lf 135804116164759) (lf 135804116164759)) (lf 1153060609204125884) (lf 136351656640566)))) (node (node (node (node (lf 2483200005) (lf 117661971955796) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651925142) (lf 990899676335603732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 936856481880997956) (lf 138003542139091) (lf 138003542139091)) (lf 2105473)) (node (node (lf 3422724115) (lf 122606687289382) (lf 3422724115) (lf 3422724115)) (node (lf 516155) (lf 945863679390810148) (lf 516155) (lf 516155)) (lf 15638257831) (lf 3293509)) (node (node (lf 86441664369572614215221262) (lf 111063492919370) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 107764085456946) (lf 129207314800843) (lf 129207314800843)) (lf 8855513644349823500462) (lf 138548935098396)) (node (node (lf 129204361732267) (lf 7453331359479384997900) (lf 129204361732267) (lf 129204361732267)) (node (lf 118211795902611) (lf 134155183489116) (lf 118211795902611) (lf 118211795902611)) (lf 136905775554745) (lf 1425454))) (node (node (node (lf 13356032135) (lf 12818939916) (lf 13356032135) (lf 13356032135)) (node (lf 16711688377) (lf 115455969345556) (lf 16711688377) (lf 16711688377)) (node (lf 8389369885) (lf 8560226109981379395658) (lf 8389369885) (lf 8389369885)) (lf 3285391)) (node (node (lf 1237139) (lf 13557555274) (lf 1237139) (lf 1237139)) (node (lf 9445602264933595545760) (lf 7248478244) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 108807751488355205353373736) (lf 3318163)) (node (node (lf 4362346525) (lf 1099000918718709842) (lf 4362346525) (lf 4362346525)) (node (lf 6241738765) (lf 12348915768) (lf 6241738765) (lf 6241738765)) (lf 7718199347) (lf 7822284270745919422504)) (node (node (lf 59927477723179) (lf 8117477196528920117260) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045651) (lf 891813888537444408) (lf 64327672045651) (lf 64327672045651)) (lf 16980599027) (lf 138550948364346))) (node (node (node (lf 13624270987) (lf 122606686879764) (lf 13624270987) (lf 13624270987)) (node (lf 9224227824150620029098) (lf 990885382684229668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 1098993765584666706) (lf 942183) (lf 942183)) (lf 3260709)) (node (node (lf 10537361547) (lf 891817741525762098) (lf 10537361547) (lf 10537361547)) (node (lf 118211393167559) (lf 11140956198) (lf 118211393167559) (lf 118211393167559)) (lf 9150666052579048063144) (lf 3309941)) (node (node (lf 100617059377319) (lf 882782497342259212) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300559) (lf 13154058308) (lf 114912858300559) (lf 114912858300559)) (lf 13724936103172250566740) (lf 109962706092076)) (node (node (lf 131403384971407) (lf 1098955282677858316) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206611) (lf 882808886963765308) (lf 134705007206611) (lf 134705007206611)) (lf 139105067245789) (lf 131955623329876))) (node (node (node (lf 1171471) (lf 12818677780) (lf 1171471) (lf 1171471)) (node (lf 106115557187757) (lf 891813885987192868) (lf 106115557187757) (lf 106115557187757)) (lf 7315693605) (lf 3326265)) (node (node (lf 103914386186381) (lf 1004417079266902084) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729796874309) (lf 114360618450986) (lf 57729796874309) (lf 57729796874309)) (lf 8389533805) (lf 95667980976156)) (node (node (lf 1333122668064743462) (lf 111060070252556) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 7583965257) (lf 13959364688) (lf 7583965257) (lf 7583965257)) (lf 16712130791) (lf 9298059827641410191404)) (node (node (lf 133053122240658) (lf 13288128532) (lf 133053122240658) (lf 133053122240658)) (node (lf 1108007568553951382) (lf 1044938474623008828) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 909375) (lf 113262583201856))))))
set_option maxRecDepth 524288 in
private def p24201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaca158c29d05610abe14e82ae8837114420d46958d2e1a52325c6970c951a2636086bc8c931b0432446638d12198a004c6bf00111ae635f86b88ce31b5433846c78dde1bb235dc6ef0d751a0e37786828d031bcc34046c58da61b7235bc6d30d6d1a1e36986868cfb1b4c33e46b58dd61ad233dc6eb0cf51b0e37486c28c731ba431c46ab8dd21aaa300c6f50c01118636284608d871b0c23046598d921182320c6c708c1047e32c811e8013190400446398c72002266bc47b19ad092614f82488833114420c4c7787a231da6a9c2a71aa532a622a8ca89a37115c68d4d2f854e34ba67dc4a919f533fe2a88cfe999f11fc6674cbf805232fa655c2ab195532462228c9083cb0aac0f2437588b20dd21b7c45906dd0db622c836c86e711641b9421d85520872110c2a90441088e154822284cb0a9c132425f854e097a12ec2a704b9321e02e8c868807115c201440188ae10021ffc45707fd086e154821a843f0aa410f4577854e15da1fdc45707f50ff622b83fc857b0a9415e42bf854a0afa15dc2a5057510be22a842e88571154215442d88aa10b26adc23b1ab5343e0a28d0e9973115c65c4cc38552330a64cc02919313616243856e9b0700dc0b74d8180420b1a6bfcd450171194e35f8653016d35f624384df0dcb11ac2b746678dca199a6bdc0c51a7d19e637286789af300dc09d4d778a2614ba6bac19b04b935ce070810c9ae3156c6b7c2c70d3e1b7a6b6c09f1a8d35ae0a282c09ad3051c1604d679a2e1b7a6b2c0371aba05ba6b1c4a7093e16b26b0c61d03c204ea6afc03f09520bb26aec089010a005a6adc2a90b06030c10f4d5994122d3c07a89869aaf355c1dc83d3079e286a6abcd57078e0f0c50e4d5794720f6c6104d55878e308a32bc6970cad0e5606d85bd072a10626a9c5c504bd3546203874e9a9f127c2714d4d8a1e14342374d4b8552030c10d49c586720d4c4e24c31949a30c41e28c609a93181430685ec9a8f008405b8d459a2a0b1a69ec5511a79350e06f806f0219350631785ee9a7f115c6468d370b1210025c8cb67141e0f145c84d3d815a0eb269dc4f908dd098615382609a73050c09581109a6f00cc0b84d3588aa115c1d44d33894e128c30e4d318336097a0e4c1c912b134be2e2826099cb18bc6724d2d81860882695c49f02d934a604081d884c70a9c1314d27854e17141314d2589f201940d841e9855607a24b5c2a5028a0aea0dfc96b12f206fc4c54d2388ee12ea690c1e51a3f146c28b846e88230fc420849bf937e347c4d9833913b1347e4df8d1f066e26da68fc33d137f270c4df834f1359347630686030b65346e06283fe8d3f1afc34f4d198142007c1e3863f1975345e35f86529a2b1a8432ac6890ca9344e234846b0ba132362548c8c9a23142c151808103ad343e14786310581343631282b29a1719a432d4d098ce61932683c07d0c5a1872682c45908ae0bb2681c5a10b521872029c053032d19ce37486729a03140c27f879099ff02b41d84cfd807202341764cfb841a323267cc017192a07dc10f49c798320d4c4e34c4180b60c9a60fc0e301be0c9a336c6f30cd901f62e085bf08dd01e603c800d00f9304602d8328937b2e1419c8b72935f26f460f89af182126f64de833b067227324decc4106a626f267bc4f5064a171c23742c3854a0b0a67ac4870ad2137a679c4870b4e137a678c5c3088a17ca4d7c341067226ba1b8c459011a0dc2677c05b065533b622282910be933ae6758c1f06a22732675c34f06aa26ba60dc9c918ae0d4c60d4ce9851a17ba673c2a70b9a3396286861c99c7115415385cf0c3904562a880ad03fd044e0898121022933861ed809f0171337e23c814c99bb125c01682dc99b70c5c0254cd98a2614ca66bc1c5029d335601280748b6b171430e45b18b6a18142d84cd38c5e17b2668c3b3016d333e00d81c7029d33360a180d49997094409d4cc981fe01ca663c10500e533162eb855c99871634067821e9983028405b4cbf88ce0b4a65ec3c7014202e265dc483029d32e62c680cf07fd32de05c8cb58cbe194636986508c7f197c31f8651016d32ce2ce85a30c3932c601482d0995f14442994cad824a048c0f48613044132ae28981e89953170c2154ca780b201ca652c49f0306084c29bc03b02e114c629886070a6d328e27c8065065132861fc858e86e314741b841e78556079a2fbc4590a3a0dd22fac5f50c0617da64fc45906e11aa633286a38d7e1aa231dc63b0d4519a63748668993b0cf45b0467f818a04ea321c6430cfd326e36586d919351abe31f86ae8d9b124c16d463d8c7a1b3264dc4bb08be155a64cc4890ce91a9631e86a48dc7164c4c6467586220b420f1c2ab03c519ae33a86e30cd5325e24a84ba8c8f1b5432340cd8192033400b4c958196031c00b4c93818202fc00b42c1854a0b02648c5c301c610aa647c0810131323601f81708aef0a040a282c0856b0a7415a45718aee119c2b84c8b92d6071c5844c8992b229dc0e08a56990f076c0d54c85838e2632641c0df01c60caa5d9cc8317860d4c5d94c8386820cec5dd4bdb86a62f6a640cb530a462d4263fcc7f0702203263fc37f06f2201a63ec60b0c1231ee01b803b027531e601482d298ef0edc1e48a3a98eb07240df896a98e706fc0e28a5698e331c44ea835118cd31c61a9834f13a1) (q (ReplayFast.packedGroup 6 0x228a335c2470cd5212641e8eaf109122562a283ac9117225447b888a920b11b40d948f785520aac0c28d2a91270a9c15482ab035a3a5c0d5488b9d4e23dc449847908ee222a449c905090a224a47bcea711ee2252759c3db1ad93ac62ca87ea9d5711b42b74e9b9bce053247bc8f711620a9c15482ab121707f40fd846b002605ca46dc2a70552242c73c88da9a4706cc0e648f791ee233a48ac10b039923de44488b71d36008c75589151ca606040ba88f719be197431e8d230b32250a755c339117e3abc75584ed11453aae19c88bf1d5614fc15482ab006605cc23488c5069e0d4c4658e8f107d3aae0118eab0cb2198c729817519bd3aae15482ab091e3aaa757c2a705563ab627c806503653a9e44a82a905563a9c2318eab806605ca754c4ed0d853a9e740889505520aac753804902d53a9e01988949d4b003c1694ea38c72196c0a64ea188d20ca274fc2a7055239e274ec4751d391abe35786a69b8b11e46e28cde9cdf027c7374e9d8a7a3a2a366c63b0d99201e1c0837b100d3a6e15482ab095200fc0b94e9989aa16aa74bc469002205ca74ac30905993a4e00880749d230d6c6514e8f883a33ba746c03505d53a2e2c983d30ab53a1e2458e869d130c546944e8787c631e2742c2a7055202b42a882029d0712241888e81804e0b42335c0010006066433581f09cff0a9c1558e709cfb02dc73dcd670ab539e62a381fc9cef016c03a4e75890e15ca739c5930fd539c602c81aa9cdf02dc65a8cde9cdb122c1664e6b803e3992691c2f50926348a734c49d05d5399e29f80a30731399631f814c9cc7053c2ad8e618d8a197a72fc0f1052d3976013831505a1396e2458e59804e0b4a72bc53d0ab5395639a82270f85394e15482ab1ca300cc0b54e4f8c5636760a08d9c9b5336a40a54e4d8c66135c2974dcb8a9e372a6ffc0171aba37fa725c48b196139262b2856d1a3d149e28583850a4d391e68d8e458c0a184c2974e438602348a720c0ed0b9e10aa71fcd8b056d38f62c5822298fb181c63e81e881fb10fc07e4e3b890a0b1a07ec27301f938e653b817d174138de06684009c6b15ec1054e339312071c53a4e3192ee071c531495581f203ec4aa4e2f94e22e5c0e389849c5b037408640a78156029c09d47958a0613fc3ca4c7198e230a2715c3131be538a618b84e490370dec40d4e27854e038409d4e2581c2098a711c37d1035388628e808d06e5387e532897903722be270ec249056a386e341868c9bab0a246ea4e1981c234ba688c383106533ae2a385728bbb0504688862b0cda1a2c15b45bd8b7a1772273c13d0c4601ac67544e589ca118c2734ddb81c2376a0b2c08902ca07a208fc11f012d385e01280729c2b0e741ff4e0d9c1a039c0fd4e1380b637a2703c51d1c0d384609982229c1b045470681fc9c1f13dc0d8471d887e1c72706c54f0855382e06784009c1335740f44e07811a07a22eec18d1a2217741244e0586e234946b04e03808a380664980d49bf718143038dfa8bbb1a0c33740fd81ae16ec2ee80fc9bff06740f34dfd818a32ea6fdc15f03d204cc1104df9873a32e26dac27f1b6937de0cd8d61811a35826fac63d0d3537ce01382ce9be3129417549bd937a2d6a6f7c46508da15ca6eec1a11bb937b62e081b09bd701646f4c02500ed379e6d482c69bcb2e140e28a6c99d713fc6754de3828604326f0c62f19b136d66db819b058204840928db49bbf183c3784ddd83e6005a2a5c54b0b1d376e0cd8d269b63035c6d84dd981ba037c00b4dd7818a10026d8c2731b61047e323811e9a4312cc6904dd581c2349a6e9c0dd02213746302860d0be5373e19d8b649b9b161430e4dcb8a9618726e4c6370581371e0a181109b8b12ec6e1c63d0cb9370664183749b7f36fc1a8833f16b136fe5b0833b16ed36f627b81b299d702042858cea9b7718dc6b44db98c6235a26dbc19b0c06181c131812d0de136d63788db38c1e098a6d8c5bb049119fe22b867e8d8f1b1c3464daf873a346a6d6c029059d36ae0f181e90a2e06c26d4c6630d41369e3368644883716f418d841a8caf18dc32b4da58b9e10ba32bc1470cad368e217842d073a113a6d0c0c3043d367e0408d9d856a362c04b4d9b8b9203940fc82648de3066c0f34657847a0b0a2eec5dd0cae1bc24b8c1c712e13666019816e959306ec5644d97893e05ba6cac0e30859364e25482ea9b23050c0874d8f8c2610026c6c62b0569362e32486929b13030c06a4d87868a25ea36bc6950dad35d6320804a9ae3144c0f34d618a3a079a6abc2ef06020bec5338a691a63009c696c03500952e466ab8b909a5312241664d218132192c29344198b721062686cb3f165e0d4c4bb4641805e00c409d40098012190267cc147058533ae04b85250c97192c36b4ce58a220dca670c4811ae1331e288852c99770b7c2004cad94ce120453c4c9b8a26079260dc0ad0aa2080237ac2ab1ac11bce1548cf88ddf0aa469646ed85563482375c47519351ba62418cc48dbb33ac60d4451854e35d21cac45107291b562e08ce4839307140e442a3854634a2277c2ab1a610a7614e8d0c80a713bc02946d38c6e14ca364c12719591b0600f8cba8d7f009466346bd8042338234bc02519b50ade14e82b683af0a8c0eb42a18282323a105c2a10415076615181d883ab0a8c0ea42b3853a) (ReplayFast.packedGroup 6 0xcb2437c547040121ae2e9844c90d3115422c8327064a003423282d290cf115c22a8cfe90c302dc42ecd670ab9216622b845906f6205a363c45708b2205c1be88288bb71b1c2ed48578a8a34d2429c10d0895213e01a82e69093173c0768262908b36fc4df4843828e08fc1614841807e364a41ec38706e520ee31985b28b6b18bc2da47f1846e08820f8c09f0a7a02dc68481f08f5316640bd84ba8f4b11d474547a3893e07b23cbc1c70d811db624e82e88dcf18cc2d586b18c2614b2339c55709fe12da32cc46902dd195627c832a8c7f370c0a544e985220742172c44901c6113a104c24b040107b6106817083d717142f74195841a07fa0c8c6550d61063e31f8cce82b703141fe415788ca118c1ad82e900220ca20aac03505d903ce05181f102aa053a03dc01500f502e644481eb01e60ecc45b8023090a056c0ab818f108220ec42286e7013e053c32d86610ce6345c05c80f90cb2215c0f883df0a7e213a0c7c8b5031e121401183b30412198468b8863013e02da0c7c4850046219c46c82090cc2345c1d9876d01f223bc1ef8cc111d1055e242802307660a9c093812f05520a940c8818f11b2055c10488f10cc2345c0ca886b0f521eac088844704da1ed20cac19511b20a940f6826b0f8907b63b68866832b222c15382ab0f2e054c3978135024e064e0c380d4831f121401183b3054e063c44188f9013e082432d86610cc6345c05c87bb01e221ac12384e9115d063e43188b5013e14f42428023031e08220c8c4850046210441d88450dce217404f814f0a7a063e32d86610cbe19cc68b86c503e21af4139855c82b722dc079888903d6063c41f815b00460ecc15382a505ca198468b819102160a5c2e98195111607b4103819310d107b615487b2832b1214172865f0d8a23d446b855f0b2e23aa0c8c611054e182c15281950bda0a5c07881ed0171056e24280230322056c424819482b70b940ad88b08edb0ecc05d42e5890a008c455888a82b7027c011815a83230ecc44588411076210c04f8cc4831f20fc44488b701e607ac0c7848500460ecc44581350c2e06443b6886710c221fc44181bb09da14f40a7865b0cc21b0c34f848f092e0b1c437834506720bbc43a887300b60d6c1938e1505c91db60c8818f07661db4469818f090a008c0c988f7029d1db624280230766229447988f503761b04732866111d21a7c163834f068a0ce447788e511c6107462088eb06b60bcc46f41919092121401181910cc2345c0ca8cd103db027c42c88f2832b21f41a7887e83230a9c15482a5029e05340da8175052a15a4121415b876618fa079c0f3116d056600a807682ab19cc32d40f381e622240f581551076214c0f5884102b220f404f84850046222c15382a905561ebc3dc879d03da054c0a6865b0cc6056a0acc09f10a6222c15382a905561ebc3dc81590f3905560aa819507ae06420cac155032a0f44464419590fa212444183cf10f106461e4887882ab0554451818f839639fa0aac1551161055e2428023111605e40a686610d3e0b1c18088ea82ab218c0aa819511a9055604f84850046222c15382ab0a7a064c360814d036a1db40aa815702a61e940c781910011064e04f863e82b3064c242802302a60564751476d854e0aa415587f10f4606343b64195832a234a456c4850046053a0cac1bb090a008c4248859029e065432d4859869e23ba424c2a7054a042c2f5829681e703cc45a419591160a9c15482ab0f5e1ee43ce81ed032919661238849067221620adc88b054e0aac0ad44e991160a9c15582a503da09ac3cc815b82b6056432c863909d201340d9485387a2214a373c1c510b103ce44481eb01e622da2cdc207046108260a781b5036e39fc45140f3854e03cc2cd88670f72091c104459b890a008c15382a50f721f0c134826b029e198468b80ba81e703cc43383d111d503ce079820907a2166c19c89428d2b09b43ae459b915a3abc48f420990c23abc439833910fd03ce2428023036e053c3308d1710c6091c15382a90f52222c1048207013e22cc1e883db054e0aa43d4888b05561e5c0a9872f054a1edc12080b10fd603cc314859b056e1a5437348db8c520ada32ac655016d21ae15382a9054a1ea43d5826b0e0107ae0f588888a73073403b41eb83d614e4242848311b514e645b8539107e218c467886b0b22241c74283db004624f40da8eb50d8124f603c88c501e214ec73d8cbc90d73a1443583c507b63a7c49e486b80463aec435814d0cc2345c75e80f101753afe00880769d7b0a9c15488a703f521ae435888a9d770aa4152818704853ae608582969d6f00540fd4907854e0aa44834eb59cca2312753c09d1a8d39961e380a10c7d33160bb8e6492670f1c29d8cc4832b056c0ca86c291570534435c177116514e6431886b0046222c0bc8e8519be198468b869f0a720f6c1638301198224ca29cc2a7055214e473c885c8a73008c445817919be198468b853911560a9c15482ab00b206cc4a6c46d03f922ae74282a7055222ac45780a1078a151c05c820301e2229e007801500e914e6011888b02f2337c4458495054e0aa40fe85390a8e229a483c1fd0a8e2352453c65b0d8613b44a6486b911612540bc82a705520aac0fd81fd002a21ac29c846d003e06cc66f88a70cb61b0c27689069d2f071c0a548f78376))) (q (ReplayFast.packedGroup 6 0x77c74b4ccb8c3618647708ed119953bc6005800d011d3bbe27981ae9ddb018409d4eeb89423992774cd3302e53b9e10082229dcb13c46084ee39dba0fa2770c4f3035936ae00880891b5505560aa83188ecb181c3098e9889331264270451f88d611b428f47618ec20c6c3b246f98df209ac3ad40cb843e0874065816e9dbf13642984c4b8aca17b2479c4f311e52fae24c84de90bb146442e4be397d6312c5f14a3f947e0edc5114edd8aa211ba3c2c78f08121e1276dc5450ae53b662f585709daf090441d4ed5811e04ea769c3551361289e2008a2707f53b4602e81ae9d9f09e437e4d95888a3652766c3890a611bee03586fa9d970054009808e9cff033c1114a459cfe36aa513c0c9075d287650e8a2705ea291274bce9702753b262498dc49d8f186c30c86130446095409d4bb39766266c4c7833913213b1607680e5075d3b0e06782209d83008c0a64ea38c1e181c14485f28d77042c42b429d81523a8a09fc13f04f20a72346c6bb0d193af602c8e169d77034409d4eb580b601da757cc1b04453aa606f80e905313a9e1cf80169d4b027c0044ab381da0992409c5051025267e4cf8ab3154e0cdc561403f807e05ba73fc0851cfd3a5e0968e9703c53a8e12682009d3f181c30985b29d3700cc01882228d4708f411f84e48ccb19943518cdc8eff13fc3bf4cc980ae332274bc25100c236aa745c251036139fe02c81e29cf714741c64ab1821601e2551c0a707612a7630386130b551fc60af87f0933f267c551833d1539267e19c834f15611db618780350ed926764cf83391339312e19d89a893bf30dc625833b13bd39be02c80769ccb00d41744e6183ba06b272ec0dd015d03ce29f80f2831f006c0c7491388ee244a72ac01f1cdd390e7198ba089cf0e0c2734d9f8282367a49bc0a9126d382e00d8e969beb007c0a6440d88ee10322dac2a70b6931f60448c7c8837036c20d4ddb8c6e0b0a413c3b3104d1fc606187f0907b144441e4dc3850e376a648c455192136fe14a829b01c2099240bc3c7102d364e20e832a9abf36ac0d54d358b1a382a685c499093618722cdc1770b3534262448e5c99a312246584ccf80b201540f34cc581c610aa660c12b0246043a65bc4a105d1250e01c813a9283027c471493d9a6631ec0b84937826204bc496cdcb0401248e135870a910713e403284450655217628a846e884b018c212832a90b301640d848578c0e183c2f648518c5a16aa421c63510850afe0a282be904f0eec1e983d1121a215c4804817803e2172206c2f51b010de62068379102e2154429894106aa251240bc40d1106205c4138853126d209e40b8897081a0fc4245885310fe21644964817912e0de422b812902621154218881707e2043c4148437104d20a622b8716902f0de420688830916214443f834b12510de620688830916225c25588af1d0e24f44918379123a21fc198892886f3122c4418e87124622bc22b845507e221fc1bc891b082e209a1bcc6190c12115c22c881706f214d44144923915e24dc49183f110fe115c22c892d06b2205a49ec40d09163a1c4a088af12420cc443f892a881b1034432491f8d560e62463c3f11ccd21a66fa8e42881b103443488b908ee225c47788c71ada23b2463c8b910d2225c477847710ce24f449a440d917221a444b88ef08ee1034753891e881b21a445c8021112e23bc23b82c70d3a1adc46383f10819247e22b8455120f15141d848f98a8e15ba471c01f196e0532470ce550f5d23663608d0b00a522f61bc874890d321a445e88d9121a0f4c48148d987b60f444a348bd917a21a41d9885712020f4449a48bd90d20f141dd890290d323841d984671a6a009c43482cf062623641dd88bc91c30ecc166831310d223641e983bb117a215c49388e3129d2366490892b0666251245ec91d12520ccc49d48a1891631e244fc20d0485225e45e845908ae357c44b489d804a016403a489b81420eec05b4887878e156a0f7c493092a07bc44f485f9cc2053233bc03303d907be24a849303de23e445041ef923e124c24a845b08ae11540f7889d10ae0f842a2885f11b20ec41808ea683df250c48f89070926125422f848f05ce226c47b8181006607b410288e1110e028c0f786771a2e21944dfc01f016d250e46c8301123e219422d893d8142351a48fc493092a24f448f88a0927b0f4c432491f8766124c24a8857113a0eec432491380460c0474d4907826e04a406a489d88ae116444e8d5f122123e62aa8493092a182430a84ab0b5639cc44f48f7830234da47ac0231d35221e22b8459110d23ce02c81ae91e3115c22c884e91df0bec17a890291d711cc75448e983fe0992472c3df10ad13f627e84b6916b22d434d48e3866624c246fc4590719221e24a8493110e357c44748ab862621c2429c45507c622ac429487188b20e2242fc45708b21254249885f1abe21c246cc45708b2125424988991abe23ea46bc1791119227e22b8459113e357c48948a188ae11644508d5f123122d631e84b68413151c10448af88aa116462048539d0e04a4098845510a522ae2f5844885b700b424b82da90bb14ec42e8cbc90d703c443548a5821617ba451c4671d49220e1f0885685cf115c22c803506120b9a43fc3131d0121f622b845508b20c9c192801510f311b41d8487588aa1164439c06509f2) (q (ReplayFast.packedGroup 6 0x171c2e5846e9f2f144464f4f95836a1b027c9c0630655161624d858508dd3e4631785329cb30f7472c4e77805239da7c7c6b50db53e3628887bc9ea718cc7a94f8b82fa05327c4c0251ced064600f81909f0f016c00b4f8580b2005a359c6ab0d653e0e02a805b193d3e060138315030e012a7bfc17d1be93df62c08d1a9ef718c415e43ab88420ebc1d585851bad3de61be87d69eef3b847568c9e9eeb15842b3885c9ee70aa42c1861c8a1718ac285465580ca19527b8c4cb098211ba0acc00f02b131ee63d81728df701b437d44018b121002707c2531c1d3d967b281e49edf11a423284e29edb372c0fe4e638906398a525ca4b14460cdc5194f6b99463d9c1944f69839601e22a6c54d0a921872201c5850c3a15342014f67810a079a7b2c08503613d8e2898f61999e37a27afc49f02e13d760858cd49eb7150c2a0861c9eb317141324f578c663362325c57f0afa11ba293c3850c560a8432585269e9f05047a740cf8b1a033a7aac23b0ddd3d4e2c085aa9ea3135441d4f4f9c7e02627a5c4c71e953d362b4885086430c841ba4f4b89a201f27a4c62d0bd93d1e1868d2c9e8b15844284f43821e3d0603380b89573160420043a7874e10ba285c50b01022ae23adc75b15072a0c0be817b14a13cfe252861c9df7119423685c11df53c8600b8d5d006607a2257c4af0e71241e1f6890707c93c7e0a082b4812f38fc04b4f1d803e0534761ccb501613abe2a283a892db1f0c3b182690f711f464b68f211e3d0ace3af87c104ee1f42049c1410126362c1594b1396262d845cf83db1411393e025802f006a0dca4e1c37d1c9d1d6e59e89c314c51a563ad86950ed539865b08b8b078a282270ec4f50649386622385f49c170a346dc4d958c1e180c2974d8d8c1e180c65b852e9a43130c266807c819f033c69a8cb9007e3aba640c6030c1a16aa341cc81169119be30685df10a1092630786030a65075e26584c100f906360618222822f09a40c6862b0a16045c0eb81190236387208bc66f0cda1a0c3458249022e363265bc4c5099e01f21bcc37911a11ef631985348177009c02540b58176000c05a40fb81ee03ec4fd42738f7a09ca645c1dd1e7132261ed8de6960f26240dc8b06902f120c40b493388f624ca562c48515892f1e2798e60978b11fc7054bb58b863652254c58d1d8500fe254803e95cf0a2470c46538142194a55cc3851a41200e401880e95072b740bb8a748e9f1d3c3a2436186c232da4e1c179159926461a68333132126be250846e935b26bc4e18345069a0ccc4d64a59978a2b9c0bc8a82932729644c98345069a263a4c9c99306a62ed252ccbc717760d1c4cd49cd9e12165c2cc8ba28fe732243f98c8b0372262a404c17915bd200e78e88088fef200c3fb89cd03722ae24b6cf1f12bf0f3c1e88a0e8ccf199c0e381c114b1199e4b681bb12bd05fe0bf86670d1d305627883249387270c19a83471829270e4db832f13852bc655a8af102f2313a79eca6d1bce2d6a79dca71172a05e456c4f3980663ca26b7c48100420f6c6b7855e9e6f26240bc89669e6b25c45a848bd917a1d42589cb13141e0f544fe4b1387b20f5c5b34a5d94da2e0c0bc8ad492e329940bc8ace8fef200c589422b8456089c11687f692c7128c0b64803900606ec4b8480392c6070452e47f3991206ec645473b813e063a292c5251b1908ae401822b0fe51b5e3a0873b04521d4a292c6d70a4931861dd83cd18c128ee1e983cb077228ea004c02d0011379e45684850046379a799c481158d3cc605083c51a8d3cbe2f78e870be53cb62418ba4958b11f423b8ac49e5711e423f848518653ca6251816e9e4f1254792c1791b8932b66568483090a2d9a791cb0303762e5a790cb9907b6281a78fcb6716be0f4c4fe407b801e01ea2aec53b0ab92bfe5c281bb15fd3c76203880a9e372c1c5a881b714e91d3e3a984090e9d3c6623f84731579338601083db19c133a62a88ce89e2f11fc0a64f1594da071c4c04c7398e63c545b782f316c53c5617d830116ad31ce5b68b5f05ea2e5257ccc7315f13c4e53a8b0703762e8263ac333068a2d6257dcafb0376299a57eca6903762bf217ccc7505f22d8c1788b6e98eb2d6c5b482f5170531ce6398b09036e29da0dec1bd18ea2c2257ccaf916a606ec5324f1193360cd45e14f0f814e0eaa1e1ca3b0786287a786c62b056d0cee4c28b5f06762dd2785c9890b2a2632292c62b0a490be617c82ff16ad3c2659c8b950b2a2e622fdc5fb04913c1e05683e89e0b066c070828504c5385670a844c9dd3039c7744f038742113a780c29119e10d76278835d06493bfe30d861909e606cc3fc805d0275110622085ec82bb00b40ae4ee3831201040b94d798c3618647718d7902e533a605683ae9877183c3038ce898333064628833918753a4e0058e929dfb229c1004c4b8c1e181c6254bb997aa26641a98bb8906f087c0c082228ff3018449142738e1e1fe413988048e3b1c7441b4efb8ae617b277cc4a105d93ba6774842e8f8f151c0ff426b84d61f1a774c42d0746113a771c03b1dd1248e27981b28f7b248c3dd47b1839e074414281b28f43151c771470d8ada215a2bcc5790f611bfe37f82790f4109ae386826b0f793ba630d860f0c32181c7744ef789e20ca277ac61b0c323bce02b805502753a5e30d861903ba) (ReplayFast.packedGroup 6 0x127c0c28d369aa335443a5502390823fec3774f8d851204426bfca71077629ba6acc49508f205e425d4cbb804235fa5bbca0707962822400c1791ca917e601080a11afd154e11f82410116021c09c8133025a116431985111ab217e423584670afa15347ad8dcb0aa601f47cc80af0b92005c5bb8449008e20025bbc125025a043c08880710529200605d83e88bf33564288808d0116116465d8f8d06ee0e1c1b1835f100208ec120823f044a01fc3fe87450fea1e9c7a781530bf22dda400c24101760ddc120823f02720494096807f0096003c012810f021a200422183b107d2169c63945db8c4a176c15848018c660894811861d0bc61f748159029100140ae8149019105940a6202833aa04716846394f8d8a2218cc29a8511011604e422c8d0309aa130426582eb06da13d42374cbb82662ae41b183670c66144465d8241011614d47c08e4f004a26b26acc1331ab22ae41b190229ab314448128f8d0a2208fc120808d011604e4099812508b216846818d591f361a5c14b81d118b2409e3f987669f3717242e68f709ab304e422c8f9a8013125c00440fb81f635627c6d0270a22022c043813908b23e3468184d509820bac1b684f50655409e81385cb0b8e3dc42889024a04f144409c84591a064096319852ea04718cc657502182660352384c7e104f21c2280fc97f16b20d4c5bd501d89020b1a74cc6331aed369e3198e98982f072c7074b778542369c151467b8cf619722f8c60f0be10afe14082be93bf17141438d40938b2e7464e8b769373277c4e28c17068226e2611c5110a5d0fae22383ea95ef2bdc53181bb167d25de57b8a63037225da18ec31d0c71149663b8a1f0776308a284c5090a490ed61da8a1aa037050c08686b382560352051c41107e2028c29f86b3073140663128f4e9e4707440e7827f03652f761dd83d117b9247e2c185ae80071b64001891e9d833c8c5384c6782621872622c4851d812f9e5f382f517fd30a66148c450672319a80bc3e90bd60f9280ac4850295404e5af833916e9404630686030b5d403e1458f7682bb125c0ae4cf98c1a17ba15dc23319f2092c15d4ff3842a05c267cc1470466030c7f9821e8c6318c467c4d638a220db22fbc08d0bed0876231846b09822c32065c583043a358c065500d9b5a043a805c23b1b1140266468e06a00f050c7135005804a34b2161c1470c6e08cc1614e1b9c3604fa801c8411c0e213a077c00f001a040c07750019efa306c6ad4e159c2a113a7ffc54d075d3ff61428d729ff712942c68e8c9ff312942c08e8c9fef13dc12981b29dd714447754ed59de63b526d4c4851b513fd62a285749fe718141614ff18c06154a7f7c62d0b653fae7038ef71fd53aae2328eaa9fdb02b465c4feb994607924f5caa115760f144f54fe987a223d27f3c025052e0742795c545075d2a9e7958ac5154e11cc5524fe58ac2159c237496b851625aa6d4c0231b520b1a7f1cabd0b2a2b0211ac635046931ae09280d4949f381c65141eb8c6207aa523cc6b148e0f3c5274c6b87a20f6c6354f85806a00947c24c1d983a276c60e89cb183a0d144da4fe18216329a7efc44f089a3f7620e83e89fb73ba422647ff86f61ffa356c46d0d593f6666780768e930dec3a44a8f9516164c5474fd7865e0ce46284fd583a201640e646b18c0a1ac2329c3bb0ca523d624288f49fa704545904fd18b0216ca7cdc62d1f353f3e3178d769a8b030c29b41bf9a8a02d20dec267037a06fa0e4c1c914ee070c4c54e7f8b1a39fa3d4c31300951ab60cf86ec8d4f12543d446598656155c32c46a589ea108c19546738996192a2abc6551ac20c9a27ec05f06be0c9a230c46b08ce1372002c3f10926164c1dc853b0ce6001416e86a70c761a9436286cb08c213f42ab42e982ae0d6c168800b001a3a8417446738a76124c23d83f10b260e6435686ab0c7a1b643394fcd88ca21fa7e5c48b0ae93e9e0af81e89eab160c7aa4d8b9b1602527bbc6351f4d06ae0d580871eed3ec62328fb09f930f8c76c4fc782223a1c0864fc588d6119c2714dcd88ae3732292c37d0a493ece0a28fb29b270fb46c983e89cfb14ec0508e7c9f870f8c08cc48b05a5026e57382610b9215d204ac0950232026a1e5c3cd0796283a4e1c0831385327619c8c9c9e670a347bd4eed88c611ac2ba4c59835601747764235846a160c2d949b786960d244db4c1d983a0d1c1a98c58983b30cc1a68c1c947f184c79c8220944f1324269846e938f0d1451f49b188ee3cca41ccdf305a60c242338a268f2b271c1a6834513611e4e3ca87930a0a20e27e0c46908ca137a254cd35007e12a27dfcdd902192c366a6852e8ccf199c5868aa7037226da62ec35b0ed9309624a84b8947f0b1436e83470686276249bc937148e30ac1e28c5c926f28fc1e883bb1849096606182a90c3a088c12c893681f703ec4a880f912f13ef618b838890bf120c42f855c9f771864304852e9f7314ec1cd4fb78c6e14ba7dac56b0ac611ba7cfc2ab0a361872075c0eb1f3d3e1e0128f869f670a2c6e44fb188da15d27d7c05f06513eb60718d909f4b0e047d24fa981da369469e8fa89f5703b47d4c5cf04c13e9e11f82bc9977160465d4fa5870620327d1c3830ea13e862a28d1a9f3f039c00b4f9d893a3a327cdc51103ae1872217c12d085d36960768da49f33)))) (q (q (ReplayFast.packedGroup 6 0x251c75988ec831f013c094c8711255013e16a818f0252013c1f88929025200b41798131119a2394433893111ce3acc43b42d58c32182416a852f11bd0b56432802d11a211dc09482f3209d04de2c98412825300b416a88d10602225c094813705ae223a094c2d511a2225c016830111e20c34094889105af00b40bc88f485ab11643b6890f031f11647de4137805a0b1409888cd110a0edc488404f805a115c179818f009e202c09b831705a904de01682f308ae0b1416b813710fa207c1f488d1005a0de466e88650c761a6420642d791a200b41798131119a0b5c4728379123a337431d8699076e103443242d791a2182422b86150b56249c2c9882a85ab00b40c7804f123622bc4978353109907be01981851b2d063e22b84590fa904de01682c5104e2192094c02d058a04c44668885076e2394494404f88ae115418d87e2800b0bec23a8004805b013c6848609005a18542d588d1025222ac09b8e73126104de094804f1a12182401686150b56234422c81370a46253c2c98e22826f04a40278d090c1200b430a85ab0c3222ac29688d105ce20cc2c98919129e0ccc493887d0d8e0fc449f4129809e22ac4a2892b06662484457834d10a9013e481845708b2013c177884f113223ea028c46b08ce1382027c7cd005a2214486893b0086013c47d88c111a211d42c9855b1f1e104a027c051005a2214486893b009e104c35a86db0ab6120c446404f809e00b4442890d0b26234418b83e910da23fc1c98359122e23f404f88af1212211c0c7888c80a311643eb404f805a221448686090c2a013c46885ab0b26208a027c02d110a115c22c876d11f6013c47f83170f961f6422c82d51029013e22c876d005a243447d888500a20d6447e890908f622bc42388751152013c276845710da006440f88fb005a243449d83f105ae0b64752891680a311643e9402d826e04a406a8131119a23944298901111a240c43680a1104e007c4df86510cbe1e8c429890310da209c4468131119a239448080a1137e1934355801f00a2211c45788fd08ae11643b684870b4e23ec1f888c7072e237467587d5005a0c72028c131119a2394429890103de21b405080190766014409b812901aa02dc3268651111a1aac32f8639005a1e8e468837902f2337a016c02b1e4a0ecc09888cd11ca214c48084590eda23ec463802d0f4507be43288531206209c22b8131119a2394480845903de1db447d83f10fb107be429890308ae23441bc88ef03de200c02488d71ccd07be429890311a223bc0f783790b22212c446405180a2013c45c491191ca2442827c131119a3cc449488e510ce24c475988e6a09b101c3f2504788ce137a442c827110a209c1e7886c9d67120475948eb8a7623aa2b9c46b0ae5226622b84590fae0b543f247a391ba1e8c44c48ef85de0c044774fbb87c639b2792c131119a0f8c48146778306127c33b47a383061e8a75fc01503611abe17d86ae90a704c442988cc9ccf115c6a8cd510ea5230622b8459093a0bb2357c3f111821abc7334d05893e1382335c2470cd523be477845708b2213c47d41bf804206fa460c3f119b922e647e88751151220682388149097007c79248298812207a29ac0251d7e012a198c011009504c6198845508b204c419243318662237c44043318662212c22c8455064a2302198c45908aa212c192833d066e0cc47dd882919a22422198c331066e0c4c45c4331866e0cc430c860911fe0c5429a4c4180163afa49dc53b0a7a245e480886711b9212e3048131105222044258917124a0cdc4844917869e0cf447e488191020d2419e891a91032494198892e909711942368c99161920a6414885b067e2492414c355067a212a098c46508d2115422c887d18820c9c0088d05209a10c40948131021e413c4a288811276216c48b83f101ee20a2827c34906aa21fc426504da09a24241aa8846a09b0d3c1a8885aa09708ec2c18f550b66127c6cc50499a3e382275dc06101a63aea823c37d1041411601f8d34a087121c2d388f89b3f04546d246258c4a367a820c35516c940fe0358d9ea07b16042d74f4382861acc6c8443986560dd206cc43901b13c7e78f86930c920a82093c12f024e3d0a81dc4870ae940e61d183e4928700f44a1503789a2131c2374d9d80d2367281acdd9021d40ce03284f9035d3e360708f8ca0630cac27a85f2923f18b448f4f3f842a163a762c08b002d360e132813b03b6360a346c44320611066038806f019904fe7628d2e81b3036420c868d027d19960148076873702841cd44bf8522044a25ec66502b9116e25f845b097912862508f3e9ecf328c2ab8c151ecd40be65984f71f69398e29e8e62a05718cc8174f8b8c1e14d2633c12f18cd1e8623387a08577051c15d47a9804e1ea24e3c377138d11062e184409d2f11e47c5450b8282142a665ce9719954056072902a9f4f008c80a4f7f8a263e9a4d8c48513613d1631b8cd89e1b11e47bf4ed782823c321d3c0e7074d35e62be8f44982f016460b42e9860a0ba23d0c46b0f41273611289cc999713cc66546f38b0e1bca630c3d318c1128e2518d7895ff135c76b45bd95fe29b206dc0db0b7940c60718dc68cd714fc33580f29573031455c4f599eb20a4a041c0831e9d14260a08508a05f1354663502d847e15c241cc027107140ae0f98264a053) (q (ReplayFast.packedGroup 6 0x3c947878b6d05e22d7a7ffc063064d3fd6423816e9fe727840bc89ec9fdb13342374fbd849e19027cfc41f08911dbe3b781530ead3e6e26a86b11ea13d6630e8e749d9f1e0c3bc840b0f1d2bb611687ea95c7183c2f94a7b9d9e1e42529cae314f6294c0bd8a9695c72b8c0be817715d92f663068bd898973d6414d45db8e1a176a0b6c15102da0d6644583588bb7312c6a645b98b72176a43bc2a910ee3e4e8228e7e975f16ec2ed4ae395c605e45d7426f84de1c127c7cd3d17211c0e13482750e05097e13180e5111e097a7c5c0eb1f253dce0ff8dbe9edb100c200846e8193032468a4f5b8a263ce279bcb2f16660cdc59d4b0b94f206e45854f2f9e6e2562796ca6d16b62dfc5018f151fd13c965b48b5b05e62dfa78aca6d15aa05dc59a4f11854e04ea787c2fd05ee2d5a781cfe50bdd14b6317852d0c1e3cba564cac914a1270619989c0992b033464a8ed49de713dc0d6499193223c424cecb2d14c6071459f46d78dae267270fca9d0a5d2f6e24582d08daf0d045ed422b84561b5a0dec1bd1c3d2bee57d8b649dab126c2c74ebb888e0fb2752cb97038a29c217fcb9505fe2d7a745c1c914ca25e40e38b529ccf3f9454e4e2780422782711c30316c5384623f8f2c9bb7051c6ed46c78936127c3638c17193537d60998ca503d137c609290209b9b00940254dcb80c23a2a6d9ce111955360e0d3824b1b030aac1114d7586ea19fc7ce4d6d89f611ba699c061036134561cf83fc9a173c0c22645c98b9a172481b4cf388b233ca683cd4f1c79340e13285c91435339e02d83749967092c08a842b09f5325e30e854d07d1321619b8c4698f7184c30385ae98eb02e40534c599fda330a5f4c49d08012f8615382d7149b0b645264bd989f616125d8c5c904c92eb63068bac928b251436a45ab8c9616aa57ec4f715f92eb627d82aa9567029444745cf8b9e2aca587c62f0a5d1d962868fb50ec92bf612981ac9587180c7c5481f903e0baa55ec84702d52abe10882d6925b178c49648939126049476884690c312ab615582d695571834127821e954700dc0b849278022249a550c35902e12a6e10a82d695130f5c1e14a5f87860f6c6184a5b815e005a526c5c908dd249e0058926948337342c4846e944b289454d82fb1549289618082f31559286e2e6846e93c7029c1d6492d8bd20b5a155c58b0b0e11ba0d2c2ab034a094449649bd8bc20b5a4ddcf9901d610b228dc51b0a2e3ed454e497d8c5a167c3638fe492df13d416b4965860238ba4b0ca471855253e2cf85a505ad251e08a815a85eb2af455082f515552516128813a90cb381c1c4403d807a21924a1c05d011d24ee49d89431816165c5ff49438b2a1664601460b8c16186c297493f927e2f8417d8bd8927f0bcc1808be8927b3a7c726493b97622ebc2c98bac926b18bc69085ee9263050c7df492f894e3fca496cc93027524ae31685ee925305c46ec8c950275249e0098f20924b04b4490c1250221247630686030b59246e0838101027524661e88cba922f050c33f491183f211ba487c64b063524361ba838c921300a4737490383023662480c0d301a218e247fc0d301a204ea405c05d101523f631c807691f7376409d48f189160f847fa48ef930a0bec4be413182623ed2476c639002d239e6498ccc91cb01040a188df9bb2044246eca79190a2e9246bc7590eba08a43f548d19e2a2e12466cdd70f09230630286130a6522e6356846e915f073c12881d091572bf45b848a9890637d244cce31167d225e43d87ea91233ed40c7488f88aa07fa0e0c1c1111e26ec0dc8b0e911f06ec0e3896e911b05fc15b488584b606ca43ec2a71f360b5a43dc7cd08121f9243bc2d507cd18d611f86350b5d21d64ad8a8901ee278a0e0c961155e070452d487194be25940e08ac28f0b1e143bc486d814e005a433c0e901ca005a432c3f91be1216e4de8c7516f60cbc5b240c7818e02ba2e5c2a9018604ea26dc23b0b0618b47f785af098e134426d8fe50636145c825442f863e172c217837490ab06940748db303cd214e1258c1a909b031406a4847807600dc09d4837825a307c641851506e520ce05685510329209e1ef8eae8d7b11d464b4485890a35b2240c4811b010f561ed86bd1a2a40721e1c3c3104e29041ea8a1a904f0ef41df8a2487870f0c5264813811a20f23bfc061027505160a280e1050204323bdc8130efe1dea409c503102510ae194832709ea10aa016c02d1b05207e0168942894300b4250480b805a3aea3ecc02d205d1f560168f6c8f4700b476a476d805a3ffa37ac02d200d1b560168c588d8f00b47cf4259805a096234cc02d1e1d100e01684028c8300b44964639805a3bca2a6c02d0a9918760168f5a8c3300b463d4615805a35d2304c02d1ee516d6016893c88b300b46854457805a16d222ac02d1b95104e0168e26814f00b4053440d805a19021cbc02d0de90de601686d486b300b4699431d805a340a18dc02d1a0d0b9e0168cb285b300b467342d7805a187209dc02d02750b56016854d1545063e32585ae826300b4279902e8253006c00c89e2809f11ac2a48223106e3662016c129005a013c1a2832f124904a6016804f068e0d14457885a809f013c09882ef025104c6027802d031e24ac18b88d108ee04c449a8f3110f504c6027887b005a04c446688e510ce) (ReplayFast.packedGroup 6 0x1dd2387c06b0df909ee865880504f61c3a865c27704ea1c7a114c7eb0f8a08a43d950c98fd61f0c11487ae8eff01743bf47ad8fd61eb411487c0a18f3b444a250c3996e334a826cd4d0a653fae009808f14493e861af813a99cf095c7d04cc580aa339a5f4c0651fd5265e02f832a8b0b16144cb835106a62f424cbc99b069e265a5ddc3a319892ede2b2856d08dd263e31c80748b0b2eec5db8355131d15365f4846f0b0a1532809c51321012dee8098b968e8f144c7044733a1861cca3a1c7eb209a1f7239ec5970fd5142639e87430a121d1a19bc33716f53e8627b85d093c70d647fa43f787ee278a4bfc0c5148225fc3098fa1135d00f601e83748803031469a840102e143161c688d0903f127440f50c395da1f0277ccaed0eb91f663ec89b698ef15f469d4c2f8116365a2afc45908dd156627984f705cd11762af845d0ab1271e04e8cba936f168c2ce831b0c3a40ea1fec84107f732e464683fb07fa129c29b49b3944a0802384c42707cd09b63dd826d0fd9149638487c2876b31dc29283cd076920d62d2861d1df112f61f884bc905b30045ff852317e11b7636e89c7136e30bc1a689b2903b20d41be881c8e2f1c5c41650c18b26212a77cc5d1129d036638587e70f8a03643f649e593ca0f445484ee78a3a3be2095c12b1dcd42fe0848103027542f65c182fb16d110861f6842107d142ee4f989e103762832564cac915bd42e643188d507aa22c285bc10501fe04ea82ac9cd0fd52eb63098bac8dcb118c3724a898402147c3204a5f972e2d7c1a28b7e944b029482a43c394be0f0c1ec8a8885eb289417a50b59b1e3ed2853c1cf214e0742192c4f1064921e61f483ed1b26107443c50b38f8e151c788c0a9014a3c440fe44af8fd612bc39984b10f9d12be25a84ae884310841d8504189e20caa4c5c98b12f641045b0498ba1660d3c1a8898aa1672e741a98986a03f328c6e74e238fe6092c7454dcf9b9e407a2d6c62d0b590bfe71182fea1630f444fc4fdd9fba0fb24b7c51f0c3913c6278896ea11f06d48474cf79dee33da84ec0271f85420e84e90829ef33de43f4463f9ab211e431f4a3f9a3e28fa857cb5b14da2e1c6448a02a15b05e45704c8b8066322c85450ab8bc23202854c6091541429e0cd82969cc7398c5654e23a14e388c5ad50a785fa42861808b829dff0dbc1b68e21024a04cc77f4d0b9a160fa27b6d05d0401363e27b84f3129d25fe6c78f6c866b42844bf8335131525fe1a6833312fd42864c08b7306822e1219ac33516f5254e01189529d430d6c7508e64955b0aa45564feb9fd642426e7d0a11b9e262a67bccf705ad428619c90a0a013402471049d193a203d452150a5875a2e42851cef70d4a0b5a850c34112f506ae0d587f2920b09544828202a073067c81c509f9ac234942fb509d8046007284dc46908ca13824a9c01b003e254a84cc0e118610bde18182f6a12f280c1ec8b869013202453b50959c5e1e541e988dca12740a46468318a12319547d58eaca11f40cc3f9504788d6411a17bc2f716dd42364f68ad1078a2b5a845cb2f13f20f1459b50899afe27825cfc9ed07762b5a1e5c3cb16ee0f4c5cf507d95b62e6c0bc8a729e1341f45b149cd939a3c2459e85931681421e42e8372a10b347c0f4508392f600644fe401d803a2562840c1651bfd41fe5ad8b21170e0f54501507d95a205e4533507b87aa298283ccb35165e0cbc599503982ce11ba0e1ca71130a070c5a64f8f87663e3a45ac477116a0b1a773c123021921f6319887c89b70aa426d4d9d84ea3672381c0c31dcd17e61e285f88df31c0c37c4ca1894a32827f0c1cb1fc11d962878764956704d4559489383b6224a1eac02107a9013e2a8804e9f3b110c81c46ad88ca1ab23d0c46d0f4110be28a842e90ab021442a4e3b804638ea698c3091a61171e1878f9c874f171c1d35077883a0f74232832b002a119c1d7435982a20d6273ec3c71cf9026e070809a875702ac1d5507593f22cbc5318c891681212e24a884a9d4b3a945a64c5194ce2d940e3897a8f2b278450681c712a10d1e3ca8c2b13aa0d1c6285073802e24460728910a0e3050c6a188e6a0df2d7c5038a7119122e62836c3e907da110c1d8506b9d26073a834cb9716be0d4c4c25067804a01d4198c00d066129ee2a38a7aa0cb1fb43e282790e15418e294852b18cd41861a78b809a0f341c2714c27839e41740d94a8987822a246134d87a0c2262c6c38980a0c341845ad8353170941861a6834716c9416682c8b34864f0c94193846920bf00440b7505d839e092c0e8505b889e113421083e8a02b405414b5059967e0d14597454d8a9a0ffa21ec48b10fd10ee21e871f08761c5282bc287036524464888262a0ab02a409d4e1b97c20a5a414c8d306a620fa411c829104536c631985ae91d3005407488e8904b03146eb86171ed910f621e843f10491c5e21f87168ff7204438887fd1c361c446d887fa9223068c48882609ccf11b427b8ed505ad033606683fe9adb35346b64d5583ae169c6a0421d8c5e0874297850d1ccd30c603081b294bf30c452f8d550785414e227841f07d1414677f81cea09f029c3b6504b8b023fba822ccb705ad290652082d6a06f075c18e502f8c963d32810c62f0be529ee2a280ae8eeb29ec3ba50078a26258a792c64b10a13c3e69a824285e3))) (q (q (ReplayFast.packedGroup 6 0xfb42bb8db702ca306c0c681d1039a40e41d090f9089915de049853105520fa40e6830f0a62133426182490086011c069886d1242358a1d2c531099a090c2998cd9009e35320f5c09303d60aea192c4cd09190aee31b80931e8a0a941f485310a6632bc2668d4d074a051c3b38043008e034443680171dea1fca0f5c3ed1f661b4c298850d0a1e1334685846e82cf30ec369409381260fb40b384470c5e11041c3831700f218bc3058e45064a373a0b3c09321e60fb415d844d1cce0fa40f58093160e33fc2bb83170286399c6ca8e4500920634021804701a2090c0b390fd1bb200b414a4b0780920c34787457787d233fc18b81431cce0fa41c382ef0c16010c023886d160d0aee1f680931fba110c03c8dce83d7024c2bb81eb05750b5616a8ecb076107ae18b83e903d6306c31b8fb71aee3b8473382ef160f1fcc86f457787da18dc0498079156235aa15dc09307da0aec22686370aee0c5c31b8fb71aee0e76770902685770fa41d083ed08863f747338637054a2c1c671905305760e72671c637091a2c32583c2991b7524d667182111f55024e1d983e9126a024c4ef8c1b062e399c31782ef1c8a14bc7308175160d39867ad818c81270c5c49a83ed07d20e1c1bb82251b2a182c730806720b601bc0388101020e44342898d771e0a31f46ff861f014e01fc13680930f8944361f68c930086308a82dce61126a0fb482d8513199e335282dd05b00923a4c3058e67070e090c06180d30f4539867228e67126a0fa41c38e6102863ff460d80490086011c121818d1bb2172c87b81ce9cc30fb47ef8dce926b398461d828d126a3eda730ce670c6e3ecc15283ed1cc208cc1ce4e61891a3982733c4d51ccd1dbe3b7872686870d0c5b24e679c8a369a1cec529099a130c1f683e9192e3f7c226846f20a60e74733501fa03e1fca885c0d301a24416012898ea0a7130c2668d0b089a414c6b64e619f663edc6858d4c94630d3c19c8a30960f2c1c8824b6796b639845bf4b078fd6442c2c98b66873f2c1c53a40cd802a0e7c066510b94ea23d45b14b6796ce23d453c49479a6a251a884c079020e23f2883c15f1c0d4386783888e8cd7005c3358072911f4384447510596be23d4538507ba0f6299c4fe8941163d41ee47a907b14f1440e6b88aa303c943ce0698067017243ca83dc8f520f627824c0c98116e60cfc5c0510197221f7255acb8314da05f459a4a5b826633324f4c5a71af9238e1db89e890630c5c0c4471f946a313c4718ab48e33376452d443590621c7c21a87189c7f050471f80909a17342c227481586f62052063d081018e40e287fc04721fb010c49850fb887e1c2a87cc07100de376400b80c7874a031a87bc1db128543d602382d2956f05ec55b45b38c9616cc263889091c711e4471466b9bb202ba0dbc1b70cd5241603089049d430c347504f038c063c0a554c03715512eee2218bba83d70a0c0f54893825a224a659c4f321e909361268cb2a0a7170c829402d854e00b25ecc61317b1399e2798e66a0630f446a34fbd80b640c2781c60f1f793b463168f0291bf010c46f4d278f1a0df43c04437886e1bf237cce071da20dba054c1ff03fa02a4693426f8df21edc137875c949f293c8194ec79d8e26ca87ac1df1da143ce06890f1808e23f21c1c3830f1943be02388e6a1db38b4875c04721d3010c00b4a418c0a29025e9ca5d0e6d05561c68154979b2f4c5e68593179d435651281fa906310fc4184817902e2df2860c03301752dde5f88bf30b262fda1e5c3cb16ee2e641ec8b92921b24341c85097802a02bc1d1832a905732342fb882aa0e7425c5c04c6986e200fc86a4c5b853a043a61acb7f17cf280c5c38a6d1706430456a4a43948631a41e38c5a8dc71b8c4c44aa983b605aa0b0c1611bfd2436182890c82e737fc0b942ab8556090a49fc93f17ce2f7a552c19508d607b239fc7d1136241bc39f90731bce43a24d8cc3513622aa423a8aa490db202c4a1886c83c7005c40581e2a1d306fc4f050e78422093c16b50e59ef2438e2f88372a1bf1f4486f43c594062df41e28b5a870b0e143f450e1854e07ea86fd0df20dd3bfe01a830d06c10bfe17f8efe8a9712942a550dfa1421fac2c98b671bce29e2850cb6314162e8c7598b28a0e72d8c5b38a67218227f277fcb7f21422d6a730c3d114052ab62f88f8706dd15ee55682428af315ec2bc4831886e20c26cfcd9f03f933f67568efe8073017401c808e92433ab40329072906f0dcc41b89208e9b293c75641e39aba078a39fca511bce2b42395ccfd03d10ef66b086550bed0ed61da8e6117120ef45af42dd87de0b722eec72b0e7e17743a650dd80de436e0388016a1b3083448550d793da03d44b342ab8556063286ac36f06da022c79450d3888e12fa868c12d024a0432867c51b03c93cfe58e89fb16863acc5aa4ec59aba079a4b1c3fb1e7d20ae01f816b12c600dc1ba45f1810e3b12205c6070be106360c68242880b102c202882a9f4310947d043a7874e07ea61ac9b1090611e461a4f7d802607b2411cf7d1972090a136c26d0f891aa64118802812b01ac04a415d8d520572389c71b06fa1c4a520c60d0c26185c5204f119e2207fa866c3830fd13be677c87229847041c08087a28a7f308c29840098a7e0022611cc230711432e72286ee900b1bbc115477584f6) (ReplayFast.packedGroup 6 0x34437a81cd054e095c0cd894f15360dac1b28318989b0384153862d05122b9c2e28dd51af2043402e81ff02b217bc6e1894f1eea2a6a5f5c63318ee2f825f1d0031c412db61b68cb306dd2bc68598264857f08fc15f47af8f3a054c3d74a35803605e431f45ad8bd616b24f5c23b0b61248e3028211111d13be6ef84ee910f14ec44348e59a3a3a7c854481b82661ffe01288fc8903206c3ff822d0e910f6e1ed848091c70f3407c80b491bf08141184839830a00cc6e64837848a397a40fc5830b591c7e1e888ad196a02d235fc02519920cc435f86148be7181431b818c8af7211c7af455f9b163b5a274c8e313d502e614880b9091613a40388e871962050c46f452d9a3e248a05cc291017207421e3cb07161d02e61488e191c560a4470c807d0a5a2c1c6d68ced0172119467784291ef201c40378c9308c632fc20c80f110a2239c41c804900860ea400b8e5d013a07b41e38a5d1aa10f1e5788c4d146a314c1e3871e88530c241b6407d852201f42fa84e9020e01bc03882591926064a03ec259009201f2169cc93123501f603e85a71b6d01f603e82d321a610a2169c07d05a6111c21442d38522096403888e484b313a403882d300de09642d388e684b301f468484e905a63d042438fc109ca2fac26f8259093a0c5c148885b106e3042169c29100fa13a403885f50202041c1698ced1f8233bc6848e2910b510663028cf885a724ac5f186110c2909662f285df0c3a157a05cc07105a501f6317829100fa34842f984471a82133426c84d51bde3ecc3178db71c1a15ea03ec2590522074403e84471a521444317829100ce02e420c8b6d1a8112fe5b289fd14ce11fc78e441980fa111c69480670172041c080806f0a220a442e285c10d4a12fc09d83750832207a25fc08d1a4501f6288862f1e020a442fa85f3097e121c03e8fbd093a24941ba42598712378412c412f825e02e40338de284b307bc7d9862f052236dc6aa81870486383415481430186350c54d813b04b218346e885871a82111c73a4e418086324c3d14e0d9b6e3ecc148861b0a262b8c58385110a1a143c7f28243018613a40378a9b123536de1488db383a201c46bec06f11cd342e2b08b0c98b7075c6ca4a4b801e004c0ac90349463316c0894a1f90b2342a50cca4b1462287c19e8a189ad72c4c83d4a27804a185248ec5ed123a17042df8a269a17372c08747b99ac2036e3b1879d0fb61f7c06d87b8923b24742f64cff9c1e32cc16b4ce78c6e35da671cf71190100f6099803c99b703ec37e4ac78766336a547ca8f0b32165c5634cdb875a0f0a642c049072131c62d8905498cf1f443ee4a9f80da1d7a4f3c46708c63df40ca49558226255437e48e393ce0f4447149e7953e0eec4f34c3b822a39047064c33862639b260ec30d10812dae4ff85f916d5304e2c4815a8c4f1d44313875297fb1fcc7118ebf03f52f8e7a5892a92a713b40cc401d92a600724eac9d518e12b8e3038ae293ab27547698c2a96db0b9c7ac4b458022003466d49d586a20d3c4ea480385ae08443ea46a989b2135c202c6a9080a200a0a5c01b02952c960c08e06963b003c009804a953700bc0474a13825a059a1d0cad907422e52497c847125d2746703851d1535268e6f38a748ef318147f8437f86fe1de24aac9a312aa27424d1ca13134603dc5fe4afd867a304a3c6cafd19960b5a1bfc37f0f19104e09586d50256104a252cb4b169a2d4c5a28b51000a2d5222ac45519ce0b5a1f9c3f3094a15242c747e18fbe13fc3f0496f9afa40ec2d1896e960f181c30785ee93b73d2c7a4447d80c2363c0d8400996be2b645ba8b2516da2e245038b9708fa13ac04f8008937f2d145a182f3169926f625082ea937339fc71e82ec8853118473a406386ea018c2148c66910b018463384f7110919ee33d8cde8def179c4de45018a021bda214c429065515ce23185729333151c0544347868e0c0c60e494da0060ef2482c25521a921b60a987b2909f27ec5328b43090a2c72424d0fb0fd91cf61a78c848437086c10f84a71b310cee19d8bb30e7a26e2400ce39167d1e2e23687028daf1b5c5f146d38da626d44ed834f13ad1b4e3698c3306a231b2369c35506a630b2305cbcf142203dc4cc4589909e39942c48d1a8aef1bd42bb8111025e26ca2bbc0ff0b9607f2239ce1114ee11cc53a4437886e1e2a0dbc4ed036d0fa623382d087ab41744a68c26874b04ec5128904874329c45928801140d0c9636f8d17137d0aee745878484f72d945d28b2b07aa28320f5cb6511ea29da0b3c133015e17c2063c1a30399024e6908d94809f024c0638edf009e18bc1f485310a66336426184cd0a1a07bc76e82ab02ce0aea063c4d50dcd013e02781eb048634d4049830f0a61013e0278093064a07ac12180c307d20fb429888c104920e942618607018e059413d829b052a040c084844319fe00b46d9427b85de0e8413d8cff18363b740d388488743050c02390f31f7d09ee3b3827b1e7d031e1f481ef04463c1c3d08cff1fba26b48368078809f07ac12180c307d20fb404985311182092426184cd074a181c1d0804f008e034c8408f0701560634063802d1d72073a027c093118214c406182a907d2010c02381ef01a6013c1878223053a3c1c60d905d21c61e8a1d0c09307d207ac12180c3074a181c29884cd1182)) (q (ReplayFast.packedGroup 6 0xf342a28a6714e63f1c478844501ba0eba12cc009013608fc02481c1044a023c0a1900b05de164412c8d790ace099485585eb04e2278453883cd14e509c61408271172a0f345cd42718b4a16444258277111609c456c42818b4a218c506894f1a3e05b477089ed13e606ec3b742778b4a16441e6884b11962b6c138c94f1a3e05b2132c14316a229944fd8b4d10960f441dd83cd159e2d0c5a58b4f191a0eac7e34259852a1f243b587ef16a62d4453281c70a46157a0e0c5d3052a06944fd8b4d07a20eec5a188f1169506962e9869504e209dc3db41458e6e1f140a287ed0b721f9a04dc09b0092050c06a80c10f52011c64981a500de0bac0e741a581360c340248143201600240d28e51213e0e320d2c08f0092026c186814301aa011c05f80c102663a7c3ad8e09034a0dd47c3908f0e4d06961c6809b81360124047814320160bbc2c88ab5170629b4501801f1096371456a848f1a6d026e024808f0286035402380bf1d3e402c7d1809b1a62439204dd0930eb5023e0a1900b00920bbc00484c7011e026c2d380d5026a14dc18b8315061e011c6498843034a3cb40e0901b198217ac14a41c1817e03045568f78834b0c3c18b85a30b4e134412c806f039e15640ce80650b660dbc4b74145844e1eca04dc08f0286402c8148317062a0c3c04d8c7b06e60bbc7bc8f2c8137011c0218dd90286402c177800901e2034409d861b116e0dcc85c87d1118607f43d08880811f050c80582ef001203c409681391be210347c08317008e169c656808f002e02743e890cd140632ec5ad408f802a021c0fd8f7920fd00260a182a701c2402c0a2800901361bd406a8193081a3e042d085a9011e069417784d1062e17242638047063a07046ae80170be2202c28f88e8838303c40fc87d1038107e61428910838302746568cb31b3607e442e8d27215d06960a180e1054e10347c086150662426c0128de31ffa11443f987d10ec6364c6e7408f89aa21f428885130662023a04dc145038202fc06280090286402c07080d12022026c1408289034a09947b98d091f1e1e843ee41a58012034463d81432016051481481c1026637ac0d2800d008e009c02282bf0982132c5f58dce857f426c0f481ae834b07046f5814519260194098cd091b9d026e06881c1203637ac7124009828a050c2d380d5038203142e3900b205202fc09985a3057e121c25580e1054e16448598ae702623ec4776809b112a15d47448d03136e37ac28484c902ea011426b90831926069402680650012149c8459089211a24dc23f814d0cbe19f42cd8b1f07a227da293c7cb0fbe1f0c293879c8a1303142e3813309aa0c5c0238c93034a019437c851e899301441988513035d04c60a281430b4e03540e080c50b8e03841d98d090262130426384c91f4a14d41c888d105e23cf2098c487054e04c468141458286007406a81c11d3e40940a241c182860a147fe8d4300e2324a0a2c143201600742d88d1d01aa04cc0e08deb20360a241338cc1028a031474f85cf008e009c022864f03d2400c69b8c731dda1dec2218b3f1c722534284464fa066373a2e7c143003a035480585b11a3a04cc0e08deb1982324c7e182eb80ca373a0e0c0e115e100760a1900b01c20a9c0788241081a034437a801d038232041328aa9049e0bac2dad0cd17a50bae120824f0f520e344d883630fa231cc83d90a11e1206fc7f9424f8c66387a0e0c1c1003a050c80580d10dea313407082a70b3e16941278de3021e11445d882eb0b570f8c7e5445180ba33fa175c14304820384127810f003a099417583310d4a373a175c0e1003a09943078241054e050c80580d10dea093c2e7810f0b3e1034175805f1b9d0bae02380171cba209c69f8dfd03ca023a127c1c10286034437a82a7103507e657d8cbb2175070600e81432016034437a8c4d01c20a147fe8d4308a201c408882611f562a6c640844907be059a00ec1432016034437a80e1054e103411f8241003a11b423381f90a8e16ac31981c1050a3ff46a190da8383050c206846b03da151c23681c1004e02ec00b85f105de0c4c4808c3517fa349a0e0c54708da11ac08a8823028610343d08b910382011c01282eb17fa31cc3bb41c1881a005c4808bfd0f0500761208143201607fc58e823f022a208c62982850496093c2da864f06262a9c18682ef002a027406886f5189a01fc07082a7081a089407885910d6a148431985531bd2023c289894f21c22e443c181c10cce0e7c00e849311691ad635a87730dda27848448cbb14cd1dce5c48a0512322d72376c6ed16be2bec1f8878920321dca376c5f9140e27cc50683f106a606ec3c3855f0ee51ad65b58b568c9f090458e82ef013a03c42c88b7f1706280c5be8a6d003e0eec23c80b31976193c5ad86b5061210445b445b598a6093c12582410286402c0ff8b1d002a04542da437b86f61e022dac377047e090441180d10dea050c07082a7081a402c63b85a5129e16d43768a9b196b0dac65a885c8ddb3b9c3768cb589160c6263bc377050a2a743de8c7702161fcc1c14c7787ce0f2c3ee4c538286402c0ff80d10dea090407082a718a6320454e8e25155231dc1bb87bd219931de0a1810d163a0bbc007840d01e230d43d4873f036a23f2629c14301c2043480581ff02b2050c0708fc70482402c0ff8b1d002a) (ReplayFast.packedGroup 6 0x23fc0ba82451792166c101455980ea3f5403c44eb94ea0e641f88b6e892f007c3608cd7036a2ac45fd439987a611fc050853b08a20e6436086ab0a0a1b642ac4003829a000c0a4c3051962118c6d6841b1d19000e53a847f029a2e540148b7909d628a4715831307660f7451e853b07e2000c32d865f0d861b1424b89f12182060450885970ab5000e29d847f0292285466b80030dd105267ae8fe106623c4c0ba81488aa30f74715414d96f20cf46328b7906720cf4616833318aa38ac5bc833d067230b41998c55029a10f4637414d876615541f38b79067a29242d48a750aaa007c19c8c2d0682275c014833318aa252423f857b175215442bb814d0cc2197c68b86c5016a11740788597179a0344069898e8aef05d43d48031005e3a4c0a185768b67007c05b8e6b0ca205d432f8f950a6916a653a8b7906820cf44eb8339185a0ccc62a85050d82198468b80b501e21b0432f867d129221fc189889d19aa3a4c23180bb162e015c02a817511b223fc0e98bcf1dc6166e2cb88de8af7027c29e88608af3111c2228ce888370c4c1ee815b18263bfc1b1841b121915761f18c328ab30ee42ae44518cc2007c32943d787ae0d344e043d787ae272a09cc13908a10fde30b892e819b003c066412382460fda2abc613124514de1c3902a8a3f02fc72e403d8c2600f2190c087064100de01b90f68a0f1844781424d8b9a0932229c0251559097e153825e87ef04cc1fb43e9890e1f6216dce53191505760ae82da858701f4151c62f0a7d0a7e288838884ff1dfc0d74253848216c208fc1d10ee901ce6ca8072817b009c18983e91e2101ce31785ed0aca2c3202fc05f0a6201cc1898fb70a223b32039c05f1bb6034416186571b76051c7db85110c6e35dc15280730c72009454d90b700e901ce7db90071c8a18dc6bb82a500e61e343f987270fe63c24797876f06a62b7a039c27f20a1017e02f8fb300e602f4152814701af031488240bd858636ec31b8657108614dc02f827f1f6601cc0e5829f00ce1fb412985fd0bfe141c29983770fca1ecc385879f017a04f4040811f01ae1eea129c7e508a6094a14fc5130d8e440a129c7bb0fd618842bc829f0b76180433887370f3e21b4151407380be3ecc6dd827f0a6e18dc039852904a6147c3e64253862e01ce31b85330a1a336402f8ddb054a073c4058f2280bf195c31b8dbb1bb6051c152876700be01cc29986bf0fe6034466540739b76195c02f82a50d7e14a46ed8dbb1086195c02f8fc50ece3dbc31b82c3028e0a943f98dcb0af6094c16b8ed5018a19fc863808d0711017e6848557099a376c29b88430c6e051c15283170a6632bc6a68559009e23e42a280d1008e010c1f2805f184618e403945598a6e210c2b88c668aaf0c5c7a245379c161d9c6ed8dbb1c160a0c6878657108618dc0a385371ede15641418d0f054a14a42ab857b835a06c46fa877e8a6f36ec70582831a1e18dc29b83110ab114de6dd8e0b0506343c31b85370ab314cc66c8ee10aaf01e43f94537870e01e480f405f8c6e092465788c11b76051c152805f002e428c72e8fda80bf1dfc0e78ea90276017c4d64527963a223a036c06d0e1d147e17783891ad20a6416182a50cae210c6ed81470a5e073c7b7851f0e9a381c61881b300ba35d228fc2ef1ede3f141c48ca5093e34ac2bd8aa9105632343bf8557084e258c03141d58cda0752284cb2d16a205f453244c9828640d2263c80f0c521ff225fc0250482012a247c3b3214910fe0e89057039d10ce07c85230e3510c67c18de886fb220440e843310320df4417441f98c2290a20dc3dd1c8d0b4e02d802505a63e221d3c1151b3e36941d343d7868230fa1e4c811087e1c4201dc15111163a4c01b803b12350eee0c483591dc50ebe0578e08872b04b4092810e866f044c37e42eb8266087c55142bf869e0cda140c3ff104618146b4426980b63a820b3ca73130e071c5ce41558c1e180c261852e828b251c69e412f816a359c72b41279bd6406a04dc8591a660432047c127025e06d404782ef0b22026c4458889107e28d4467409b808e010c6ec8127028640d4024809b01a204bc0a282910012402c73c823f011e09940aa894f20a2077c0e741558a8616ac1348eed1f62174420f882302ce0552134c5430b560f7c221882302ce344c0aa42658286011c02180d1217e40d212ccb9507762e32093c12f028a0a440da80090286402c73c808f00920bbc078806701fe01bc038810b0396324c0218017013a3974478812718ea09640468e5104ca09a413bc27707ae0f445c94277940e0f24504426981e209945538cbb1bce2782132cf09097d09667208f79071a424c8678a5d16ce1d2a0e0c14321d90516004809b044a08fc2cf82710092050c805808f0aaa10c40a2825903821f143f68baf0f75096621884450fba1fa43e287e70f763b5c349868908360e543eb8dfd0fc9070604d823f001209b20a2c0091e9a1a341368144825f00240a1900b013639e42cf823f011e0bbc09783b31e9a0a5413883e3109e06960d28268825f1f7404d8049047e023c0a1900b0012070412c826704ca09a46bc856704e204bc337828107a23a943b3427182860444089805701ba009487442698f921dac13487be825f026c04785670cde433487a812f16b6253c7ba838c84cb2784538908907a2))))) (q (q (q (ReplayFast.packedGroup 6 0x6c41258e0701a603441b4812d19960f8c1ef80af1c12011c012858907e50a0e09a81750eb6202c0d8824b1c0e034c0688369005e0434141828904860aac70b89b909160fce63981e286fb04d40ba875b01a2034c665880b1c1e0b5c30e8369021a0ffc25b85710ade11c42458f0907ca0df414d8e170466078c1f98c7286fb04d409680f1021e009435f8d5d05de271a1b4c135199607a44a2410d826a1d6c40580d101a616942cf8d8f021a09fc6658cff03d1043609a875b101616942cf84c91b1e08fc08688ff04a230c47038e9903d2183c28d897d052e040c071808f20fa0cb41be838f1301043609a875b101616942cf84c91b1e04b4086843f15363fdc3d8894f0a320da4221907d085a10d2221cfb5089d043609a812d101616942cf84c91b1e08fc7aa80d101a6381c0cd81df0c3a253c2f085d1052e043c2d58443021a15d2264c135004a072c6648cff11fd078e70381e3091b017c7bc838d14b90ffe25b8f3b07660f3476c907c83c7078c24684b702ea1d6c79d818d0c0a184c29783ff1c12011c0138f0907a2132472189a2899305d425743ff82ea078c246875b031a184c493824301a238f42c384b71e7602741ff8d8308e2122c25dd0311e110ffe04e800f1e5e12dc79d83ff0bd641f426480f7079a0a4c38a86ad176d123609a875b01a6151c12581fd1366080411d82330422077c04e86f707ff12dc2b782970ae211c424580f1076632ec78441e382ea1d6c79d80d103c62c74246855710a6092c0fd83ff0476225a246c1e31e5e381c0c584eb09de06d435684bb02ea2c74703848d004e1d1c1c5448d8eb62a0c86f873f091a08fc79280f10ff513be0ba84b71b561d7c05d806908e63c243e881be89d7066c54f41e3808e078c25bcff31415078e239875b0086078c04e8e07096e0c4c25dc5311ef230d225bcf090fa2351a015c02b1415125e1c89086892704d46e78fa11b0d116e0f9801d048500ae0158a0e83c704d40f14449826a23f2211c13521e1107e6ec8fc684fb03c465d419980be090a000c24708fe1764276827d0d0a1a1c334865f033200040a743b7876e23d2209c135106a15c2203ce2120662db213ac75f0f8209d4383427f826a09fa13cc7010f5609e43da425d8336097409684ee87b32a3c7f18a8687af04d4014898e879f3f5466a81d0867b2e0c2498b68866711fc23c8ba08607144c73d410d826a12342b5856705ca1034233844f001207f42248f9f0846147c086802511d9043609a840d001212342b3810d052a0c0c74c838d13590c0e4a181ce8553023c1c8429f853e0e42153c45111510a9624a88ea840f101c72a417b89b234a209ac88b111204d40bc8206826b05ec45982a711aa0ccc24581350552185c15283030b222324121830500920ffc43d430382f622cc15388d50606169c3f5430390c6222415388d50666122c00f888b119e11e466f8f270cba0bbc31e88c908f60c0c45d88c305d232c445f88d3068220fa153c8c9040e2224431801f111605e466f865f08a21b144628e9d1d0a22c20bdc17b040f233c684833282f70a9c154817b116239e40bd88b110c63a1446288d508ea165444386e10cc63c34444417b9116081c0bd84ab044a054415481890e590cce7a08829116d0ca60208045002d0c161f08eda85c3107c63083d90782317a16ec09d002d0b2e01a830900950b261098abc84474344209403da0661b547798ee1007a0b5a0abcffb04450526493804a8057281c2c9802b13fa0f3c18089e11c761a6c31e8d5907ae27b2015ca0708c6122c4f08a0f0b2600ac0ba817d02f227e44f689e711ee356c3f5402b940e052416582ef0916283c506802b02ae0c4c50141578b2611941a48523069a0ccc504845b12a228043658e8f00b633bc3558a05002e10541dc809d1f7100ae16482ef0916283c5068465002200ac4ff830505c2280c1948333140100ae009802b0b26119c2388493000a11ec50286cb075a18ec16e4149941a122c50789e1092e052450485d50796281c2c9846506aa0d2419e8951140628040148dad00b633bc608815707ce0e8c1ab89ff002e0bec01586cd0dd5125e0ba8179218227b20a4cdf3141a12ac5038149140614c429183030f9d05262458a0f07ba281429d8a070b260ecc238855b0916283c503859313c2283423884ab0dc21b6c331863d178a254423d89ff05d2052223dc49305f612ea1ebc9e100460b142aa87d1140e0c0471d86a10cc63a5c4fc8181095615544f08e3b0d42198c50683d7036a22b21ebca0b141e11ec01983d713fa34c43d489ff1406124c50384010a46164c25b86d10d9e1ae436284110692281450483dd1a7a395c4fb43d793c20f5c1a9895087af38ec01186a10cc63a5c4fc80d301a2218c3ff439988a21e5a101d0771cb106de23f81b6829b001c7218b7906720d0400389b507ae053453a895713a6080c2ae89dc84071b042288551139d001e5bc833916c6000e5bc83331706053453a847f00063a1c4a580291c560c4c1d983dd141e318c050800717ae034c068898f0202289c0ba8e6a800f39ac0ba817721822bd2001cb95029a29d40018e2b10fe0c4c1ee846308ce001c1cc84eb07de3a32003c3d308fe24e424b865b0cc2197c3348d170cfa16cc05a8007013a027c0788ba7113a335403c8b1500ae015419881b512a6) (q (ReplayFast.packedGroup 6 0x1d6c48080030a71007609a875b004a0344069898f026a05d43ad801d1012034485b810b005e41f43d4834914b9007609a875b1202009425b8f3b01a23c245538301003a03c485b8cbb005e0b7200ec13522161d6a001c135096e05d43ad8f3b1016007407b83d301ca000c23a803912e2072c35f8e1705de03c40df89091e1100e609a801d01ee1d6c79d80030b26039401284b707a6034406988090bae117436f8d17007202d2001c0a31e6a000c5d040a3826a0394012875b101602c2001c4b714ea007c0728f3b003a03dc1e981c519ae198468b869f016a028c0788e770005039679780e501e61d6c79d84b7003a03dc1e9847301f229d45d0873b165103e600c83d31012164c3f5823f01f229842bd812f03e2174c41b40f982f2071c73140f794f242b45d140f3826a3cbc3ad880b096e034c79a80f503a23a2c37e90d11ae6357a072cf2f096e1d6c54180f31e6a03d407281351016034c0568115183608ec11982551ae61fac38288ff081a18a403f80171e9e011c013837705fe1c1a079c85301cb12dc7978019003a3cec23980f301ca2e8c5c68e431a3103960bc8ae101ca2b5a079ca7514f229bc072c5931cf902c60e58076807303c44c7401d896e007400f8038803b04d400e810d01ee3cd40ba875b101612dc79d80d314ea02c40798d5701ca3cbc11180f503921bf2079c1350eb6007453a80b101ee05d44058f3b03a2009407282ef05f634b453440e5804a29d479a84b71e7603940218017013a12ec021802510123cd425b875b01a63a1c189841f20fa2974298843281cb04d401281750eb6034c696861501ca392c53340e5896e3cec1e881bf1e6203e4537907d07be0eaa058c4ad0fd500e601c80f71e6a05e40728333016103960e28ba0816303dc79a84b71e76053c3308d170d3e238c83e909d014712dc79d8f0907a21c7c71d80b701ea31cc04e8f851e5d00e609a801d021a03dc79a875b096e3cec5288add003e11e4058814f0cc2345c47180a320fa027404f80a115962b5c2a382010aae0f7c2b8825704aa05142f282d711fe0dac01c40b1838a2b7a051c4b714a2007c79d88e3016e02c483e83d121ae3a1c568401d826a043407b8f3502ea1d6c40584b71e7603440698f55047e363c13f81b3036a091400e80a3025a2a6c09f8d2f01ca294456e8acb003e11e40a7809f01e6198456b8d1711e202dc1e88f08827f04d42a381ff04ae2c744a7836519690396697827902a6069a051c1350eb6202c0868d8f036600747aa859f0b4a164407b8f35096e3cec06880d311fe0e94442825b01ca03b40aa85671af240bc09f89af01461ebc6bf817904b1028e56e8b9f0145055609a875b047e3d542d285911e7609e40aa83b30ad6158c4d7897f0762069c0a980a315b9069e37f879881472b4c5658ad705f6028a0aac4b71e7614947958d7f04b205e45cf410d826a03dc79a875b01a604347aa823f1b1e055430781df12fa23fc48281e3003a09b20aac13502ea1d6c086823f1eaa169407b8f35129e07a4493861d025a069c2b490b502aa2c7425f8de303fe078e139825d0ee905563ad823f02aa023c83241a7896e3cec0d3866f0b563c241e887dc834f3cd425b8f3b20fa249407c83cd0e29043607b8f35096e05d43ad8f3b03c60a0c7848aa707a2043423181a70fd609f4121818d1cfe18343098e450e5607a4639812d1a8e06fc130809f01e209ac2588b2884fb381c3ad80d100be35a46dc902d1ef2181c1ef8a5d03d20e3c0968047075d069e086846708c605d43ad8f3b096e03dc0f182831e120f445538f3501a2034c0d3823303fe07f404e8b1d03360bbc2118cbb01ea3cba0d3c28301a2034c1218211034e07a416085e50ae20f7c140872b18e609f40cd81f30566011c6ae427d90de09cc04e827c858304d416b82570bbe21bc13985711f3a11520d3c13503be3b1a086c13503c603dc3ad8175021a151c47c8d1f1b7217942ef8aaf048504360f180f71e6a1d6c0ba810d05561ab40d38def1d56111c137410d9c0e05d43ad80d101a6017c6b48db9205a3de430383df14ba07a41c7812d008e02bc086428389160f8c6f7857119d636e415541e39c0e03dc79a84b702ea1d6c069907d01f2078c01282830916043400987a9083e29742988712850703dc0f181751e7612dc83e83cd1e6a03e47848aa70506027458e82ef19750a0e5538f8518e606fa0f1d07d1e5e0d440ba875b1e5e41f406980270916043400987a906962972086ce092092184c30385470582063207bc1751e76043407b81cb0506381c0cd81e305de2c74437837d004e0b2c3a382f7071e29721bec1750eb603446398035137212341214283826a03dc0e5875b021a202c06880d305063f242f58eab036622bc47f849315350a0e09a80f703963cbc3ad810d02ea202c83e82831d563c8c61382ab09160d461a88f08850703dc0e58f2f20fa0a1c7568369067e2de207bc135021a1d6c40584b701a2034c14181af0daa3aac2f5828920fa385c79780f70dfa390c1b4c35510110a0e09a875b01a603441b4880b021a0ffc7038283034e3aac2f5837d091a0a4a1bec135025a12dc0ba875b01a603c408780250d7e35741778665013a3c245538cba850704d4086875b02ea202c0d8824b05060fcc1be8605057206321f9c135021a1d6c14185711016) (ReplayFast.packedGroup 6 0x249469c802501f5088e11184190aef3a2c3b3422384462c1c20c8f608447106411185770ecd088e20c8223037a1d9a111c143044510666db80b900fa0a4420c85f5028606d4687885103a2148c17785af0486083486f45af80061cda2d5ca6d1406205c5c34595818603ea1cfc977073e16545858f0a8b37166c61442c98c66159c685426d85920ae41364255890e095423745a9861a00946498cd509e20e220c9c1430325168e243852b0392082c271447786b60e22163c30108ee0b1a250c107020207d4250459b8e7a2bf46154589862e0e422bdce8b0aef37ac57c456b80e241c2282cd010ed214143f7456394fa0d4c546455d83f6228c0fe455b8766050c6f98027008640d22a6c2591bd1014e19c805313e9149600f8ec3029d025e0a0809688273ec42094523804a040411a451b922a073a28cca1705f62882284c045008203ea278c363006a03ea277c0c5199903f631180fc89d70ae416e43bf96362ce459b8b3d16621abc56642e1877e0b8451d8a0e877f0b845218a0f077e28e2264c4991c1d12ee3ef87c313861f4a0bbc98b1106373a09aca59026a05dc0be8af2826b2adc52a40d7826a035a164c135059100f609a803c896f04d447f4265826a0992169c13505a512b609a8900894304d46114499826a1dfa246c135103511f609a8a2688eb04d44724473826a1afa111c1350445116609a880288ab04d44de4443826a2742219c13508a9108e09a90d4883f04d4873441d826a4422206c1351fe90b5609a82d4880704d47d043ff826a15321f9c1351eb10fa609a891a877304d48634123826a048a1d7c13513c50eae09a8834874b04d44d9437d826a0fa21bcc13520810dae09a8a2486d304d485f4365826a42da1a8c13519ed0cde09a84f0866704d4854431d826a413a18dc135206d0bde09a892c85cf04d464b42dd826a2a8216cc135129d0b5e09a8abc859704d448b42c1826a243a15cc135108d0a0e09a8928850304d4250427d826a202a13cc1350fa909b609a87a284d704d43b64263826a1b52130c1350d31097609a840284b704d43204259826a18e212ac1350c39091609a8618846b04d430a4231826a19fa105c13508b1029e09a80a683eb04d420641f1826a0c720f1c1350635072609a82e6835b04d416b413b826a04ea0b3c13519a60de45db4161826a2a2400a8fea81d304d43bf81b2810b214409a862d00f615a42b385611fde0894120823f010a183c68f816d000605840c58d8f035a3bbc479801501d21f1c13085eb0e4e38bc0b38795079a17720b0cfef048201ec31680850c1e159c2b08d1f02da000c0b0800911d21c9c70b87f2815302a46a941619fde090403d862d010a183c2b385611a3e05b40018f75047e09040b08293117a1c8c2de808f071d058657c8722810b04d47f78241129e171485580851de62be40b0817980061c9a0b0c07b1ca1021609a8fef129e19bc85585c10b8a15842b3816102f2079c04280b1124a385a0bcc13500f6224c23e88fe82c33d94842407b80f608ec2c18fef026a01ec0bc8f550b06127c0b081d706f23b420b0cf5500f6136c31681791ab601447aa849f0b8a3b440c2909a80f704d40bc8f771eaa356c11d8583039206940f1854710de003c00a8161093e121c2d1846f11ce13c403d8d090dad05860e481791eee06944fd823b040a16445968b5114ca14240b041e38476078c2d84051826a061458e82010c823d6c02841e382f23ddc0e481a51ab6306c8008591169a2d545328b4b09060ee429d855b0dbe1a7c68485c7168626fc011901c839305e47bb8f5500121dd40e489eb03de342442a8e1702a507266ad81f51eaa078c0e481f11a3e07ba0f8c135093e286c17341c99eaa00cc6ad81f502f23ddc0048775047634745a88a650a122d340e48b430b56009c0588867194e098a0f1c1791eee00243ba823b0916121c5a88b4314ca14245a681c982aa27ea0bcc23b0b0605e47f78235034d05e64218d5b0392151c0f18295052608042f5817883c7160c0e485a31eaa127c6ad8547090e11bc061823b00122aac16c829b0c12136c0c28498839308ec2c186350b5e18b40d3c29b00120a520bcc14314950586118801f0cf505561808fe882a72d4c4bc8353168505163068a4c827f04d4885412f847a0ae4097805f026a33cc2f089e8825f3424421805f0d4638a41778383215d03ce28980f2821b1a3c34586790d0217ec10540fb826a050c47d40f982c2382207bc0c3199903d64a6838881e73914072c1350c5e411429740b19d1603ec19b403b8ad20fb200ec01d029a2e8200ec01d16c60c4c00e8b630073000c0ba90c0803b2e84562800302ea0d4c1a78989173600ec02d8659141610745c6805b058a335475080f118e617e2001c13502ea1d6c069801d1742053401c8a5d01463c241a9834f1e5e41f44808f5d0005028e09a8027062621fc71583310c2a1194245832b084a1c2201cc01d174205341a2834d06922d8c797907d1cee042c01c40039e7612dc00e8a7500063cd478d871f01e203d466a8f2e803b007479780a31e120d4c40440a3803a3cbc051836920f9028e09a81750eb6009c16580d301460c4c3d486151d0200bc232842507120a7c1ba40a3803a2024797834d14b9007625b8f3b003a0f4c1e883cd01ee3c24743907c803b007401cc135004a))) (q (q (ReplayFast.packedGroup 6 0xf406d857300fa02e455382910286350c0388c9301d23f3c083801301120fa45718f20820f324c0a180f101f6005c0f0808d013a000c3a4838d14063c7453640e9807a036c2b9807d01722a9c14881431a86324c687909901d204442068ae7000615e408380171bba027422d822b14c627e48458e6a820f050c0fa40db807a158403e862d0ace2c341488cf1028602e406d859f020e350c1bc885a820f0aa401e40db807a158403e862d0ace2c341548291017215ac6c3403d822e036c01e8291008a41c206dc0db02ee0424081810b020e05c401e8117035205743b341a9a0aa16b440f857f048a06220bbc57b0ecd05c601e811701b6111c633817b18e1036e01e85f51a920a240b880db1836368206dcd49022e041c42b85f503620a241338c9105c20f9c06d4171820e045c42b85f51a9206c4144803d02e205dc48581fd031201242304177822e215c2fa8d49036205d407880491f4a0e440bb4107822e041c10981ab1ec606a20d5c143020e045c14880450816374c07c41a9820e00f442b81a914b6079a0d4c117007a041c10f81710bea050c6928bb5143e11a4232846d0352012442684dd0762062464380a68353045c01e8107043e17d40b88d250426050c50f81a90356088c68783eb07860862111c02911cd087e0a181071f19086e02284488433432479b41ab820e045c6a487f082e318b448e410782e237840b8821906e206ac08384451ef22dcc5a48a6d0ec207145c24219888a220c6b08f668357045c01e8045020e41c20b8c117020e01241c88d8d1a81041e08b810700920c0c17b85e30bd211141c48d611c0e0ef44a683f9043d041e2f48289052233647028f7902160a4410c403d82e20a44144803d020e06ac7028f79043506ae083803d022e2c941c64107807a045c642803d02e20a4414481070356086e0b88291020e0866468876683570e0c0d58f78842733040a1810f025a142201ec62f02e20a241488107022e084c6a48e45118204240c184d90712381c01e9026842705c41448291020e045c0d88513073906c617b90c3161d05c608390d10256142408b4107820e0a240b88291022e056411b81fa82e306c402a8107052219940b8417794da2c8450190731c2225020b8c107021605c408b817501e205dc177838507222e045ad834f170906c608380ff096d05de6568d6a820f17d408084b70bea041c70c87dd091a02e43e841718c5e045c0b890c3196e22920b8c62f078e1aec2974139872e0eba08bc4191a1e088c14485bb022e04e40b88d4902ee18bc3168fc1208e173c0828859042505de0b884190b76088c2f681770832088c2dd8117027205c42f681b10b8216fc6a482891a1e041442c82131e963e941c885bc8427083c6f883a48363024c239817799821fcc0a184c882e3106408b85bb0272088c1448d0f0212042c22381030fe62264692815d02e234a46e7417189aa08ac6f885ca82bb1fcc86688d107220c440bb41398832045c2dd8223051205740b8862d0b4201ec814847306621fcc09c8d5e82e3343c1118289022e05740a184190b76090c7b780c30b7211cc3f9415d822e05746848eba82bb045c2dd815d1d1205dc3f9415d8286045c1118d0f021603fc0ae85cb13b6090a0aec4190286123208bc5bb0446099c20c8d0f022e1814317862d0bd206c4033810501fe05c40ae820f0486030c2e582590432084c04683cb0975084e20c81b1022e18bc3168d0f044616ec30285e902e23c4c0ae84af041e041412180c304b208640c680ff04da10346fe846b0426292c1d642198cca3aea109c2230362041468781170c5a16ec302841902e2057410782430186096407f818d057218bc78984af008e19aa107c21315ed05766388d0f044616ec08b86070c5e18b420c8289036205c460d8219020a174c0788243041e4364102836504b2000c5648a9b08e60d5c177815d11560d8c7d185aa8433079444f8c7082e3088c0d880ff020a343c20c8289022e181431685e91a4a39c442c8c7d08d211b40b88c1b074a0b840ed800307ce1d2a0b8c171044a084e6d0822a82e30164082821903b605c40f083650052084c79b42198fd606344e641e183b60a0a0d8c223022e16ec31685e90c5e23747218eb11132050c087812d04ca12ba08bc1e10362045c16b85bb04460a2420c8143018613241318ccb043e381c29788bd2189078608b87f30b7506c608b85bb04460a2420c800303622f1c3f941b18b760b5c001811704460a2420c81e1036218342c1821504321fac10d839f043f076c1b485ec8363106411182890b760b5c08b800303c20bdc0d687f3198217040d8827d043d078610b825b035a1fcc00a8dec822f0b5c2dd82230512343c082810b01fe045c25382b91e5207842e544a78b76088c08582d70832343c1448105022e0f2c03382670bda14bc2e18c17094e1ee425d44a798e20fb410982590cc9045e00188570bda14bc2db8c1703ca1cc43978739022e1ca216bc2d70c1e088c42b8109020613ac2d742d7844614bc25385e30b8216bc2dd82230512106416b85cf8fe6050c50f42d78832088c14485bb020a03fc42c82d71ac23de41c685bc894f088c2f681ad0212040c2d784a70b9b0ae40b845c998b618222ddc4190ecd089e3ae87231df2089c03d8758883b030c012841c8b7312640d845b39882) (ReplayFast.packedGroup 6 0x15455882cb1376241c35440e98a663b9442d40c998420ce462140c19c263e243a6851a814b070c4aa40858c260212006c00d017e17ac4c5400d8182151c00681fd014a042424585e70bc211641008015001e03241bb80e9210e049470040c98a8e00340fe80a50212085c2f385e108b2306c68482050402004c00780c881d30c247fd40c9800606243d48d31019103062f38547001a07f42f080a50212162c10b8459183632e468480c1040a0804009800f05da0e347bc8135031203260258b6916fe2b545be82ef097902962458547001a080400780c110ba0b4468f85e702c207f405280d3009228fa060c547001a080424585e71a9a003c16883150a5d0036006800f0182151c2458d4d019219d458740c98bce14ca060c00d001e046406081090a8e0a742f5800d015a32a40f98015001e0a1c125848b017e00042b4887f05a203a40648a4105be0932074c54b0b1e11a4195836d1ef21fdc21b8c57187a0d044e440c18a8e003400a848b017e21741c680c0801b10f42a381ff0916179c2a3904d00020a1c05f824b0fe6122c2a3800d053a17ac2f385e10182182418280e88183217477b8334801b151c2f3848b001a0a1c12580bf053a17ac00087f3018210f408c83e101d30e0c6548437170103060068d4d161a19d429940bf800202fc1438078817f151c0008efc8137121c10584e081130d640b7403d8102025a000c03d000217840744001828600042238f8d007a15a42b283b30136022468780bf018203a408480f3024e36447a18a3104ca037c12182151abe16341d087f30f0903ce01e80bf0182050c000844701d204242f3809b1a1e15a42b680730aca0ecc04480ff004a03cc06180c51bd603446498ca11566384c275822b03ca0efc6628bb505a903ce0a180ff00ce03541b2822507ee01fc00186271c7e1d02074c09b1a1e000401e85690286111c7c685651ba2044c4928d39004a03ec1d280d51d36090a060c001088e00f42b680730ad215940a1809b0112343c3038ea31c92217477081610c263ce4001818d041e1c9a05fc001088e026c01e80c1041602fc67a861302cd030601e80010ad2111c04d862f0bce09c427240bf807a00042b4856d0136082c0d68cf509c60c5c46040018182022401e8001017e37540ac886e817f03040a18089007a016405f8def10b20384144811102b210743e340bf807a151c044862d0ace01ec004852d04f100060608089007a2b9c05f800110b211a423284f303c637ba000c0010182022401e80e9021622843b3827715f502fe0008ae70182022401e86050c1a184c079852f027237446788e8702b23cac05f80e91ce2216470282a91bdd04e6060803d11420304085803d0a8200040a18089076a048c2a6400195ce03040a1809b011200f468780010a8a05c40b4815d048639d406181a90bce178407f8139042a058a09cc139031906a657c876282e300f42a280891a4a21645da846908ca13cc6f783a90b02078a0b4c09b0112343c07b88e115ee1d8a000c0891a1e2b9c4b680c1013600f4648851f000205a4470807b1b42352c2c58def0c2600946cc88591d8905a65968b3702161d8c3ed8b3b15ee105c6928b328003022401e800102bb167c2d381708003147c0448d0f15ce03040a1809b007a090c6f780c310b20004096815d07ee1814306861301e6058e001874a82bb15cc0c680251ac9000607883e906ca0002060c143011200f4060815d02c6042466587f302d21e0a0b8c21d010905a601e80c10286049c09d80dd02c617ac0718f2b0ab60ed20b1c0890aed05760448577028600f406081270dea026c044813b01be17ac0ae800b204e184c3068605143e357c1998dee82bb00f430980c10286049c09d80df01ba1bd4044815d0fe63c84131415d81121d9a093c12d21a217ac087400195f2049c0ae8a6f16962e3c59180011601057657c816902ba27845328a5702c629820b4ca0d16a62cac58481638782091c3b8415d88fe05744fb89fb000227ca0aec0a10a49049e5398b8b173a2c145a781b7164d04262f385e10359030609585eb198102fe7bc838d0789026e0848089013603440a1821a8137042404d80ff007a17842f38089028602fc0d680c10b96380c02c805b199e13ec1dd849b04a9008e0118e2714cd008e011801f13f902fe0848089017e030602a804500ed02fe0448109013603fc01e85e10bce0a240a18d0f06ca172c05f80c1024e291428981630a3a145c1818bc71ef23f9459a85bd11ad049e11885cb09460eec02485c71a120a7c1788453100e3cb204dc09b022f249469c85088213084c04dc09b007a17ac083c12b21a2142204dc09b007a17ac044812701d103ce0e483f2813702240ac803d0bd6111c0a18237048237bc3e38ae7013603a657c876681b703444928508817302e45c28343173902e605c8b5b06922d8205cc34520c1022614881d10522073403880db007a022427c80b9018f111c6f740b98522031c23681430522044406e8d431926249407d8dd101b602e401e8d0f10de00cc3818509031a08ac79b40898522050c6a18071192600f404484470ada15946e98bb7124a044400b86f5186205a482440898522050c038808901d242640888883009202e4161839110b503a614881431a86324c03e80b901e6010407d808d03be3dac1c6885a8113)) (q (ReplayFast.packedGroup 6 0x358c7d141499d02118c746413189c6006c26e40ef80521562055ce2119f900b607a8131029200b428989271bfe0094028801b008e3f147b681cf0336099c02f8d091bea089425582431a0e121c055815103b612dc3e887eb02ca10846fc80ef07d905963e187350c5205fc15840ab81ea04c40168513124e37fc01280510036011c7e28f6d0be6219466c402d8262006c02f80f500a22c7426684c3005a19dc0e188b8805b006c58e8317049204c42898f9119b2003c07a80d3098600540a4805f124e34246fa80510be602bc055802d052e07840b2851b009e2c4c3ee40af801e02bc28f8867052d0526098801b00be03d40698513124e34246fa805102e205246ff8317099a130c66c81cd03a2067c033846f038606dc53d80dd027d070e0fb8242836f1de415581db18e905c601281d082cb29ec6c241318036144c493813102ca011c7ec8d091b0d05966848dcd1b0d04c63b3813101ea059400d8513124e1a5c5a2852b1d161fcc7078443194504c600d8513124e1a5c098416580a2006c0cc80f59a1203d429590590036059407a862f0c6e18140db849f1a8a333414d81711d163af457c41718036059407a8637044d059607a862f0c6e181400d851302e206dc24f81c301ee37c46b886f1033a067c7f3816482e3070c0da817101ea14ac3028da10dde127c6848df11ae206740cf8165001e00940e88209165e2cd417e907482cb144c0b2801b02921bcc7f64171967203d431786370c0a006c0db902902e203dc14d8ea5044d06de028880482e337c4289902901ee03d431786370de20a5c1e740f581ea336468481b7003601442898b451bb60c5c7e28b1d1be232ac8148cc32006123c0b8840516721f0c576873482e321e40b88388836f336400d80510a26121c18b8d4f036d03d607a8cd90036144c18b852681eb144c66c801b062e030c58e80d5024a1b246b88217035a095c12d40518a2618cc74c801b0982135426581e501ea22440ef85830c1221f427b8d711936014417540f59d32144c0f88f5709aa03d427b8d61071103d674c84c10996144c0f88f991bea3d5c26a863307fe03d20f2ce991eae01bc26584c10036144c0f281f11f32079c88190291a12381c4398dce83cf08ec0f2ce99099618cc28981df0b0617243048db10a8615d20efce990387144c81481b79be207a20a7cb4d06022d0a002c005087a2d02002c9f90aaa06dc0e1814f05d2226400241c38aaa070a0a7c555036e27e471583dd10fe2ce444c847103be007c0a78451132a2f2c1a08bc083bf2a34540834112b5001643f8b391c560f742388d0903be2a1453f8a8b000a2a320efc313003e053c01c865d08a218f45de8bc90b2611ea0e1c1b71c5634245a083e70b622ce471583b31a120c4c0138f430386324c06a8389053e04940f281df06ea05d469841e59a120c4c1c88e4510fe2ce42328e2b004e0ba41958dd70746005c01980410eb61d3a0e1ce2b07660c4c44c8d0913f20cc40ba81df05d201940e786fd10ea182c0e1816705f62efa0efca6303862f444cd833f1785070e4fc801f1e2e198432f8d170d8a02d4305859308ba175459d41b7993231c20d8c87f08c638ac18982691d1a106c1f341ab8036168a031c12d00c506a62ce833704a905ee29e8ce080e7006c587870d00e505b600d853082d72d9464e8b588243048435941678b26007c4548dc50cbe117c36287a482bb0ddc3198caf100d049e6c284870c5e413203bd00902d500c67498031024d01be037801b127a0904037c0770c6614bc74f813f02f601c4037863300ee14bc2888e9902ba2a6c02180d101f50576319853f00ef135429484cb098205743198389198a059c0b880770afa05b4339416782ba14a426a8389198a18cc0128697163a33540048c93005e096c1b2816706e905ee620869702f640920c9cf5320d905ee2948e9f095a37a20b6c171066e13d41af8d3b0b06079c0b6417186ea17dc61740978c52025a0b7c27713fa0f345af415d82ba18cc0b7830b0eca14ba0b7c29f1c9a40120aec15d002a16a20aec633006a05bc26084cb061614a4734815d035a3e641358d1a82df00d4319830d06c214ba0aec60d0b0211520a2c02f06e900f601e87a681e70a5c82e829a81d3003447c4077835a3e641bc401b81e603a400d84cf09ae13642628d09008a010403b8d871b9e14ac294838908ee0b9c2378d3b066e0c8c0e78c95002e34543c240f381d2006c26784d709b2131469486a91b0e373c062852b0a5203cc03b816281d3006c26784d9098a32c407481450d52195c0ae8079079e3e240e5885b17b214ac0728e1a82bb006c0a286a9018a064a0a2c65709b2006c26b8187004a01dc0a2814311ce21340378784828b13642678cb101d2131403c83cf1f12072c42d852b05ce35b40a28cb7052d006e26784d9003632c452f8b7b16be2e5c1c4834f06be0b4c5c9401b82ea2e5c4c28a7120d20d041aa801b178a05ec5ba8b930cb6198450383b304060f8c3558d17171205745cc41698bd60f3a0b3c05b17d214e20b1c1cf1d9d03a630385290a2203a20b0c00100f1057629d839b10be32f420a886a82730a540a28dbe826b1dd471281a4824f00bc1b240f398ba097469d4077830a06d403b87f3149e04c203bc1b51a12133c26280251c2601e462081591cde01dc7608dd915f2) (ReplayFast.packedGroup 6 0x257c3538a2b13de28b47a384011129008e66a83311f12008c186885a80473e24003817d19aa0cc4177802316f607945ab41ab8d2e216a0d4cf8916660ce4597415d8a5206aa0a9c9d903722c6209cc38f0241027e04f898a824331fc00a409f9b0e027c6e7411f84ce047a05bc961148e288c1e98c3681630e44028c01b016208fc11d8331163a3424028815d016e14a400a40b78b42132c260863303e20c6c5f0888f1b7a073c09c81a502a502c600d80b700f602c40908331163a342442180510352014426584c10c66223c32781390002312a0d4c4cb098218cc307850d18f63bbc4488fe503c236fa05bc0b70a2214a40c7c807002902de0e784cb1a121304319837d031e13e46e740b180360cc405b80b100360cc468484cb098218cc6e786a5040a16740d4851106a108162f78fde83ef18cc29f412993f204a400f895a83631dd414d8076833f0c4c1c8417f8a26143c288905f1ded052601681ee82670ecc08c83ca81df3e940bf409f994613e4201407780ee342404f831301b714c40f4409f80ee342404f80150a6231fa04fc38900ef036c18983091c420c54177802713f601240218077107a0dbc1b985151e723e2c25b809f14a63e8a03bc19f01b637c401385f1026604b4021804906260c24710831501de000c4818c6900ee11a4106909681df036c18a820481b7036c05880db1d02122c2328d09041e067c0f383e701a6034412c83d702922494346843881b703bc740848b1a12009c0f389fb03ee154406d8465041e034c0688403028a012c1298e8b036239cc60689ab06822fb20d8ca95180634645fc40ef9d02122c68481f70aa206c425240db9a123a046048465041e07dc0cf80db00220514195868d1f12269c0778355180903be740848b1a12154410489fa81b73424740848b18162a5c013804b02ea036c2a889fb17fe0a9c5fd40db9a12085c0f380db01dd085e6848c0518120d544d3420f853e07da104cbff1812269c54b8bfb0732302a0fbc1f719a214c4103cfa50029052601380351d4e05220fbc19f1d02122c244853103ee0f744fd820717ea2fc44d08bf715260e645f7420783a23a2c1bf41f7802a07dc603834d134907de1a4834b135107a67bc8014833f067c74480270232079a04fcbf1013e2fcc5498be503d2007c764419f83ee37cc1898e8901de067a0fbc1f70476009c103803311ee24c42318c78840f3a2479a8df3040b0c4c341853100921d420fbc027023237cc1898e890fd62ddc0f9c531219907a65f98a9302fa2eaa0f3c93b0b621faa0dfc2411a61067e3418531032b3a2c0e887688323121c098415583a20aea0a2c035028902de80d80a1804a239a04fcbab0b322fca00aca03037e2e1c05b819107c22df405083b302aa2e0c53684791cd606fc5c380b703220f8c5c083e116fa027c2a3819f02aa2dfc55a80031a6208340ca8033080207b45b480771876005423483f1065a1f8c20b8b7283cb1664764409f9642027c0c8c1bf170e396c05b409f940629b404f819f016e06fc5c38b7f07660f845be8d3116d20644463419f82aa2e0c0df8b87016e122c5018b7f02ea067c0f28ad514da007c1668e9505de2da40f38b2119be212c32d863b040e33720f3c19f016e06fc5c3848b02aa079416682ef140629b400f8ad5170633ac2c88f2683cb29b4501801f033e05d40aa8b83037e2e1c05b848b16fe0b3474a818105de0cf459a85991b8907862a3800d0ae9067e50181bf170e02dc1f08b7d01420ecc0ba8155170629b423c8e6a82ab342405bca6d037e2e1c0aa848714062d6c0108b6716fe07940f08651016e226c04f8b7d164204540f382ef05e23fec2e383f5044206140cf41e794062d9c5ad802103ca05540df8b87090e29b40f08651016e027c5908b7f11362df408a8f3d11ea06d40ba8f15093e07bc03d802d09bd07965368155037e2e1c2438b6716b6280c2d381e5090a3cf459081df1bca2d220f2c2ef03860bc20f0c65f0d3a311471d81751e2a0bbc0cf415585fe2d9c5ad8a0314da05542428b2082ab05545368b5b16ce2dfc501802117060b1c3508663037e2e1c2a381e10006337a0f0c181041a06548498b1c837f07945ad8a6d0906280c5bf83d30aaa078485781bf036a03c403c8d8683c307840ba81e505de07a417841e183ce07945ad8a0314da2dfc1e9855511ea078417782f1030e07a68028d8683cf07945ad8a6d14062dfc1e98b3502aa165c0f388a911ea198417886b90b8e0fbc20741e794062cd45368b7f07a6165c0f28b5b02aa3c54814820503ce1a843218663045e1b040da807b15d9079e71d82ef1072361a0f2ca6d0906280c00f8b7f07a615540f28d091706164c0f38d31217a39f45f38b7d10662c8404f83251d39079e5018a6d0fd6120c5bf83d302ea08e4454865f08a21b145be8e571fa507962aa8d0918e107865ad8b8314062e1c0f082f911e9055655a8155140507862558b5b03c2060467d82ff1d662c820f0c4ab00062b545ad849505fe2dfc1ed859310d1077e006904283871274098415594da2d6c5c1815516fd06de00082b2833f00cc682802d1b2d066e2348465026105fe25784e5189d02c60e880b082cf34244c48959062605fc860800302cd05fe0ba8d09131225640b3c98511de10f44c6816712a105c60448002829b053463641658e92)))) (q (q (ReplayFast.packedGroup 6 0x7bc0fd82cf00f907ee10485111be20dd402281ef1f12006c7228dd700fa3a040e7848b00ba19541f383a3065107be1098cc511cd01f61048511161e3edc0f38f890b0a1b4c4ea819505f60c0403e8c0e814308242888cc5014233520f4c0250a2205b472741e7841214440fb81e7003601bc0128e4e83cf01440fb41e3802a331c40341df825a006c6ca83ba83ab3424298419f907623320cac7ad044a1ccc0ca879b003637ec6bb4195898e1eb40618733010206540da819f0ffa05046ce8045191e191c34882b504ce1c440a18449020d067e0928732832b1ccc09287fd0102131c3d68733003608943af8e450dde054478f826705420734322818b03a904b600d8d76824b0ddc0b6411f8eea079a05ec4ef00f1004e0098391040e004e86683130029003e0ef8241001e004c092812c8027003c0ef819f047602f406981de801f077c11d819f037e004c0048e7903fa050c0fd854f08ce11b400784231a1215741688bbb153a0c244cb836d03d1004e0df819f1a12077c120823b023e18b46bc866f03fe004c16e85b4823f11340ef823b033e06fc684823f074e39dc08f80f30d0606520dfc1bf001e3f0c684824e837f18cc0cf8d0903be08ec44787c70aae14446d38ecc833f078c0cf86331a1214ba051c0d30145067e0cf81be825b04b41898027046906fe00a820703c6077c7bc8429040606fc1b980271425078e684909d153906861ea81cf03423ada0efc1e3062a077a0f1d09d0b61077e6848fbb0b6107762cf85a506ba0cdc1d541af9c0e06ba055c367080e0a14055416b876605aa0d2c26f12da38640d24185852e08120c1c96915d20d4c572417783a205da0b5c26105c104e62b1895a826341e402d8992824f3dd40f140cb9a424082058c03b036501f638e83c908121c5a01dc5a70076077c029403b8b4e006c243805f0486030c01d8eab0292360201dc48700be006c2d38243018618bc01d83f31bde144c0f78d808077017c00d85a70486121c0618d070aca0c5c0934011893e04c403e84650162060c01d8d9700223a4c21f403b819605ac01d80b1030604e46b0862f071233620b5c0b10076085410084890396077417b898a827308ec272403b840202c40c1828d0912119c1218f5f191a2ae42d080130272077417b8ac700761f7209cc0b103063d7c03e906a816302c4065c4cd036502c641c80b109123432058c201051a02c410c816b0c5a132c06584d1207a2f8c09c416b830a1ccc266816a816340a4058815f03dd02c6100828d04360c5c058421b923e40a2058c4e501621cca100c1d1039a01f444e40cb88ce18b42698d971a56032c00982010b8a0a1c2f74219825e06ca0ebc49f003635120c7c1d70391055660d818c825f02c4177862f195e063a058c0b105de000400d906681630bbc0588e83025e03d40cd801b066210fc02f81af0fe6089c686412f9d06262c1778155025e277c058805300360664741852905ee08540e7874d1b9d04be74190690162014c177819b025e1fcc01680d101a60ee2097c01b0162014c0cc80010a521e142c68457025e0a4a0aac0b102ba1784029815d0bc218bc29480b10336095424e849b0036121c6a78f7b104a1bbc11581551671085e235846d08ce0b047e2420f9bee04e2104c389031d0816139807683cb000c3a241c389120c1c0e14065811630444c5405d80ba01941ba41e1825a37020b7c27702de2d82045c08b1389074e5ec8bad1da907066f88372836716240b5d0cd0029022e15f816a80a7065c00d819900a6006c0cc819b02ee3f540e68211038200b404581b30a5614a449a843280a705dc0e8801b005a1fac0298f9310f5014e0168cd102ee07340298b7a8117006c0cb8177011640140e8408b82ee07440cb801b03a614441b9808b1b99074e0c781978036017c12180c3062e092426684c302ee07340e8802d03a601c41388043061e12840cb8d6283a705dc09f81d0838305dc00083ce837706d42bd40b180de02c209ec857161d015609e806b00a904062d9811281df01bc298408d92d603bc0a1828b1a86372413881c10202034409d81bb011a05f67bc817c8377074c0a181bb0029074e077831712d608f41198e510b5d06ee1458dc9219903be4b5814305163724807823d04661a8c1c880ef0e6e225c6bd800283730e44103415390e2054c0dd81c712e506ae02481ab0036081a0d5c01b0721014e029903281630c5c058405189aa0142091c549024506a60da8bfc832f2484819417d871a005206dc0151d06036a07ecd0901b600542988fa51ef237c402483091f4638841b98f390005036e18980d79d02122c63840b78dc6261202cc29500020a4a02ac4ff01f9014e0e59090809b335402a80071a623e24198831306de0c5406d400780f2335419882ef00b206d409f8f89114e0094003804d1bce22b41d980b7126e196c44a866901ae051c064817d07a228cc50c8053065e113c0e98a370bca12a418b8fd1045505f6623859b1fae113c18b8f47209634d411540c9a1622ce2026c00716c9008e1ef8f2a800f04fc0d4807919aa0cc402c804d036a3e2474988a7004a06ac003802302fa3e9c32e863d0cb618ec33482ef1b520ecc1a2833908fe06e45178c1916223cc46448f4709da065c0648c491872074c44a83ef1a6a394466e8aee83730ecc0be8fe9076e) (q (ReplayFast.packedGroup 6 0x754298830f107a37c4058804f0a22011c871808f114e113c36e408f8a620c3c41e8df1008e14448718d630292023c87f80ab039d023e187883d010e13342618029124a1a940fc80c080b72e945078ac11e321492018c1b5051e017c28240298126016c298808f061a39140778029027e00040828dd7004a034422481b5013200c42b8409985de013c3a1906e8117022c298408f8126016c2988029027e03fc3e6808b896e31cc1b1820880b706e402d8031827e00a408583e5020a022c05c80311f3a13f4053405b827e000402d808f0ae1016e09f810b005205bc045805b05de03fc04c842b015a00c60188f86815b000407880ad0fc209ea04cc029027e042c05c808b01fe0d7c25b4093836604fc049801b01fe041423e4093827e00a40858317017100a66848029062607cc00a4029812600a409f80ff020a08d401e81b8812704fc0858029026603fc08282ef201a392c1f382350062060425f80d1046e11240dc90dd1c8a033408a88970741024602f86a281132e6456c8b9716062e541528b8880fb18cc5864073943a14641798301145101962be8ff9092d017602f804b005e12dc58e82431a6a108424787dc807700f402b8c72806b0c3c01a81871b9a05da008c03d1019001e0b08e0b02c200041e780011d26001c00d8011099a3732008c62f0022000400385e31ed23e241058d6d00ba026401d405d803618bc2888caf070e085a01dce930036082426a8d090d2e41e42408014800f0a8c024862f1aee0004749803b000e0a8c0008e771d261ea418481650029001e0b080010022017409f800700fa1d4c0b483d880bb18bc6bb80011d2600ee6ca8170802300040088ae31d262c3c01d80110196373201dc01115c60172008c011003602443178073161e3bec28880650022006c58785111dca00047b4803b0052022201dc011003604f2008c0930002229c7498079051a004401d8cd31a92316c283818c80770004749807900220a3404980bf0076024405e4099895a04fc1488de8812700c4012800b1b9a3da47c4804d0126334c4cf80898c5e046424585690bb6159458681d30211004631780110bc20264044401199a6024c6ca8c5b002102f6722818c813335dc01d80f4812301bc1648ac31e9101f603782c90dcd00f603e880f007a04b430f807d017a0ab40ca8141056e1a3c33c809100fe04746558f7f02a238d43fa4091817a00f4096861f00fa0ab40ca8141056e1a4c324801b0a620ddc04c403d824a01f405e82ad032a00f413380eb0d26192415087a6807b02440e8806702da0ddc03e80bd055a065415684c70079024605e80e501aa01f405e82ad032a03ac349864900ce05043d38081012103ae0a082ae81cb0ab4159800104e9035605e82ad01ca06dc05e80d5037a050403e82ad032a1df446d868b0cda1d54040801b02ea14845a880eb08f225e40a5865d0c7a12e4612849103b103ae54c807712ba0d4c54840e5817a0ab407240d5817a0ab406a80e584ea1bec4bc40c7a042031c6a040d5800202f415682b3206625e45a98341168d030e245856e817b195c3fe40a180360a8a03ecaff00363912030ceb50115005e02b807d003639140b6829f01ca08246ca8057008a010432b800b089e113405080eb0642324c00b8ee9063e425c07983ce80af006c775805d00ae035202ec01b161d015e104805706b605b202bc0450082002c02b844f089a03ac6d7860d1b45015e10482e300ae079c7758045013e01746f88c9f000a0b3c32b801b1c8a3b8c06680f911ad017610482e300ae006c77580450082002c4228079114e05cc0c440578412006c775800b0186408c7fd8b0f0a620d6c70a81fb1dd6006c587800b041214c41ad90231b2a3164194809f0cae079c7fd805d00ae368c21a80c31c2a03f42cd814d0b321faa02bc05700c2073a02ec0c3053601e470a8cda8017002c00d80490cae02f402e8eeb01ee05641048045009213c406280d59082062202ec00b0092082400580450a22035447381ef00ba146a06ac0bd0016012404f86570286079c6c488d6817b002c00d8531017a001468640bd801601146be800b0092079c04f8b39017a1e12005c1af01aa0824288800b1c9e07a40138992801706bc00280d5066206bc094800b11cd04a66e68d0c81ab04c47ad81290086011c6ec81431be243bc06a85cb1a8a075c7288c8d102614c4189852f08d218bc3728ccf1ed60cea098c1af21de04e40ea813082730c5c2d7412980860bbc0d785910c66135429b8f5108ea1ac4189806f0252000c5d9818302722ee465189770c7d06be0d781e709aa39147a841af828636240ef40d79c0e082204fc09f01ae06bc0fe81df80be08aa04fc09f03ed035e06b809f031106be06b809f219505663de822881af027c0fe81b50066035c0128dcd0cae03bc0ca81591cde3c4c57d83011d81056604f803301ae37342988025036a2424658807902b20a7c7628df108c6165477140d7813e035c0d787f3036a01ec319809f1b2a077c16d41af83fa027c02f8e4318a225940ca409f83fa06d400d8d0903fe014410081af093e35146ed8195025e0a6c0a1809f0fe506be0ff80510336006c19881b5041206bc3f942019d1607fe00d81b50a6907f60da8899133a08247098ab103d207ee0028f3680fb006c7228dd7008a08242888df106ea) (ReplayFast.packedGroup 6 0x3424002804b163a017c69682090a2205148718085032a04bc005c0071fbe262a003c005004a001c1988075000e0026004800a800f001c037805c800f001c00b83171a12001402f80150016011c7c4848120f1005e003800b000a14c41898f89009a299c53b833914d5001e0238025095a001c66a8c93008603ec00b8003006e022a00bc0050e6d001e00284ad000e0c5c0cb805f003243ac70b81cb049240540cc4005800a006c0054005810e0bbc00d80170009006e024801b0009005e00b80788037002409f40058092001400d818101ad006e01e801b007500f60b6803d000a0c4c00d8fcf19ce009c005801717b60a6c08f403d803600147e78ce702da0c4c00490a700ad004675680ed0ca90016020800500a6012401e86570022006c0048c731dd62c3c14d8775029d014e00d8005009200ea002c0410036391402b80530009015e0248657001202840d840058092010432b801b1c8a05b402b809f033e00143c788d7139a36842458fbb01d20292020c049002e023c0248041011207440e7801b1f6e2c3c6ca816d044a002406880d3093203cc0c2832904a202bc25b83930aa23b2c03980d8811f012401e8089039e074400d8fb7161e05b400b800901a2034c24c82970652094425b8ecb06c631ca044c51100920822032c04500c9008e07887570f2201b43ba86248023012429080110112006c2988e45053e07dc04980228117023c6f44023972a03440118897109238545cd40898092027c044800b00f2006c38789888113012400b4087809200f2042c1ab00fa0b1468681b3062e0cc40058cd480fb03f45974077884a100c7d7813a80e704ec1af842c80e301142d8406580b63d247a590aa80bb1354298405b808a24ac2df85c11902338c7a581b8808b011402e85691cb605ba022c5610ace01c42f58001079e0194022805b062e0212032c5670bbe18b40d6864b05b2016c022856900020c34032844b085e0c7c0918c6b06e901961c6804480b701142ef85670c5a0e2c7ba81ad05b237c4032404580ee18b42ef805b0136003c03985eb00ba15a458e89fb008a2ae449f8895101a2f7441640458c5a0a047328ff90089016e03b81b300e617ac4fd805d002a136c177800f0b222d4418c8c8d00fa0f4402d884b15d501f6600834517bd01de02480730bbe17ac3168077035a07240078ff9127e1f3203bc5610ace217409040738ac2159c0398d4d10ba05f2039c5eb0bbe0b64039862d057901ce2b385df0c5a06b432585810c1217ac02e85610ad201dc03980a909f23ea4757800f126e13a40e2876680ef00040b4826e80e718240d6825f0346192a038cd4d031e01f202ec5690fb9016e03b89e480af012402b40539a1220ea022c567024d00fe0068998806b06d43c9402b8fa2205200cc019005602c4684804f036500ae00c83150162319a011c2ef003306e4004c03f0012034401180190336342408581430926082200cc0351c8a14c40228181046e14840088143007e002408181f5096e0344011810b01e2082404580ab0be2021c2788fc91be621fc2a88167013a1c6471b83b308ca00ac00c80b3034206a413f864d0f0a022201ac143007e002408181f5017600fc004810301161f32011c03f0012042c08181430482014425b82351d32154c77840098046014c0378de300a2038c86881431c5a00243198241007e06fc000803500b60b9c10481930b3e07741ef82d91a360dd46898e8c80b70c742099100806b3bac7ad803480a700fc01186330482050c291805103c500d663981e48047014c011820901a2009427881e88047014c01f805f0286378c7168d730256038c06f83291a62066401181d10f9a00d43f587370fa212d40d28b508047008c43783fd02ad014e104851100a6016c6f190d103c23f341b9405b80a60824288803f028603c46628cd1196219947438dad08e206d41d983dd0a460ca403b815b02ea027444b805b140e02d47358d17157e2aec36f893280a70824288805f0a4203c40298243003600440838cc5065237a4553807305ea02740da852480a70824288803f0286014c6f18e2d21a2037c0f0837509ea031c1728eab1a6a21e2029c237007e050c291403f8132371c08981010412037428890dd028a02b404c8dc7124a02e405e823b00a6044c003810100e2082406e9013007e0d6c641846508da3aac740805c807f144406e86b121c63e5c01f878b190502f605c8099124a044c05e806f002a201c8028ce4817b066405cc117013300a41098143017a00a408780b9015a02643198e99039e1fe42974099817a00a47d680b9015a017c1218b1d017e181429881cf0196030406180330802430404c40cb9f5a032c32a884481972c7486082cd08ce1c0a061cb1d120e430406040bf80be090c05680b9017a35dc0678b1d0522050c1ca8fad017e241c86080c10c2608442c380c310ed03060c6815510de0f9a05fcfad072a050c02f8243015a02e405e8d77019e0a442b8816b0fb902f6056805f00b102e600d80ad00be016401480b900a2066205cc143021e037c7d683950002006c056823b03363f142e887b119560824195821520c63e5a056c14301c20444014810e815701240c08864814f210c0d340999d22072c6e74093825e2c3a023c387008d023e01481cc808f075402385110862361a023c5111f22))) (q (q (ReplayFast.packedGroup 5 0x7e0088985131a0f4c05b898912f6420c16383010d3a1a6c0bd86c50c7a25d401389831066262400186bd12cd003600c898512b2007c72a8975002225ec16386a10cc63e9c0da8e8b1c46003402c80310531009e4c2853b0f49008e00281b8804300143f684ff0fd1006e002817c80332e5c506801116ca0f4400d801905de07aa00dc019008601240088a0d0036034c004800314ee2d940108b9707a22e84163869d0d6e0bbc2428b2b19f608340f68b7108c6008c5d287c710660dac5c78aa9082200fc2c888f8804700841e882c70d3a1adc09b401b800a008a00ccb97000a006400d80238366200200dc005003200445b28a0d03660f440ba8b1d14ee2e840018301006612145528b2a803329dc0088b65141a2e5c1e8800912262e82009cd09007100460028012801300140d940078386101a002c0050012011c00380b11a120c5c027802b0029001e00385308017006414d4005800a001e005800700120c4c6e7400580be002402380150016001c002899109023e6c004400b80160024013801b00220c4c0038d0c80230044002802300be089a013c53100220c5c00a837b0047328c00381ce8037017c00d80190036000460f8ca3000e073c00880051b2a378c0d38dbf033208340bc401b8022328c00381cf0dfa001402f801b1c3a30547ff8f67064e009c2988b0f00060ddc0118724804f001c0e7800502ee07c414d805918960664317841e8037017c6518007039e004400d80b102ee0a6c317844106f61e0c00a8e830fa1006e0028ca3000e073c008801b0c6601ec297900702f1006e298837700be00146518007039e0894008801b0a2605fc001872100da1c943a98081012d006e6ca8007161e0a6c09a806d12f1004600880070fe50046651800b808e002600380090016009c0088d0d00be1f140f380050fd608b439b4017819201f2008c0090016009c0038dcf0f9a0824004800b004e001c00b802d00360014004800b004e082400b802d0caa13e406880d3000e0d7c03b84b713aa004421381f719560fec1f28404805b001c058812f1fbe1b741af84b7005a004200bc0050012002c0138331000e005c028819b016204bc6c98fdf087627540a9816280370d1c00a40178012002c013800506620e0400a8ea118e5002e002804b006634b400585310006005c104829f03ee05143a9874518e6028c4e640178016001402580331a5a2f6c001800518e61d12005c005009634b4198800700a2342400581910162143c104814503820574352898a8017001c6848d870a5614a40028017009600bc25b800700a2066c6848d2d0412051403184251a92002a00bc00700a2) (ReplayFast.packedGroup 4 0x1403e87cd06020024038802117a9001e0008766800b0bbc03e801714c6379c000c00701fa000401280050375001e0008029037500160da8ab100c100060da8e8b0002029c00080190062002c002800718a2003446e8e2f0032165c718823d0466024401682ef035200ec75987948017001400688dd1c5e00640008e8b036a003c2cb800b1c61003e00c80010061001e6848005801a237471780191ce638ca000c00d1d1623743f9801900460bbc3ca9095000a000462890171d66214c01d4001801e003446e87f31c5e06d400d80010b26390c74180068003003c3ca8023000200340da806d0056005406d8311003d003e006879500460bbc46e85d30b2201940078d6f18a1003674581b50022029c0da803d016200443ca80191c661fcc2b88eab0766372c01981c7001a034c06884b70006076c13f40338fe606d47558dcb0dca00644ac8069006636447e4835318a100ce05881b5053608f40a382330b9a000c2808032802317ac008403d9c5e226400c80091c66166401f8631007900fe0da87eb008a069a01ec843003222647198599006100ee53081c712e90016281800480733584104403782a2035a008c011131500160028820806b00141074033800a1d42018c005006900be00290cc805b00147e0402b800a3442013c0050fd1)) (q (ReplayFast.packedGroup 3 0x16c57680490e6d001601080188007441c0af801510620822000c003000a009c01780010ece00243e2862b0abe020c7a7801500ce1f5c03f8081061a073c3cf819d077a43ac07384b68013000c0248027005e1cdc42187eb002a12c418b801c8007001400480d10e6e1f3401780150016004c3e280910466000c6398d3f1839002e3e6802700121cdc259862b0282142c44680370f3d00260038027005e00243e2862b1dae157c0418f4f00ce1f5c08d811d01021e7c01a8e070072441c3dd815103a2062c3d982670219002611e80058012001401387eb005e2ce443d80c5199a1c2c42681470f8a01ac2af40099672) (ReplayFast.packedGroup 2 0x70002089400180051e661fb2002c003011a1c2c01384e700aa1e7c6da87ba8007008c00287c50282009c3158009056a1a4c324802f00060a4404a870a8007009c3e2862b00020894017805b04522bb439b80031b661e7c81f870a80131f140008267000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24201 : (runProg 6 (evenMask 217) (s24201,get4 s24201 0) p24201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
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
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h48 h68 h72 h74 h76 h82 h88 h90 h102 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4405 u26 26) u48 48) u90 90) u112 112)
  have u81 := (R (R (R (R Z4406 u26 26) u48 48) u90 90) u112 112)
  have u33 := (R (R (R (R Z4407 u26 26) u48 48) u90 90) u112 112)
  have u97 := (R (R (R (R Z4408 u26 26) u48 48) u90 90) u112 112)
  have u8 := (R (R (R (R (R Z4822 u26 26) u48 48) u72 72) u90 90) u112 112)
  have u38 := (R (R (R (R (R Z5555 u26 26) u48 48) u90 90) u102 102) u112 112)
  have good : Claims4 f s24201 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5739 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z7087 u24 24) u74 74) u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2240 u108 108),(R (R Z7725 u108 108) u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R (R Z6164 u74 74) u118 118),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1529,(R Z7230 u82 82),Z1529,Z1529⟩,(R u49 Z2549 49),Z3589⟩,⟨⟨Z706,Z6548,Z706,Z706⟩,⟨Z1832,(R (R Z7405 u24 24) u88 88),Z1832,Z1832⟩,Z2768,(R (R Z5102 u26 26) u90 90)⟩,⟨⟨(R u68 Z1004 68),(R (R Z6952 u24 24) u88 88),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 (R u8 Z2043 8) 38),(R (R Z7548 u24 24) u88 88),(R u38 (R u8 Z2043 8) 38),(R u38 (R u8 Z2043 8) 38)⟩,(R u127 Z3050 127),(R (R Z5393 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5847 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1392,(R Z7134 u74 74),Z1392,Z1392⟩,⟨Z2328,(R Z7754 u108 108),Z2328,Z2328⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z415 1),Z6292,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7252 u82 82) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2632 113),Z3641⟩,⟨⟨(R u79 Z742 79),(R Z6612 u108 108),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,(R (R Z7494 u24 24) u88 88),Z1912,Z1912⟩,Z2859,Z5193⟩,⟨⟨Z1057,Z6985,Z1057,Z1057⟩,⟨Z2115,(R (R (R Z7564 u24 24) u88 88) u118 118),Z2115,Z2115⟩,Z3106,(R (R Z5430 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z6050,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R u76 Z1440 76),(R Z7162 u74 74),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2380,(R Z7801 u118 118),Z2380,Z2380⟩,Z3325⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z6372 u24 24) u88 88),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1656 u88 88),(R (R Z7286 u82 82) u108 108),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2678,Z3763⟩,⟨⟨(R u15 (R u8 Z766 8) 15),(R Z6676 u108 108),(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,⟨(R u38 Z1934 38),(R (R Z7511 u24 24) u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u113 Z2940 113),(R (R Z5264 u48 48) u112 112)⟩,⟨⟨Z1086,Z7013,Z1086,Z1086⟩,⟨Z2143,Z7661,Z2143,Z2143⟩,(R u127 Z3152 127),(R (R Z5532 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6110 u74 74),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1496,(R (R (R Z7202 u24 24) u82 82) u88 88),Z1496,Z1496⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7839,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3495⟩,⟨⟨(R u79 Z647 79),Z6416,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1798,(R (R Z7319 u24 24) u88 88),Z1798,Z1798⟩,Z2696,Z3849⟩,⟨⟨Z949,(R Z6908 u82 82),Z949,Z949⟩,⟨Z2009,(R (R Z7527 u24 24) u88 88),Z2009,Z2009⟩,Z2992,(R (R Z5332 u26 26) u90 90)⟩,⟨⟨Z1174,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z1174,Z1174⟩,⟨Z2170,Z7694,Z2170,Z2170⟩,Z3210,(R (R Z5571 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5770 u48 48) u112 112),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1356,(R (R (R Z7091 u24 24) u74 74) u88 88),Z1356,Z1356⟩,⟨Z2250,(R Z7730 u118 118),Z2250,Z2250⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z343 79),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1536,(R Z7234 u82 82),Z1536,Z1536⟩,(R u113 Z2570 113),Z3613⟩,⟨⟨Z713,(R Z6564 u118 118),Z713,Z713⟩,⟨(R u68 Z1848 68),(R (R (R Z7409 u24 24) u88 88) u118 118),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u63 Z2814 63),(R (R Z5108 u26 26) u90 90)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z6956 u24 24) u88 88),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z7552 u24 24) u88 88) u108 108),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,(R u127 Z3061 127),Z5407⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5857 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1401,(R Z7142 u74 74),Z1401,Z1401⟩,⟨Z2341,(R Z7759 u108 108),Z2341,Z2341⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z449 65),Z6312,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7256 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2636 113),Z3649⟩,⟨⟨(R u79 Z746 79),Z6632,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R (R Z7498 u24 24) u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,Z2891,(R (R Z5208 u26 26) u90 90)⟩,⟨⟨Z1065,(R Z6990 u118 118),Z1065,Z1065⟩,⟨(R Z2130 u97 97),Z7627,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3115,(R (R Z5509 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z6070,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1471,(R Z7167 u74 74),Z1471,Z1471⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7811 u108 108),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3397⟩,⟨⟨(R u79 Z551 79),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1752,(R (R Z7293 u24 24) u88 88),Z1752,Z1752⟩,Z2682,Z3774⟩,⟨⟨(R (R Z886 u17 17) u26 26),Z6690,(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨(R u38 Z1938 38),(R (R Z7515 u24 24) u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u113 Z2952 113),(R (R Z5288 u48 48) u112 112)⟩,⟨⟨Z1096,Z7018,Z1096,Z1096⟩,⟨Z2147,Z7675,Z2147,Z2147⟩,(R u127 Z3163 127),(R (R Z5541 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z6122 u74 74),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1502,(R (R (R Z7206 u24 24) u82 82) u88 88),Z1502,Z1502⟩,⟨(R u113 Z2530 113),(R Z7845 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3517⟩,⟨⟨(R u79 Z658 79),Z6426,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1814 u97 97),(R Z7341 u118 118),(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2700,Z3866⟩,⟨⟨Z962,Z6920,Z962,Z962⟩,⟨Z2019,(R (R Z7532 u24 24) u88 88),Z2019,Z2019⟩,Z3003,(R (R Z5337 u26 26) u90 90)⟩,⟨⟨(R Z1180 u88 88),(R (R Z7047 u74 74) u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2186 u74 74) u108 108),Z7702,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3219,(R (R (R (R Z5581 u26 26) u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5785 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1371,(R Z7115 u74 74),Z1371,Z1371⟩,⟨(R Z2266 u12 12),Z7741,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u24 24),(R Z6208 u82 82),(R (R u8 (R Z374 u4 4) 8) u24 24),(R (R u8 (R Z374 u4 4) 8) u24 24)⟩,⟨Z1546,(R Z7238 u82 82),Z1546,Z1546⟩,(R u49 Z2595 49),Z3617⟩,⟨⟨(R Z720 u74 74),Z6580,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1856,(R Z7463 u108 108),Z1856,Z1856⟩,(R u127 Z2840 127),(R (R Z5153 u48 48) u112 112)⟩,⟨⟨Z1032,Z6974,Z1032,Z1032⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R Z7556 u24 24) u88 88),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,Z3071,(R (R Z5414 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5865 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z7148 u74 74),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2348,Z7765,Z2348,Z2348⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z6350 u24 24) u88 88),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1628 u24 24),(R Z7268 u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2665,Z3706⟩,⟨⟨(R u79 Z750 79),Z6652,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1926 38),(R (R Z7503 u24 24) u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R (R Z2908 u88 88) u118 118),(R (R Z5224 u26 26) u90 90)⟩,⟨⟨(R Z1074 u81 81),(R Z6996 u108 108),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2135 u97 97),Z7642,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3121 u108 108),(R (R Z5515 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6080,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1481,(R (R (R Z7174 u24 24) u82 82) u88 88),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7825 u108 108) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3417⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z6392 u24 24) u88 88),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z7310 u24 24) u88 88),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,Z2687,Z3799⟩,⟨⟨Z917,(R (R (R Z6887 u24 24) u74 74) u88 88),Z917,Z917⟩,⟨(R u38 Z1942 38),(R (R Z7519 u24 24) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u113 Z2958 113),(R (R Z5307 u48 48) u112 112)⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z7027 u108 108),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2151,(R Z7683 u118 118),Z2151,Z2151⟩,Z3175,(R (R Z5550 u26 26) u90 90)⟩⟩,⟨⟨⟨Z290,(R Z6136 u74 74),Z290,Z290⟩,⟨Z1509,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z1509,Z1509⟩,Z2541,Z3540⟩,⟨⟨Z671,Z6438,Z671,Z671⟩,⟨Z1819,(R Z7378 u108 108),Z1819,Z1819⟩,(R u113 Z2738 113),Z3879⟩,⟨⟨(R Z967 u81 81),Z6939,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2027,(R (R (R Z7537 u24 24) u88 88) u118 118),Z2027,Z2027⟩,(R Z3014 u90 90),Z5356⟩,⟨⟨(R (R Z1260 u17 17) u26 26),(R Z7065 u74 74),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2191,(R Z7713 u108 108),Z2191,Z2191⟩,Z3226,Z5591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5828 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1387,(R Z7129 u74 74),Z1387,Z1387⟩,⟨Z2318,(R Z7749 u108 108),Z2318,Z2318⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u24 24),Z6256,(R (R u8 (R Z378 u4 4) 8) u24 24),(R (R u8 (R Z378 u4 4) 8) u24 24)⟩,⟨(R Z1551 u90 90),(R (R Z7246 u82 82) u118 118),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u113 Z2621 113),Z3632⟩,⟨⟨(R u15 Z728 15),Z6600,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1865 u108 108),(R Z7484 u118 118),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u127 Z2849 127),(R (R Z5183 u48 48) u112 112)⟩,⟨⟨(R Z1048 u17 17),Z6979,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2107 u33 33),(R (R (R Z7560 u24 24) u88 88) u108 108),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3091,(R (R Z5420 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5872,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1429,(R (R Z7158 u74 74) u108 108),Z1429,Z1429⟩,⟨Z2358,(R Z7771 u108 108),Z2358,Z2358⟩,Z3317⟩,⟨⟨(R Z484 u26 26),(R (R Z6364 u24 24) u88 88),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1645,(R (R Z7276 u82 82) u118 118),Z1645,Z1645⟩,Z2670,Z3730⟩,⟨⟨(R u79 Z754 79),Z6662,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1930 38),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z2912,(R (R Z5232 u26 26) u90 90)⟩,⟨⟨Z1082,Z7000,Z1082,Z1082⟩,⟨Z2139,Z7649,Z2139,Z2139⟩,(R u63 Z3127 63),(R (R Z5525 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6094 u118 118),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1492,(R Z7192 u82 82),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7830 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3464⟩,⟨⟨(R u15 Z622 15),Z6406,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1783,(R (R (R Z7315 u24 24) u88 88) u108 108),Z1783,Z1783⟩,Z2692,Z3842⟩,⟨⟨Z934,(R (R (R Z6903 u24 24) u82 82) u88 88),Z934,Z934⟩,⟨Z1978,(R (R Z7523 u24 24) u88 88),Z1978,Z1978⟩,(R Z2988 u26 26),(R (R Z5327 u26 26) u90 90)⟩,⟨⟨(R Z1154 u24 24),(R Z7032 u118 118),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,Z7688,Z2155,Z2155⟩,Z3197,(R (R Z5566 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z6150 u74 74) u108 108),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1516,(R (R (R Z7214 u24 24) u82 82) u88 88),Z1516,Z1516⟩,(R u49 Z2545 49),Z3575⟩,⟨⟨Z690,Z6530,Z690,Z690⟩,⟨Z1824,(R (R Z7400 u24 24) u88 88),Z1824,Z1824⟩,(R u113 Z2745 113),(R (R Z5074 u26 26) u90 90)⟩,⟨⟨Z974,(R (R Z6948 u24 24) u88 88),Z974,Z974⟩,⟨(R u38 Z2033 38),(R (R Z7543 u24 24) u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u63 Z3024 63),(R (R Z5378 u48 48) u112 112)⟩,⟨⟨Z1280,(R (R (R Z7083 u24 24) u74 74) u88 88),Z1280,Z1280⟩,⟨Z2235,(R Z7718 u108 108),Z2235,Z2235⟩,(R u63 Z3234 63),(R (R Z5659 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5748 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1287 u81 81),(R (R (R Z7088 u24 24) u74 74) u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2241,(R Z7726 u108 108),Z2241,Z2241⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R Z6166 u74 74),(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1530,(R Z7231 u82 82),Z1530,Z1530⟩,(R u49 Z2550 49),Z3591⟩,⟨⟨Z707,(R Z6552 u108 108),Z707,Z707⟩,⟨Z1835,(R (R (R Z7406 u24 24) u88 88) u108 108),Z1835,Z1835⟩,(R u38 Z2769 38),(R (R Z5103 u26 26) u90 90)⟩,⟨⟨Z1005,(R (R Z6953 u24 24) u88 88),Z1005,Z1005⟩,⟨(R u38 (R u8 Z2046 8) 38),(R (R Z7549 u24 24) u88 88),(R u38 (R u8 Z2046 8) 38),(R u38 (R u8 Z2046 8) 38)⟩,(R u127 Z3051 127),(R (R Z5399 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5848 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1393,(R (R Z7135 u74 74) u118 118),Z1393,Z1393⟩,⟨Z2329,Z7755,Z2329,Z2329⟩,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z6294 u24 24) u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7253 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2633 113),Z3642⟩,⟨⟨(R u79 Z743 79),Z6616,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1913,(R (R Z7495 u24 24) u88 88),Z1913,Z1913⟩,Z2871,(R (R Z5194 u26 26) u90 90)⟩,⟨⟨Z1058,(R Z6987 u108 108),Z1058,Z1058⟩,⟨Z2116,(R (R Z7565 u24 24) u88 88),Z2116,Z2116⟩,Z3108,Z5436⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z6054,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R Z1442 u90 90),(R (R Z7163 u74 74) u108 108),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2381,(R Z7803 u108 108),Z2381,Z2381⟩,Z3328⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z6374 u24 24) u88 88),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1657 u88 88),(R (R Z7288 u82 82) u118 118),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2679,Z3765⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z6682 u108 108) u118 118),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 Z1935 38),(R (R Z7512 u24 24) u88 88),(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R u113 Z2943 113),Z5269⟩,⟨⟨Z1093,(R Z7014 u118 118),Z1093,Z1093⟩,⟨Z2144,(R Z7665 u118 118),Z2144,Z2144⟩,(R u127 Z3153 127),(R (R Z5535 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1497,(R (R (R Z7203 u24 24) u82 82) u88 88),Z1497,Z1497⟩,⟨(R u113 Z2525 113),Z7841,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3496⟩,⟨⟨(R u79 Z648 79),Z6418,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1808,Z7332,Z1808,Z1808⟩,Z2697,Z3854⟩,⟨⟨Z950,(R Z6910 u82 82),Z950,Z950⟩,⟨Z2010,(R (R Z7528 u24 24) u88 88),Z2010,Z2010⟩,Z2994,(R (R Z5333 u26 26) u90 90)⟩,⟨⟨(R Z1176 u88 88),(R (R Z7041 u74 74) u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2179,(R Z7695 u118 118),Z2179,Z2179⟩,Z3213,(R (R Z5572 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5775 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1366,(R (R (R Z7092 u24 24) u74 74) u88 88),Z1366,Z1366⟩,⟨Z2256,Z7731,Z2256,Z2256⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z344 79),(R Z6194 u82 82),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1540,(R Z7235 u82 82),Z1540,Z1540⟩,(R u113 Z2575 113),Z3614⟩,⟨⟨Z717,Z6566,Z717,Z717⟩,⟨Z1850,(R (R Z7410 u24 24) u88 88),Z1850,Z1850⟩,(R u63 Z2815 63),(R (R (R (R Z5111 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z1023,(R (R (R Z6957 u24 24) u88 88) u118 118),Z1023,Z1023⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z7553 u24 24) u88 88),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,(R u127 Z3062 127),(R (R Z5408 u48 48) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5858 u48 48) u112 112),Z88,Z88⟩,⟨Z1403,(R Z7145 u74 74),Z1403,Z1403⟩,⟨Z2344,(R (R Z7761 u108 108) u118 118),Z2344,Z2344⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z450 65),Z6326,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7260 u82 82) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2647,Z3697⟩,⟨⟨(R u79 Z747 79),(R Z6636 u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R (R Z7499 u24 24) u88 88) u118 118),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z2902,Z5215⟩,⟨⟨(R Z1070 u81 81),Z6991,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2131 u97 97),Z7636,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R Z3118 u108 108),(R (R Z5510 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z6072,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1478,(R (R Z7168 u74 74) u118 118),Z1478,Z1478⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7817 u118 118),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3399⟩,⟨⟨(R u79 Z555 79),(R (R Z6386 u24 24) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1754,(R (R Z7307 u24 24) u88 88),Z1754,Z1754⟩,Z2684,Z3793⟩,⟨⟨(R Z887 u17 17),Z6706,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R u38 Z1939 38),(R (R Z7516 u24 24) u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u113 Z2953 113),(R (R Z5294 u48 48) u112 112)⟩,⟨⟨Z1110,Z7019,Z1110,Z1110⟩,⟨Z2148,(R Z7676 u118 118),Z2148,Z2148⟩,(R u127 Z3164 127),(R (R Z5544 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u38 (R u8 Z262 8) 38),(R Z6130 u74 74),(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨Z1503,(R (R (R Z7207 u24 24) u82 82) u88 88),Z1503,Z1503⟩,⟨(R u113 Z2531 113),(R (R Z7848 u108 108) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3521⟩,⟨⟨(R u79 Z659 79),(R Z6430 u108 108),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1815 u97 97),Z7343,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2706 49),Z3868⟩,⟨⟨(R Z964 u81 81),(R (R Z6932 u24 24) u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2022,(R (R Z7533 u24 24) u88 88),Z2022,Z2022⟩,Z3005,(R (R Z5339 u26 26) u90 90)⟩,⟨⟨Z1235,(R (R (R Z7048 u74 74) u82 82) u108 108),Z1235,Z1235⟩,⟨(R Z2187 u74 74),(R Z7710 u118 118),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3222,(R (R (R (R Z5582 u26 26) u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1375,(R (R Z7123 u74 74) u108 108),Z1375,Z1375⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z7743 u108 108),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u8 (R Z375 u4 4) 8),(R Z6222 u82 82),(R u8 (R Z375 u4 4) 8),(R u8 (R Z375 u4 4) 8)⟩,⟨(R Z1547 u90 90),(R Z7241 u82 82),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u49 Z2597 49),Z3618⟩,⟨⟨(R Z722 u74 74),(R Z6584 u108 108),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u68 Z1857 68),(R Z7472 u118 118),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u127 Z2841 127),(R (R Z5168 u48 48) u112 112)⟩,⟨⟨Z1037,Z6975,Z1037,Z1037⟩,⟨Z2083,(R (R (R Z7557 u24 24) u88 88) u108 108),Z2083,Z2083⟩,Z3085,Z5415⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5869 u48 48) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u76 Z1426 76),(R (R Z7150 u74 74) u118 118),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2354,(R Z7766 u118 118),Z2354,Z2354⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z481 u12 12),(R (R Z6354 u24 24) u88 88),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1629,(R (R Z7270 u82 82) u118 118),Z1629,Z1629⟩,Z2666,Z3725⟩,⟨⟨(R u79 Z751 79),(R Z6654 u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1927 38),(R (R Z7504 u24 24) u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R (R Z2909 u88 88) u118 118),(R (R Z5225 u26 26) u90 90)⟩,⟨⟨(R Z1075 u81 81),Z6997,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2136,Z7644,Z2136,Z2136⟩,(R Z3122 u108 108),(R (R (R (R Z5517 u26 26) u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6082 u108 108),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1482,(R Z7177 u82 82),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7826 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3418⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7311 u24 24) u88 88),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z2688,Z3823⟩,⟨⟨Z922,(R Z6891 u74 74),Z922,Z922⟩,⟨(R u38 Z1943 38),(R (R (R Z7520 u24 24) u88 88) u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z2961,(R (R Z5308 u48 48) u112 112)⟩,⟨⟨Z1129,(R Z7028 u108 108),Z1129,Z1129⟩,⟨Z2152,Z7684,Z2152,Z2152⟩,Z3177,(R (R Z5559 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z6138 u74 74),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1510,(R (R (R Z7211 u24 24) u82 82) u88 88),Z1510,Z1510⟩,(R u49 Z2542 49),Z3553⟩,⟨⟨Z683,(R Z6442 u118 118),Z683,Z683⟩,⟨Z1820,Z7380,Z1820,Z1820⟩,(R u113 Z2739 113),Z3881⟩,⟨⟨(R Z969 u81 81),Z6942,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2028,(R (R Z7539 u24 24) u88 88),Z2028,Z2028⟩,(R Z3015 u90 90),Z5367⟩,⟨⟨Z1273,(R (R (R Z7068 u24 24) u74 74) u88 88),Z1273,Z1273⟩,⟨Z2229,Z7715,Z2229,Z2229⟩,(R Z3227 u118 118),(R (R Z5604 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5833 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1388,(R Z7131 u74 74),Z1388,Z1388⟩,⟨Z2319,Z7750,Z2319,Z2319⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u24 24),Z6260,(R (R u8 (R Z379 u4 4) 8) u24 24),(R (R u8 (R Z379 u4 4) 8) u24 24)⟩,⟨(R Z1552 u90 90),(R Z7248 u82 82),(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u113 Z2622 113),Z3633⟩,⟨⟨(R u15 Z732 15),Z6604,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1873 38),(R (R Z7489 u24 24) u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z2850 127),(R (R Z5187 u48 48) u112 112)⟩,⟨⟨Z1051,(R Z6980 u118 118),Z1051,Z1051⟩,⟨(R Z2108 u33 33),(R (R Z7561 u24 24) u88 88),(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z3094,(R (R Z5421 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6030 u74 74),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u76 Z1430 76),(R Z7159 u74 74),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u38 Z2365 38),(R Z7798 u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3318⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z6366 u24 24) u88 88),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1653 u88 88),(R (R Z7278 u82 82) u108 108),(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2671,Z3735⟩,⟨⟨(R u79 Z757 79),(R Z6668 u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1931 38),(R (R Z7508 u24 24) u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u49 Z2920 49),(R (R Z5243 u48 48) u112 112)⟩,⟨⟨Z1083,(R Z7007 u118 118),Z1083,Z1083⟩,⟨Z2140,(R Z7650 u118 118),Z2140,Z2140⟩,(R u63 Z3128 63),(R (R (R (R Z5528 u26 26) u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6096 u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1493,(R Z7193 u82 82),Z1493,Z1493⟩,⟨(R u49 Z2509 49),(R Z7833 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3488⟩,⟨⟨(R u15 Z634 15),Z6410,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1788 u33 33),(R (R Z7316 u24 24) u88 88),(R Z1788 u33 33),(R Z1788 u33 33)⟩,Z2693,Z3843⟩,⟨⟨Z935,(R Z6905 u82 82),Z935,Z935⟩,⟨Z2004,(R (R Z7524 u24 24) u88 88),Z2004,Z2004⟩,(R Z2989 u26 26),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨Z1167,(R Z7034 u118 118),Z1167,Z1167⟩,⟨Z2156,Z7689,Z2156,Z2156⟩,Z3200,(R (R Z5567 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z6152 u74 74) u108 108),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1520,(R Z7227 u82 82),Z1520,Z1520⟩,(R u49 Z2546 49),Z3582⟩,⟨⟨Z691,Z6536,Z691,Z691⟩,⟨Z1826,(R (R Z7401 u24 24) u88 88),Z1826,Z1826⟩,(R Z2750 u118 118),Z5078⟩,⟨⟨Z979,(R (R Z6949 u24 24) u88 88),Z979,Z979⟩,⟨(R u38 (R u8 Z2034 8) 38),(R (R (R Z7544 u24 24) u88 88) u118 118),(R u38 (R u8 Z2034 8) 38),(R u38 (R u8 Z2034 8) 38)⟩,(R u63 Z3025 63),Z5379⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z7084 u24 24) u74 74) u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2236 u108 108),Z7720,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3237 63),(R (R Z5668 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5749 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1341,(R (R (R Z7089 u24 24) u74 74) u88 88),Z1341,Z1341⟩,⟨Z2244,Z7727,Z2244,Z2244⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z340 79),(R Z6168 u74 74),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1534,(R Z7232 u82 82),Z1534,Z1534⟩,(R u49 Z2551 49),Z3598⟩,⟨⟨Z711,Z6558,Z711,Z711⟩,⟨Z1845,(R (R Z7407 u24 24) u88 88),Z1845,Z1845⟩,(R u38 Z2773 38),(R (R Z5104 u26 26) u90 90)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u8 Z2049 8),(R (R (R Z7550 u24 24) u88 88) u118 118),(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R u127 Z3056 127),(R (R Z5404 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5849 u48 48) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1394,(R Z7136 u74 74),Z1394,Z1394⟩,⟨Z2330,(R Z7757 u118 118),Z2330,Z2330⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z446 65),Z6298,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7254 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2634 113),Z3644⟩,⟨⟨(R u79 Z744 79),(R Z6624 u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R (R Z7496 u24 24) u88 88) u108 108),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R Z2883 u24 24),Z5197⟩,⟨⟨Z1063,Z6988,Z1063,Z1063⟩,⟨Z2119,(R (R (R Z7566 u24 24) u88 88) u118 118),Z2119,Z2119⟩,Z3110,Z5447⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z6058,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1447,(R (R Z7164 u74 74) u108 108),Z1447,Z1447⟩,⟨Z2384,(R Z7808 u108 108),Z2384,Z2384⟩,Z3392⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z6378 u24 24) u88 88),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1712,(R (R Z7290 u82 82) u118 118),Z1712,Z1712⟩,Z2680,Z3767⟩,⟨⟨(R u79 Z787 79),(R (R Z6684 u108 108) u118 118),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1936 38),(R (R Z7513 u24 24) u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u113 Z2946 113),(R (R Z5273 u48 48) u112 112)⟩,⟨⟨Z1094,Z7015,Z1094,Z1094⟩,⟨Z2145,Z7670,Z2145,Z2145⟩,(R u127 Z3154 127),(R (R (R (R Z5538 u26 26) u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1499,(R (R (R Z7204 u24 24) u82 82) u88 88),Z1499,Z1499⟩,⟨(R u113 Z2526 113),(R Z7843 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3505⟩,⟨⟨(R u79 Z656 79),Z6422,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1812 u97 97),Z7333,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2698,Z3861⟩,⟨⟨Z960,(R Z6913 u82 82),Z960,Z960⟩,⟨Z2013,(R (R (R Z7529 u24 24) u88 88) u118 118),Z2013,Z2013⟩,Z2997,(R (R Z5335 u26 26) u90 90)⟩,⟨⟨(R Z1177 u88 88),(R (R Z7042 u74 74) u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2184 u74 74) u108 108),Z7698,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,Z3215,(R (R (R (R Z5573 u26 26) u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5783 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1369,(R (R (R (R Z7093 u24 24) u74 74) u88 88) u118 118),Z1369,Z1369⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z7732 u118 118),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z346 79),(R Z6196 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1541,(R (R Z7236 u82 82) u118 118),Z1541,Z1541⟩,(R (R Z2593 u82 82) u118 118),Z3615⟩,⟨⟨(R Z718 u74 74),Z6568,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u68 Z1851 68),(R Z7451 u118 118),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u127 Z2834 127),(R (R Z5112 u26 26) u90 90)⟩,⟨⟨Z1025,(R (R Z6958 u24 24) u88 88),Z1025,Z1025⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R Z7554 u24 24) u88 88),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,(R u127 Z3063 127),(R (R Z5412 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5859 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1412,(R Z7146 u74 74),Z1412,Z1412⟩,⟨Z2345,Z7763,Z2345,Z2345⟩,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z452 65),(R Z6330 u108 108),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1606,(R Z7262 u82 82),Z1606,Z1606⟩,Z2662,Z3699⟩,⟨⟨(R u79 Z748 79),Z6640,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1923 u97 97),(R (R Z7501 u24 24) u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z2906 u118 118),(R (R Z5222 u26 26) u90 90)⟩,⟨⟨(R Z1071 u81 81),Z6993,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2133 u97 97),(R Z7638 u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3119,(R (R Z5511 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,Z6076,Z194,Z194⟩,⟨Z1479,(R Z7169 u74 74),Z1479,Z1479⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7818 u108 108),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3412⟩,⟨⟨(R u79 Z556 79),(R (R Z6388 u24 24) u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z7308 u24 24) u88 88),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,Z2685,Z3794⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R Z6710 u118 118),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u38 Z1940 38),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u113 Z2955 113),Z5295⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z7020 u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2149,(R Z7678 u108 108),Z2149,Z2149⟩,(R u127 Z3165 127),(R (R (R (R Z5547 u26 26) u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u38 (R u8 Z263 8) 38),(R Z6132 u74 74),(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨Z1504,(R (R (R Z7208 u24 24) u82 82) u88 88),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z7849 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨(R u79 Z660 79),(R Z6432 u108 108),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1817 u97 97),Z7350,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u49 Z2707 49),Z3874⟩,⟨⟨(R Z965 u81 81),Z6936,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2024,(R (R (R Z7534 u24 24) u88 88) u108 108),Z2024,Z2024⟩,Z3008,Z5345⟩,⟨⟨Z1248,(R (R (R Z7054 u24 24) u74 74) u88 88),Z1248,Z1248⟩,⟨(R (R Z2188 u74 74) u108 108),Z7711,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,(R Z3224 u118 118),(R (R (R (R Z5583 u26 26) u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5819 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1376,(R Z7125 u74 74),Z1376,Z1376⟩,⟨Z2295,(R Z7746 u118 118),Z2295,Z2295⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R u8 (R Z376 u4 4) 8) u24 24),(R (R Z6238 u24 24) u88 88),(R (R u8 (R Z376 u4 4) 8) u24 24),(R (R u8 (R Z376 u4 4) 8) u24 24)⟩,⟨(R Z1548 u90 90),(R (R Z7243 u82 82) u108 108),(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R u49 Z2598 49),Z3619⟩,⟨⟨(R Z723 u74 74),(R Z6594 u118 118),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u68 Z1860 68),Z7476,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u127 Z2846 127),(R (R Z5174 u48 48) u112 112)⟩,⟨⟨Z1038,Z6976,Z1038,Z1038⟩,⟨Z2084,(R (R (R Z7558 u24 24) u88 88) u108 108),Z2084,Z2084⟩,Z3086,Z5417⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5870 u48 48) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1427,(R (R Z7153 u74 74) u108 108),Z1427,Z1427⟩,⟨(R u38 Z2356 38),Z7767,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z6358 u24 24) u88 88),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R Z1630 u24 24),(R (R Z7273 u82 82) u108 108),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2667,Z3726⟩,⟨⟨(R u79 Z752 79),(R Z6656 u108 108),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1928 38),(R (R Z7505 u24 24) u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R Z2910 u88 88),(R (R Z5228 u26 26) u90 90)⟩,⟨⟨Z1076,Z6998,Z1076,Z1076⟩,⟨Z2137,Z7645,Z2137,Z2137⟩,(R Z3123 u108 108),(R (R Z5520 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6084 u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1490,(R Z7181 u82 82),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7827,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3420⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R Z6398 u24 24) u88 88),(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1770,(R (R Z7313 u24 24) u88 88),Z1770,Z1770⟩,Z2690,Z3830⟩,⟨⟨Z925,(R (R Z6896 u74 74) u108 108),Z925,Z925⟩,⟨(R u38 Z1944 38),(R (R Z7521 u24 24) u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z2965,Z5317⟩,⟨⟨(R Z1150 u24 24),(R (R Z7029 u108 108) u118 118),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2153,(R Z7685 u118 118),Z2153,Z2153⟩,Z3194,(R (R Z5560 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R Z6142 u74 74),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1514,(R (R (R Z7212 u24 24) u82 82) u88 88),Z1514,Z1514⟩,(R u49 Z2543 49),Z3557⟩,⟨⟨Z688,Z6446,Z688,Z688⟩,⟨Z1821,Z7396,Z1821,Z1821⟩,(R u113 Z2743 113),Z3884⟩,⟨⟨Z970,(R (R Z6946 u24 24) u88 88),Z970,Z970⟩,⟨Z2029,(R (R (R Z7541 u24 24) u88 88) u108 108),Z2029,Z2029⟩,(R Z3016 u90 90),(R (R Z5369 u48 48) u112 112)⟩,⟨⟨Z1274,(R (R Z7080 u74 74) u118 118),Z1274,Z1274⟩,⟨Z2230,(R Z7716 u118 118),Z2230,Z2230⟩,(R Z3228 u118 118),(R (R Z5613 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5834 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1389,(R (R Z7132 u74 74) u108 108),Z1389,Z1389⟩,⟨Z2326,Z7751,Z2326,Z2326⟩,(R u127 Z3263 127)⟩,⟨⟨Z406,Z6272,Z406,Z406⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7249 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2623 113),Z3637⟩,⟨⟨(R u15 Z735 15),Z6608,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1886,(R (R Z7490 u24 24) u88 88),Z1886,Z1886⟩,(R u127 Z2852 127),(R (R Z5188 u48 48) u112 112)⟩,⟨⟨Z1052,Z6982,Z1052,Z1052⟩,⟨Z2110,(R (R (R Z7562 u24 24) u88 88) u118 118),Z2110,Z2110⟩,Z3099,(R (R Z5424 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6042,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z1437 76),(R Z7160 u74 74),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u38 Z2366 38),Z7799,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3320⟩,⟨⟨(R u15 Z531 15),(R (R Z6368 u24 24) u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1654 u88 88),(R (R Z7284 u82 82) u108 108),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2672,Z3739⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z6670,(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,⟨(R u38 Z1932 38),(R (R Z7509 u24 24) u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u49 Z2921 49),Z5258⟩,⟨⟨Z1084,Z7009,Z1084,Z1084⟩,⟨Z2141,Z7654,Z2141,Z2141⟩,(R u63 Z3140 63),(R (R Z5529 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6098,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1494,(R Z7195 u82 82),Z1494,Z1494⟩,⟨(R u49 Z2511 49),(R (R Z7835 u108 108) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3489⟩,⟨⟨(R u79 Z645 79),Z6412,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1789 u33 33),(R (R Z7317 u24 24) u88 88),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2694,Z3847⟩,⟨⟨(R Z941 u17 17),(R Z6906 u82 82),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2006,(R (R Z7525 u24 24) u88 88),Z2006,Z2006⟩,(R Z2990 u26 26),(R (R Z5329 u26 26) u90 90)⟩,⟨⟨Z1168,Z7035,Z1168,Z1168⟩,⟨Z2167,Z7691,Z2167,Z2167⟩,Z3201,(R (R (R (R Z5568 u26 26) u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R (R Z299 u72 72) u102 102),(R Z6154 u74 74),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1525 u26 26),(R Z7228 u82 82),(R Z1525 u26 26),(R Z1525 u26 26)⟩,(R u49 Z2547 49),Z3585⟩,⟨⟨Z695,Z6540,Z695,Z695⟩,⟨Z1829,(R (R Z7402 u24 24) u88 88),Z1829,Z1829⟩,Z2755,(R (R Z5084 u48 48) u112 112)⟩,⟨⟨Z985,(R (R Z6950 u24 24) u88 88),Z985,Z985⟩,⟨(R u8 Z2040 8),(R (R Z7546 u24 24) u88 88),(R u8 Z2040 8),(R u8 Z2040 8)⟩,(R u127 Z3045 127),Z5380⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z7085 u24 24) u74 74) u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2237 u108 108),(R Z7723 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3244 63),(R (R Z5713 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5764 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1343,(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),Z1343,Z1343⟩,⟨Z2245,(R Z7728 u118 118),Z2245,Z2245⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z341 79),(R Z6172 u82 82),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1535,(R (R Z7233 u82 82) u108 108),Z1535,Z1535⟩,(R u113 Z2569 113),Z3602⟩,⟨⟨Z712,(R Z6562 u118 118),Z712,Z712⟩,⟨Z1847,(R (R Z7408 u24 24) u88 88),Z1847,Z1847⟩,Z2806,(R (R Z5105 u26 26) u90 90)⟩,⟨⟨(R u68 Z1016 68),(R (R Z6955 u24 24) u88 88),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2062,(R (R Z7551 u24 24) u88 88),Z2062,Z2062⟩,(R u127 Z3057 127),Z5405⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5853 u48 48) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1399,(R (R Z7140 u74 74) u108 108),Z1399,Z1399⟩,⟨Z2339,Z7758,Z2339,Z2339⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z447 65),Z6310,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7255 u82 82) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2635 113),Z3647⟩,⟨⟨(R u79 Z745 79),Z6628,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z7497 u24 24) u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R Z2884 u24 24),(R (R Z5204 u48 48) u112 112)⟩,⟨⟨Z1064,Z6989,Z1064,Z1064⟩,⟨Z2128,Z7620,Z2128,Z2128⟩,Z3112,(R (R Z5469 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z6064,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1452,(R (R (R Z7165 u74 74) u108 108) u118 118),Z1452,Z1452⟩,⟨Z2393,(R (R Z7810 u108 108) u118 118),Z2393,Z2393⟩,Z3395⟩,⟨⟨(R u79 Z550 79),(R (R Z6380 u24 24) u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1736 u33 33),(R Z7291 u82 82),(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2681,Z3773⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z6688 u108 108),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u38 Z1937 38),(R (R Z7514 u24 24) u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u113 Z2947 113),Z5274⟩,⟨⟨Z1095,(R Z7017 u108 108),Z1095,Z1095⟩,⟨Z2146,(R Z7671 u118 118),Z2146,Z2146⟩,(R u127 Z3162 127),(R (R Z5539 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,(R Z6118 u74 74),Z247,Z247⟩,⟨Z1500,(R (R (R Z7205 u24 24) u82 82) u88 88),Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R (R Z7844 u108 108) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3510⟩,⟨⟨(R u79 Z657 79),Z6424,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1813 u97 97),Z7336,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2699,Z3864⟩,⟨⟨Z961,(R (R Z6918 u24 24) u88 88),Z961,Z961⟩,⟨Z2016,(R (R Z7530 u24 24) u88 88),Z2016,Z2016⟩,Z3002,(R (R (R (R Z5336 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨(R Z1179 u88 88),(R (R Z7043 u74 74) u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z7700 u108 108),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,Z3216,(R (R (R (R Z5577 u26 26) u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5784 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1370,(R (R (R Z7094 u24 24) u74 74) u88 88),Z1370,Z1370⟩,⟨(R (R Z2265 u12 12) u48 48),Z7737,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z349 u72 72),(R Z6200 u82 82),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1542,(R Z7237 u82 82),Z1542,Z1542⟩,Z2594,Z3616⟩,⟨⟨(R Z719 u74 74),Z6576,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u68 Z1854 68),(R Z7459 u118 118),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u127 Z2837 127),(R (R Z5144 u48 48) u112 112)⟩,⟨⟨Z1031,Z6972,Z1031,Z1031⟩,⟨(R (R Z2081 u72 72) u112 112),(R (R (R Z7555 u24 24) u88 88) u118 118),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,Z3068,(R (R Z5413 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5863 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1417 u12 12) u26 26),(R (R Z7147 u74 74) u108 108),(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨Z2347,(R Z7764 u118 118),Z2347,Z2347⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z455 u74 74),Z6346,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1627 u24 24),(R (R Z7263 u82 82) u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2664,Z3703⟩,⟨⟨(R u79 Z749 79),(R Z6648 u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1925 38),(R (R Z7502 u24 24) u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R (R Z2907 u88 88) u118 118),(R (R Z5223 u26 26) u90 90)⟩,⟨⟨(R Z1072 u81 81),Z6994,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2134 u97 97),Z7640,(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R Z3120 u108 108),(R (R Z5514 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6078,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1480,(R (R Z7172 u74 74) u118 118),Z1480,Z1480⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7824 u108 108),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3413⟩,⟨⟨(R u79 Z557 79),(R (R Z6390 u24 24) u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z7309 u24 24) u88 88),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,Z2686,Z3797⟩,⟨⟨(R (R Z889 u17 17) u26 26),(R Z6712 u118 118),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R u38 Z1941 38),(R (R Z7518 u24 24) u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u113 Z2956 113),(R (R Z5299 u48 48) u112 112)⟩,⟨⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z7024,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2150,Z7682,Z2150,Z2150⟩,(R u127 Z3166 127),(R (R Z5548 u26 26) u90 90)⟩⟩,⟨⟨⟨Z281,(R Z6134 u74 74),Z281,Z281⟩,⟨Z1508,(R (R (R Z7209 u24 24) u82 82) u88 88),Z1508,Z1508⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7850,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3538⟩,⟨⟨Z669,Z6434,Z669,Z669⟩,⟨Z1818,(R Z7372 u108 108),Z1818,Z1818⟩,(R u49 Z2719 49),Z3875⟩,⟨⟨(R Z966 u81 81),Z6937,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2025,(R (R Z7536 u24 24) u88 88),Z2025,Z2025⟩,(R Z3013 u90 90),(R (R Z5348 u48 48) u112 112)⟩,⟨⟨(R (R Z1259 u17 17) u26 26),(R Z7060 u74 74),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2189,Z7712,Z2189,Z2189⟩,(R Z3225 u118 118),(R (R Z5585 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5824 u48 48) u112 112),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1382,(R Z7128 u74 74),Z1382,Z1382⟩,⟨Z2300,Z7747,Z2300,Z2300⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R u8 Z377 8) u24 24),(R (R Z6240 u24 24) u88 88),(R (R u8 Z377 8) u24 24),(R (R u8 Z377 8) u24 24)⟩,⟨(R Z1549 u90 90),(R Z7245 u82 82),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u49 Z2610 49),Z3620⟩,⟨⟨(R u15 Z726 15),(R Z6596 u118 118),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u68 Z1863 68),Z7483,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u127 Z2847 127),(R (R Z5179 u48 48) u112 112)⟩,⟨⟨(R Z1046 u17 17),Z6978,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2105 u33 33),(R (R (R (R Z7559 u24 24) u88 88) u108 108) u118 118),(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3087,(R (R Z5419 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5871 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u76 Z1428 76),(R (R Z7156 u74 74) u118 118),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u38 Z2357 38),(R Z7768 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z6362 u24 24) u88 88),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1631 u24 24),(R Z7275 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2668,Z3729⟩,⟨⟨(R u79 Z753 79),Z6660,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1929 38),(R (R Z7506 u24 24) u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R (R Z2911 u88 88) u118 118),(R (R (R (R Z5231 u26 26) u48 48) u90 90) u112 112)⟩,⟨⟨Z1081,(R Z6999 u118 118),Z1081,Z1081⟩,⟨Z2138,Z7648,Z2138,Z2138⟩,Z3124,(R (R Z5521 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6086,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1491,(R (R (R Z7188 u24 24) u82 82) u88 88),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7828 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3458⟩,⟨⟨(R u15 Z621 15),Z6402,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1782,(R (R Z7314 u24 24) u88 88),Z1782,Z1782⟩,Z2691,Z3832⟩,⟨⟨Z926,(R Z6898 u74 74),Z926,Z926⟩,⟨Z1977,(R (R Z7522 u24 24) u88 88),Z1977,Z1977⟩,Z2986,(R (R Z5323 u48 48) u112 112)⟩,⟨⟨(R Z1153 u24 24),Z7031,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,Z7686,Z2154,Z2154⟩,Z3195,(R (R (R (R Z5562 u26 26) u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R Z6144 u74 74),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1515,(R (R (R (R Z7213 u24 24) u82 82) u88 88) u118 118),Z1515,Z1515⟩,(R u49 Z2544 49),Z3560⟩,⟨⟨Z689,(R Z6486 u118 118),Z689,Z689⟩,⟨Z1823,(R (R Z7399 u24 24) u88 88),Z1823,Z1823⟩,(R u113 Z2744 113),Z5072⟩,⟨⟨Z972,(R (R Z6947 u24 24) u88 88),Z972,Z972⟩,⟨Z2030,(R (R Z7542 u24 24) u88 88),Z2030,Z2030⟩,(R Z3017 u90 90),Z5375⟩,⟨⟨Z1277,(R (R (R Z7082 u24 24) u74 74) u88 88),Z1277,Z1277⟩,⟨Z2231,Z7717,Z2231,Z2231⟩,(R Z3229 u118 118),(R (R Z5648 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5839 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1390,(R Z7133 u74 74),Z1390,Z1390⟩,⟨Z2327,(R Z7752 u118 118),Z2327,Z2327⟩,Z3264⟩,⟨⟨(R u1 Z414 1),(R Z6276 u108 108),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7251 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2624 113),Z3639⟩,⟨⟨(R u15 Z741 15),(R Z6610 u108 108),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,(R (R Z7491 u24 24) u88 88),Z1911,Z1911⟩,Z2855,(R (R Z5189 u48 48) u112 112)⟩,⟨⟨Z1053,Z6984,Z1053,Z1053⟩,⟨Z2113,(R (R Z7563 u24 24) u88 88),Z2113,Z2113⟩,Z3101,(R (R (R (R Z5427 u26 26) u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6046 u24 24) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z1439 76),(R (R Z7161 u74 74) u118 118),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u38 Z2368 38),Z7800,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3324⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z6370 u24 24) u88 88),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1655,(R (R (R Z7285 u82 82) u108 108) u118 118),Z1655,Z1655⟩,Z2673,Z3756⟩,⟨⟨(R u15 Z761 15),Z6672,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1933 38),(R (R (R Z7510 u24 24) u88 88) u118 118),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u49 Z2932 49),Z5261⟩,⟨⟨Z1085,Z7012,Z1085,Z1085⟩,⟨Z2142,(R Z7658 u118 118),Z2142,Z2142⟩,(R u127 Z3151 127),(R (R Z5531 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6108 u74 74),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1495,(R Z7198 u82 82),Z1495,Z1495⟩,⟨(R u49 Z2515 49),(R Z7836 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3493⟩,⟨⟨(R u79 Z646 79),Z6414,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1796,(R (R (R Z7318 u24 24) u88 88) u118 118),Z1796,Z1796⟩,Z2695,Z3848⟩,⟨⟨Z948,(R Z6907 u82 82),Z948,Z948⟩,⟨Z2007,(R (R (R Z7526 u24 24) u88 88) u108 108),Z2007,Z2007⟩,(R Z2991 u26 26),(R (R Z5330 u26 26) u90 90)⟩,⟨⟨Z1171,(R Z7036 u118 118),Z1171,Z1171⟩,⟨Z2168,(R Z7692 u108 108),Z2168,Z2168⟩,Z3209,(R (R Z5569 u26 26) u90 90)⟩⟩,⟨⟨⟨Z300,(R (R Z6162 u74 74) u118 118),Z300,Z300⟩,⟨Z1528,(R Z7229 u82 82),Z1528,Z1528⟩,(R u49 Z2548 49),Z3587⟩,⟨⟨Z705,Z6544,Z705,Z705⟩,⟨Z1830,(R (R Z7404 u24 24) u88 88),Z1830,Z1830⟩,(R u38 Z2767 38),(R (R Z5088 u26 26) u90 90)⟩,⟨⟨(R (R Z995 u4 4) u24 24),(R (R Z6951 u24 24) u88 88),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨(R u38 Z2042 38),(R (R (R Z7547 u24 24) u88 88) u108 108),(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u127 Z3049 127),Z5381⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z7086 u24 24) u74 74) u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2238 u108 108),(R Z7724 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3245 63),(R (R Z5728 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24201 ok24201)
